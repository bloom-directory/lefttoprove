"""Build and replay the command evidence from one set of assembled bytes."""

import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import select
import subprocess
import tarfile
import tempfile
import time

REPO = Path(__file__).resolve().parents[2]
WASMTIME = "42.0.1"
MODULES = ("root.wasm", "wasi-p1.wasm")
PROFILES = ("cat", "wc")
ISOLATION = ["--network", "none", "--cap-drop", "ALL",
             "--security-opt", "no-new-privileges"]


def output(command, **kwargs):
    return subprocess.check_output(command, text=True, **kwargs).strip()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def archive(command, path, **kwargs):
    path.mkdir()
    with tarfile.open(fileobj=io.BytesIO(subprocess.check_output(command, **kwargs))) as tar:
        tar.extractall(path, filter="data")


def docker(image, source, artifacts=None):
    command = ["docker", "run", "--rm", "--platform", "linux/amd64", *ISOLATION, "-v", f"{source}:/src:ro"]
    if artifacts is not None:
        command += ["-v", f"{artifacts}:/artifacts:ro"]
    return [*command, image]


def build(destination, image):
    revision = output(["git", "rev-parse", "HEAD"], cwd=REPO)
    destination.mkdir(parents=True)
    source = destination / "source"
    archive(["git", "archive", revision], source, cwd=REPO)
    artifacts = destination / "wasm"
    archive(docker(image, source) + ["sh", "-eu", "-c", """
        [ "$(wasm-tools --version | cut -d ' ' -f 2)" = 1.252.0 ]
        work=$(mktemp -d)
        cd "$work"
        for module in root/root root/wasi-p1 cat/cat wc/wc; do
            wasm-tools parse "/src/targets/$module.wat" -o "${module##*/}.wasm"
        done
        tar -cf - ./*.wasm
    """], artifacts)
    image_data = json.loads(output(["docker", "image", "inspect", image]))[0]
    tools = output(docker(image, source) + ["sh", "-ec",
        'git -C "$WASMCERT" rev-parse HEAD && opam exec -- rocq --version'])
    wasmcert_revision, rocq_version = tools.split("\n", 1)
    registry = json.loads((source / ".github/targets.json").read_text())["targets"]
    manifest = {
        "schema_version": 1,
        "revision": revision,
        "image_id": image_data["Id"],
        "wasmcert_revision": wasmcert_revision,
        "rocq": rocq_version,
        "image_digests": image_data["RepoDigests"] or [],
        "wasm_tools": "1.252.0",
        "wasmtime": WASMTIME,
        "wasm": {name: digest(artifacts / name) for name in
                 (*MODULES, *(f"{target}.wasm" for target in PROFILES))},
        "profiles": {
            target: {
                "proof": f"targets/{target}/Contract.v",
                "theorem": "artifact_accepted",
                "statement": registry[target]["statement"],
                "entry_point": "_start",
                "preloads": ["root_host=wasi-p1.wasm", "root=root.wasm"],
            } for target in PROFILES
        },
    }
    (destination / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")


def check_artifacts(bundle):
    manifest = json.loads((bundle / "manifest.json").read_text())
    expected = {*MODULES, *(f"{target}.wasm" for target in PROFILES)}
    if set(manifest["wasm"]) != expected:
        raise SystemExit("Missing or unexpected Wasm files in manifest")
    for name, expected_digest in manifest["wasm"].items():
        if digest(bundle / "wasm" / name) != expected_digest:
            raise SystemExit(f"SHA-256 mismatch for {name}")
    return manifest


def proof(bundle, image):
    manifest = check_artifacts(bundle)
    if image is None:
        image = manifest["image_digests"][0] if manifest["image_digests"] else manifest["image_id"]
    base = docker(image, bundle / "source", bundle / "wasm")
    for target in PROFILES:
        command = base + ["sh", "-ec", """
            cd /src
            exec opam exec -- sh "targets/$1/verify.sh" \
              /artifacts/root.wasm "/artifacts/$1.wasm" /artifacts/wasi-p1.wasm
        """, "sh", target]
        result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                text=True, timeout=900)
        (bundle / f"{target}-proof.log").write_text(result.stdout)
        print(result.stdout, end="")
        result.check_returncode()


def expect(name, result, code, stdout):
    if (result.returncode, result.stdout) != (code, stdout):
        preview = result.stdout[:80] if result.stdout is not None else None
        raise SystemExit(f"{name} failed: exit={result.returncode}, stdout={preview!r}, "
                         f"stderr={result.stderr[:160]!r}")


def runtime(bundle):
    manifest = check_artifacts(bundle)
    version = output(["wasmtime", "--version"])
    if version.split()[1] != manifest["wasmtime"] or manifest["wasmtime"] != WASMTIME:
        raise SystemExit(f"Expected Wasmtime {WASMTIME}, found {version}")
    artifacts = bundle / "wasm"
    env = dict(os.environ, LC_ALL="C")

    def command(target):
        return ["wasmtime", "run", "--preload", f"root_host={artifacts / 'wasi-p1.wasm'}",
                "--preload", f"root={artifacts / 'root.wasm'}", str(artifacts / f"{target}.wasm")]

    names = []
    for name, data in (
        ("empty", b""), ("binary", bytes(range(256))), ("unterminated", b"alpha\nbeta"),
        ("9 bytes", b"x" * 9), ("10 bytes", b"x" * 10),
        ("99 lines", b"\n" * 99), ("100 lines", b"\n" * 100),
        ("buffer boundary", b"x" * 65535 + b"\n" + b"y"),
    ):
        for target in PROFILES:
            stdout = data if target == "cat" else f"{data.count(10):7d} {len(data):7d}\n".encode()
            result = subprocess.run(command(target), input=data, env=env, capture_output=True, timeout=45)
            case = f"{target} {name}"
            expect(case, result, 0, stdout)
            names.append(case)

    case = "wc eight-digit count"
    result = subprocess.run(command("wc"), input=b"x" * 10_000_000, env=env,
                            capture_output=True, timeout=45)
    expect(case, result, 0, b"      0 10000000\n")
    names.append(case)

    fd = os.open(artifacts, os.O_RDONLY)
    try:
        result = subprocess.run(command("cat"), stdin=fd, env=env, capture_output=True, timeout=45)
        expect("cat read error", result, 1, b"")
        names.append("cat read error")
    finally:
        os.close(fd)

    reader, writer = os.pipe()
    os.close(reader)
    try:
        result = subprocess.run(command("cat"), input=b"x", env=env, stdout=writer,
                                stderr=subprocess.PIPE, timeout=45)
        expect("cat write error", result, 1, None)
        names.append("cat write error")
    finally:
        os.close(writer)

    # The input exceeds pipe capacity. Closing stdout after a prefix
    # forces a write failure after at least those bytes reached the reader.
    with tempfile.TemporaryFile() as stdin:
        prefix = bytes(range(64))
        stdin.write(prefix * 65536)
        stdin.seek(0)
        with subprocess.Popen(command("cat"), stdin=stdin, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, env=env) as process:
            try:
                observed = bytearray()
                deadline = time.monotonic() + 45
                while len(observed) < len(prefix):
                    if not select.select([process.stdout], [], [], max(0, deadline - time.monotonic()))[0]:
                        raise TimeoutError("cat did not produce the test prefix")
                    chunk = os.read(process.stdout.fileno(), len(prefix) - len(observed))
                    if not chunk:
                        break
                    observed.extend(chunk)
                process.stdout.close()
                exit_status = process.wait(timeout=45)
            except BaseException:
                process.kill()
                raise
        if (observed, exit_status) != (prefix, 1):
            raise SystemExit("cat did not preserve the observed prefix on a broken pipe")
        names.append("cat write error after output")

    report = {"runtime": version, "system": platform.platform(), "passed": names}
    (bundle / "runtime-results.json").write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(names)} runtime cases passed with {version}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("build", "proof", "runtime"))
    parser.add_argument("bundle", type=Path)
    parser.add_argument("--image")
    args = parser.parse_args()
    bundle = args.bundle.resolve()
    if args.mode == "build":
        if args.image is None:
            parser.error("build requires --image")
        build(bundle, args.image)
    elif args.mode == "proof":
        proof(bundle, args.image)
    else:
        runtime(bundle)


if __name__ == "__main__":
    main()
