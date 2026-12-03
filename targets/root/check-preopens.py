#!/usr/bin/env python3
"""Replay the root.preopens fixtures as an unprivileged user on a Unix host."""

import json
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent


def populate(directory):
    (directory / "empty.txt").touch()
    (directory / "nul.bin").write_bytes(b"\0a\0")
    (directory / "sub").mkdir()
    (directory / "sub/inner.txt").write_bytes(b"inner\n")
    (directory / "link").symlink_to("sub/inner.txt")
    (directory / "escape").symlink_to("/etc/hosts")
    (directory / "adir").mkdir()
    (directory / "noperm.txt").touch()
    (directory / "noperm.txt").chmod(0)
    (directory / "ro.txt").write_bytes(b"ro")
    (directory / "ro.txt").chmod(0o444)
    (directory / "trunc.txt").write_bytes(b"old contents\n")
    (directory / "app.txt").write_bytes(b"ab")


def check(fixture, command, driver):
    with tempfile.TemporaryDirectory() as temp:
        sandbox = Path(temp)
        preopen = []
        if "preopens" in fixture:
            for index, files in enumerate(fixture["preopens"]):
                directory = sandbox / f"dir{index}"
                directory.mkdir()
                for name, hex_bytes in files.items():
                    (directory / name).write_bytes(bytes.fromhex(hex_bytes))
                preopen.extend(["--dir", f"{directory}::{directory.name}"])
        else:
            populate(sandbox)
            preopen = ["--dir", f"{sandbox}::."]
        program, *args = shlex.split(fixture["start"])
        if program != "fio":
            raise ValueError(f"unknown fixture driver {program}")
        actual = subprocess.run(
            [*command, *preopen, driver, *args],
            input=bytes.fromhex(fixture.get("stdinHex", "")),
            capture_output=True,
            timeout=30,
        )
        expected = (fixture["exit_status"], fixture.get("stdoutHex", ""), b"")
        observed = (actual.returncode, actual.stdout.hex(), actual.stderr)
        if observed != expected:
            return f"expected {expected!r}, got {observed!r}"
        if "file" in fixture:
            path = sandbox / fixture["file"]
            content = path.read_bytes().hex() if path.is_file() else None
            if content != fixture["fileHex"]:
                return f"{path.name} expected {fixture['fileHex']!r}, got {content!r}"


def main():
    fixtures = [
        f for f in json.loads((HERE / "fixtures.json").read_text())
        if f["milestone"] == "root.preopens"
    ]
    if not fixtures:
        raise ValueError("no root.preopens fixtures")
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        for module in ("wasi-p1", "root", "fio"):
            subprocess.run(
                ["wasm-tools", "parse", HERE / f"{module}.wat", "-o", work / f"{module}.wasm"],
                check=True,
            )
        command = [
            "wasmtime", "run", "--preload", f"root_host={work / 'wasi-p1.wasm'}",
            "--preload", f"root={work / 'root.wasm'}",
        ]
        failures = 0
        for fixture in fixtures:
            error = check(fixture, command, work / "fio.wasm")
            if error:
                print(f"{fixture['name']}: {error}", file=sys.stderr)
                failures += 1
        print(f"{len(fixtures) - failures}/{len(fixtures)} root.preopens fixtures passed")
        return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main())
