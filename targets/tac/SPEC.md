# tac — reverse LF-terminated records from stdin

With no options or operands, `LC_ALL=C tac` reads a byte stream from a pipe. For this profile stdin is empty or ends in LF, and its total length is at most 65,536 bytes, including every LF. The output contains the same records in reverse order. Each record keeps its payload and trailing LF. Consecutive LFs represent blank records. NUL, CR and non-UTF-8 bytes are ordinary payload. Successful execution produces empty stderr and process status 0. Custom separators, operands, unterminated or oversized input, and I/O failures are outside the profile. The reference is GNU Coreutils 9.11. [GNU tac manual](https://www.gnu.org/software/coreutils/manual/html_node/tac-invocation.html)

## Milestone tac.records

```coq
Theorem records_accepted : TacContract.records root_bytes tac_bytes.
```

The two arguments are the embedded bytes of the assembled root and tac modules. The contract requires WasmCert to decode both. Its linking witness supplies a single store linking both instances, with typed function imports and the declared memory minima. Root exports `read_byte` and `write_byte`. Tac imports those operations from root and exports its command body as `tac() -> i32`. The checker should compile the existing `Specs.RootContract` and `Specs.UniqContract` before `Specs.TacContract`. The latter reuses uniq's generic typed linking and private-memory host definitions. The proof prerequisite is `root.io`.

For every list of LF-free payloads whose encoded input fits the bound, the initial stdin is the concatenation of those payloads with one LF after each. From any ready state and any caller frame, execution of the `tac` export consumes all of stdin, appends the encoded reversed list to the existing stdout prefix, and returns i32 zero in the caller's frame. The final state is ready. This states the command body's byte and status result. Process startup, stderr and the mapping to a process exit status are checked at the CLI boundary by fixtures.

The host serves the next stdin byte, or EOF when stdin is empty. A read leaves stdout alone. A successful write appends a single byte to stdout and leaves stdin alone. Both preserve the command's private memories and the invariant that the instances remain linked. The invariant is closed under the command rewriting its own memories at the same types and sizes. The byte limit bounds **input length** and permits a one-page input buffer. It places no requirement on the guest's choice of algorithm or exact allocation.

## Differential fixtures

The [fixtures](fixtures.json) record GNU tac's stdout, stderr and status on piped inputs. Each pair `[count, hex]` contributes `count` copies of the byte sequence in `hex`, in order. This keeps the two 65,536-byte boundary cases readable. Run the following in `targets/tac` with GNU Coreutils 9.11's `tac` on PATH. The inputs and expected outputs are byte strings.

```sh
python3 - <<'PY'
import json
import os
import subprocess

def expand(parts):
    return b"".join(bytes.fromhex(value) * count for count, value in parts)

env = dict(os.environ, LC_ALL="C")
for case in json.load(open("fixtures.json")):
    completed = subprocess.run(["tac"], input=expand(case["stdin"]),
                               capture_output=True, env=env)
    observed = completed.stdout, completed.stderr, completed.returncode
    expected = expand(case["stdout"]), bytes.fromhex(case["stderrHex"]), case["exitStatus"]
    if observed != expected:
        raise SystemExit(case["name"])
    print("ok", case["name"])
PY
```
