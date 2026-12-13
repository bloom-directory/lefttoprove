# base64

The first profile encodes a finite byte stream from stdin as RFC 4648 Base64 under `base64 -w 0`, using canonical `=` padding, no line wrapping, and no trailing LF. Bytes and arguments pass through the [root](../root/SPEC.md) byte I/O and argument interfaces, one byte per call.

[Rocq contract](Contract.v) · [Scope and reference fixtures](https://lefttoprove.com/bundles/base64.json)

## First milestone: encoding stdin without wrapping (`base64.encode`)

The `base64.encode` milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem encode_accepted : Base64Contract.encode root_bytes base64_bytes.
```

`root_bytes` is the assembled `targets/root/root.wat` and `base64_bytes` is the submitted `base64.wasm`. `encode` is closed, and so is `accepted`, the conjunction of base64's milestones in [milestones.json](milestones.json): [Contract.v](Contract.v) and the root contract define everything it mentions, so a proof can't choose its own run relation, host model, or linking assumptions. The run relation is WasmCert's `reduce_trans`. The statement holds for every host function class, memory implementation, and host runtime. It says:

- **Decoding.** WasmCert decodes both artifacts.
- **Interface.** `base64.wasm` exports a function `encode` with no parameters that returns one `i32`: `0` after encoding and writing all input to end of input, and `1` on a read or write error. It reads bytes and arguments by importing `root.read_byte`, `root.write_byte`, `root.arg_count`, and `root.arg_byte`.
- **Linking.** For any instances of `root` and `base64` whose function spaces are their imports followed by their own decoded functions, with `root`'s `root_host` imports bound to the adapter (`root_all_imports`) and `base64`'s `root` imports bound to `root`'s exports (`base64_imports`). The instances must stay linked in every state where `base64` calls `root`.
- **Host.** `stdin` and `stdout` are any views of the host state as byte lists, `read_fails` and `write_fails` are boolean views controlling whether the next read or write fails, and `operands` is the fixed operand list without the program name (`valid_input operands`, i.e., `["-w"; "0"]`, which is `addressable` under `i32_limit = 2^32`). `arg_count` and `arg_byte` answer from `operands` and leave `stdin`, `stdout`, `read_fails`, and `write_fails` alone. Each adapter read returns `ReadError` (`-2`) without consuming `stdin` when `read_fails` holds, or otherwise consumes the next stdin byte (`NextByte b`) or returns `EndOfInput` (`-1`) on empty `stdin`. Each adapter write of byte `b` appends `b` to `stdout` and returns `0` (`write_result true`) when `negb (write_fails)` holds, or leaves `stdout` alone and returns `1` (`write_result false`) on failure.
- **Every trace & finite stdin.** Under any host meeting `host_model` with `valid_input operands`, calling `encode` from any frame of any ready state runs to a final state `q'` returning `0` (`command_status false`) or `1` (`command_status true`). On `0`, `stdin` ends empty and `stdout` gains all of `encode_bytes stdin`. On `1`, `stdout` gains a prefix of `encode_bytes stdin`. When every ready state succeeds (`read_fails = false` and `write_fails = false`), `encode` returns `0`, empties `stdin`, and appends `encode_bytes stdin` to `stdout`. When `read_fails` holds at the initial state, `encode` returns `1` and leaves `stdin` and `stdout` unchanged.
- **Non-vacuity.** Some store links both modules this way, with `root` exporting `read_byte`, `write_byte`, `arg_count`, and `arg_byte`, and `base64` exporting `encode` (`encode_linkable`). Without this, an artifact with no `encode` export, or one that can't be linked, would make the statement hold trivially.

### The profile and RFC 4648 encoding

`encode_bytes` encodes raw byte sequences using the 64-character RFC 4648 Base64 alphabet (`A–Z`, `a–z`, `0–9`, `+`, `/`), splitting the input into 3-byte (24-bit) groups emitted as four 6-bit Base64 characters with canonical `=` padding:

- A trailing 1-byte group emits two Base64 characters followed by `==`.
- A trailing 2-byte group emits three Base64 characters followed by `=`.
- An empty input emits `[]`, and no line breaks (`-w 0`) or trailing LF are emitted.

Outside this profile:

- Decoding (`-d` / `--decode`), line wrapping other than `-w 0`, alternate alphabets (such as Base64URL), file operands, and other CLI flags or invalid arguments.
- Reporting exit status through `root.exit` (`base64.exit`, reserved for a later milestone).

What the statement leaves unconstrained, a proof can't rely on:

- Imports other than the four `root` imports, such as `root.exit` or `root_host.fail` for the command shim, are linked to arbitrary addresses for this milestone, so `encode` mustn't call them.
- Tables, memories, and globals are arbitrary, so `encode` must keep its state in locals.
- How the host state represents `stdin`, `stdout`, `read_fails`, and `write_fails`, and which host states are reachable, are arbitrary.

## Checked by fixtures, not by the theorem

- The `_start` command shim (calling `encode` and reporting failure via `root_host.fail` or `root.exit`) and the Preview 1 adapter in `targets/root/wasi-p1.wat`, including how `argv` (`-w 0`) reaches the command and how exit statuses reach Wasmtime.
- Empty input, lengths 1–6 (all mod-3 remainders), binary bytes exercising `+` and `/`, full `0x00..0xff` byte coverage (covering all 64 alphabet characters), and a 200-byte multi-chunk stream longer than the default 76-character wrap threshold.

The reference target in the [bundle](https://lefttoprove.com/bundles/base64.json) is GNU Coreutils `9.11` (`src/basenc.c`). The [reference fixtures](fixtures.json) were generated and verified locally against `base64 (GNU coreutils) 9.12` via piped stdin with `LC_ALL=C base64 -w 0`.

## Boundaries

The milestone proves that returning executions exist with the right status and stream output under `host_model` for `valid_input` (`base64 -w 0`), including finite stdin and read/write errors. It doesn't prove that every execution returns (no divergence), say anything about a host that answers outside `host_model`, or cover `root.exit`, invalid options, decoding, wrapping, or alternate alphabets.
