# wc

The first profile is stdin-only `wc -l -c` in the C locale, with stdin connected to a pipe. Count LF bytes and total bytes, in that order, and print them as `"%7d %7d\n"`. GNU pads to 7 columns when stdin isn't a regular file, and a Wasm command can't tell the difference, so the pipe form is the one in scope.

[Rocq contract](Contract.v) · [Scope and reference fixtures](https://lefttoprove.com/bundles/wc.json)

## First milestone: counting through root

A submission is accepted when this theorem replays, with exactly this type:

```coq
Theorem artifact_accepted :
  WcContract.command_accepted artifact_bytes wc_bytes adapter_bytes.
```

`artifact_bytes` is the assembled Root, `wc_bytes` is the submitted command, and `adapter_bytes` is the assembled base-branch Preview 1 adapter. The embedded `accepted` counting contract is closed: [Contract.v](Contract.v) defines everything it mentions, so a proof can't choose its own run relation, host model or linking assumptions. It says:

- **Decoding.** WasmCert decodes both artifacts.
- **Interface.** `wc.wasm` exports a function `count` with no parameters that returns two `i32` values, the line count and then the byte count. It reads stdin by importing `root.read_byte`.
- **Linking.** For any instances of root and wc whose function spaces are their typed imports followed by their own decoded functions, with root's `root_host.read_byte` bound to the host adapter and wc's `root.read_byte` bound to root's export.
- **Host.** For any host in which each adapter call returns the next stdin byte or `-1` at end of input, and consumes that byte.
- **Result.** For every stdin shorter than 2^32 bytes, calling `count` returns `counts stdin`, the number of LF bytes and the number of bytes.
- **Non-vacuity.** Some store links both modules this way, with root exporting `read_byte` and wc exporting `count`. Without this, an artifact with no `count` export, or one that can't be linked, would make the statement hold trivially.

What the statement leaves unconstrained, a proof can't rely on:

- Imports other than `root.read_byte`, such as `root.write_byte` and `root_host.fail` for the command shim, are linked to functions of the declared type at otherwise unconstrained addresses, so `count` mustn't call them.
- Tables, memories and globals are arbitrary, so `count` must keep its state in locals. Byte-at-a-time counting needs nothing else.
- The bound is fixed at 2^32, the range of the unsigned `i32` results. A submission can't pick a smaller one.

Reading one byte per call through root makes every split of the input into reads the same, so the chunking obligation holds trivially for this milestone.

## Command entry and decimal output

The Wasm entry point `_start` implements the single `-l -c` mode with no
guest arguments. The POSIX shell runner uses that invocation. The proof
shows that, for correctly linked instances and input shorter than 2^32
bytes, the export has a normal-return execution and appends the exact
unsigned decimal fields, at least seven columns each, separated by one
space and terminated by LF. Reads preserve stdout, and writes append their
byte and return success. The proof composes with Root’s forwarding theorem.

The Wasmtime bundle exercises the concrete adapter and the resulting bytes.
Read and write failures, all-runs termination, argument parsing and the
runtime's conformance remain outside this successful-run theorem.
