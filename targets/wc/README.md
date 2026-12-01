# wc line and byte count milestone

This milestone is `wc -l -c` on stdin, built on the [root byte I/O layer](../root/README.md). `wc.wat` imports `read_byte` and `write_byte` from `root` and the adapter's `fail` from `root_host`. It reuses `root.wat` and `wasi-p1.wat` from `targets/root` without changing them.

## Run wc

With `wasm-tools` and Wasmtime on `PATH`, run from the repository root:

```sh
printf 'one\ntwo\n' | ./targets/wc/run.sh
```

This prints `      2       8`. Replay was tested with wasm-tools 1.252.0 and Wasmtime 42.0.1. Both [reference fixtures](https://lefttoprove.com/bundles/wc.json) match byte for byte.

## Replay the proof

Build the pinned WasmCert checkout as described in the [root README](../root/README.md#replay-the-proof), then run:

```sh
WASMCERT=/path/to/WasmCert-Rocq ./targets/wc/verify.sh
```

The script assembles and embeds `root.wasm`, `wc.wasm`, and `wasi-p1.wasm`, compiles the contract and the proof, prints the assumptions, and checks the compiled libraries. When assembly and Rocq run separately, pass all three binaries as arguments in that order.

## What the proof covers

`artifact_accepted` in [Wc.v](Wc.v) checks
`WcContract.command_accepted artifact_bytes wc_bytes adapter_bytes`.
The theorem includes the function-level counter result and follows
`_start` through the decimal output. It exhibits a normal returning run
with the expected stdout for each input within the bound and a host that
completes successful byte I/O. It uses Root’s shared forwarding proofs.

The [command spec](SPEC.md#command-entry-and-decimal-output) defines the
format and the host assumptions. The replay reports upstream WasmCert and
Rocq assumptions. The Preview 1 adapter is pinned and runtime-tested.
