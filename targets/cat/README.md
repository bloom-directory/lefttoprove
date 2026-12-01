# cat byte-copy milestone

The first `cat` milestone is a no-argument, stdin-only copy built on the [root byte I/O layer](../root/README.md). `cat.wat` imports `read_byte` and `write_byte` from `root` and uses the adapter's process exit on error. It reuses `root.wat`, `wasi-p1.wat`, `Steps.v` and `Root.v` from `targets/root` without changing them.

## Run stdin-only cat

With `wasm-tools` and Wasmtime on `PATH`, run from the repository root:

```sh
printf 'hello\n' | ./targets/cat/run.sh
```

Replay was tested with wasm-tools 1.252.0 and Wasmtime 42.0.1. The script assembles three modules in a temporary directory and preloads the adapter and runtime before starting `cat`.

## Replay the proof

Build the pinned WasmCert checkout as described in the [root README](../root/README.md#replay-the-proof), then run:

```sh
WASMCERT=/path/to/WasmCert-Rocq ./targets/cat/verify.sh
```

The script embeds and decodes `root.wasm`, `cat.wasm`, and the trusted `wasi-p1.wasm` adapter. It compiles both contracts and proofs, prints their assumptions, and independently checks the libraries. To replay already assembled modules, pass those three binaries in that order.

## What the proof covers

`artifact_accepted` in [Cat.v](Cat.v) proves `CatContract.command_accepted`.
It includes the original `copy` loop proof, and reuses that proof at the actual
`_start` export. Under the modeled I/O and exit behavior, a successful copy
returns from `_start`; an I/O failure marks exit status 1 and preserves the
prefix already emitted. With unique successors on reachable states and
append-only stdout, the theorem proves prefix safety at every reachable
state and termination of every maximal execution.

The [contract](SPEC.md#command-entry) explains the linking, host, and runtime
assumptions. The Preview 1 adapter is pinned and decoded, and its behavior
remains a trusted dependency. The replay reports the upstream Rocq and
WasmCert assumptions. The full buffered profile is still open.
