# echo join-operands milestone

The first `echo` milestone writes every operand to stdout, separated by one ASCII space, and ends the line with LF. `echo.wat` reads its operands through the [root argument interface](../root/README.md) with `arg_count` and `arg_byte`, one byte per call, and writes them with `write_byte`. It reuses `root.wat`, `wasi-p1.wat`, `Steps.v` and `Root.v` from `targets/root` without changing them.

## Run echo

With `wasm-tools` and Wasmtime on `PATH`, run from the repository root:

```sh
./targets/echo/run.sh hello world
```

The script assembles three modules in a temporary directory and preloads the adapter and runtime before starting `echo`. With no operands it writes a single LF; empty operands are preserved and joined by one space.

## Replay the proof

Build the pinned WasmCert checkout as described in the [root README](../root/README.md#replay-the-proof), then run:

```sh
WASMCERT=/path/to/WasmCert-Rocq ./targets/echo/verify.sh
```

The script assembles and embeds `root.wasm` and `echo.wasm`, compiles both contracts, the step lemmas and both proofs, prints their assumptions, and independently checks the compiled libraries. When assembly and Rocq run separately, pass both binaries as arguments in that order.

## What the proof covers

`join_accepted` in [Echo.v](Echo.v) proves `EchoContract.join`, the statement of the `echo.join` milestone, for the assembled `root.wasm` and `echo.wasm`. The statement and what it pins are in the [SPEC](SPEC.md#first-milestone-joining-operands-through-root). The proof checks that WasmCert decodes `echo.wasm`, and uses root's forwarding lemmas for every call to `root`. It builds a finite execution of the exported `echo` function: one loop over the operands, one loop over each operand's bytes, and the closing LF. For every host that answers the argument interface from a fixed operand list and succeeds every write, stdout gains exactly the joined operands and a final LF.

The replay uses WasmCert's experimental decoder and reports its upstream transitive assumptions, which include classical logic, functional extensionality, the classical Dedekind-reals axioms and abstract SIMD functions. The proved bodies contain no SIMD, and the proofs introduce no local axioms.

The Wasmtime checks cover the Preview 1 adapter and the fixture cases in [fixtures.json](fixtures.json), against GNU coreutils `echo`. The machine-checked boundary ends at `echo`'s returned stream: the `_start` export (the same function as `echo`), the Preview 1 adapter's host behaviour, and write errors are outside this milestone, as the [profile](SPEC.md#profile) says.
