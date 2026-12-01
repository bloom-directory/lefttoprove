# Left to Prove

Left to Prove is a project to build small Unix utilities in WebAssembly and prove what their released binaries do. Contributions pair WebAssembly text or binary code with replayable Rocq proofs. Each task defines the supported behavior and the assumptions it makes about the host.

Read the [verification scope](SCOPE.md) for what a claim covers and the evidence required at each boundary.

## First task

Start with [root](targets/root/SPEC.md), a shared WASI support library for command startup, exit, and byte I/O. The [first byte I/O milestone](targets/root/README.md) proves its byte I/O and argument forwarding exports. The stdin-only [cat](targets/cat/README.md) milestone composes Root with a Rocq proof of the command entry point.

## Prerequisites

| Work | What you need |
| --- | --- |
| Clone and use the scripts | Git and a POSIX shell (`sh`) |
| Run a Wasm artifact | [Wasmtime](https://docs.wasmtime.dev/cli.html) for `./run` |
| Assemble WAT to Wasm | A WAT assembler such as [wasm-tools](https://github.com/bytecodealliance/wasm-tools), when the contribution ships WAT |
| Replay proofs | [Rocq](https://rocq-prover.org/) for `./verify`, plus the pinned [WasmCert-Rocq](https://github.com/WasmCert/WasmCert-Rocq) library and its dependencies for proofs that use it |

Each implementation records the exact versions it uses. The repository scripts use the tools on your `PATH`.

## Run and verify

Run the `cat` example and replay the proofs:

```sh
printf 'hello\n' | ./targets/cat/run.sh
WASMCERT=/path/to/WasmCert-Rocq ./targets/root/verify.sh
WASMCERT=/path/to/WasmCert-Rocq ./targets/cat/verify.sh
```

To pick a target and replay it exactly as the pull request check does, use `./ltp`:

```sh
./ltp next
./ltp check cat              # in the published checker image, needs Docker
./ltp check cat --native     # with your local Rocq and $WASMCERT
```

See the [milestone documentation](targets/root/README.md) for the pinned WasmCert build and the proof boundary. The repository also has generic wrappers for individual Wasm artifacts and compiled Rocq libraries:

```sh
# Run a command module or component. Arguments go to Wasmtime.
./run path/to/command.wasm

# Example: compile a Rocq file and independently check the resulting library.
rocq compile -Q proof Example proof/Execution.v
./verify -Q proof Example Example.Execution
```

`./verify` checks compiled Rocq libraries. Each target's `verify.sh` should reproduce the artifact when applicable, compile its proof sources, and check the resulting libraries from a clean checkout. See [Contributing](CONTRIBUTING.md) for the proof and replay requirements, and for how claims and leases work.

## Mechanical acceptance

A target with a closed contract has one statement in its `Contract.v`, such as `RootContract.accepted artifact_bytes`. A proof is accepted when `Theorem artifact_accepted` proves that statement about the bytes built from the submitted `.wat`. The targets and their statements are listed in [.github/targets.json](.github/targets.json).

For a proof pull request, CI runs `verify.sh`. For a registered target it also runs the acceptance check in [.github/scripts/accept.py](.github/scripts/accept.py). The check uses the base branch's copy of itself, `targets.json`, the allowlist and every `Contract.v`. It takes proof sources and submitted `.wat` files from the pull request. A trusted runtime dependency marked `from_base` is assembled from the base branch. It:

1. builds the artifacts with the pinned wasm-tools and writes their SHA-256 to the job summary,
2. compiles the proof against the base `Contract.v`,
3. requires `artifact_accepted` to have exactly the type `<Contract>.accepted <bytes>`, and
4. requires every assumption, by its fully qualified name from the Rocq checker, to match [.github/assumptions-allowlist.txt](.github/assumptions-allowlist.txt).

To run it locally with your own Rocq and wasm-tools:

```sh
WASMCERT=/path/to/WasmCert-Rocq python3 .github/scripts/accept.py \
  --trusted . --submission . --target cat --any-wasm-tools
```

A maintainer reviews and merges submissions. Before merging a registered proof, replay it against the contract on current `main`. A closed contract can cover a milestone or a full target. Record a milestone in its pull request and task brief. Use the `proof-accepted` label only when the merged proof covers the full catalogue profile, since that label awards the target's seeds. Scope changes and proofs without a registered contract require manual review.

## Trusted computing base

The artifact checker embeds the complete bytes of each Wasm module named
in the contract, and Rocq checks the theorem against WasmCert's parser and
operational model. The proof relies on the Rocq checker, the pinned WasmCert
definitions and their [allowed axioms](.github/assumptions-allowlist.txt).
The [toolchain recipe](.github/proof-toolchain/Dockerfile) pins the model and
the versions used to replay it.

The CI result also relies on the checker selecting the correct contract,
embedding the bytes it hashes, and reporting the result for the checked
revision. The assembler constructs the artifact. It need not preserve a
source-level interpretation for an artifact-level theorem about those bytes.
The contract itself specifies the intended behavior and requires human review.

Running a command additionally relies on the runtime implementing the modeled
Wasm semantics, correctly instantiating and linking the modules, and providing
the stated host behavior. The project’s Preview 1 adapter remains trusted for
this purpose. Its bytes are pinned separately when checking the cat command
theorem. That theorem relies on the adapter meeting the modeled I/O and exit
contract, and its all-executions result states the required determinacy and
stdout conditions explicitly. See the [cat contract](targets/cat/Contract.v)
for the precise hypotheses.

## Licence

[Apache-2.0](LICENSE).
