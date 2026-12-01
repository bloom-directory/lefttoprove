# Left to Prove scope

Left to Prove checks behavior of small Unix command implementations in
WebAssembly using Rocq and WasmCert. The unit of verification is a **versioned
command profile** tied to exact Wasm artifacts. A utility name identifies a
family of profiles, each with its own claim.

## Profiles and claims

A command profile specifies the invocation, input domain, resource bounds,
observable stdout and stderr, exit status, and any filesystem effects in scope.
It declares the host responses the command accepts and the progress needed
for termination. Root library profiles specify reusable operations and their
preconditions. POSIX or a pinned reference program informs the profile.
Fixtures establish agreement on the cases they exercise.

A proof declares its entry point, initial states, observations and guarantee:
existence of a correct execution, safety across all permitted executions,
or safety and termination under explicit progress assumptions. Internal
functions and narrower interfaces can have their own checked milestones.
One registered acceptance theorem can collect these component results. A
result about the abstract I/O protocol and a result about the loaded Wasm
cover different boundaries, so both can be useful.
A full-profile claim covers the command entry point, all stated observations
and all permitted executions. If the profile promises termination, its proof
must state and use the host progress and resource assumptions.

## Responsibility at each boundary

| Boundary | Evidence |
| --- | --- |
| Exact guest binary | The checker embeds the declared Wasm bytes and checks a theorem about the decoded modules. The author states how the proof relates to instantiation and the entry point. |
| Command and Root | The command proof uses a stated import contract. Root's proofs are reused at the imported functions. An assumption about the guest-and-host transition relation is recorded separately from assumptions about host I/O. |
| Adapter | Pin the adapter bytes. State whether its behavior is proved under WASI assumptions or trusted and exercised by runtime tests. |
| Deployed runtime | Pin the engine and configuration used in tests. Wasmtime, its WASI implementation, and the host are deployment dependencies. Engine or OS conformance needs separate evidence. |
| Proof tools | Record the Rocq and WasmCert revisions, logical assumptions, checker image identity, and replay procedure. The proof establishes the claim in that model. |

The same claim may have both a mechanized guarantee and runtime test evidence.
Record those independently. A dependency's digest identifies its bytes. The
behavior relied on without a separate proof determines what must be trusted.

## Current command evidence

- **`cat`, byte-at-a-time stdin copy.** The command theorem covers `_start`,
  successful output and the emitted prefix on I/O failure under the stated
  linking and host contracts. Its all-executions result assumes unique
  successors on reachable configurations of the combined guest and host.
  The abstract dialogue also has a separate all-responses invariant and
  termination proof. Instantiation uses an abstract typed adapter. The concrete Preview 1
  adapter is trusted for behavior and exercised through Wasmtime.
- **`wc -l -c`, stdin-only.** A normal-return execution prints the two
  unsigned decimal counts under the successful byte-I/O contract.
- **Other targets.** Each target's `SPEC.md` names its checked function or
  entry point and any separate fixture coverage. The catalogue's larger
  scope stays open until its corresponding command claim is checked.

The proof repository studies these profiles. Completeness of a POSIX or GNU
implementation, general Wasmtime correctness, and behavior on unspecified
hosts are outside the claims recorded here.

## Replaying command evidence

The **Recheck proofs** workflow assembles the Root, Preview 1 adapter, cat, and
wc modules once for the command bundle. The proof replay and pinned Wasmtime
suite both consume those files. The workflow uploads the Wasm, the source
revision, the checker image identity, proof logs, and runtime results.

To replay a downloaded bundle, unpack the archive and use the script included
in its source tree:

```sh
python3 command-proof-bundle/source/.github/scripts/release_bundle.py proof command-proof-bundle
python3 command-proof-bundle/source/.github/scripts/release_bundle.py runtime command-proof-bundle
```

Proof replay needs Docker and the recorded checker image. If a CI build only has
a local image ID, rebuild the bundled checker recipe and supply it via
`--image`. Runtime replay needs Wasmtime 42.0.1. Both commands validate the
Wasm digests before proceeding.
