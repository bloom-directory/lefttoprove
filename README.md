# Left to Prove

Left to Prove is a project to build small Unix utilities in WebAssembly and prove what their released binaries do. Contributions pair WebAssembly text or binary code with replayable Rocq proofs. Each task defines the supported behavior and the assumptions it makes about the host.

## First task

Start with [root](targets/root/SPEC.md), a shared WASI support library for command startup, exit, and byte I/O. The [first byte I/O milestone](targets/root/README.md) proves its two core Wasm exports. A runnable stdin-only [cat](targets/cat/README.md) is built on it, with a Rocq proof of its copy loop.

## Prerequisites

| Work | What you need |
| --- | --- |
| Clone and use the scripts | Git and a POSIX shell (`sh`) |
| Run a Wasm artifact | [Wasmtime](https://docs.wasmtime.dev/cli.html) for `./run` |
| Assemble WAT to Wasm | A WAT assembler such as [wasm-tools](https://github.com/bytecodealliance/wasm-tools), when the contribution ships WAT |
| Replay proofs | Bash and Docker for `./verify`, or Bash, wasm-tools, [Rocq](https://rocq-prover.org/), and the pinned [WasmCert-Rocq](https://github.com/WasmCert/WasmCert-Rocq) build for native replay |

Each implementation records the exact versions it uses. The repository scripts use the tools on your `PATH`.

## Run and verify

```sh
printf 'hello\n' | ./run cat
printf 'a\nb\nc\n' | ./run head -n 2
./verify cat
./verify root
```

`./run` assembles the command and its shared WASI modules, then runs it under Wasmtime. Each command declares whether it accepts arguments in its own `run.conf`.

`./verify` reads the target's `verify.conf`, assembles its artifacts, embeds their bytes in the proof, compiles the sources, and checks the resulting Rocq library. Run `./verify --list` to see the registered proof targets.

Proof replay uses the pinned Docker image by default. For native replay, put Rocq and wasm-tools on `PATH` and set `WASMCERT` to the [pinned WasmCert build](targets/root/README.md#replay-the-proof). You can also supply the Wasm artifacts explicitly for native replay, in the order listed in the registry.

```sh
WASMCERT=/path/to/WasmCert-Rocq ./verify cat
WASMCERT=/path/to/WasmCert-Rocq ./verify cat root.wasm cat.wasm

# Run a standalone Wasm command or component.
./run path/to/command.wasm

# Independently check an already compiled Rocq library.
./verify --library -Q proof Example Example.Execution

# Find a target to work on.
./ltp next
```

See [Contributing](CONTRIBUTING.md) for replay requirements and how claims and leases work.

## Mechanical acceptance

A target with a closed contract is split into milestones, listed in order in its `milestones.json`. Each milestone names a closed statement in the target's `Contract.v` and the theorem a proof gives for it, such as `io` and `io_accepted` for root. The target's headline statement, `accepted`, is the conjunction of its milestone statements in that order, and CI checks that it is. Give every milestone its own statement, even a target's only one, such as `copy` and `copy_accepted` for `cat.copy`, with `accepted` defined as that statement. A scope pull request can then add a second milestone without changing the proof of the first. Each target's `verify.conf` declares its headline statement and the inputs needed to replay its proof.

A milestone is proved when its theorem proves its statement about the bytes built from the submitted `.wat`. A milestone whose theorem the proof doesn't define is open. Each checked milestone can be accepted on its own. So a scope pull request can add a milestone, by defining its statement, adding it to `accepted` and registering it in `milestones.json`, without breaking `main`: the new milestone is open until a proof lands, and the proved ones keep being checked.

A target's scope and `verify.conf` must land on the base branch before a proof pull request can pass. CI checks a new scope's contract and lists its milestones as open until the first proof PR provides the WAT and Rocq sources. For proof submissions, CI runs `./verify <target>` and the acceptance check in [.github/scripts/accept.py](.github/scripts/accept.py). The check uses the base branch's copy of itself, the shared settings, the allowlist, and each target's `verify.conf`, `Contract.v` and `milestones.json`. It takes only the proof sources and `.wat` files from the pull request. It:

1. builds the artifacts with the pinned wasm-tools and writes their SHA-256 to the job summary,
2. compiles the proof against the base `Contract.v`, and checks that `accepted` is the conjunction of the milestones,
3. requires each milestone theorem the proof defines to have exactly the type `<Contract>.<statement> <bytes>`,
4. requires every assumption, by its fully qualified name from the Rocq checker, to match [.github/assumptions-allowlist.txt](.github/assumptions-allowlist.txt), and
5. requires at least one checked milestone, the milestone named on the pull request's `Obligation:` line when supplied, and every milestone the base branch already proves.

To run it locally with your own Rocq and wasm-tools:

```sh
WASMCERT=/path/to/WasmCert-Rocq python3 .github/scripts/accept.py \
  --trusted . --submission . --target cat --any-wasm-tools
```

A maintainer reviews and merges submissions after replay against current `main`. Each checked milestone can be accepted independently. The platform shows checked milestones out of the current registered milestones. Seed distribution is a separate follow-up.

## Published proof replays

[Recheck proofs](https://github.com/bloom-directory/lefttoprove/actions/workflows/recheck.yml)
uploads a `proof-replay-bundle` on `main` when every registered target passes. The
bundle contains the exact `.wasm` files the checker used. Its
`manifest.json` records the commit, checker image, contract statements,
each milestone's status and assumptions, and artifact hashes. A successful main replay also publishes the proved IDs in a public `Milestone replay` check for the exact revision. Every target with a `verify.conf`
is included automatically. See each target's `SPEC.md` for the scope of
its registered contract.

[Left to Prove](https://lefttoprove.com/proofs/) links to successful
main-branch replay bundles. For a fresh main-branch bundle, run
**Recheck proofs** on `main` from the repository's Actions tab.

Successful main replays also publish a public browser workspace under
`rocq-workspace-<commit>` in [GitHub Releases](https://github.com/bloom-directory/lefttoprove/releases).
The workspace contains the checked proof sources, browser dependencies, and
Rocq byte definitions generated from the replay's Wasm. Its
`workspace.json` records the revision, milestone files, and ZIP hash.

## Licence

[Apache-2.0](LICENSE).
