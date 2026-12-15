# true

The first profile runs `true` with no arguments. It exits with status 0, writes nothing to stdout or stderr, reads nothing from stdin and changes no host files. The first milestone covers ending through [root's `exit`](../root/SPEC.md) with status 0 and no other host interaction.

[Rocq contract](Contract.v) · [Reference fixtures](fixtures.json)

## Profile

- **Invocation.** `true`, with no operands.
- **Input domain.** No arguments. Standard streams are present in the host model, in any state: empty, nonempty, closed, or failing if used.
- **Proof obligation.** Exit with status 0 and empty output streams, without reading input or changing host files.
- **Excluded.** GNU `--help` and `--version`, and extra operands. POSIX `true` ignores operands; GNU `true` treats a lone `--help` or `--version` as an option. Neither is in this profile.
- **Reference.** [POSIX.1-2024 `true`](https://pubs.opengroup.org/onlinepubs/9799919799/utilities/true.html), and [GNU Coreutils 9.11 `true`](https://www.gnu.org/software/coreutils/manual/html_node/true-invocation.html) with no arguments.

## First milestone: success through root (true.exit)

The `true.exit` milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem exit_status_accepted : TrueContract.exit_status root_bytes true_bytes.
```

`root_bytes` is the assembled `targets/root/root.wat` and `true_bytes` is the submitted `true.wasm`. `exit_status` is closed, and so is `accepted`, the conjunction of true's milestones in [milestones.json](milestones.json): [Contract.v](Contract.v) and the root contract define everything it mentions, so a proof can't choose its own run relation, host model or linking assumptions. The run relation is WasmCert's `reduce_trans`. The statement holds for every host function class, memory implementation and host runtime. It says:

- **Decoding.** WasmCert decodes both artifacts.
- **Interface.** `true.wasm` exports `_start`, with no parameters and no results, and imports `root.exit`.
- **Linking.** For any instances of root and true whose function spaces are their imports followed by their own decoded functions, with root's `root_host.exit` import bound to the adapter and true's `root.exit` import bound to root's `exit` export (`true_imports`). Any other import true declares is linked to an arbitrary address, so `_start` must not call it.
- **Success, and nothing else.** From any state `q` where both instances are linked: whatever root's `exit`, called with status 0 (`status`, which is `RootContract.command_status false`) from `q`, does, returning with no values or trapping, calling `_start` from any frame in `q` ends the same way, between the same states (`exits_successfully`). The exit call starts in `q` itself, so `_start` makes no host call before it: it reads no input, writes no output and changes no host files, for every host. It returns right after `exit` returns, and nothing after the call can change the run's status.
- **Non-vacuity.** Some store links both modules this way, with root exporting `exit` and true exporting `_start` (`true_linkable`). Without this, an artifact with no `_start`, or one that can't be linked, would make the statement hold trivially.

Together with `root.exit`, which proves that root's `exit` passes the status to the host adapter unchanged, this covers the run from true's entry point to the status the host receives. It requires `root.exit`. The proof can follow `cat.exit`: `_start` is `i32.const 0; call exit`, so Root.v's `launch` argument applies with a constant in place of the first call.

What the statement leaves unconstrained, a proof can't rely on:

- Imports other than `root.exit` are linked to arbitrary addresses.
- Tables, memories and globals are arbitrary, so `_start` must not depend on them.
- How the host state represents the streams and files, and which host states are reachable, are arbitrary.

## Checked by fixtures, not by the theorem

- How the Preview 1 adapter's `exit` reaches the process status. Status 0 reaches Wasmtime unchanged ([root's fixtures](../root/fixtures.json)).
- The Preview 1 adapter in `targets/root/wasi-p1.wat`.
- The streams under Wasmtime: empty and nonempty stdin through a pipe, input left unread for the next reader, a directory as stdin so any read would fail, closed stdin, and closed stdout so any write would fail.

The [reference fixtures](fixtures.json) pin the expected output and exit status for each case. Every case exits with 0 and writes nothing to stdout or stderr, except "input left unread", where the bytes on stdout come from the `cat` that runs after `true`. Feed stdin through a pipe unless the fixture's `process` says otherwise. Run with `LC_ALL=C`. The fixtures were recorded against GNU Coreutils 9.12 `true`, the closest available release to the pinned 9.11, and against a draft `true.wat` of `i32.const 0; call exit` under Wasmtime 51.0.0 with root and the Preview 1 adapter preloaded, as `targets/cat/run.sh` does. Between 9.11 and 9.12, `src/true.c` only changes how it shares its code with `false` (`EXIT_STATUS` and `PROGRAM_NAME` come from `true_mode`); its `main`, which returns `EXIT_SUCCESS` without touching the streams when there are no arguments, is unchanged.

## Boundaries

The milestone proves that `_start` ends as root's `exit` with status 0 ends, from its initial state. It says nothing about a host whose `exit` neither returns nor traps, and it doesn't cover `--help`, `--version` or operands. Those are open for a later milestone.
