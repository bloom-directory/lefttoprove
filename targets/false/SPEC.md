# false

The first profile runs `false` with no arguments. It exits with status 1, writes nothing to stdout or stderr, reads nothing from stdin and changes no host files. The first milestone covers ending through [root's `exit`](../root/SPEC.md) with status 1 and no other host interaction.

[Rocq contract](Contract.v) · [Reference fixtures](fixtures.json)

## Profile

- **Invocation.** `false`, with no operands.
- **Input domain.** No arguments. Standard streams are present in the host model, in any state: empty, nonempty, closed, or failing if used.
- **Proof obligation.** Exit with status 1 and empty output streams, without reading input or changing host files.
- **Excluded.** GNU `--help` and `--version`, and extra operands. POSIX `false` ignores operands; GNU `false` treats a lone `--help` or `--version` as an option, and still exits with 1. Neither is in this profile.
- **Reference.** [POSIX.1-2024 `false`](https://pubs.opengroup.org/onlinepubs/9799919799/utilities/false.html), and [GNU Coreutils 9.11 `false`](https://www.gnu.org/software/coreutils/manual/html_node/false-invocation.html) with no arguments. GNU builds `false` from `src/true.c`.

## First milestone: failure through root (false.exit)

The `false.exit` milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem exit_status_accepted : FalseContract.exit_status root_bytes false_bytes.
```

`root_bytes` is the assembled `targets/root/root.wat` and `false_bytes` is the submitted `false.wasm`. `exit_status` is closed, and so is `accepted`, the conjunction of false's milestones in [milestones.json](milestones.json): [Contract.v](Contract.v) and the root contract define everything it mentions, so a proof can't choose its own run relation, host model or linking assumptions. The run relation is WasmCert's `reduce_trans`. The statement holds for every host function class, memory implementation and host runtime. It says:

- **Decoding.** WasmCert decodes both artifacts.
- **Interface.** `false.wasm` exports `_start`, with no parameters and no results, and imports `root.exit`.
- **Linking.** For any instances of root and false whose function spaces are their imports followed by their own decoded functions, with root's `root_host.exit` import bound to the adapter and false's `root.exit` import bound to root's `exit` export (`false_imports`). Any other import false declares is linked to an arbitrary address, so `_start` must not call it.
- **Failure, and nothing else.** From any state `q` where both instances are linked: whatever root's `exit`, called with status 1 (`status`, which is `RootContract.command_status true`) from `q`, does, returning with no values or trapping, calling `_start` from any frame in `q` ends the same way, between the same states (`exits_failing`). The exit call starts in `q` itself, so `_start` makes no host call before it: it reads no input, writes no output and changes no host files, for every host. It returns right after `exit` returns, and nothing after the call can change the run's status.
- **Non-vacuity.** Some store links both modules this way, with root exporting `exit` and false exporting `_start` (`false_linkable`). Without this, an artifact with no `_start`, or one that can't be linked, would make the statement hold trivially.

Together with `root.exit`, which proves that root's `exit` passes the status to the host adapter unchanged, this covers the run from false's entry point to the status the host receives. It requires `root.exit`. The proof can follow `cat.exit`: `_start` is `i32.const 1; call exit`, so Root.v's `launch` argument applies with a constant in place of the first call.

What the statement leaves unconstrained, a proof can't rely on:

- Imports other than `root.exit` are linked to arbitrary addresses.
- Tables, memories and globals are arbitrary, so `_start` must not depend on them.
- How the host state represents the streams and files, and which host states are reachable, are arbitrary.

## Checked by fixtures, not by the theorem

- How the Preview 1 adapter's `exit` reaches the process status. Status 1 reaches Wasmtime unchanged ([root's fixtures](../root/fixtures.json)).
- The Preview 1 adapter in `targets/root/wasi-p1.wat`.
- The streams under Wasmtime: empty and nonempty stdin through a pipe, input left unread for the next reader, a directory as stdin so any read would fail, closed stdin, and closed stdout so any write would fail.

The [reference fixtures](fixtures.json) pin the expected output and exit status for each case. Every case exits with 1 and writes nothing to stdout or stderr, except "input left unread", where the bytes on stdout come from the `cat` that runs after `false`. Feed stdin through a pipe unless the fixture's `process` says otherwise. Run with `LC_ALL=C`. The fixtures were recorded against GNU Coreutils 9.12 `false`, the closest available release to the pinned 9.11, and against a draft `false.wat` of `i32.const 1; call exit` under Wasmtime 51.0.0 with root and the Preview 1 adapter preloaded, as `targets/cat/run.sh` does. Between 9.11 and 9.12, `src/false.c` is dropped and `src/true.c` selects `false` through `true_mode` instead of `#define EXIT_STATUS EXIT_FAILURE` (`EXIT_STATUS` and `PROGRAM_NAME` come from `true_mode`); `main`, which returns `EXIT_STATUS` (1 for `false`) without touching the streams when there are no arguments, is unchanged.

## Boundaries

The milestone proves that `_start` ends as root's `exit` with status 1 ends, from its initial state. It says nothing about a host whose `exit` neither returns nor traps, and it doesn't cover `--help`, `--version` or operands. Those are open for a later milestone.
