# root

The WASI support module shared by the verified utilities.

## Proof brief

### Invocation

root · shared WASI support module

### Input domain

Commands pass arguments, bytes, exit status, and preopened file handles through the core Wasm guest interface. Runtime fixtures use a WASI Preview 1 adapter.

### Proof obligation

Show that root forwards argument and byte operations, exit status, and file operations to the modeled adapter with the same arguments and results.

### Test cases

Empty and binary input, end of input, argument lookup, exit status, and opening, reading, writing, and closing files through a preopen.

### Outside this profile

Buffered I/O, the WASI adapter and host proofs, and a full libc ABI. WASI 0.2 is the longer-term library target.

## Goal

Give utilities one implementation of startup, exit, and common byte I/O. A command can prove its own behavior against the library's interfaces, then compose that proof with the library's implementation proof.

Pin a [WASI 0.2](https://wasi.dev/releases/wasi-p2) CLI interface revision. A suitable starting point is a core Wasm module with explicit host imports and a documented adapter to that interface. [WASI-libc](https://github.com/WebAssembly/wasi-libc) is a reference for the boundary between the host and guest support code.

## First profile

| Operation | Contract |
| --- | --- |
| Startup and exit | Receive the modeled ordered list of UTF-8 arguments and standard stream handles. Preserve argument order and values. Distinguish success from failure at the command boundary. State how the adapter maps these outcomes to the host. |
| Read bytes | Return at most the requested bytes in stream order. Distinguish a short read, an empty read while the stream remains open, end-of-stream, and a failure. Keep the read cursor consistent with bytes consumed. |
| Write all | For a successful call, deliver the supplied bytes once and in order under the stated stream contract. Respect write capacity. If output is unavailable, wait according to the host interface. If writing or flushing fails, return failure and state what can be guaranteed about the prefix already accepted or flushed. |
| Open a file | Open an existing regular file for reading using an explicitly supplied preopened directory. Use a restricted relative-path grammar and return modeled errors for missing files or insufficient permission. File lookup and access control follow the specified host model. |

Use byte-preserving input and output streams. Model finite inputs and bounded guest memory. For a `wasi:io` adapter, define how write permits, readiness, and flush completion map to the library contract. The [WASI stream interface](https://github.com/WebAssembly/wasi-io/blob/main/wit/streams.wit) describes those operations.

## Proof obligations

1. **Byte stream behavior.** For each input and host response sequence allowed by the contract, show that reads and writes preserve byte order across chunk boundaries. On failure, characterize any observable partial progress and show that the operation reports failure.
2. **Memory and capabilities.** Under the documented buffer and initial-state preconditions, show that guest memory accesses are in bounds, bytes outside the declared writable regions are preserved, and calls use only the handles allowed by the interface.
3. **Progress.** State the host progress assumption. For finite input and available guest resources, show termination under that assumption. Establish what remains true while a host call is pending or a stream remains unready.
4. **Execution on the artifact.** Connect the exact compiled Wasm bytes to the WasmCert instructions and operational theorem. Account for relevant exports, imports, and initial state. Describe the proof boundary around binary decoding and any host or component adapter.
5. **Composition.** Show that commands can use `root`'s contracts, as the [cat milestone](../cat/README.md) does for a no-argument, stdin-only `cat`. Derive that its successful stdout equals stdin byte for byte and that it propagates I/O failure, using the library contracts. Track what is checked at core-module and end-to-end command boundaries.

## Fixtures

Cover empty input, embedded NUL bytes, one-byte chunks, an empty read before EOF, limited or temporarily zero write capacity, and read or write failure after partial progress. Include flush failure, denied and missing file access, and the observable distinction between normal and error exits. When useful, a deliberately faulty variant can demonstrate that a claimed invariant detects a real behavioral defect.

## First milestone: byte I/O and argument forwarding

The `root.io` milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem io_accepted : RootContract.io root_bytes.
```

root's milestones are listed in [milestones.json](milestones.json). `RootContract.accepted` is their conjunction, so root is accepted once each one is proved.

`root_bytes` is the submitted `root.wasm`, assembled from `root.wat`. `io` is closed: [Contract.v](Contract.v) defines everything it mentions, so a proof can't choose its own run relation, host model or linking assumptions. The run relation is WasmCert's `reduce_trans`. The statement holds for every host function class, memory implementation and host runtime. It says:

- **Decoding.** WasmCert decodes the artifact.
- **Interface.** `root.wasm` exports `read_byte`, `write_byte`, `arg_count` and `arg_byte`. They return the encoded results of the byte I/O and argument interfaces: a byte from 0 through 255, `-1` at end of input or `-2` on failure for a read; 0 or 1 for a write; the number of arguments; and a byte from 0 through 255, or `-1` past the end of an argument or past the last argument, for `arg_byte`. `arg_count_result` and `arg_byte_result` in the contract define the argument encoding for commands to use.
- **Arguments.** The argument list excludes the program name. Argument 0 is the first argument after it. `arg_byte(arg, pos)` reads both values as unsigned. The interface needs no shared memory: a command reads an argument one byte at a time, as it reads stdin.
- **Linking.** For any instance whose function space is its imports followed by its own decoded functions. For the read and write results, `root_host.read_byte` and `root_host.write_byte` are bound to the adapter's functions. For the argument results, `root_host.arg_count` and `root_host.arg_byte` are. The other imports are arbitrary in each case, so an export can't depend on them.
- **Host.** For any adapter call that, from any frame, runs between two host states and stores and returns one `i32`.
- **Result.** Calling the matching export from any frame runs between the same states and returns the same `i32`. `write_byte` passes its argument through unchanged, for every `i32` argument. `arg_byte` passes both arguments through in order, for every pair of `i32` arguments.
- **Non-vacuity.** Some store links the module with all four adapter imports bound and all four exports present. Without this, an artifact with no such export, or one that can't be linked, would make the statement hold trivially.

What the statement leaves unconstrained, a proof can't rely on:

- Imports other than the adapter functions an export forwards to are linked to arbitrary addresses, so the exports mustn't call them.
- Tables, memories and globals are arbitrary.
- The adapter's behaviour beyond the one call is arbitrary. Command contracts such as [cat's](../cat/SPEC.md) state the host model for whole runs, including any fixed argument list.

The host hypothesis is stated for every calling frame. WasmCert's host calls don't read the caller's frame, so a real adapter call that runs from one frame runs from all of them.

## Second milestone: exit status (root.exit)

Commands report their status through root instead of importing the adapter's `fail` directly. The `root.exit` milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem exit_accepted : RootContract.exit root_bytes.
```

`exit` is the second conjunct of root's headline `accepted`. Until a proof lands, the milestone is open: `io_accepted` keeps being checked, and every command proof replays unchanged, since commands use root's vocabulary rather than its headline. A proof submission keeps `io_accepted` and adds `exit_accepted` beside it. `exit` says:

- **Decoding.** WasmCert decodes the artifact.
- **Interface.** `root.wasm` also exports `exit(status: i32)`, with no result. It imports `root_host.exit`.
- **Status encoding.** 0 is success and 1 is the generic failure (`exit_success`, `exit_failure`). `command_status` maps a command's failed flag to one of them. Commands may use other failure statuses, such as 2 for a usage error. `exit_status_in_range` is 0 through 125: Wasmtime rejects larger values for `proc_exit`, and WASI 0.2's `wasi:cli/exit` carries only success or failure. root forwards every `i32` status. Keeping it in range is the command's obligation.
- **Linking.** For any instance whose function space is its imports followed by its own decoded functions, with `root_host.exit` bound to the adapter's function. The other imports are arbitrary, so `exit` can't depend on them.
- **Host.** For any adapter call that, from any frame, takes the status and runs between two host states and stores, and either returns with no values or traps (`exit_end`). WasmCert models Preview 1's `proc_exit`, which unwinds the guest, as a trapping host call. A host that records the status and returns is also covered.
- **Result.** Calling `exit` from any frame passes the status through unchanged, for every `i32` status, runs between the same states, and ends the same way: it returns when the adapter returns and traps when the adapter traps.
- **Non-vacuity.** Some store links the module with all five adapter imports bound and all five exports present (`root_exit_linkable`).

What the statement leaves unconstrained, a proof can't rely on:

- Whether the adapter's exit returns. Code after a call to `exit` must be correct either way, or unreachable.
- How the adapter maps a status to the host. The Preview 1 adapter passes it to `proc_exit`. A WASI 0.2 adapter maps 0 to `exit(ok)` and any other status to `exit(err)`, which the host reports as 1, unless the host offers `exit-with-code`. Each adapter records its mapping and checks it with fixtures.

Commands that use `exit` can state their contract as "the run ends with one call to `root.exit` whose status is `command_status failed`", composing with this milestone. Moving cat, head, wc and uniq from `root_host.fail` to `root.exit` is follow-up work for each command. For a `_start` of the form `call run; call exit`, where `run` returns the status, `launch` in `Root.v` reduces the command's exit proof to its existing proof about `run`.

## Third milestone: files under a preopen (root.preopens)

Commands open files named on their command line, relative to a directory the host preopened, and read or write them one byte per call. The `root.preopens` milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem preopens_accepted : RootContract.preopens root_bytes.
```

`preopens` is the third conjunct of root's headline `accepted`. It requires `root.io`. It says:

- **Decoding.** WasmCert decodes the artifact.
- **Interface.** `root.wasm` also exports `open_arg(dir: i32, arg: i32, mode: i32) -> i32`, `read_file(handle: i32) -> i32`, `write_file(handle: i32, byte: i32) -> i32` and `close_file(handle: i32) -> i32`. It imports `root_host.open_file`, `root_host.read_file`, `root_host.write_file` and `root_host.close_file`.
- **Paths are arguments.** `open_arg` names the file by an argument index, counted as in `arg_byte`, so the interface still needs no shared memory: the adapter reads the path's bytes itself. `dir` picks the preopened directory, 0 for the first one the host lists. This covers the commands that open their operands, such as `cat FILE`, `head FILE` or `cp SRC DST`. Paths a command computes, and directory listing, are later work.
- **Encodings.** `open_mode` and `mode_code`: 0 reads an existing regular file, 1 writes it, creating or truncating it, and 2 appends to it, creating it if absent. `open_event` and `open_result`: a handle from 0 through 2^31 - 1 (`handle_in_range`), or -1 not found, -2 denied, -3 bad path, -4 no such preopen and -5 any other failure. `read_file` returns what `read_byte` does (`read_result`), `write_file` what `write_byte` does (`write_result`), and `close_file` 0 or 1 (`close_result`).
- **Path grammar.** `path_ok` is the restricted relative-path grammar: nonempty components separated by single slashes, none of them `.` or `..`, and no NUL byte. So a valid path is relative, has no empty, leading or trailing component, and can't name a parent. The examples in the contract pin the edge cases. A path outside the grammar, or an absent argument, opens nothing and returns -3.
- **Linking.** For any instance whose function space is its imports followed by its own decoded functions, with the four file imports bound to the adapter's functions (`root_file_imports`). The other imports are arbitrary, so the file exports can't depend on them.
- **Host.** For any adapter call that, from any frame, takes the export's arguments, runs between two host states and stores and returns one `i32`.
- **Result.** Calling the matching export from any frame passes its arguments through unchanged and in order, for every `i32` argument, runs between the same states and returns the same `i32`.
- **Non-vacuity.** Some store links the module with all nine adapter imports bound and all nine exports present (`root_preopens_linkable`).

What the statement leaves unconstrained, a proof can't rely on:

- What the adapter does with the arguments: the grammar check, the choice of preopen, the host's file lookup and permissions, and the errno mapping. As for `read_byte` and `exit`, root forwards and the adapter's behaviour is checked by fixtures. A command's contract states the file model it needs, in terms of `open_result`, `path_ok` and the read and write encodings, as cat's states its stdin model.
- Tables, memories and globals are arbitrary.

Keeping the grammar check and the error mapping in the adapter keeps root memory-free. Moving the grammar check into root, over `arg_byte`, so that a theorem rather than a fixture shows a bad path never reaches the host, is a candidate next milestone.

Adding the file imports moves root's own functions from index 5 to index 9. Commands name root's functions through the `witness_*` addresses in `Root.v` and build root's linking from `witness_split`, `witness_import_types`, `witness_import_bindings` and `witness_own_funcs`, so a proof of this milestone changes `Root.v` and `root.wat`, and the command proofs replay unchanged.

## Checked by fixtures, not by the theorem

The [exit fixtures](fixtures.json) record the process status Wasmtime 42.0.1 reports through the Preview 1 adapter for each status passed to `exit`. They also cover a status out of range, code after `exit` that never runs, a return from `_start` without `exit`, and a trap, which exits with 134 and is not a command status.

The [file fixtures](fixtures.json), marked `root.preopens`, record what a small fixture driver, `fio MODE PATH`, observes through the Preview 1 adapter under Wasmtime 51.0.0 with a sandbox directory preopened as `.` (`--dir SANDBOX::.`). Mode 0 copies the file to stdout; modes 1 and 2 copy stdin into it. The driver exits 0 on success, 10 + n when `open_arg` returns -n, 2 on a read or write failure and 3 when `close_file` fails. They cover an empty file, NUL bytes, a nested path, a symbolic link inside the preopen, a missing file and a missing parent directory, a file without read permission, a symbolic link out of the preopen, each kind of path outside `path_ok`, an absent argument, a run with no preopen, a directory, an unknown mode, and writing: creating, truncating, appending, a read-only file and a directory. The Preview 1 adapter maps `path_open`'s `noent` and `notdir` to -1, `acces`, `perm` and `notcapable` to -2, and every other error to -5, and returns -5 for anything but a regular file.

For byte I/O, root has no fixtures of its own. The Preview 1 adapter in [wasi-p1.wat](wasi-p1.wat) is exercised by [cat's](../cat/README.md) Wasmtime checks, which cover binary input, EOF and injected read and write errors. Its argument functions are exercised by the fixtures of commands that take arguments.

Replay with `targets/root/verify.sh`, as described in the [README](README.md#replay-the-proof).

## Boundaries

The first profile covers this small guest API and its stated host contract. Full libc ABI compatibility, threading, subprocesses, sockets, locale handling, and verification of the WASI host are outside this task. Start with a small independently replayable obligation, then extend the proof toward the full profile.
