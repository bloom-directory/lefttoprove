# cat

The first profile copies a finite byte stream from stdin to stdout with no arguments. Successful writes of nonempty buffers make positive progress. Prove byte-for-byte equality across read boundaries and short writes. The first milestone covers byte-at-a-time copying through the [root](../root/SPEC.md) interface and its modeled errors. It has a [checked proof](README.md).

[Rocq contract](Contract.v) · [Scope and reference fixtures](https://lefttoprove.com/bundles/cat.json)

## First milestone: copying through root

A submission is accepted when this theorem replays, with exactly this type:

```coq
Theorem artifact_accepted :
  CatContract.command_accepted artifact_bytes cat_bytes adapter_bytes.
```

`artifact_bytes` is the assembled Root, `cat_bytes` is the submitted command, and `adapter_bytes` is the assembled base-branch Preview 1 adapter. The embedded `accepted` loop contract is closed: [Contract.v](Contract.v) and the root contract define everything it mentions, so a proof can't choose its own run relation, host model or linking assumptions. The run relation is WasmCert's `reduce_trans`. The statement holds for every host function class, memory implementation and host runtime. It says:

- **Decoding.** WasmCert decodes both artifacts.
- **Interface.** `cat.wasm` exports a function `copy` with no parameters that returns one `i32`: 0 after copying to end of input and 1 after a failure. It reads and writes by importing `root.read_byte` and `root.write_byte`.
- **Linking.** For any instances of root and cat whose function spaces are their imports followed by their own decoded functions, with root's `root_host` imports bound to the adapter and cat's `root` imports bound to root's exports. The instances must stay linked in every state where cat calls root.
- **Host.** `stdin` and `stdout` are any views of the host state as byte lists. Each adapter read, called from any frame, returns the encoded event and leaves stdout alone. A byte is taken from the front of stdin, end of input happens only on empty stdin, and a failed read consumes nothing. Each adapter write of byte `b` returns its encoded result, leaves stdin alone, and appends `b` to stdout on success and nothing on failure.
- **Every trace.** For every sequence of such calls, calling `copy` from any frame runs from the first state to the last and returns the status of `copy_spec`'s outcome. stdout gains exactly the bytes written, which are a prefix of stdin. After success they are all of stdin and stdin is empty.
- **Finite stdin.** For any invariant the host keeps between calls, under which reads return the next stdin byte or `-1` and writes succeed, calling `copy` returns 0, stdout gains all of stdin, and stdin ends empty.
- **Non-vacuity.** Some store links both modules this way, with root exporting `read_byte` and `write_byte` and cat exporting `copy`. Without this, an artifact with no `copy` export, or one that can't be linked, would make the statement hold trivially.

What the statement leaves unconstrained, a proof can't rely on:

- Imports other than `root.read_byte` and `root.write_byte`, such as `root_host.fail` for the command shim, are linked to arbitrary addresses, so `copy` mustn't call them.
- Tables, memories and globals are arbitrary, so `copy` must keep its state in locals.
- How the host state represents stdin and stdout, and which host states are reachable, are arbitrary.

Reading and writing one byte per call through root makes every split of the input the same, so the chunking obligation holds trivially for this milestone. Buffered copying and short writes are open.

## Command entry

The command theorem decodes all three Wasm modules and follows the actual
`_start` export, including the call to the linked `root_host.fail` on
failure. Its host model represents `proc_exit(1)` as a non-returning call
that records exit status 1 and leaves both streams unchanged. The recorded
exit distinguishes it from an ordinary trap. Returning normally corresponds
to a successful command exit.

The abstract byte dialogue covers every sequence of permitted responses,
including read errors and write errors after progress. Its invariant says
that emitted bytes are a prefix of stdin, and success emits all input.
The proof bounds the number of completed responses for finite input.
It relates each completed adapter trace used by the Wasm proof to this
dialogue. Host calls must complete for the protocol's progress result to
apply to a running command.

For a correctly linked initial state and finite input, assume host calls can
complete, every reachable Wasm configuration has at most one successor, and
host calls only append to stdout. Then every reachable stdout is the
initial stdout followed by a prefix of the input, and every maximal
execution has the specified outcome. On success all input is copied. On
failure the prefix emitted before the failure is preserved.

The adapter implements the modeled I/O and process exit contract as a
trusted deployment assumption. WasmCert checks instantiation of Root and
the command against the typed adapter interface. Wasmtime fixtures exercise
the concrete adapter and runtime loading. Buffered
I/O, short writes within a buffer, and host behavior outside the stated
assumptions remain outside this milestone.
