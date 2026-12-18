# test

The `test` profile evaluates the unary string predicates `test -n STRING` and `test -z STRING`, returning 0 when the predicate holds and 1 otherwise, with both output streams remaining empty. The operands come from the [root](../root/SPEC.md) argument interface, one byte per call.

[Rocq contract](Contract.v) · [Scope and reference fixtures](https://lefttoprove.com/bundles/test.json)

## First milestone: evaluating string predicates through root (`test.strings`)

A submission is accepted when this theorem replays, with exactly this type:

```coq
Theorem strings_accepted : TestContract.strings root_bytes test_bytes.
```

`root_bytes` is the assembled `targets/root/root.wat` and `test_bytes` is the submitted `test.wasm`. `strings` is closed, and so is `accepted`, the conjunction of test's milestones in [milestones.json](milestones.json): [Contract.v](Contract.v) and the root contract define everything it mentions, so a proof can't choose its own run relation, host model or linking assumptions. The run relation is WasmCert's `reduce_trans`. The statement holds for every host function class, memory implementation and host runtime. It says:

- **Decoding.** WasmCert decodes both artifacts.
- **Interface.** `test.wasm` exports a function `test` with no parameters that returns one `i32` (`0` or `1`), and a `_start` command shim that reports its status. `test` reads its operands by importing `root.arg_count` and `root.arg_byte`.
- **Linking.** For any instances of root and test whose function spaces are their imports followed by their own decoded functions, with root's `root_host.arg_count` and `root_host.arg_byte` imports bound to the adapter and test's `root.arg_count` and `root.arg_byte` imports bound to root's exports. The instances must stay linked in every state where test calls root.
- **Host.** `stdout` and `stderr` are any views of the host state as byte lists, and `operands` is any fixed operand list without the program name. Under any invariant `ready` the host keeps between calls, each adapter argument-count call, from any frame, returns the number of operands and leaves `stdout` and `stderr` alone. Each adapter argument-byte call for an index and a position, both read as unsigned, from any frame, returns that byte of that operand, or `-1` when the index or the position is out of range, and leaves `stdout` and `stderr` alone.
- **Addressability.** root's `arg_count` answers a count as an i32, and `arg_byte` takes the position as an i32, so an artifact can only see the first 2^32 operands and the first 2^32 bytes of each one. `valid_input` includes `addressable`, stated over Z since 2^32 has no unary nat representation.
- **Every admissible input.** For every such host and every `operands` satisfying `valid_input` (`[op; s]` where `op` is `-n` or `-z`, `s` is NUL-free, and `operands` is addressable), calling `test` from any ready state runs to a final state for every caller frame, returns `expected_status operands` (`0` when `-n` and `s` is non-empty, or `-z` and `s` is empty; `1` otherwise), and leaves both `stdout` and `stderr` unchanged.
- **Non-vacuity.** Some store links both modules this way, with root exporting `arg_count` and `arg_byte` and test exporting `test` (`test_linkable`). Without this, an artifact with no `test` export, or one that can't be linked, would make the statement hold trivially.

What the statement leaves unconstrained, a proof can't rely on:

- Imports other than `root.arg_count` and `root.arg_byte`, such as `root.write_byte`, `root.read_byte`, `root.exit`, or `root_host.fail` for the command shim, are linked to arbitrary addresses, so `test` cannot call them or write to any output stream.
- Tables, memories and globals are arbitrary, so `test` must keep its state in locals.
- How the host state represents `stdout` and `stderr`, and which host states are reachable, are arbitrary.

## Profile

The published profile for `test` is: invocation `test -n STRING / test -z STRING`; input domain "Take exactly one of the two unary operators and one NUL-free operand."; proof obligation "Return 0 when the chosen predicate holds and 1 otherwise. Both output streams stay empty."; excluded "Other operators, filesystem predicates, bracket syntax, and malformed expressions."

This milestone takes the profile as it stands:

- **Operators.** Only the two two-argument forms `test -n STRING` and `test -z STRING` are in `valid_input`. Other unary operators (such as `-f`), binary operators (such as `=`), `-a`/`-o`/`!`/parentheses as operators, zero- or one-argument forms, and malformed expressions are outside the domain.
- **Operands.** `STRING` is any NUL-free byte string shorter than 2^32 bytes, including empty strings, whitespace, operator-like strings (`-n`, `-z`, `!`, `(`, `)`, `=`, `-f`), and arbitrary non-ASCII or multibyte UTF-8 sequences.
- **Streams.** Neither `test` nor the argument interface writes to `stdout` or `stderr`. Both streams stay empty on every valid input.

## Checked by fixtures, not by the theorem

- The `_start` export, which calls `test` and reports the exit status. The milestone is about the `test` export; `_start` is the command shim and is checked by the fixtures (a later milestone can prove `_start` through `root.exit`).
- The Preview 1 adapter in `targets/root/wasi-p1.wat`, including how it passes argv.
- Empty strings, whitespace, operators used as operands, and multibyte UTF-8 values with high bytes, checked under `LC_ALL=C`.

The [reference fixtures](fixtures.json) pin the expected exit status and empty `stdout` and `stderr` for each case. The pinned reference release in the target bundle is GNU Coreutils `9.11` (`src/test.c`, `LC_ALL=C`); the fixtures were verified against `/usr/bin/test` from GNU Coreutils `9.12` (`9.12-3`) under `LC_ALL=C` (the two-argument `-n` and `-z` string predicate behavior is unchanged).

## Boundaries

The milestone proves that returning executions exist with the right status (`0` or `1`) and unchanged `stdout` and `stderr` for every input in `valid_input` under a host answering the argument interface. It does not prove that every execution returns, cover `_start` and `root.exit`, or constrain behavior on inputs outside `valid_input`. Those are open for later milestones.
