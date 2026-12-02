# echo

The `echo` profile writes every operand to stdout, separated by one ASCII space, and ends the line with LF. Empty operands are preserved: `echo "" ""` writes one space and an LF, and a space inside an operand is part of that operand. The operands come from the [root](../root/SPEC.md) argument interface, one byte per call.

[Rocq contract](Contract.v) · [Scope and reference fixtures](https://lefttoprove.com/bundles/echo.json)

## First milestone: joining operands through root

A submission is accepted when this theorem replays, with exactly this type:

```coq
Theorem join_accepted : EchoContract.join root_bytes echo_bytes.
```

`root_bytes` is the assembled `targets/root/root.wat` and `echo_bytes` is the submitted `echo.wasm`. `join` is closed: [Contract.v](Contract.v) and the root contract define everything it mentions, so a proof can't choose its own run relation, host model or linking assumptions. The run relation is WasmCert's `reduce_trans`. The statement holds for every host function class, memory implementation and host runtime. It says:

- **Decoding.** WasmCert decodes both artifacts.
- **Interface.** `echo.wasm` exports a function `echo` with no parameters and no results, and a `_start` shim that calls it. `echo` reads its operands by importing `root.arg_count` and `root.arg_byte`, and writes by importing `root.write_byte`. The bytes of one operand are copied by a helper function `write_operand`, which takes the operand's index and writes that operand's bytes until `root.arg_byte` answers -1 at the end of it.
- **Linking.** For any instances of root and echo whose function spaces are their imports followed by their own decoded functions, with root's `root_host` imports bound to the adapter and echo's `root` imports bound to root's exports. The instances must stay linked in every state where echo calls root.
- **Host.** The operand list is fixed before the run. Each adapter argument-count call, from any frame, returns the number of operands and leaves stdout alone. Each adapter argument-byte call for an index and a position, both read as unsigned, from any frame, returns that byte of that operand, or `-1` when the index or the position is out of range, and leaves stdout alone. Each adapter write of byte `b`, from any frame, reports success, appends `b` to stdout, and leaves the operands alone.
- **Addressability.** root's `arg_count` answers a count as an i32, and `arg_byte` takes the position as an i32, so an artifact can only see the first 2^32 operands and the first 2^32 bytes of each one. The statement covers only operand lists inside that range, which `addressable` in the contract says — stated over Z, since 2^32 has no unary nat representation.
- **Every trace.** For every such host, and every operand list the artifact can address, calling `echo` from any frame of any ready state runs to a final state, returns nothing, and leaves stdout with exactly the joined operands and a final LF.
- **Non-vacuity.** Some store links both modules this way, with root exporting `arg_count`, `arg_byte` and `write_byte` and echo exporting `echo`. Without this, an artifact with no `echo` export, or one that can't be linked, would make the statement hold trivially.

The specification the statement proves is `echo_output`: the operands joined by one space, then one LF. `join_operands` keeps every operand's bytes and every empty operand, and adds exactly one space between two operands.

What the statement leaves unconstrained, a proof can't rely on:

- Imports other than `root.arg_count`, `root.arg_byte` and `root.write_byte`, such as `root_host.fail` for the command shim, are linked to arbitrary addresses, so `echo` mustn't call them.
- Tables, memories and globals are arbitrary, so `echo` must keep its state in locals.
- How the host state represents stdout, and which host states are reachable, are arbitrary.

The operand list is a parameter of the statement, so the theorem covers every operand list the artifact can address, and in particular every list in the input domain below.

## Profile

The published profile for `echo` is: invocation `echo ARG…`; input domain "NUL-free arguments with no backslashes. The first argument is absent or does not start with a hyphen"; proof obligation "Join the operands with one ASCII space and append LF. Preserve empty operands and all operand bytes."; excluded "Escape expansion, option-like first operands, and I/O errors."

This milestone takes the profile as it stands:

- **Operands.** Operands are byte strings. NUL-free operands are in the domain; the argument interface reports a byte as an unsigned value, so NUL inside an operand is outside the domain and is not modelled specially.
- **No options.** The artifact parses no options. A first operand that starts with a hyphen is outside the domain, so `echo -n` is not part of this profile; the artifact would write `-n` and an LF where GNU coreutils writes nothing.
- **No escapes.** Backslash sequences are not expanded, which is outside the domain and matches GNU coreutils `echo` without `-e`.
- **I/O errors.** Excluded from the profile, so the host model has every write succeed, and the artifact ignores `write_byte`'s result. A failed write is therefore not modelled in this milestone: the artifact still exits 0. Modelling write errors, and reporting them the way GNU coreutils does, is a later milestone.

## Checked by fixtures, not by the theorem

- The `_start` export, which calls `echo` and returns. The milestone is about the `echo` export; `_start` is the command shim and is checked by the fixtures.
- The Preview 1 adapter in `targets/root/wasi-p1.wat`.
- Empty operands, several empty operands, and spaces within an operand, under Wasmtime, against GNU coreutils `echo`.

The [reference traces](fixtures.json) pin the expected output and exit status.

## Boundaries

The milestone proves that for every host that answers the argument interface from a fixed operand list and succeeds every write, the returned execution appends exactly the joined operands and an LF to stdout. It doesn't prove that every execution returns, that the operand list can be any list the host likes, or say anything about a host that answers outside the modeled events. All three are open for a later milestone.
