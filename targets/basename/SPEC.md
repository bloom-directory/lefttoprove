# basename

The first milestone covers `basename NAME [SUFFIX]`. `NAME` is a nonempty pathname containing at least one byte other than slash. Both operands are NUL-free, and the optional suffix may be empty. Operand bytes beginning with hyphens are included; invoke the GNU reference with `--` before the operands.

Trim all trailing slashes, then take the bytes after the last remaining slash, or the whole trimmed pathname if it contains no slash. Remove the suffix only if it is nonempty, matches the end of that component byte for byte, and leaves at least one byte. Append one LF. This is a byte operation and does no filesystem resolution. In particular, `.` and `..` are ordinary components.

The [milestone](milestones.json) is open until a proof supplies this theorem with the exact type in the [Rocq contract](Contract.v).

```coq
Theorem basenames_accepted : BasenameContract.basenames root_bytes basename_bytes.
```

The statement decodes the assembled root module and the submitted basename module using WasmCert. It requires a store in which both modules link, root exports `write_byte`, `arg_count`, `arg_byte` and `exit`, and basename exports `_start`. The host model supplies fixed arguments excluding the program name, with each argument shorter than 2^32 bytes for root's argument ABI. Argument calls preserve the streams, and each successful write appends one byte to stdout and preserves stdin.

For every ready state and in-scope invocation, the contract requires a ready state with the expected bytes appended to stdout and stdin unchanged. Execution of `_start` from any caller frame then ends as a call to `root.exit(0)` from that state ends, whether it returns with no values or traps. The contract uses WasmCert's `reduce_trans`.

The [fixtures](fixtures.json) record stdout bytes and exit status. Missing or extra operands, empty or all-slash pathnames, options, and I/O failures are outside the milestone.
