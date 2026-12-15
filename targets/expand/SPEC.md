# expand with fixed tab stops

The command profile is `LC_ALL=C expand -t N`, with exactly two arguments after the program name. `N` is a nonempty ASCII decimal numeral whose unsigned value is from 1 through 4294967295. Leading zeros are allowed, and the numeral must fit the wasm32 argument interface (fewer than 2^32 bytes). The command reads printable ASCII (0x20–0x7e), TAB (0x09), and LF (0x0a) from a pipe until EOF. This profile assumes successful reads and writes and no file operands.

Columns start at zero. A TAB at column `c` writes `N - (c mod N)` spaces, so it always advances, including at a stop. LF is copied and resets the column to zero. Every other input byte is copied and advances the column by one. EOF adds no newline. Successful runs leave stderr empty, exit with status 0, and do not change any files. Backspace, multibyte column widths, stop lists, option errors, and failing I/O are outside the profile.

## Tab padding (expand.tabs)

`tab_padding(width: i32, column: i32) -> i32` gives the number of spaces to emit for one TAB, with all three values interpreted as unsigned. For every `1 <= width < 2^32` and `0 <= column < 2^32`, the result is in `[1, width]`. It is the distance to the **strictly next** multiple of the width. The result remains representable when the next column exceeds the range of an i32. For example, width 8 at column 4294967295 returns 1. A stream implementation may pass its column modulo the interval, which preserves the answer even on longer lines.

The proof submission supplies the assembled root and expand modules and proves the following closed statement from [Contract.v](Contract.v).

```coq
Theorem tabs_accepted : ExpandContract.tabs root_bytes expand_bytes.
```

The root artifact satisfies `RootContract.io`, the prerequisite for the command's stream interface. WasmCert decodes the expand artifact. For each host-function class and memory model, a store and instance link the module and expose the helper. In every such linked instance the export is a native function with the declared signature. From every host state and caller frame, its invocation has a finite WasmCert reduction returning exactly the padding with the original host state, store and caller frame. The statement assumes no behaviour for imports.

This milestone covers the arithmetic export. A subsequent stream milestone can apply it at every TAB, prove that LF resets the column and other printable bytes advance it, and connect those transitions to argv, root byte I/O and process exit.

## Reference fixtures

[fixtures.json](fixtures.json) records process observations for GNU Coreutils 9.11 `expand` on macOS (arm64) with `LC_ALL=C`. Decode `stdinHex` to bytes and pipe them to `expand` with the listed `args`. Compare stdout and stderr byte for byte with their hex encodings and compare the exit status. These fixtures characterize the intended command, including cases beyond the arithmetic export. The maximum-width fixture contains no TAB so it runs without producing gigabytes of spaces.

The fixed-stop rule follows [POSIX.1-2024 expand](https://pubs.opengroup.org/onlinepubs/9799919799/utilities/expand.html) and the [GNU Coreutils 9.11 reference source](https://github.com/coreutils/coreutils/blob/v9.11/src/expand.c).
