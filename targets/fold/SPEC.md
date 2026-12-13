# fold

The first profile is stdin-only `fold -b -w N` in the C locale (`LC_ALL=C`), reading stdin through a pipe and wrapping LF-terminated byte lines with no carriage returns or backspaces at fixed byte width `N`, for positive bounded `N`. Insert an LF between consecutive `N`-byte pieces of each original line, and preserve each original LF with no extra empty piece when a line's byte length is a multiple of `N`. It reads arguments and bytes through the [root](../root/SPEC.md) interface, one byte per call.

[Rocq contract](Contract.v) · [Scope and reference fixtures](https://lefttoprove.com/bundles/fold.json)

## First milestone: byte-width wrapping (fold.bytes)

The `fold.bytes` milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem bytes_accepted : FoldContract.bytes root_bytes fold_bytes.
```

`root_bytes` is the assembled `targets/root/root.wat` and `fold_bytes` is the submitted `fold.wasm`. `bytes` is closed, and so is `accepted`, the conjunction of fold's milestones in [milestones.json](milestones.json): [Contract.v](Contract.v) and the root contract define everything it mentions, so a proof can't choose its own run relation, host model or linking assumptions. The run relation is WasmCert's `reduce_trans`. The statement holds for every host function class, memory implementation and host runtime. It says:

- **Decoding.** WasmCert decodes both artifacts.
- **Interface.** `fold.wasm` exports a function `fold` with no parameters that returns one `i32` (`0` on success). It reads arguments and bytes by importing `root.arg_count`, `root.arg_byte`, `root.read_byte` and `root.write_byte`.
- **Linking.** For any instances of root and fold whose function spaces are their imports followed by their own decoded functions, with root's four `root_host` imports bound to the adapter and fold's `root` imports bound to root's exports (`fold_imports`). The instances must stay linked in every state where fold calls root (`fold_linked`).
- **Host.** `stdin` and `stdout` are any views of the host state as byte lists, and `args` is any fixed argument list without the program name, addressable within 32-bit positions (`addressable`). Under any invariant `ready` the host keeps between calls, each adapter read returns the next stdin byte and consumes it, or `-1` on empty stdin. Each write succeeds (`write_result true`) and appends its byte. `arg_count` and `arg_byte` answer from `args` as root's contract defines. Argument calls leave both streams alone.
- **Wrapping.** If `fold_width args` is `Some width` and `valid_input stdin = true`, calling `fold` from any frame and any ready state returns `0`, consumes all of `stdin`, and appends `fold_bytes width stdin` to `stdout`.
- **Non-vacuity.** Some store links both modules this way, with root exporting all four operations and fold exporting `fold` (`fold_linkable`). Without this, an artifact with no `fold` export, or one that can't be linked, would make the statement hold trivially.

### Input domain and argument grammar

`fold_width` accepts `[ "-b"; "-w"; width_arg ]` where `width_arg` is a nonempty string of ASCII digits whose decimal value `width` satisfies `1 <= width < 2^31` (`width_bound = 2147483648`). Leading zeros are allowed. Keeping `width < 2^31` ensures both `width` and the byte-column counter fit in signed and unsigned 32-bit Wasm integers without overflow.

`valid_input` accepts empty stdin or non-empty stdin ending in `Byte.x0a` (LF) with no `Byte.x0d` (CR) and no `Byte.x08` (BS). Multibyte UTF-8 sequences and NUL bytes (`Byte.x00`) are ordinary bytes and count as 1 byte each under `-b`.

What the statement leaves unconstrained, a proof can't rely on:

- Imports other than the four `root` imports, such as `root_host.fail` for a standalone command shim or `root.exit` for a later exit-status milestone, are linked to arbitrary addresses, so `fold` mustn't call them.
- Tables, memories and globals are arbitrary, so `fold` must keep its state in locals. Byte-at-a-time folding needs only the parsed width and a column counter.
- How the host state represents stdin and stdout, and which host states are reachable, are arbitrary.

Reading and writing one byte per call through root makes every chunk split of stdin and stdout the same.

## Checked by fixtures, not by the theorem

- A `_start` entry point or Preview 1 command shim (`targets/root/wasi-p1.wat`), including how `argv` is passed and exit status is reported.
- Usage errors (such as `-w 0`, missing width, or non-digit width) and I/O errors (`ReadError` and write failures).

The [reference fixtures](fixtures.json) are pinned against GNU coreutils `fold` (`LC_ALL=C fold -b -w N` via piped stdin; reference target is GNU Coreutils `9.11`, verified locally against GNU coreutils `9.12`). They cover width `1`, exact multiples (`2`, `3`, `4`), non-multiples, empty input, single and consecutive empty lines, mixed multi-line input, leading zeros in `-w`, embedded NUL, multibyte UTF-8 split across byte boundaries under `-b`, and a long line exceeding 4 KB spanning multiple read chunks.

## Boundaries

The milestone proves that returning executions exist with the right wrapped output and return status `0`, under a host that always answers reads and succeeds writes, for valid `fold -b -w N` (`1 <= N < 2^31`) and valid LF-terminated stdin with no CR or BS. Display widths (`-b` omitted), word wrapping (`-s`), carriage returns, backspaces, named file inputs, unterminated lines, widths `>= 2^31`, usage errors, read/write failures, and `_start` exit-status forwarding through `root.exit` are outside this milestone and open for later milestones.
