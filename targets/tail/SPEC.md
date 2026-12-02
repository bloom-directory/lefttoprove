# tail

The first profile is stdin-only `tail -n N` for bounded nonnegative `N`, on input made of complete LF-terminated lines. Output the final `min(N, line count)` lines in input order. GNU tail accepts `N = 0` and emits empty output. tail can't know which lines are final until EOF, so it keeps a rolling buffer with a documented limit. The milestones prove that forgetting old lines is safe, and that the artifact emits the right suffix whenever that suffix fits in the limit. The count comes from the command line through the [root](../root/SPEC.md) interface.

[Rocq contract](Contract.v) · [Scope and reference fixtures](https://lefttoprove.com/bundles/tail.json)

## The specification

`input_lines` splits the input after each LF, and each line keeps its LF. `line_suffix N input` concatenates the last `N` of those lines, or all of them if there are fewer. `terminated input` holds when the input is empty or ends in an LF. A final line without an LF is outside this profile.

## First milestone: dropping old lines (tail.window)

The `tail.window` milestone is proved when this theorem replays, with exactly this type:

```coq
Theorem window_accepted : TailContract.window root_bytes tail_bytes.
```

`window` is `drops_old_lines`, a statement about the specification alone, so it holds for any artifact bytes:

```coq
forall count old recent,
  terminated old ->
  count <= List.length (input_lines recent) ->
  line_suffix count (old ++ recent) = line_suffix count recent.
```

Dropping complete old lines from the front of the input cannot change the final `count` lines, as long as at least `count` lines remain. This is the brief's obligation for the rolling buffer, and a proof of tail.lines can use it to reason about the lines it has forgotten.

## Second milestone: the line suffix from argv (tail.lines)

```coq
Theorem lines_accepted : TailContract.lines root_bytes tail_bytes.
```

`root_bytes` is the assembled `targets/root/root.wat` and `tail_bytes` is the submitted `tail.wasm`. `lines` is closed, and so is `accepted`, the conjunction of tail's milestones in [milestones.json](milestones.json). The run relation is WasmCert's `reduce_trans`. The statement holds for every host function class, memory implementation and host runtime. It follows [head.lines](../head/SPEC.md#first-milestone-the-line-count-from-argv), with one change: tail keeps its buffer in memory of its own.

- **Decoding.** WasmCert decodes both artifacts.
- **Interface.** `tail.wasm` exports a function `tail` with no parameters that returns one `i32`: 0 on success and 1 on a usage error. It reads arguments and bytes by importing `root.arg_count`, `root.arg_byte`, `root.read_byte` and `root.write_byte`.
- **Linking.** For any instances of root and tail whose function spaces are their imports followed by their own decoded functions, with root's four `root_host` imports bound to the adapter and tail's `root` imports bound to root's exports. The instances must stay linked in every state where tail calls root.
- **Private memory.** Every import is a function, so tail's memories are the ones it defines. In every such state, each of them is at least as large as the minimum the module declares, as instantiation makes it (`owns_memories`). The host's adapter calls leave them alone (`keeps`). The host's invariant doesn't depend on their contents: rewriting them at the same type and size leaves a ready state ready (`rewrites`). A WASI host meets this, since the adapter has its own memory and tail exports none. Tables and globals stay unconstrained, and `tail` must not grow its memories.
- **Host.** As for head: `stdin` and `stdout` are any views of the host state as byte lists, and `args` is any fixed argument list without the program name, each argument shorter than 2^32 bytes. Under any invariant the host keeps between calls, each adapter read returns the next stdin byte and consumes it, or `-1` on empty stdin. Each write succeeds and appends its byte. `arg_count` and `arg_byte` answer from `args` as root's contract defines. No call changes a stream it doesn't use.
- **Success.** If `line_count args` is `N` with `N < 2^31`, stdin is `terminated`, and `line_suffix N stdin` is at most `buffer_limit` = 4095 bytes long, calling `tail` from any frame returns 0 and stdout gains exactly `line_suffix N stdin`.
- **Usage errors.** If `usage_error args` holds, calling `tail` returns 1 and stdout is unchanged.
- **Non-vacuity.** Some store links both modules this way, with tail's memories in place, root exporting all four operations and tail exporting `tail`.

### The buffer limit

`buffer_limit` is 4095 bytes. It bounds the output, not the input: stdin may be any length, as long as its final `N` lines total at most 4095 bytes. An artifact may keep a larger buffer. A 4096-byte ring is enough, since it holds the suffix and the LF before it. What an artifact does when the suffix is longer is resource exhaustion, outside this profile. The limit is small so that the fixtures can wrap such a buffer several times while staying a reasonable size. A later milestone can raise it without changing the rest of the statement.

### The argument grammar

The grammar is head's. GNU tail 9.12 accepts and rejects the same count strings for `-n` as GNU head, in the C locale: a count can start with a digit, `+`, `-`, white space or one of the size suffixes `bkKmMGTPEZYRQ`, and digits can be followed only by digits or one size suffix. `line_count` accepts:

- no arguments, which means 10 lines, as in GNU;
- exactly `-n` and a nonempty string of ASCII digits, read as a decimal number. Leading zeros are allowed.

`usage_error` lists argument lists that GNU tail rejects with exit status 1:

- `-n` with no count;
- `-n` with an empty count;
- `-n` with a count whose first byte can't start a number;
- `-n` with a count made of digits and then a byte that is neither a digit nor a size suffix, such as `5x` or `0x10`.

Other argument lists are outside the theorem. They include `-nN`, `--lines`, `-n +N` (output from line N), `-n -N`, white space, size suffixes, file operands, `-f`, `-c` and counts of 2^31 or more. A submission may do anything with them.

The statement allows any read pattern, since tail must read to EOF before writing.

## Checked by fixtures, not by the theorem

- `_start` and the status it passes to root's `exit`. A later milestone, tail.exit, can cover it as head.exit does.
- The Preview 1 adapter in `targets/root/wasi-p1.wat`, including how it passes argv.
- GNU's message on stderr for a usage error. The fixtures check only the exit status and stdout.

The [reference fixtures](fixtures.json) come from GNU tail 9.12 in the C locale, with stdin fed through a pipe. 9.12 was the closest available release to the pinned 9.11. Between them, `src/tail.c` changes only how it quotes file names in multi-file headers, which this profile doesn't use. Maintainers can rerun the fixtures against 9.11. The fixtures cover zero, one and more lines requested than present, empty input, repeated empty lines, an embedded NUL, leading zeros, no arguments, each usage error form, and four inputs of 10,000 to 14,000 bytes. Those wrap a 4096-byte buffer at least twice, including one whose suffix is exactly 4095 bytes. They use the same fields as the [bundle](https://lefttoprove.com/bundles/tail.json).

## Boundaries

Outside this profile: follow mode, byte mode, named files, `+N` offsets, resource exhaustion (a suffix longer than `buffer_limit`), and an unterminated last line. The milestone proves that returning executions exist with the right status and output, under a host that always answers reads and writes. It doesn't prove that every execution returns, or say anything about read and write errors.
