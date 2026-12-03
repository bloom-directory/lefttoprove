(module
  (import "wasi_snapshot_preview1" "fd_read"
    (func $fd_read (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_write"
    (func $fd_write (param i32 i32 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "proc_exit" (func $exit (param i32)))
  (import "wasi_snapshot_preview1" "args_sizes_get"
    (func $args_sizes_get (param i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "args_get"
    (func $args_get (param i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_prestat_get"
    (func $prestat (param i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "path_open"
    (func $path_open (param i32 i32 i32 i32 i32 i64 i64 i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_fdstat_get"
    (func $fdstat (param i32 i32) (result i32)))
  (import "wasi_snapshot_preview1" "fd_close" (func $close (param i32) (result i32)))
  (memory (export "memory") 1)

  ;; Arguments are loaded once, on first use. argc is stored at 16, the
  ;; buffer size at 20, then the argv pointers, lengths, and strings from 64.
  ;; Bytes 24..47 hold prestat or fdstat. Bytes 48..51 hold path_open's fd.
  (global $args_loaded (mut i32) (i32.const 0))

  ;; An array after argv holds the fds owned by file handles, encoded as
  ;; fd + 1 in an i64, with zero meaning free. Its base may equal 2^32.
  (global $handles_base (mut i64) (i64.const 0))
  (global $handle_count (mut i32) (i32.const 0))

  ;; iovec at 0: buffer pointer 12, length 1. Byte count is written at 8.
  (data (i32.const 0) "\0c\00\00\00\01\00\00\00")

  (func (export "fail")
    i32.const 1
    call $exit)

  ;; exit passes the status to proc_exit, which does not return.
  (func (export "exit") (param $status i32)
    local.get $status
    call $exit)

  (func (export "read_byte") (result i32)
    i32.const 0  ;; stdin
    call $read_fd)

  (func $read_fd (param $fd i32) (result i32)
    local.get $fd
    i32.const 0  ;; iovec
    i32.const 1  ;; iovec count
    i32.const 8  ;; bytes read
    call $fd_read
    if
      i32.const -2
      return
    end
    i32.const 8
    i32.load
    if (result i32)
      i32.const 12
      i32.load8_u
    else
      i32.const -1
    end)

  (func (export "write_byte") (param $byte i32) (result i32)
    i32.const 1  ;; stdout
    local.get $byte
    call $write_fd)

  (func $write_fd (param $fd i32) (param $byte i32) (result i32)
    i32.const 12
    local.get $byte
    i32.store8
    local.get $fd
    i32.const 0  ;; iovec
    i32.const 1  ;; iovec count
    i32.const 8  ;; bytes written
    call $fd_write
    if
      i32.const 1
      return
    end
    i32.const 8
    i32.load
    i32.const 1
    i32.ne)

  (func $load_args
    (local $argc i32) (local $lengths i32) (local $bytes i64) (local $pages i32)
    (local $arg i32) (local $start i32) (local $length i32)
    global.get $args_loaded
    if
      return
    end
    i32.const 16
    i32.const 20
    call $args_sizes_get
    if
      unreachable
    end
    i32.const 16
    i32.load
    local.set $argc
    ;; Reserve 4 bytes for the pointer and 4 for the length of each argument.
    ;; Use i64 for the layout calculation before narrowing to Wasm addresses.
    local.get $argc
    i64.extend_i32_u
    i64.const 8
    i64.mul
    i64.const 64
    i64.add
    i32.const 20
    i32.load
    i64.extend_i32_u
    i64.add
    local.tee $bytes
    i64.const 4294967296
    i64.gt_u
    if
      unreachable
    end
    local.get $bytes
    global.set $handles_base
    local.get $bytes
    i64.const 65535
    i64.add
    i64.const 16
    i64.shr_u
    i32.wrap_i64
    local.tee $pages
    memory.size
    i32.gt_u
    if
      local.get $pages
      memory.size
      i32.sub
      memory.grow
      i32.const -1
      i32.eq
      if
        unreachable
      end
    end
    ;; Skip args_get when there are no arguments at all.
    local.get $argc
    if
      i32.const 64
      local.get $argc
      i32.const 4
      i32.mul
      i32.const 64
      i32.add
      local.tee $lengths
      local.get $argc
      i32.const 4
      i32.mul
      i32.add
      call $args_get
      if
        unreachable
      end
      ;; Skip argv[0], the program name. Scan each remaining string once.
      i32.const 1
      local.set $arg
      (block $cached
        (loop $cache
          local.get $arg
          local.get $argc
          i32.ge_u
          br_if $cached
          i32.const 64
          local.get $arg
          i32.const 4
          i32.mul
          i32.add
          i32.load
          local.set $start
          i32.const 0
          local.set $length
          (block $end
            (loop $scan
              local.get $start
              local.get $length
              i32.add
              i32.load8_u
              i32.eqz
              br_if $end
              local.get $length
              i32.const 1
              i32.add
              local.set $length
              br $scan))
          local.get $lengths
          local.get $arg
          i32.const 4
          i32.mul
          i32.add
          local.get $length
          i32.store
          local.get $arg
          i32.const 1
          i32.add
          local.set $arg
          br $cache))
    end
    i32.const 1
    global.set $args_loaded)

  ;; The number of arguments after the program name. A failure to fetch the
  ;; arguments traps.
  (func $arg_count (export "arg_count") (result i32)
    call $load_args
    i32.const 16
    i32.load
    i32.eqz
    if
      i32.const 0
      return
    end
    i32.const 16
    i32.load
    i32.const 1
    i32.sub)

  ;; argv[0] is the program name. Callers have checked arg against arg_count.
  (func $arg_slot (param $arg i32) (result i32)
    (i32.add (i32.const 68) (i32.mul (local.get $arg) (i32.const 4))))

  (func $arg_len (param $arg i32) (result i32)
    (i32.load (i32.add (call $arg_slot (local.get $arg))
                       (i32.mul (i32.load (i32.const 16)) (i32.const 4)))))

  (func (export "arg_byte") (param $arg i32) (param $pos i32) (result i32)
    (if (i32.ge_u (local.get $arg) (call $arg_count)) (then (return (i32.const -1))))
    (if (i32.ge_u (local.get $pos) (call $arg_len (local.get $arg)))
      (then (return (i32.const -1))))
    (i32.load8_u (i32.add (i32.load (call $arg_slot (local.get $arg))) (local.get $pos))))

  ;; argv contains NUL-terminated strings. Validate each component at its
  ;; terminating slash or NUL, including the final component of an empty path.
  (func $path_ok (param $path i32) (result i32)
    (local $start i32) (local $p i32) (local $c i32) (local $len i32)
    (local.set $start (local.get $path))
    (local.set $p (local.get $path))
    (loop $scan
      (local.set $c (i32.load8_u (local.get $p)))
      (if (i32.or (i32.eqz (local.get $c)) (i32.eq (local.get $c) (i32.const 47)))
        (then
          (local.set $len (i32.sub (local.get $p) (local.get $start)))
          (if (i32.eqz (local.get $len)) (then (return (i32.const 0))))
          (if (i32.eq (i32.load8_u (local.get $start)) (i32.const 46))
            (then
              (if (i32.eq (local.get $len) (i32.const 1)) (then (return (i32.const 0))))
              (if (i32.and (i32.eq (local.get $len) (i32.const 2))
                           (i32.eq (i32.load8_u offset=1 (local.get $start)) (i32.const 46)))
                (then (return (i32.const 0))))))
          (if (i32.eqz (local.get $c)) (then (return (i32.const 1))))
          (local.set $start (i32.add (local.get $p) (i32.const 1)))))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (br $scan))
    unreachable)

  (func $open_error (param $errno i32) (result i32)
    ;; NOENT or NOTDIR, then ACCES, PERM or NOTCAPABLE.
    (if (i32.or (i32.eq (local.get $errno) (i32.const 44))
                (i32.eq (local.get $errno) (i32.const 54))) (then (return (i32.const -1))))
    (if (i32.or (i32.eq (local.get $errno) (i32.const 2))
          (i32.or (i32.eq (local.get $errno) (i32.const 63))
                  (i32.eq (local.get $errno) (i32.const 76)))) (then (return (i32.const -2))))
    (i32.const -5))

  (func $slot (param $handle i32) (result i32)
    (i32.add (i32.wrap_i64 (global.get $handles_base))
             (i32.mul (local.get $handle) (i32.const 8))))

  ;; Reserve a slot before path_open can create or truncate a file. The
  ;; zeroed bytes of a fresh memory page already denote unoccupied slots.
  (func $free_handle (result i32)
    (local $h i32) (local $end i64)
    (block $append
      (loop $search
        (br_if $append (i32.eq (local.get $h) (global.get $handle_count)))
        (if (i64.eqz (i64.load align=1 (call $slot (local.get $h))))
          (then (return (local.get $h))))
        (local.set $h (i32.add (local.get $h) (i32.const 1)))
        (br $search)))
    (local.set $end (i64.add (global.get $handles_base)
      (i64.mul (i64.extend_i32_u (i32.add (local.get $h) (i32.const 1))) (i64.const 8))))
    (if (i64.gt_u (local.get $end)
                  (i64.shl (i64.extend_i32_u (memory.size)) (i64.const 16)))
      (then
        (if (i32.eq (memory.grow (i32.const 1)) (i32.const -1))
          (then (return (i32.const -1))))))
    (global.set $handle_count (i32.add (local.get $h) (i32.const 1)))
    (local.get $h))

  (func (export "open_file") (param $dir i32) (param $arg i32) (param $mode i32) (result i32)
    (local $path i32) (local $preopen i32) (local $flags i32) (local $append i32)
    (local $rights i64) (local $err i32) (local $fd i32) (local $handle i32)
    (if (i32.ge_u (local.get $arg) (call $arg_count)) (then (return (i32.const -3))))
    (local.set $path (i32.load (call $arg_slot (local.get $arg))))
    (if (i32.eqz (call $path_ok (local.get $path))) (then (return (i32.const -3))))

    ;; Wasmtime numbers its preopens contiguously from fd 3. Check the
    ;; descriptor with prestat, including when a regular file occupies it.
    (if (i32.gt_u (local.get $dir) (i32.const -4)) (then (return (i32.const -4))))
    (local.set $preopen (i32.add (local.get $dir) (i32.const 3)))
    (if (call $prestat (local.get $preopen) (i32.const 24)) (then (return (i32.const -4))))
    (if (i32.gt_u (local.get $mode) (i32.const 2)) (then (return (i32.const -5))))
    (local.set $rights (i64.const 2))  ;; FD_READ
    (if (local.get $mode)
      (then
        (local.set $rights (i64.const 64))  ;; FD_WRITE
        (if (i32.eq (local.get $mode) (i32.const 1))
          (then (local.set $flags (i32.const 9)))  ;; CREAT | TRUNC
          (else (local.set $flags (i32.const 1)) (local.set $append (i32.const 1))))))
    (local.set $handle (call $free_handle))
    (if (i32.lt_s (local.get $handle) (i32.const 0)) (then (return (i32.const -5))))
    (local.set $err (call $path_open (local.get $preopen) (i32.const 1) ;; follow symlinks
      (local.get $path) (call $arg_len (local.get $arg)) (local.get $flags)
      (local.get $rights) (i64.const 0) (local.get $append) (i32.const 48)))
    (if (local.get $err) (then (return (call $open_error (local.get $err)))))
    (local.set $fd (i32.load (i32.const 48)))
    (if (i32.or (call $fdstat (local.get $fd) (i32.const 24))
                (i32.ne (i32.load8_u (i32.const 24)) (i32.const 4))) ;; regular file
      (then (drop (call $close (local.get $fd))) (return (i32.const -5))))
    (i64.store align=1 (call $slot (local.get $handle))
      (i64.add (i64.extend_i32_u (local.get $fd)) (i64.const 1)))
    (local.get $handle))

  ;; Only handles issued by open_file can reach these WASI operations.
  (func $owned_fd (param $h i32) (result i64)
    (if (i32.ge_u (local.get $h) (global.get $handle_count)) (then (return (i64.const 0))))
    (i64.load align=1 (call $slot (local.get $h))))

  (func (export "read_file") (param $h i32) (result i32)
    (local $fd i64)
    (if (i64.eqz (local.tee $fd (call $owned_fd (local.get $h)))) (then (return (i32.const -2))))
    (call $read_fd (i32.wrap_i64 (i64.sub (local.get $fd) (i64.const 1)))))

  (func (export "write_file") (param $h i32) (param $byte i32) (result i32)
    (local $fd i64)
    (if (i64.eqz (local.tee $fd (call $owned_fd (local.get $h)))) (then (return (i32.const 1))))
    (call $write_fd (i32.wrap_i64 (i64.sub (local.get $fd) (i64.const 1))) (local.get $byte)))

  (func (export "close_file") (param $h i32) (result i32)
    (local $fd i64)
    (if (i64.eqz (local.tee $fd (call $owned_fd (local.get $h)))) (then (return (i32.const 1))))
    (if (call $close (i32.wrap_i64 (i64.sub (local.get $fd) (i64.const 1))))
      (then (return (i32.const 1))))
    (i64.store align=1 (call $slot (local.get $h)) (i64.const 0))
    (i32.const 0))
)
