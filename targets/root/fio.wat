(module
  (import "root" "arg_byte" (func $arg_byte (param i32 i32) (result i32)))
  (import "root" "open_arg" (func $open (param i32 i32 i32) (result i32)))
  (import "root" "read_file" (func $read_file (param i32) (result i32)))
  (import "root" "write_file" (func $write_file (param i32 i32) (result i32)))
  (import "root" "close_file" (func $close (param i32) (result i32)))
  (import "root" "read_byte" (func $read (result i32)))
  (import "root" "write_byte" (func $write (param i32) (result i32)))
  (import "root" "exit" (func $exit (param i32)))

  ;; fio MODE PATH uses argument 1 as the path. Mode 0 copies to stdout.
  ;; The two writing modes copy stdin into the opened file.
  (func $copy (param $mode i32) (param $handle i32) (result i32)
    (local $byte i32)
    (loop $next
      (if (result i32) (i32.eqz (local.get $mode))
        (then (call $read_file (local.get $handle)))
        (else (call $read)))
      local.tee $byte
      i32.const -1
      i32.eq
      (if (then (return (i32.const 0))))
      (if (i32.gt_u (local.get $byte) (i32.const 255))
        (then (return (i32.const 2))))
      (if (result i32) (i32.eqz (local.get $mode))
        (then (call $write (local.get $byte)))
        (else (call $write_file (local.get $handle) (local.get $byte))))
      (if (then (return (i32.const 2))))
      br $next)
    unreachable)

  ;; fio pair PATH opens PATH in both preopens before consuming either file.
  (func $pair (result i32)
    (local $first i32) (local $second i32)
    (local.set $first (call $open (i32.const 0) (i32.const 1) (i32.const 0)))
    (local.set $second (call $open (i32.const 1) (i32.const 1) (i32.const 0)))
    (if (i32.lt_s (local.get $first) (i32.const 0)) (then (return (i32.const 5))))
    (if (i32.lt_s (local.get $second) (i32.const 0)) (then (return (i32.const 5))))
    (if (call $copy (i32.const 0) (local.get $first)) (then (return (i32.const 2))))
    (if (call $close (local.get $first)) (then (return (i32.const 3))))
    (if (call $copy (i32.const 0) (local.get $second)) (then (return (i32.const 2))))
    (call $close (local.get $second)))

  (func $run (result i32)
    (local $mode i32) (local $handle i32) (local $status i32)
    (local.set $mode (call $arg_byte (i32.const 0) (i32.const 0)))
    (if (i32.eq (local.get $mode) (i32.const 112)) ;; 'p' for pair
      (then (return (call $pair))))
    (local.set $mode (i32.sub (local.get $mode) (i32.const 48)))
    (local.set $handle (call $open (i32.const 0) (i32.const 1) (local.get $mode)))
    (if (i32.lt_s (local.get $handle) (i32.const 0))
      (then (return (i32.sub (i32.const 10) (local.get $handle)))))
    (local.set $status (call $copy (local.get $mode) (local.get $handle)))
    (if (call $close (local.get $handle)) (then (return (i32.const 3))))
    ;; The adapter must report an error for each operation on a closed handle.
    (if (i32.ne (call $read_file (local.get $handle)) (i32.const -2))
      (then (return (i32.const 4))))
    (if (i32.ne (call $write_file (local.get $handle) (i32.const 0)) (i32.const 1))
      (then (return (i32.const 4))))
    (if (i32.ne (call $close (local.get $handle)) (i32.const 1))
      (then (return (i32.const 4))))
    local.get $status)

  (func (export "_start") (call $exit (call $run))))
