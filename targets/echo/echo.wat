(module
  ;; The echo profile: write every operand to stdout, separated by one space,
  ;; and end the line with LF.
  ;;
  ;; Operands come from the root argument interface: arg_count says how many
  ;; there are, and arg_byte reads one byte of one operand and answers -1
  ;; past its end.
  (import "root" "arg_count" (func $arg_count (result i32)))
  (import "root" "arg_byte" (func $arg_byte (param i32 i32) (result i32)))
  (import "root" "write_byte" (func $write (param i32) (result i32)))

  ;; Write one operand's bytes to stdout, from its first byte onwards, until
  ;; the argument interface answers -1 at the end of the operand. The
  ;; operand's index is the argument; the position inside it is local.
  (func $write_operand (param $arg i32)
    (local $pos i32) (local $byte i32)
    (block $done
      (loop $next
        local.get $arg
        local.get $pos
        call $arg_byte
        local.set $byte
        ;; -1 reads as a large unsigned value, so anything above 255 ends it.
        local.get $byte
        i32.const 255
        i32.gt_u
        br_if 1
        local.get $byte
        call $write
        drop
        local.get $pos
        i32.const 1
        i32.add
        local.set $pos
        br 0)))

  ;; Print every operand, separated by one ASCII space, and end the line.
  (func $echo (export "echo")
    (local $count i32) (local $arg i32)

    ;; How many operands are there?
    call $arg_count
    local.set $count

    (block $done
      (loop $next
        ;; Stop once every operand has been written.
        local.get $arg
        local.get $count
        i32.ge_u
        br_if 1

        ;; One space separates this operand from the one before it. The first
        ;; operand has no separator before it.
        (block $separator
          local.get $arg
          i32.eqz
          br_if 0
          i32.const 32
          call $write
          drop)

        ;; Write this operand's bytes.
        local.get $arg
        call $write_operand

        local.get $arg
        i32.const 1
        i32.add
        local.set $arg
        br 0))

    ;; The line ends with LF.
    i32.const 10
    call $write
    drop)

  (func (export "_start")
    call $echo))
