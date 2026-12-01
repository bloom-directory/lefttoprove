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

  (func (export "echo") (export "_start")
    (local $count i32) (local $arg i32) (local $pos i32) (local $byte i32)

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

        ;; Write this operand's bytes, from its first byte onwards.
        i32.const 0
        local.set $pos
        (block $operand_done
          (loop $operand_next
            local.get $arg
            local.get $pos
            call $arg_byte
            local.set $byte
            ;; -1 means past the end of the operand.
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
            br 0))

        local.get $arg
        i32.const 1
        i32.add
        local.set $arg
        br 0))

    ;; The line ends with LF.
    i32.const 10
    call $write
    drop))
