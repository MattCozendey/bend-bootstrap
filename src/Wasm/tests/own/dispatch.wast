;; Multi-value signatures used by the machine. Exercise both destinations
;; of br_table in nested empty blocks and a br carrying four results to
;; an outer block with type index 4. Keep the exact binary encodings.
;; pick(a,b,c,d) returns c when a is zero and b otherwise.
(module binary
  "\00\61\73\6d\01\00\00\00\01\34\06\60\04\7f\7f\7f"
  "\7f\01\7f\60\01\7f\04\7f\7f\7f\7f\60\02\7f\7f\05"
  "\7f\7f\7f\7f\7f\60\05\7f\7f\7f\7f\7f\02\7f\7f\60"
  "\00\04\7f\7f\7f\7f\60\00\05\7f\7f\7f\7f\7f\03\07"
  "\06\00\01\02\03\04\05\07\2d\06\04\70\69\63\6b\00"
  "\00\04\66\6f\75\72\00\01\04\66\69\76\65\00\02\04"
  "\70\61\69\72\00\03\04\6a\75\6d\70\00\04\06\76\61"
  "\6c\75\65\73\00\05\0a\55\06\14\00\02\40\02\40\20"
  "\00\0e\01\01\00\0b\20\01\21\02\0b\20\02\0b\0a\00"
  "\20\00\20\00\20\00\20\00\0b\0c\00\20\00\20\01\20"
  "\00\20\01\20\00\0b\06\00\20\01\20\04\0b\12\00\02"
  "\04\02\04\41\01\41\02\41\03\41\04\0c\01\0b\0b\0b"
  "\0c\00\41\01\41\02\41\03\41\04\41\05\0b"
)
(assert_return (invoke "pick" (i32.const 0x0) (i32.const 0x7) (i32.const 0x8) (i32.const 0x9)) (i32.const 0x8))
(assert_return (invoke "pick" (i32.const 0x1) (i32.const 0x7) (i32.const 0x8) (i32.const 0x9)) (i32.const 0x7))
(assert_return (invoke "four" (i32.const 0x6)) (i32.const 0x6) (i32.const 0x6) (i32.const 0x6) (i32.const 0x6))
(assert_return (invoke "five" (i32.const 0x1) (i32.const 0x2)) (i32.const 0x1) (i32.const 0x2) (i32.const 0x1) (i32.const 0x2) (i32.const 0x1))
(assert_return (invoke "pair" (i32.const 0x1) (i32.const 0x2) (i32.const 0x3) (i32.const 0x4) (i32.const 0x5)) (i32.const 0x2) (i32.const 0x5))
(assert_return (invoke "jump") (i32.const 0x1) (i32.const 0x2) (i32.const 0x3) (i32.const 0x4))
(assert_return (invoke "values") (i32.const 0x1) (i32.const 0x2) (i32.const 0x3) (i32.const 0x4) (i32.const 0x5))
