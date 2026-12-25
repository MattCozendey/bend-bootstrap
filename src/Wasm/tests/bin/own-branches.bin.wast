(module definition binary
  "\00\61\73\6d\01\00\00\00\01\96\80\80\80\00\04\60"
  "\00\04\7f\7f\7f\7f\60\01\7f\01\7f\60\00\01\7f\60"
  "\01\7e\01\7e\03\89\80\80\80\00\08\01\02\02\02\00"
  "\01\02\03\07\cb\80\80\80\00\08\05\63\6f\75\6e\74"
  "\00\00\04\6f\75\74\31\00\01\04\6f\75\74\32\00\02"
  "\04\6b\65\70\74\00\03\09\6f\75\74\5f\74\79\70\65"
  "\64\00\04\05\74\61\62\6c\65\00\05\0b\6f\75\74\5f"
  "\6f\66\5f\6c\6f\6f\70\00\06\08\6c\6f\6f\70\5f\69"
  "\36\34\00\07\0a\88\82\80\80\00\08\9c\80\80\80\00"
  "\01\01\7f\02\40\03\40\20\01\41\01\6a\21\01\20\01"
  "\20\00\4f\0d\01\0c\00\0b\0b\20\01\0b\a3\80\80\80"
  "\00\01\01\7f\02\40\02\40\02\40\41\01\21\00\0c\01"
  "\0b\20\00\41\02\72\21\00\0b\20\00\41\04\72\21\00"
  "\0b\20\00\0b\a3\80\80\80\00\01\01\7f\02\40\02\40"
  "\02\40\41\01\21\00\0c\02\0b\20\00\41\02\72\21\00"
  "\0b\20\00\41\04\72\21\00\0b\20\00\0b\93\80\80\80"
  "\00\00\41\07\02\40\02\40\41\05\41\06\0c\01\0b\0b"
  "\41\01\6a\0b\9a\80\80\80\00\00\02\00\02\40\41\01"
  "\41\02\41\03\41\04\0c\01\0b\41\05\41\06\41\07\41"
  "\08\0b\0b\9b\80\80\80\00\01\01\7f\02\40\02\40\41"
  "\01\21\01\20\00\0e\02\00\01\01\0b\41\02\21\01\0b"
  "\20\01\0b\95\80\80\80\00\01\01\7f\02\40\03\40\20"
  "\00\41\01\6a\21\00\0c\01\0b\0b\20\00\0b\a0\80\80"
  "\80\00\01\01\7e\03\7e\20\00\50\45\04\40\20\01\20"
  "\00\7c\21\01\20\00\42\01\7d\21\00\0c\01\0b\20\01"
  "\0b\0b"
)
(module instance)
(assert_return (invoke "count" (i32.const 0x1)) (i32.const 0x1))
(assert_return (invoke "count" (i32.const 0x5)) (i32.const 0x5))
(assert_return (invoke "count" (i32.const 0x3e8)) (i32.const 0x3e8))
(assert_return (invoke "out1") (i32.const 0x5))
(assert_return (invoke "out2") (i32.const 0x1))
(assert_return (invoke "kept") (i32.const 0x8))
(assert_return (invoke "out_of_loop") (i32.const 0x1))
(assert_return
  (invoke "out_typed")
  (i32.const 0x1)
  (i32.const 0x2)
  (i32.const 0x3)
  (i32.const 0x4)
)
(assert_return (invoke "table" (i32.const 0x0)) (i32.const 0x2))
(assert_return (invoke "table" (i32.const 0x1)) (i32.const 0x1))
(assert_return (invoke "table" (i32.const 0x2)) (i32.const 0x1))
(assert_return (invoke "table" (i32.const 0x9)) (i32.const 0x1))
(assert_return (invoke "loop_i64" (i64.const 0x0)) (i64.const 0x0))
(assert_return (invoke "loop_i64" (i64.const 0x1)) (i64.const 0x1))
(assert_return (invoke "loop_i64" (i64.const 0x5)) (i64.const 0xf))
