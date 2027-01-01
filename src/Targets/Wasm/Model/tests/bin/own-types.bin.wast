(module definition binary
  "\00\61\73\6d\01\00\00\00\01\b9\80\80\80\00\07\60"
  "\04\7f\7f\7f\7f\01\7f\60\01\7f\04\7f\7f\7f\7f\60"
  "\00\04\7f\7f\7f\7f\60\00\05\7f\7f\7f\7f\7f\60\02"
  "\7f\7f\05\7f\7f\7f\7f\7f\60\05\7f\7f\7f\7f\7f\02"
  "\7f\7f\60\00\02\7f\7f\03\87\80\80\80\00\06\00\01"
  "\02\03\04\06\07\af\80\80\80\00\06\03\6d\69\78\00"
  "\00\06\73\70\72\65\61\64\00\01\04\66\6f\75\72\00"
  "\02\04\66\69\76\65\00\03\05\77\69\64\65\6e\00\04"
  "\06\6e\61\72\72\6f\77\00\05\0a\fc\80\80\80\00\06"
  "\8d\80\80\80\00\00\20\00\20\01\6b\20\02\6a\20\03"
  "\6b\0b\93\80\80\80\00\00\20\00\20\00\41\01\6a\20"
  "\00\41\02\6a\20\00\41\03\6a\0b\8a\80\80\80\00\00"
  "\41\01\41\02\41\03\41\04\0b\8c\80\80\80\00\00\41"
  "\01\41\02\41\03\41\04\41\05\0b\8f\80\80\80\00\00"
  "\20\00\20\01\02\04\41\07\41\08\41\09\0b\0b\98\80"
  "\80\80\00\01\01\7f\41\01\41\02\41\03\41\04\41\05"
  "\02\05\6a\6a\21\00\6b\20\00\0b\0b"
)
(module instance)
(assert_return
  (invoke "mix" (i32.const 0xa) (i32.const 0x3) (i32.const 0x5) (i32.const 0x1))
  (i32.const 0xb)
)
(assert_return
  (invoke "spread" (i32.const 0x7))
  (i32.const 0x7)
  (i32.const 0x8)
  (i32.const 0x9)
  (i32.const 0xa)
)
(assert_return
  (invoke "four")
  (i32.const 0x1)
  (i32.const 0x2)
  (i32.const 0x3)
  (i32.const 0x4)
)
(assert_return
  (invoke "five")
  (i32.const 0x1)
  (i32.const 0x2)
  (i32.const 0x3)
  (i32.const 0x4)
  (i32.const 0x5)
)
(assert_return
  (invoke "widen" (i32.const 0x1) (i32.const 0x2))
  (i32.const 0x1)
  (i32.const 0x2)
  (i32.const 0x7)
  (i32.const 0x8)
  (i32.const 0x9)
)
(assert_return (invoke "narrow") (i32.const 0xffff_ffff) (i32.const 0xc))
