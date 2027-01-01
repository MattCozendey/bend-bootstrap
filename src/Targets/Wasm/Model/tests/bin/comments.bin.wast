(module definition binary "\00\61\73\6d\01\00\00\00")
(module instance)
(module definition binary "\00\61\73\6d\01\00\00\00")
(module instance)
(module definition binary "\00\61\73\6d\01\00\00\00")
(module instance)
(module definition binary "\00\61\73\6d\01\00\00\00")
(module instance)
(module definition binary
  "\00\61\73\6d\01\00\00\00\01\85\80\80\80\00\01\60"
  "\00\01\7f\03\84\80\80\80\00\03\00\00\00\07\90\80"
  "\80\80\00\03\02\66\31\00\00\02\66\32\00\01\02\66"
  "\33\00\02\0a\a5\80\80\80\00\03\87\80\80\80\00\00"
  "\41\01\41\02\0f\0b\87\80\80\80\00\00\41\01\41\02"
  "\0f\0b\87\80\80\80\00\00\41\01\41\02\0f\0b"
)
(module instance)
(assert_return (invoke "f1") (i32.const 0x2))
(assert_return (invoke "f2") (i32.const 0x2))
(assert_return (invoke "f3") (i32.const 0x2))
