(module definition binary
  "\00\61\73\6d\01\00\00\00\01\99\80\80\80\00\04\60"
  "\02\7e\7e\01\7e\60\01\7e\01\7e\60\03\7f\7e\7e\01"
  "\7e\60\02\7f\7e\01\7e\03\8b\80\80\80\00\0a\00\00"
  "\01\01\01\00\02\03\01\01\04\85\80\80\80\00\01\70"
  "\01\05\05\07\b2\80\80\80\00\07\04\65\76\65\6e\00"
  "\03\03\6f\64\64\00\04\03\72\65\76\00\05\05\77\6f"
  "\72\64\73\00\06\04\77\6f\72\64\00\07\04\6c\61\73"
  "\74\00\08\05\61\66\74\65\72\00\09\09\95\80\80\80"
  "\00\01\04\41\00\0b\05\d2\00\0b\d2\01\0b\d2\02\0b"
  "\d2\03\0b\d2\04\0b\0a\a6\81\80\80\00\0a\87\80\80"
  "\80\00\00\20\00\20\01\7d\0b\88\80\80\80\00\00\20"
  "\01\20\00\12\00\0b\87\80\80\80\00\00\20\00\42\01"
  "\88\0b\92\80\80\80\00\00\20\00\50\04\40\42\01\0f"
  "\0b\20\00\42\01\7d\12\04\0b\95\80\80\80\00\00\20"
  "\00\50\04\40\42\00\0f\0b\20\00\42\01\7d\41\03\13"
  "\01\00\0b\88\80\80\80\00\00\20\00\20\01\12\01\0b"
  "\8b\80\80\80\00\00\20\01\20\02\20\00\13\00\00\0b"
  "\89\80\80\80\00\00\20\01\20\00\13\01\00\0b\8e\80"
  "\80\80\00\00\42\07\42\08\02\40\20\00\12\02\0b\00"
  "\0b\8c\80\80\80\00\00\20\00\42\e4\00\10\01\42\01"
  "\7c\0b"
)
(module instance)
(assert_return
  (invoke "rev" (i64.const 0xa) (i64.const 0x3))
  (i64.const 0xffff_ffff_ffff_fff9)
)
(assert_return (invoke "last" (i64.const 0x9)) (i64.const 0x4))
(assert_return (invoke "after" (i64.const 0x1e)) (i64.const 0x47))
(assert_return
  (invoke "words" (i32.const 0x0) (i64.const 0xa) (i64.const 0x3))
  (i64.const 0x7)
)
(assert_return
  (invoke "words" (i32.const 0x1) (i64.const 0xa) (i64.const 0x3))
  (i64.const 0xffff_ffff_ffff_fff9)
)
(assert_return (invoke "word" (i32.const 0x2) (i64.const 0x9)) (i64.const 0x4))
(assert_return (invoke "even" (i64.const 0x0)) (i64.const 0x1))
(assert_return (invoke "odd" (i64.const 0x0)) (i64.const 0x0))
(assert_return (invoke "even" (i64.const 0xc8)) (i64.const 0x1))
(assert_return (invoke "odd" (i64.const 0xc8)) (i64.const 0x0))
(assert_return (invoke "word" (i32.const 0x4) (i64.const 0xc9)) (i64.const 0x1))
(assert_trap
  (invoke "word" (i32.const 0x5) (i64.const 0x1))
  "undefined element"
)
(assert_trap
  (invoke "word" (i32.const 0xffff_ffff) (i64.const 0x1))
  "undefined element"
)
(assert_trap
  (invoke "word" (i32.const 0x0) (i64.const 0x1))
  "indirect call type mismatch"
)
(assert_trap
  (invoke "words" (i32.const 0x3) (i64.const 0x1) (i64.const 0x2))
  "indirect call type mismatch"
)
(assert_invalid
  (module binary
    "\00\61\73\6d\01\00\00\00\01\89\80\80\80\00\02\60"
    "\00\01\7f\60\00\01\7e\03\83\80\80\80\00\02\00\01"
    "\0a\93\80\80\80\00\02\84\80\80\80\00\00\41\01\0b"
    "\84\80\80\80\00\00\12\00\0b"
  )
  "type mismatch"
)
(assert_invalid
  (module binary
    "\00\61\73\6d\01\00\00\00\01\88\80\80\80\00\02\60"
    "\01\7e\00\60\00\00\03\83\80\80\80\00\02\00\01\0a"
    "\93\80\80\80\00\02\82\80\80\80\00\00\0b\86\80\80"
    "\80\00\00\41\01\12\00\0b"
  )
  "type mismatch"
)
