(module definition binary
  "\00\61\73\6d\01\00\00\00\05\07\02\00\82\00\00\82"
  "\00"
)
(module instance)
(module definition binary
  "\00\61\73\6d\01\00\00\00\05\13\03\00\83\80\80\80"
  "\00\00\84\80\80\80\00\00\85\80\80\80\00"
)
(module instance)
(module definition binary
  "\00\61\73\6d\01\00\00\00\05\05\02\00\00\00\00\0b"
  "\06\01\00\41\00\0b\00"
)
(module instance)
(module definition binary
  "\00\61\73\6d\01\00\00\00\05\05\02\00\00\00\01\0b"
  "\07\01\02\01\41\00\0b\00"
)
(module instance)
(module definition binary
  "\00\61\73\6d\01\00\00\00\05\05\02\00\00\00\01\0b"
  "\0a\01\02\81\80\80\00\41\00\0b\00"
)
(module instance)
(assert_malformed
  (module binary
    "\00\61\73\6d\01\00\00\00\05\10\02\00\01\00\82\80"
    "\80\80\80\80\80\80\80\80\80\00"
  )
  "integer representation too long"
)
(assert_malformed
  (module binary "\00\61\73\6d\01\00\00\00\05\03\02\00\00")
  "unexpected end of section or function"
)
