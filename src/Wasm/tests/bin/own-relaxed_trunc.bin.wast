(module definition binary
  "\00\61\73\6d\01\00\00\00\01\86\80\80\80\00\01\60"
  "\01\7b\01\7b\03\85\80\80\80\00\04\00\00\00\00\07"
  "\b3\80\80\80\00\04\07\66\33\32\78\34\5f\73\00\00"
  "\07\66\33\32\78\34\5f\75\00\01\0c\66\36\34\78\32"
  "\5f\73\5f\7a\65\72\6f\00\02\0c\66\36\34\78\32\5f"
  "\75\5f\7a\65\72\6f\00\03\0a\b1\80\80\80\00\04\87"
  "\80\80\80\00\00\20\00\fd\81\02\0b\87\80\80\80\00"
  "\00\20\00\fd\82\02\0b\87\80\80\80\00\00\20\00\fd"
  "\83\02\0b\87\80\80\80\00\00\20\00\fd\84\02\0b"
)
(module instance)
(assert_return
  (invoke "f32x4_s"
    (v128.const i32x4 0x3fc0_0000 0xbfc0_0000 0x4eff_ffff 0xcf00_0000)
  )
  (v128.const i32x4 0x1 0xffff_ffff 0x7fff_ff80 0x8000_0000)
)
(assert_return
  (invoke "f32x4_s"
    (v128.const i32x4 0x3f66_6666 0xbf66_6666 0x42c9_fae1 0xc0f0_0000)
  )
  (v128.const i32x4 0x0 0x0 0x64 0xffff_fff9)
)
(assert_return
  (invoke "f32x4_u"
    (v128.const i32x4 0x3ff3_3333 0x4f7f_ffff 0x3f00_0000 0x4780_0060)
  )
  (v128.const i32x4 0x1 0xffff_ff00 0x0 0x1_0000)
)
(assert_return
  (invoke "f64x2_s_zero"
    (v128.const i32x4 0xfff9_999a 0x41df_ffff 0x1c_cccd 0xc1e0_0000)
  )
  (v128.const i32x4 0x7fff_ffff 0x8000_0000 0x0 0x0)
)
(assert_return
  (invoke "f64x2_s_zero" (v128.const i32x4 0x0 0xbff8_0000 0x0 0x3fd0_0000))
  (v128.const i32x4 0xffff_ffff 0x0 0x0 0x0)
)
(assert_return
  (invoke "f64x2_u_zero"
    (v128.const i32x4 0xfffc_cccd 0x41ef_ffff 0x0 0x3ff8_0000)
  )
  (v128.const i32x4 0xffff_ffff 0x1 0x0 0x0)
)
(assert_return
  (invoke "f64x2_u_zero" (v128.const i32x4 0x0 0x3fe8_0000 0x0 0x41cd_cd65))
  (v128.const i32x4 0x0 0x3b9a_ca00 0x0 0x0)
)
