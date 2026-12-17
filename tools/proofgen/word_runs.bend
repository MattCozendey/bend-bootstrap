# the word arm on V.word(0, bits): two static labels
def up.tot_word_run0(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32,
  +hs: {Hp.H(x, R.Regs.with(st, sv), L, rs, fs, chs) == True{} : Bool},
  +hcell_st0: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hz: {U32.is_zero(Hp.Fd(2n, Lg.St.cells(st), c)) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, up.c_word(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(3n, List.length(&2, U32, L))),
    u => up.Qb(x, st, sv, L, rs, fs, chs, Hp.V.word(0n, Hp.Fd(3n, Lg.St.cells(st), c)), u), Lg.No):
@@PRE@@
  -Qf = {u => up.Qb(x, st, sv, L, rs, fs, chs, Hp.V.word(0n, bits), u) : Cr.Cir.State -> Type}
  -Qrest = {st2 => Lg.Tot.go(funcs, True{}, rest1, st2, B, Qf, Lg.No) : Cr.Cir.State -> Type}
  +hnzc = {(%Equal.sym(Bool, U32.is_eq(w, 0), True{}, hz) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==}) :
    {U32.is_zero(Bool.to_u32(U32.is_eq(w, 0))) == False{} : Bool}}
  +S4 = Lg.St.set(S3, 3n, lwn)
  +enr_S4 = Equal.trans(Nat, Lg.St.nregs(S4), Lg.St.nregs(S3), 7n, Lg.nregs.set(S3, 3n, lwn), enr_S3)
  +hr4 = {(%Equal.sym(Nat, Lg.St.nregs(S4), 7n, enr_S4) : {Nat.is_lt(4n, _) == True{} : Bool}; {==}) : {Nat.is_lt(4n, Lg.St.nregs(S4)) == True{} : Bool}}
  +S5 = Lg.St.set(S4, 4n, lun)
  +enr_S5 = Equal.trans(Nat, Lg.St.nregs(S5), Lg.St.nregs(S4), 7n, Lg.nregs.set(S4, 4n, lun), enr_S4)
  +hnregs5 = {(%Equal.sym(Nat, Lg.St.nregs(S5), 7n, enr_S5) : {Nat.is_eq(_, 7n) == True{} : Bool}; {==}) : {Nat.is_eq(Lg.St.nregs(S5), 7n) == True{} : Bool}}
  +hreg2_5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S5, 2n), Lg.Reg(S4, 2n), Some{1}, up.reg_set_ne(S4, 4n, lun, 2n, hr4, {==}),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(S4, 2n), Lg.Reg(S3, 2n), Some{1}, up.reg_set_ne(S3, 3n, lwn, 2n, hr3, {==}), hreg2_S3))
  +hreg3_5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S5, 3n), Lg.Reg(S4, 3n), Some{lwn}, up.reg_set_ne(S4, 4n, lun, 3n, hr4, {==}), up.reg_set_same(S3, 3n, lwn, hr3))
  +hreg4_5 = up.reg_set_same(S4, 4n, lun, hr4)
  +sw5 = R.Regs.with(S5, sv)
  +esw = @@SW:z@@
  +hs5b = up.h_state_eq(x, L, rs, fs, chs, sw0, sw5, Equal.sym(Cr.Cir.State, sw5, sw0, esw), hs)
  +hlab = up.fix_lab_unit(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(sw5), up.h_fixed(x, sw5, L, rs, fs, chs, hs5b))
  +hs5 = up.img_lab_root(x, sw5, L, rs, fs, chs, Mc.N.unit(), Pg.Program.name.unit(), hs5b, hlab)
@@LK:e5:z:2@@
  +hstat5 = {(%Equal.sym(Nat, R.Stat(S5), R.Stat(st), e5stat) : {Nat.is_le(_, R.Stat(st)) == True{} : Bool}; up.nat_le_refl(R.Stat(st))) :
    {Nat.is_le(R.Stat(S5), R.Stat(st)) == True{} : Bool}}
  +hagg5 = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(S5), m0, e5cells) : {Hp.Agree(L, m0, _) == True{} : Bool}; Hp.agree.refl(L, m0)) :
    {Hp.Agree(L, m0, Lg.St.cells(S5)) == True{} : Bool}}
  +himg5 = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(S5), m0, e5cells) : {I.ImgOK.agree(x, m0, _) == True{} : Bool}; RP.pr.imgok_agree_refl(x, m0)) :
    {I.ImgOK.agree(x, m0, Lg.St.cells(S5)) == True{} : Bool}}
  tail = up.tot_pair_tail(funcs, x, st, sv, L, rs, fs, chs, Mc.N.wnil(), Pg.Program.name.wnil(), tu, S5, lun, lwn, L,
    hs5, hreg2_5, hreg3_5, hreg4_5, hnregs5, up.nat_le_const_add(0n, 3n, List.length(&2, U32, L), {==}),
    up.hw_same_next(st, S5, fi, Nat.add(3n, List.length(&2, U32, L)), e5next), hstat5, hagg5, himg5, e5fixed, e5out, e5outn, {==},
    m => hf => up.fix_lab_wnil(U32.to_nat(Hp.Cx.im(x)), x, m, hf))
  tZ = up.tot_set_seq(funcs, True{}, 3n, Mc.M.c(lwn), Mc.M.do([Mc.M.set(4n, Mc.M.c(lun))]), S3, B, Qrest, Lg.No, lwn, {==}, hr3,
    up.tot_set_seq(funcs, True{}, 4n, Mc.M.c(lun), Cr.Cir.Stmt.nop{}, S4, B, Qrest, Lg.No, lun, {==}, hr4,
      up.tot_nop(funcs, True{}, S5, B, Qrest, Lg.No, tail)))
  tIF = up.tot_if_t(funcs, True{}, Mc.M.eq(Mc.M.g(5n), Mc.M.c(0)), Zst, Sst, S3, B, Qrest, Lg.No, Bool.to_u32(U32.is_eq(w, 0)), econd, hnzc, tZ)
@@END@@

# the word arm on V.word(1+n, bits): the kid word (static wnil, byte cache or a new cell), then the two pairs
def up.tot_word_runS(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32,
  +hs: {Hp.H(x, R.Regs.with(st, sv), L, rs, fs, chs) == True{} : Bool},
  +hcell_st0: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hok: {Hp.V.word.ok(Hp.Fd(2n, Lg.St.cells(st), c), Hp.Fd(3n, Lg.St.cells(st), c)) == True{} : Bool},
  +hnz: {U32.is_zero(Hp.Fd(2n, Lg.St.cells(st), c)) == False{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, up.c_word(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(3n, List.length(&2, U32, L))),
    u => up.Qb(x, st, sv, L, rs, fs, chs, Hp.V.word(1n+U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(st), c), 1)), Hp.Fd(3n, Lg.St.cells(st), c)), u), Lg.No):
@@PRE@@
  +pw = U32.sub(w, 1)
  +sh = U32.shrn(bits, 1n)
  +hokp = up.word_ok_step(w, bits, hok, hnz)
  -Qf = {u => up.Qb(x, st, sv, L, rs, fs, chs, Hp.V.word(1n+U32.to_nat(pw), bits), u) : Cr.Cir.State -> Type}
  -Qrest = {st2 => Lg.Tot.go(funcs, True{}, rest1, st2, B, Qf, Lg.No) : Cr.Cir.State -> Type}
  -Q6 = {s6 => Lg.Tot.go(funcs, True{}, Mc.M.do([mk5, mk4]), s6, B, Qrest, Lg.No) : Cr.Cir.State -> Type}
  +hzc = {(%Equal.sym(Bool, U32.is_eq(w, 0), False{}, hnz) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}) :
    {U32.is_zero(Bool.to_u32(U32.is_eq(w, 0))) == True{} : Bool}}
  +S4 = Lg.St.set(S3, 3n, lwc)
  +enr_S4 = Equal.trans(Nat, Lg.St.nregs(S4), Lg.St.nregs(S3), 7n, Lg.nregs.set(S3, 3n, lwc), enr_S3)
  +hr5b = {(%Equal.sym(Nat, Lg.St.nregs(S4), 7n, enr_S4) : {Nat.is_lt(5n, _) == True{} : Bool}; {==}) : {Nat.is_lt(5n, Lg.St.nregs(S4)) == True{} : Bool}}
  +hreg5_S4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S4, 5n), Lg.Reg(S3, 5n), Some{w}, up.reg_set_ne(S3, 3n, lwc, 5n, hr3, {==}), hreg5_S3)
  +esub = up.eval_op(True{}, Cr.Cir.Op.sub{}, Mc.M.g(5n), Mc.M.c(1), S4, w, 1, hreg5_S4, {==})
  +S5 = Lg.St.set(S4, 5n, pw)
  +enr_S5 = Equal.trans(Nat, Lg.St.nregs(S5), Lg.St.nregs(S4), 7n, Lg.nregs.set(S4, 5n, pw), enr_S4)
  +hr4 = {(%Equal.sym(Nat, Lg.St.nregs(S5), 7n, enr_S5) : {Nat.is_lt(4n, _) == True{} : Bool}; {==}) : {Nat.is_lt(4n, Lg.St.nregs(S5)) == True{} : Bool}}
  +hreg5_S5 = up.reg_set_same(S4, 5n, pw, hr5b)
  +hreg6_S5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S5, 6n), Lg.Reg(S4, 6n), Some{bits}, up.reg_set_ne(S4, 5n, pw, 6n, hr5b, {==}),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(S4, 6n), Lg.Reg(S3, 6n), Some{bits}, up.reg_set_ne(S3, 3n, lwc, 6n, hr3, {==}), hreg6_S3))
  +hreg2_S5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S5, 2n), Lg.Reg(S4, 2n), Some{1}, up.reg_set_ne(S4, 5n, pw, 2n, hr5b, {==}),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(S4, 2n), Lg.Reg(S3, 2n), Some{1}, up.reg_set_ne(S3, 3n, lwc, 2n, hr3, {==}), hreg2_S3))
  +hreg3_S5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S5, 3n), Lg.Reg(S4, 3n), Some{lwc}, up.reg_set_ne(S4, 5n, pw, 3n, hr5b, {==}), up.reg_set_same(S3, 3n, lwc, hr3))
  +econd0 = up.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(5n), Mc.M.c(0), S5, pw, 0, hreg5_S5, {==})
  +econd8 = up.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(5n), Mc.M.c(8), S5, pw, 8, hreg5_S5, {==})
  +esh : {Cr.Cir.eval.in(True{}, Mc.M.shr(Mc.M.g(6n), Mc.M.c(1)), S5) == Some{sh} : Maybe<&2, U32>} =
    up.eval_op(True{}, Cr.Cir.Op.shr_u{}, Mc.M.g(6n), Mc.M.c(1), S5, bits, 1, hreg6_S5, {==})
  +sw5 = R.Regs.with(S5, sv)
  +esw5 = @@SW:s@@
  +hs5 = up.h_state_eq(x, L, rs, fs, chs, sw0, sw5, Equal.sym(Cr.Cir.State, sw5, sw0, esw5), hs)
@@LK:e5:s:2@@
  +ci = U32.add(Mc.I.cache(), sh)
  +mkw = Mc.M.make(4n, Mc.M.c(Mc.M.h.word()), Mc.M.g(5n), Mc.M.shr(Mc.M.g(6n), Mc.M.c(1)))
  +set8 = Mc.M.set(4n, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.shr(Mc.M.g(6n), Mc.M.c(1))))
  tIFk = K.bool.case(U32.is_eq(pw, 0), Lg.Tot.go(funcs, True{}, IFk, S5, B, Q6, Lg.No),
    +ha => (
      +hnz0 = {(%Equal.sym(Bool, U32.is_eq(pw, 0), True{}, ha) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==}) :
        {U32.is_zero(Bool.to_u32(U32.is_eq(pw, 0))) == False{} : Bool}}
      +S6 = Lg.St.set(S5, 4n, Mc.I.wnil())
      +enr_S6 = Equal.trans(Nat, Lg.St.nregs(S6), Lg.St.nregs(S5), 7n, Lg.nregs.set(S5, 4n, Mc.I.wnil()), enr_S5)
      +sw6 = R.Regs.with(S6, sv)
      +esw6 = @@SW:a@@
      +hsb = up.h_state_eq(x, L, rs, fs, chs, sw0, sw6, Equal.sym(Cr.Cir.State, sw6, sw0, esw6), hs)
      +hZ = up.img_at_root_nv(x, sw6, L, rs, fs, chs, Mc.I.wnil(), Hp.V.word(0n, 0), hsb,
        up.fix_at_wnil(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(sw6), up.h_fixed(x, sw6, L, rs, fs, chs, hsb)), {==})
      +ezp = Equal.sym(Nat, U32.to_nat(pw), 0n, Equal.cong(U32, Nat, z => U32.to_nat(z), pw, 0, up.u32_eq_ok(pw, 0, ha)))
      +hs6 = {(%ezp : {Hp.H(x, sw6, L, Con{Hp.Rt{Mc.I.wnil(), 0n, Hp.V.word(_, sh)}, rs}, fs, chs) == True{} : Bool}; hZ) :
        {Hp.H(x, sw6, L, Con{Hp.Rt{Mc.I.wnil(), 0n, Hp.V.word(U32.to_nat(pw), sh)}, rs}, fs, chs) == True{} : Bool}}
      +hfva = up.fv_zero_of_no_var(U32.to_nat(Lg.St.next(sw6)), x, Lg.St.cells(sw6), Mc.I.wnil(), Hp.V.word(0n, 0),
        up.root_head_tm(x, sw6, L, Mc.I.wnil(), Hp.V.word(0n, 0), rs, fs, chs, hZ), {==})
      +hca = up.reg_set_same(S5, 4n, Mc.I.wnil(), hr4)
      +hreg2_6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S6, 2n), Lg.Reg(S5, 2n), Some{1}, up.reg_set_ne(S5, 4n, Mc.I.wnil(), 2n, hr4, {==}), hreg2_S5)
      +hreg3_6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S6, 3n), Lg.Reg(S5, 3n), Some{lwc}, up.reg_set_ne(S5, 4n, Mc.I.wnil(), 3n, hr4, {==}), hreg3_S5)
      +hreg6_6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S6, 6n), Lg.Reg(S5, 6n), Some{bits}, up.reg_set_ne(S5, 4n, Mc.I.wnil(), 6n, hr4, {==}), hreg6_S5)
@@LK:e6:a:6@@
      +hstat6 = {(%Equal.sym(Nat, R.Stat(S6), R.Stat(st), e6stat) : {Nat.is_le(_, R.Stat(st)) == True{} : Bool}; up.nat_le_refl(R.Stat(st))) :
        {Nat.is_le(R.Stat(S6), R.Stat(st)) == True{} : Bool}}
      +hagg6 = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(S6), m0, e6cells) : {Hp.Agree(L, m0, _) == True{} : Bool}; Hp.agree.refl(L, m0)) :
        {Hp.Agree(L, m0, Lg.St.cells(S6)) == True{} : Bool}}
      +himg6 = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(S6), m0, e6cells) : {I.ImgOK.agree(x, m0, _) == True{} : Bool}; RP.pr.imgok_agree_refl(x, m0)) :
        {I.ImgOK.agree(x, m0, Lg.St.cells(S6)) == True{} : Bool}}
      fin = up.word_finish(funcs, x, st, sv, L, rs, fs, chs, bits, pw, S6, L, Mc.I.wnil(), 0n, hs6, hca, hfva, hreg2_6, hreg3_6, hreg6_6, enr_S6,
        up.nat_le_const_add(2n, 3n, List.length(&2, U32, L), {==}), {==},
        up.hw_same_next(st, S6, fi, 0n, e6next), hstat6, hagg6, himg6, e6fixed, e6out, e6outn, ma => mb => h => h)
      up.tot_if_t(funcs, True{}, Mc.M.eq(Mc.M.g(5n), Mc.M.c(0)), Mc.M.set(4n, Mc.M.c(Mc.I.wnil())), IF8, S5, B, Q6, Lg.No,
        Bool.to_u32(U32.is_eq(pw, 0)), econd0, hnz0,
        up.tot_set(funcs, True{}, 4n, Mc.M.c(Mc.I.wnil()), S5, B, Q6, Lg.No, Mc.I.wnil(), {==}, hr4, fin))),
    +hna => (
      +hz0 = {(%Equal.sym(Bool, U32.is_eq(pw, 0), False{}, hna) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}) :
        {U32.is_zero(Bool.to_u32(U32.is_eq(pw, 0))) == True{} : Bool}}
      t8 = K.bool.case(U32.is_eq(pw, 8), Lg.Tot.go(funcs, True{}, IF8, S5, B, Q6, Lg.No),
        +hb8 => (
          +hnz8 = {(%Equal.sym(Bool, U32.is_eq(pw, 8), True{}, hb8) : {U32.is_zero(Bool.to_u32(_)) == False{} : Bool}; {==}) :
            {U32.is_zero(Bool.to_u32(U32.is_eq(pw, 8))) == False{} : Bool}}
          +e8 = up.u32_eq_ok(pw, 8, hb8)
          +ok8 = {(%e8 : {Hp.V.word.ok(_, sh) == True{} : Bool}; hokp) : {Hp.V.word.ok(8, sh) == True{} : Bool}}
          +hlt = up.word_ok_8_lt(sh, ok8)
          +eci = up.eval_op(True{}, Cr.Cir.Op.add{}, Mc.M.c(Mc.I.cache()), Mc.M.shr(Mc.M.g(6n), Mc.M.c(1)), S5, Mc.I.cache(), sh, {==}, esh)
          +S6 = Lg.St.set(S5, 4n, ci)
          +enr_S6 = Equal.trans(Nat, Lg.St.nregs(S6), Lg.St.nregs(S5), 7n, Lg.nregs.set(S5, 4n, ci), enr_S5)
          +sw6 = R.Regs.with(S6, sv)
          +esw6 = @@SW:b@@
          +hsb = up.h_state_eq(x, L, rs, fs, chs, sw0, sw6, Equal.sym(Cr.Cir.State, sw6, sw0, esw6), hs)
          +hC = up.img_cache_root(x, sw6, L, rs, fs, chs, sh, hsb, hlt)
          +e8n = Equal.sym(Nat, U32.to_nat(pw), 8n, Equal.cong(U32, Nat, z => U32.to_nat(z), pw, 8, e8))
          +hs6 = {(%e8n : {Hp.H(x, sw6, L, Con{Hp.Rt{ci, 0n, Hp.V.word(_, sh)}, rs}, fs, chs) == True{} : Bool}; hC) :
            {Hp.H(x, sw6, L, Con{Hp.Rt{ci, 0n, Hp.V.word(U32.to_nat(pw), sh)}, rs}, fs, chs) == True{} : Bool}}
          +hfva = up.fv_zero_of_no_var(U32.to_nat(Lg.St.next(sw6)), x, Lg.St.cells(sw6), ci, Hp.V.word(8n, sh),
            up.root_head_tm(x, sw6, L, ci, Hp.V.word(8n, sh), rs, fs, chs, hC), up.word_no_var(8n, sh))
          +hca = up.reg_set_same(S5, 4n, ci, hr4)
          +hreg2_6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S6, 2n), Lg.Reg(S5, 2n), Some{1}, up.reg_set_ne(S5, 4n, ci, 2n, hr4, {==}), hreg2_S5)
          +hreg3_6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S6, 3n), Lg.Reg(S5, 3n), Some{lwc}, up.reg_set_ne(S5, 4n, ci, 3n, hr4, {==}), hreg3_S5)
          +hreg6_6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S6, 6n), Lg.Reg(S5, 6n), Some{bits}, up.reg_set_ne(S5, 4n, ci, 6n, hr4, {==}), hreg6_S5)
@@LK:e6:b:10@@
          +hstat6 = {(%Equal.sym(Nat, R.Stat(S6), R.Stat(st), e6stat) : {Nat.is_le(_, R.Stat(st)) == True{} : Bool}; up.nat_le_refl(R.Stat(st))) :
            {Nat.is_le(R.Stat(S6), R.Stat(st)) == True{} : Bool}}
          +hagg6 = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(S6), m0, e6cells) : {Hp.Agree(L, m0, _) == True{} : Bool}; Hp.agree.refl(L, m0)) :
            {Hp.Agree(L, m0, Lg.St.cells(S6)) == True{} : Bool}}
          +himg6 = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(S6), m0, e6cells) : {I.ImgOK.agree(x, m0, _) == True{} : Bool}; RP.pr.imgok_agree_refl(x, m0)) :
            {I.ImgOK.agree(x, m0, Lg.St.cells(S6)) == True{} : Bool}}
          fin = up.word_finish(funcs, x, st, sv, L, rs, fs, chs, bits, pw, S6, L, ci, 0n, hs6, hca, hfva, hreg2_6, hreg3_6, hreg6_6, enr_S6,
            up.nat_le_const_add(2n, 3n, List.length(&2, U32, L), {==}), {==},
            up.hw_same_next(st, S6, fi, 0n, e6next), hstat6, hagg6, himg6, e6fixed, e6out, e6outn, ma => mb => h => h)
          up.tot_if_t(funcs, True{}, Mc.M.eq(Mc.M.g(5n), Mc.M.c(8)), set8, mkw, S5, B, Q6, Lg.No,
            Bool.to_u32(U32.is_eq(pw, 8)), econd8, hnz8,
            up.tot_set(funcs, True{}, 4n, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.shr(Mc.M.g(6n), Mc.M.c(1))), S5, B, Q6, Lg.No, ci, eci, hr4, fin))),
        +hnb => (
          +hz8 = {(%Equal.sym(Bool, U32.is_eq(pw, 8), False{}, hnb) : {U32.is_zero(Bool.to_u32(_)) == True{} : Bool}; {==}) :
            {U32.is_zero(Bool.to_u32(U32.is_eq(pw, 8))) == True{} : Bool}}
          +hdx5 = up.hdx_of(x, S5, sv, L, rs, fs, chs, hs5)
          +hble6 = up.bytes_le(fi, 1n+List.length(&2, U32, L), Nat.add(3n, List.length(&2, U32, L)), up.nat_le_const_add(1n, 3n, List.length(&2, U32, L), {==}))
          tmk = up.tot_make_word_in(funcs, x, S5, sv, L, rs, fs, chs, 4n, Mc.M.g(5n), Mc.M.shr(Mc.M.g(6n), Mc.M.c(1)), pw, sh,
            hs5, hr4, hdx5, hreg5_S5, esh, hokp, B, hble6, Q6,
            +st6 => +hs6 => +hag6 => +himg6 => +hstat6 => +hhw6 => +hfx6 => +hout6 => +houtn6 => +hnr6 => +est6 => (
              +a6 = R.Alloc.cell(S5)
              +L6 = {Con{a6, L} : List<&2, U32>}
              +cell6 = {Cr.Cir.Cell{Mc.M.h.word(), 1, pw, sh} : Cr.Cir.Cell}
              +sw6 = R.Regs.with(st6, sv)
              +hca : {Lg.Reg(st6, 4n) == Some{a6} : Maybe<&2, U32>} =
                (%Equal.sym(Cr.Cir.State, st6, R.Make.st(S5, 4n, cell6), est6) : {Lg.Reg(_, 4n) == Some{a6} : Maybe<&2, U32>};
                  up.reg_make_same(S5, 4n, cell6, hr4))
              +hfva : {Hp.Fv(Lg.St.cells(sw6), a6) == 0 : U32} =
                (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(sw6), Lg.St.cells(st6), up.with_regs_cells(st6, sv)) : {Hp.Fv(_, a6) == 0 : U32};
                  %Equal.sym(Cr.Cir.State, st6, R.Make.st(S5, 4n, cell6), est6) : {Hp.Fv(Lg.St.cells(_), a6) == 0 : U32}
                  %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(S5, 4n, cell6)), a6), cell6, up.make_st_cell(S5, 4n, cell6)) :
                    {Hs.Hd.fv(Cr.Cir.Cell.get(0n, _)) == 0 : U32}
                  {==})
              +hreg2_6 : {Lg.Reg(st6, 2n) == Some{1} : Maybe<&2, U32>} =
                (%Equal.sym(Cr.Cir.State, st6, R.Make.st(S5, 4n, cell6), est6) : {Lg.Reg(_, 2n) == Some{1} : Maybe<&2, U32>};
                  Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(S5, 4n, cell6), 2n), Lg.Reg(S5, 2n), Some{1}, up.reg_make_ne(S5, 4n, cell6, 2n, hr4, {==}), hreg2_S5))
              +hreg3_6 : {Lg.Reg(st6, 3n) == Some{lwc} : Maybe<&2, U32>} =
                (%Equal.sym(Cr.Cir.State, st6, R.Make.st(S5, 4n, cell6), est6) : {Lg.Reg(_, 3n) == Some{lwc} : Maybe<&2, U32>};
                  Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(S5, 4n, cell6), 3n), Lg.Reg(S5, 3n), Some{lwc}, up.reg_make_ne(S5, 4n, cell6, 3n, hr4, {==}), hreg3_S5))
              +hreg6_6 : {Lg.Reg(st6, 6n) == Some{bits} : Maybe<&2, U32>} =
                (%Equal.sym(Cr.Cir.State, st6, R.Make.st(S5, 4n, cell6), est6) : {Lg.Reg(_, 6n) == Some{bits} : Maybe<&2, U32>};
                  Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(S5, 4n, cell6), 6n), Lg.Reg(S5, 6n), Some{bits}, up.reg_make_ne(S5, 4n, cell6, 6n, hr4, {==}), hreg6_S5))
              +enr6 = Equal.trans(Nat, Lg.St.nregs(st6), Lg.St.nregs(S5), 7n, hnr6, enr_S5)
              +hhw6p : {R.Hw(st, st6, fi, 1n+List.length(&2, U32, L)) == True{} : Bool} =
                (%e5next : {Nat.is_le(U32.to_nat(Lg.St.next(st6)), Nat.max(U32.to_nat(_), Nat.add(U32.to_nat(fi), 1n+List.length(&2, U32, L)))) == True{} : Bool}; hhw6)
              +hstat6p : {Nat.is_le(R.Stat(st6), R.Stat(st)) == True{} : Bool} = (%e5stat : {Nat.is_le(R.Stat(st6), _) == True{} : Bool}; hstat6)
              +hagg6p : {Hp.Agree(L, m0, Lg.St.cells(st6)) == True{} : Bool} = (%e5cells : {Hp.Agree(L, _, Lg.St.cells(st6)) == True{} : Bool}; hag6)
              +himg6p : {I.ImgOK.agree(x, m0, Lg.St.cells(st6)) == True{} : Bool} = (%e5cells : {I.ImgOK.agree(x, _, Lg.St.cells(st6)) == True{} : Bool}; himg6)
              up.word_finish(funcs, x, st, sv, L, rs, fs, chs, bits, pw, st6, L6, a6, 1n+List.length(&2, U32, L), hs6, hca, hfva, hreg2_6, hreg3_6, hreg6_6, enr6,
                up.nat_le_const_add(3n, 3n, List.length(&2, U32, L), {==}), up.nat_le_const_add(1n, 3n, List.length(&2, U32, L), {==}),
                hhw6p, hstat6p, hagg6p, himg6p,
                Equal.trans(Lg.St.Fixed, Lg.St.fixed(st6), Lg.St.fixed(S5), Lg.St.fixed(st), hfx6, e5fixed),
                Equal.trans(List<&2, Word(8n)>, Lg.St.out(st6), Lg.St.out(S5), Lg.St.out(st), hout6, e5out),
                Equal.trans(U32, Lg.St.outn(st6), Lg.St.outn(S5), Lg.St.outn(st), houtn6, e5outn),
                ma => mb => h => K.bool.and_r(Hp.V.same(ma, mb, a6), Hp.Agree(L, ma, mb), h))))
          up.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.g(5n), Mc.M.c(8)), set8, mkw, S5, B, Q6, Lg.No,
            Bool.to_u32(U32.is_eq(pw, 8)), econd8, hz8, tmk)))
      up.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.g(5n), Mc.M.c(0)), Mc.M.set(4n, Mc.M.c(Mc.I.wnil())), IF8, S5, B, Q6, Lg.No,
        Bool.to_u32(U32.is_eq(pw, 0)), econd0, hz0, t8)))
  tS = up.tot_set_seq(funcs, True{}, 3n, Mc.M.c(lwc), Mc.M.do([Mc.M.set(5n, Mc.M.sub(Mc.M.g(5n), Mc.M.c(1))), IFk, mk5, mk4]), S3, B, Qrest, Lg.No, lwc, {==}, hr3,
    up.tot_set_seq(funcs, True{}, 5n, Mc.M.sub(Mc.M.g(5n), Mc.M.c(1)), Mc.M.do([IFk, mk5, mk4]), S4, B, Qrest, Lg.No, pw, esub, hr5b,
      Lg.tot.seq.go(funcs, True{}, IFk, Mc.M.do([mk5, mk4]), S5, B, Qrest, Lg.No, tIFk)))
  tIF = up.tot_if_f(funcs, True{}, Mc.M.eq(Mc.M.g(5n), Mc.M.c(0)), Zst, Sst, S3, B, Qrest, Lg.No, Bool.to_u32(U32.is_eq(w, 0)), econd, hzc, tS)
@@END@@

# the word arm (tag 19): a compact value read as the pair Tup{p, a, b}
def up.tot_word_case(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32,
  +p: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +hs: {Hp.H(x, R.Regs.with(st, sv), L, rs, fs, chs) == True{} : Bool},
  +hn: {Hp.V.Held(x, R.Regs.with(st, sv), L, c, 0n, Bk.Term.Tup{p, a, b}) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(R.Regs.with(st, sv))), Lg.St.cells(R.Regs.with(st, sv)), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(R.Regs.with(st, sv))), Lg.St.cells(R.Regs.with(st, sv)), c), x, R.Regs.with(st, sv), L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), c) == 19 : U32}) ->
  Lg.Tot.go(funcs, True{}, up.c_word(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost_fst(a), List.length(&2, U32, L))),
    u => up.Qb(x, st, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, u), Lg.No):
  +sw0 = R.Regs.with(st, sv)
  +m0 = Lg.St.cells(st)
  +w = Hp.Fd(2n, m0, c)
  +bits = Hp.Fd(3n, m0, c)
  +t = {Bk.Term.Tup{p, a, b} : Bk.Term}
  -G = Lg.Tot.go(funcs, True{}, up.c_word(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost_fst(a), List.length(&2, U32, L))),
    u => up.Qb(x, st, sv, L, rs, fs, chs, t, u), Lg.No)
  +ecs = up.with_regs_cells(st, sv)
  +htg_sw0 = Equal.trans(U32, Hp.Tg(Lg.St.cells(sw0), c), Hp.Tg(m0, c), 19,
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Tg(z, c), Lg.St.cells(sw0), m0, ecs), htg)
  +h12_0 = K.bool.and_l(Hp.V.Held(x, sw0, L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(sw0)), Lg.St.cells(sw0), c, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw0)), Lg.St.cells(sw0), c), x, sw0, L), hn)
  +hHeld_0 = K.bool.and_l(Hp.V.Held(x, sw0, L, c, 0n, t), Hp.V.rc(U32.to_nat(Lg.St.next(sw0)), Lg.St.cells(sw0), c, 0n), h12_0)
  +hin_c0 = K.bool.and_l(Hp.V.in(x, sw0, L, c), Hp.V.is(Hp.V.at(x, sw0, c, 0n), t), hHeld_0)
  +his = K.bool.and_r(Hp.V.in(x, sw0, L, c), Hp.V.is(Hp.V.at(x, sw0, c, 0n), t), hHeld_0)
  +hroom0 = up.h_room(x, sw0, L, rs, fs, chs, hs)
  +hcell_sw0 = RP.pr.in_is_cell(x, sw0, L, c, hroom0, hin_c0)
  +hcell_st0 = {(%up.with_regs_is_cell(st, c, sv) : {_ == True{} : Bool}; hcell_sw0) : {Lg.St.is_cell(st, c) == True{} : Bool}}
  +etm = up.v_is_some(Hp.V.at(x, sw0, c, 0n), t, his)
  SP.sp.p_elim({Hp.V.word.ok(Hp.Fd(2n, Lg.St.cells(sw0), c), Hp.Fd(3n, Lg.St.cells(sw0), c)) == True{} : Bool},
    {t == Hp.V.word(U32.to_nat(Hp.Fd(2n, Lg.St.cells(sw0), c)), Hp.Fd(3n, Lg.St.cells(sw0), c)) : Bk.Term}, G,
    Hp.view.word(U32.to_nat(Lg.St.next(sw0)), x, Lg.St.cells(sw0), c, 0n, t, etm, htg_sw0), +hok0 => +ev0 => (
  +hok = {(%ecs : {Hp.V.word.ok(Hp.Fd(2n, _, c), Hp.Fd(3n, _, c)) == True{} : Bool}; hok0) : {Hp.V.word.ok(w, bits) == True{} : Bool}}
  +ev = Equal.trans(Bk.Term, t, Hp.V.word(U32.to_nat(Hp.Fd(2n, Lg.St.cells(sw0), c)), Hp.Fd(3n, Lg.St.cells(sw0), c)), Hp.V.word(U32.to_nat(w), bits), ev0,
    Equal.cong(Cr.Cir.Cells, Bk.Term, z => Hp.V.word(U32.to_nat(Hp.Fd(2n, z, c)), Hp.Fd(3n, z, c)), Lg.St.cells(sw0), m0, ecs))
  K.bool.case(U32.is_zero(w), G,
    +hz => (
      +e0 = Equal.cong(U32, Nat, z => U32.to_nat(z), w, 0, up.u32_eq_ok(w, 0, hz))
      +evz = Equal.trans(Bk.Term, t, Hp.V.word(U32.to_nat(w), bits), Hp.V.word(0n, bits), ev, Equal.cong(Nat, Bk.Term, z => Hp.V.word(z, bits), U32.to_nat(w), 0n, e0))
      %Equal.sym(Bk.Term, t, Hp.V.word(0n, bits), evz) :
        Lg.Tot.go(funcs, True{}, up.c_word(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]),
          I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost(_), List.length(&2, U32, L))),
          u => up.Qb(x, st, sv, L, rs, fs, chs, _, u), Lg.No)
      up.tot_word_run0(funcs, x, st, sv, L, rs, fs, chs, c, hs, hcell_st0, hz)),
    +hnz => (
      +es = Equal.sym(Nat, 1n+U32.to_nat(U32.sub(w, 1)), U32.to_nat(w), up.u32_sub1_nat(w, hnz))
      +evs = Equal.trans(Bk.Term, t, Hp.V.word(U32.to_nat(w), bits), Hp.V.word(1n+U32.to_nat(U32.sub(w, 1)), bits), ev,
        Equal.cong(Nat, Bk.Term, z => Hp.V.word(z, bits), U32.to_nat(w), 1n+U32.to_nat(U32.sub(w, 1)), es))
      %Equal.sym(Bk.Term, t, Hp.V.word(1n+U32.to_nat(U32.sub(w, 1)), bits), evs) :
        Lg.Tot.go(funcs, True{}, up.c_word(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]),
          I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost(_), List.length(&2, U32, L))),
          u => up.Qb(x, st, sv, L, rs, fs, chs, _, u), Lg.No)
      up.tot_word_runS(funcs, x, st, sv, L, rs, fs, chs, c, hs, hcell_st0, hok, hnz))))

