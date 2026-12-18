  +RS0 : List<&2, U32> = [c, 0, 0, 0, 0, 0, 0]
  +cur0 = R.Regs.with(st, RS0)
  +sw0 = R.Regs.with(st, sv)
  +m0 = Lg.St.cells(st)
  +w = Hp.Fd(2n, m0, c)
  +bits = Hp.Fd(3n, m0, c)
  +fi = Hp.Cx.fi(x)
  +B = I.Cells.bytes(fi, Nat.add(3n, List.length(&2, U32, L)))
  +lwn = Mc.I.lab(Mc.N.wnil())
  +lwc = Mc.I.lab(Mc.N.wcon())
  +lun = Mc.I.lab(Mc.N.unit())
  +tu = {Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}
  +rest1 = Mc.M.do([Mc.M.set(1n, Mc.M.c(2))])
  +mk5 = Mc.M.make(5n, Mc.M.c(842), Mc.M.g(4n), Mc.M.c(lun))
  +mk4 = Mc.M.make(4n, Mc.M.c(842), Mc.M.pick(Mc.M.and(Mc.M.g(6n), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), Mc.M.g(5n))
  +IF8 = Mc.M.if(Mc.M.eq(Mc.M.g(5n), Mc.M.c(8)), Mc.M.set(4n, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.shr(Mc.M.g(6n), Mc.M.c(1)))),
    Mc.M.make(4n, Mc.M.c(Mc.M.h.word()), Mc.M.g(5n), Mc.M.shr(Mc.M.g(6n), Mc.M.c(1))))
  +IFk = Mc.M.if(Mc.M.eq(Mc.M.g(5n), Mc.M.c(0)), Mc.M.set(4n, Mc.M.c(Mc.I.wnil())), IF8)
  +Zst = Mc.M.do([Mc.M.set(3n, Mc.M.c(lwn)), Mc.M.set(4n, Mc.M.c(lun))])
  +Sst = Mc.M.do([Mc.M.set(3n, Mc.M.c(lwc)), Mc.M.set(5n, Mc.M.sub(Mc.M.g(5n), Mc.M.c(1))), IFk, mk5, mk4])
  +IFs = Mc.M.if(Mc.M.eq(Mc.M.g(5n), Mc.M.c(0)), Zst, Sst)
  +enr_cur0 = Equal.trans(Nat, Lg.St.nregs(cur0), List.length(&2, U32, RS0), 7n, up.wr_nregs(st, RS0), up.len_rs0(c))
  +hr2 = {(%Equal.sym(Nat, Lg.St.nregs(cur0), 7n, enr_cur0) : {Nat.is_lt(2n, _) == True{} : Bool}; {==}) : {Nat.is_lt(2n, Lg.St.nregs(cur0)) == True{} : Bool}}
  +S1 = Lg.St.set(cur0, 2n, 1)
  +enr_S1 = Equal.trans(Nat, Lg.St.nregs(S1), Lg.St.nregs(cur0), 7n, Lg.nregs.set(cur0, 2n, 1), enr_cur0)
  +hr5 = {(%Equal.sym(Nat, Lg.St.nregs(S1), 7n, enr_S1) : {Nat.is_lt(5n, _) == True{} : Bool}; {==}) : {Nat.is_lt(5n, Lg.St.nregs(S1)) == True{} : Bool}}
  +S2 = Lg.St.set(S1, 5n, w)
  +enr_S2 = Equal.trans(Nat, Lg.St.nregs(S2), Lg.St.nregs(S1), 7n, Lg.nregs.set(S1, 5n, w), enr_S1)
  +hr6 = {(%Equal.sym(Nat, Lg.St.nregs(S2), 7n, enr_S2) : {Nat.is_lt(6n, _) == True{} : Bool}; {==}) : {Nat.is_lt(6n, Lg.St.nregs(S2)) == True{} : Bool}}
  +S3 = Lg.St.set(S2, 6n, bits)
  +enr_S3 = Equal.trans(Nat, Lg.St.nregs(S3), Lg.St.nregs(S2), 7n, Lg.nregs.set(S2, 6n, bits), enr_S2)
  +hr3 = {(%Equal.sym(Nat, Lg.St.nregs(S3), 7n, enr_S3) : {Nat.is_lt(3n, _) == True{} : Bool}; {==}) : {Nat.is_lt(3n, Lg.St.nregs(S3)) == True{} : Bool}}
  +hreg0_cur0 = Equal.trans(Maybe<&2, U32>, Lg.Reg(cur0, 0n), List.get(&2, U32, Lg.St.regs(cur0), 0n), Some{c},
    up.reg_list_get(cur0, 0n),
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(cur0), 0n), List.get(&2, U32, RS0, 0n), Some{c},
      Equal.cong(List<&2, U32>, Maybe<&2, U32>, z => List.get(&2, U32, z, 0n), Lg.St.regs(cur0), RS0, up.with_regs_regs(st, RS0)), {==}))
  +hreg0_S1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S1, 0n), Lg.Reg(cur0, 0n), Some{c}, up.reg_set_ne(cur0, 2n, 1, 0n, hr2, {==}), hreg0_cur0)
  +hreg0_S2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S2, 0n), Lg.Reg(S1, 0n), Some{c}, up.reg_set_ne(S1, 5n, w, 0n, hr5, {==}), hreg0_S1)
  +hcell_cur0 = {(%Equal.sym(Bool, Lg.St.is_cell(cur0, c), Lg.St.is_cell(st, c), up.with_regs_is_cell(st, c, RS0)) : {_ == True{} : Bool}; hcell_st0) :
    {Lg.St.is_cell(cur0, c) == True{} : Bool}}
  +hcell_S1 = up.cell_after_set(cur0, 2n, 1, c, hcell_cur0)
  +hcell_S2 = up.cell_after_set(S1, 5n, w, c, hcell_S1)
  +ec1 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(S1), Lg.St.cells(cur0), m0, up.set_cells(cur0, 2n, 1), up.with_regs_cells(st, RS0))
  +ec2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(S2), Lg.St.cells(S1), m0, up.set_cells(S1, 5n, w), ec1)
  +he_f2 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(0n)), S1), Some{Hp.Fd(2n, Lg.St.cells(S1), c)}, Some{w},
    up.eval_field(True{}, 2n, Mc.M.g(0n), S1, c, hreg0_S1, hcell_S1),
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(2n, z, c)}, Lg.St.cells(S1), m0, ec1))
  +he_f3 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(3n, Mc.M.g(0n)), S2), Some{Hp.Fd(3n, Lg.St.cells(S2), c)}, Some{bits},
    up.eval_field(True{}, 3n, Mc.M.g(0n), S2, c, hreg0_S2, hcell_S2),
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(3n, z, c)}, Lg.St.cells(S2), m0, ec2))
  +hreg5_S3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S3, 5n), Lg.Reg(S2, 5n), Some{w}, up.reg_set_ne(S2, 6n, bits, 5n, hr6, {==}), up.reg_set_same(S1, 5n, w, hr5))
  +hreg6_S3 = up.reg_set_same(S2, 6n, bits, hr6)
  +hreg2_S3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S3, 2n), Lg.Reg(S2, 2n), Some{1}, up.reg_set_ne(S2, 6n, bits, 2n, hr6, {==}),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(S2, 2n), Lg.Reg(S1, 2n), Some{1}, up.reg_set_ne(S1, 5n, w, 2n, hr5, {==}), up.reg_set_same(cur0, 2n, 1, hr2)))
  +econd = up.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.g(5n), Mc.M.c(0), S3, w, 0, hreg5_S3, {==})
@@SPLIT@@
  up.tot_set_seq(funcs, True{}, 2n, Mc.M.c(1), Mc.M.do([Mc.M.set(5n, Mc.M.f(2n, Mc.M.g(0n))), Mc.M.set(6n, Mc.M.f(3n, Mc.M.g(0n))), IFs, Mc.M.set(1n, Mc.M.c(2))]), cur0, B, Qf, Lg.No, 1, {==}, hr2,
    up.tot_set_seq(funcs, True{}, 5n, Mc.M.f(2n, Mc.M.g(0n)), Mc.M.do([Mc.M.set(6n, Mc.M.f(3n, Mc.M.g(0n))), IFs, Mc.M.set(1n, Mc.M.c(2))]), S1, B, Qf, Lg.No, w, he_f2, hr5,
      up.tot_set_seq(funcs, True{}, 6n, Mc.M.f(3n, Mc.M.g(0n)), Mc.M.do([IFs, Mc.M.set(1n, Mc.M.c(2))]), S2, B, Qf, Lg.No, bits, he_f3, hr6,
        Lg.tot.seq.go(funcs, True{}, IFs, rest1, S3, B, Qf, Lg.No, tIF))))
