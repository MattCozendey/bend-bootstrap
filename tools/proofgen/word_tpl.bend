def up.wand_zero(n: Nat, w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p), up.wand_zero(p, t))
        case WCon{True{}, t}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p), up.wand_zero(p, t))

def up.u32_and1_bit.go(b: Bool, +t: Word(31n)) ->
  {U32.and(U32{WCon{b, t}}, 1) == Bool.to_u32(U32.is_ne(U32.and(U32{WCon{b, t}}, 1), 0)) : U32}:
  match b:
    case False{}:
      +ew = Equal.cong(Word(31n), U32, z => U32{WCon{False{}, z}}, Word.and(31n, t, Word.zero(31n)), Word.zero(31n), up.wand_zero(31n, t))
      %Equal.sym(U32, U32.and(U32{WCon{False{}, t}}, 1), 0, ew) : {_ == Bool.to_u32(U32.is_ne(_, 0)) : U32}
      {==}
    case True{}:
      +ew = Equal.cong(Word(31n), U32, z => U32{WCon{True{}, z}}, Word.and(31n, t, Word.zero(31n)), Word.zero(31n), up.wand_zero(31n, t))
      %Equal.sym(U32, U32.and(U32{WCon{True{}, t}}, 1), 1, ew) : {_ == Bool.to_u32(U32.is_ne(_, 0)) : U32}
      {==}

def up.u32_and1_bit(v: U32) -> {U32.and(v, 1) == Bool.to_u32(U32.is_ne(U32.and(v, 1), 0)) : U32}:
  match v:
    case U32{wv}:
      match wv:
        case WCon{b, t}:
          up.u32_and1_bit.go(b, t)

def up.word_no_var(+n: Nat, +v: U32) -> {up.no_var(Hp.V.word(n, v)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      K.bool.case(U32.is_ne(U32.and(v, 1), 0),
        {up.no_var(Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0))) && (up.no_var(Hp.V.word(p, U32.shrn(v, 1n))) && True{}) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_ne(U32.and(v, 1), 0), True{}, ht) :
            {up.no_var(Pg.Program.bit(_)) && (up.no_var(Hp.V.word(p, U32.shrn(v, 1n))) && True{}) == True{} : Bool}
          K.bool.and_i(up.no_var(Hp.V.word(p, U32.shrn(v, 1n))), True{}, up.word_no_var(p, U32.shrn(v, 1n)), {==})),
        hf => (
          %Equal.sym(Bool, U32.is_ne(U32.and(v, 1), 0), False{}, hf) :
            {up.no_var(Pg.Program.bit(_)) && (up.no_var(Hp.V.word(p, U32.shrn(v, 1n))) && True{}) == True{} : Bool}
          K.bool.and_i(up.no_var(Hp.V.word(p, U32.shrn(v, 1n))), True{}, up.word_no_var(p, U32.shrn(v, 1n)), {==})))

def up.bit_no_var(b: Bool) -> {up.no_var(Pg.Program.bit(b)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the static cell of a bit as a root
def up.bit_root(+x: Hp.Cx, +sw: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, b: Bool,
  +hs: {Hp.H(x, sw, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, sw, L, Con{Hp.Rt{Bool.pick(U32, b, Mc.I.true(), Mc.I.false()), 0n, Pg.Program.bit(b)}, rs}, fs, chs) == True{} : Bool}:
  match b:
    case True{}:
      up.img_at_root_nv(x, sw, L, rs, fs, chs, Mc.I.true(), Pg.Program.bit(True{}), hs,
        up.fix_at_true(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(sw), up.h_fixed(x, sw, L, rs, fs, chs, hs)), {==})
    case False{}:
      up.img_at_root_nv(x, sw, L, rs, fs, chs, Mc.I.false(), Pg.Program.bit(False{}), hs,
        up.fix_at_false(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(sw), up.h_fixed(x, sw, L, rs, fs, chs, hs)), {==})

def up.bit_fv(+x: Hp.Cx, +sw: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +b: Bool,
  +hB: {Hp.H(x, sw, L, Con{Hp.Rt{Bool.pick(U32, b, Mc.I.true(), Mc.I.false()), 0n, Pg.Program.bit(b)}, rs}, fs, chs) == True{} : Bool}) ->
  {Hp.Fv(Lg.St.cells(sw), Bool.pick(U32, b, Mc.I.true(), Mc.I.false())) == 0 : U32}:
  up.fv_zero_of_no_var(U32.to_nat(Lg.St.next(sw)), x, Lg.St.cells(sw), Bool.pick(U32, b, Mc.I.true(), Mc.I.false()), Pg.Program.bit(b),
    up.root_head_tm(x, sw, L, Bool.pick(U32, b, Mc.I.true(), Mc.I.false()), Pg.Program.bit(b), rs, fs, chs, hB), up.bit_no_var(b))

# the wcon arm's end: pair (kid, ()) in register 5, pair (bit, reg 5) in register 4, then the tail
def up.word_finish(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +bits: U32, +pw: U32, +s6: Cr.Cir.State, +L6: List<&2, U32>, +ca: U32, +n6: Nat,
  +hs6: {Hp.H(x, R.Regs.with(s6, sv), L6, Con{Hp.Rt{ca, 0n, Hp.V.word(U32.to_nat(pw), U32.shrn(bits, 1n))}, rs}, fs, chs) == True{} : Bool},
  +hca: {Lg.Reg(s6, 4n) == Some{ca} : Maybe<&2, U32>},
  +hfva: {Hp.Fv(Lg.St.cells(R.Regs.with(s6, sv)), ca) == 0 : U32},
  +hreg2_6: {Lg.Reg(s6, 2n) == Some{1} : Maybe<&2, U32>},
  +hreg3_6: {Lg.Reg(s6, 3n) == Some{Mc.I.lab(Mc.N.wcon())} : Maybe<&2, U32>},
  +hreg6_6: {Lg.Reg(s6, 6n) == Some{bits} : Maybe<&2, U32>},
  +enr6: {Lg.St.nregs(s6) == 7n : Nat},
  +hlen6: {Nat.is_le(2n+List.length(&2, U32, L6), Nat.add(3n, List.length(&2, U32, L))) == True{} : Bool},
  +hn6: {Nat.is_le(n6, Nat.add(3n, List.length(&2, U32, L))) == True{} : Bool},
  +hhw6: {R.Hw(st, s6, Hp.Cx.fi(x), n6) == True{} : Bool},
  +hstat6: {Nat.is_le(R.Stat(s6), R.Stat(st)) == True{} : Bool},
  +hagg6: {Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(s6)) == True{} : Bool},
  +himg6: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s6)) == True{} : Bool},
  +hfx6: {Lg.St.fixed(s6) == Lg.St.fixed(st) : Lg.St.Fixed},
  +hout6: {Lg.St.out(s6) == Lg.St.out(st) : List<&2, Word(8n)>},
  +houtn6: {Lg.St.outn(s6) == Lg.St.outn(st) : U32},
  hagr: @+ma: Cr.Cir.Cells -> @+mb: Cr.Cir.Cells -> @+h: {Hp.Agree(L6, ma, mb) == True{} : Bool} -> {Hp.Agree(L, ma, mb) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.make(5n, Mc.M.c(842), Mc.M.g(4n), Mc.M.c(Mc.I.lab(Mc.N.unit()))),
      Mc.M.make(4n, Mc.M.c(842), Mc.M.pick(Mc.M.and(Mc.M.g(6n), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), Mc.M.g(5n))]), s6,
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(3n, List.length(&2, U32, L))),
    st2 => Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.set(1n, Mc.M.c(2))]), st2, I.Cells.bytes(Hp.Cx.fi(x), Nat.add(3n, List.length(&2, U32, L))),
      u => up.Qb(x, st, sv, L, rs, fs, chs, Hp.V.word(1n+U32.to_nat(pw), bits), u), Lg.No), Lg.No):
  +fi = Hp.Cx.fi(x)
  +B = I.Cells.bytes(fi, Nat.add(3n, List.length(&2, U32, L)))
  -Qf = {u => up.Qb(x, st, sv, L, rs, fs, chs, Hp.V.word(1n+U32.to_nat(pw), bits), u) : Cr.Cir.State -> Type}
  -Qrest = {st2 => Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.set(1n, Mc.M.c(2))]), st2, B, Qf, Lg.No) : Cr.Cir.State -> Type}
  +lun = Mc.I.lab(Mc.N.unit())
  +lwc = Mc.I.lab(Mc.N.wcon())
  +tu = {Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}
  +sh = U32.shrn(bits, 1n)
  +tw = Hp.V.word(U32.to_nat(pw), sh)
  +P1 = {Bk.Term.Tup{Bk.Quan.Q1{}, tw, tu} : Bk.Term}
  +bb = U32.is_ne(U32.and(bits, 1), 0)
  +tb = Pg.Program.bit(bb)
  +bc = Bool.pick(U32, bb, Mc.I.true(), Mc.I.false())
  +sw6 = R.Regs.with(s6, sv)
  +mk5 = Mc.M.make(5n, Mc.M.c(842), Mc.M.g(4n), Mc.M.c(lun))
  +pk = Mc.M.pick(Mc.M.and(Mc.M.g(6n), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()))
  +mk4 = Mc.M.make(4n, Mc.M.c(842), pk, Mc.M.g(5n))
  +hr5 = {(%Equal.sym(Nat, Lg.St.nregs(s6), 7n, enr6) : {Nat.is_lt(5n, _) == True{} : Bool}; {==}) : {Nat.is_lt(5n, Lg.St.nregs(s6)) == True{} : Bool}}
  +hdx6 = up.hdx_of(x, s6, sv, L6, Con{Hp.Rt{ca, 0n, tw}, rs}, fs, chs, hs6)
  +hU = up.img_lab_root(x, sw6, L6, Con{Hp.Rt{ca, 0n, tw}, rs}, fs, chs, Mc.N.unit(), Pg.Program.name.unit(), hs6,
    up.fix_lab_unit(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(sw6), up.h_fixed(x, sw6, L6, Con{Hp.Rt{ca, 0n, tw}, rs}, fs, chs, hs6)))
  +hs6p = Hp.h.rts_swap(x, sw6, L6, [], Hp.Rt{lun, 0n, tu}, Hp.Rt{ca, 0n, tw}, rs, fs, chs, hU)
  +htm_u = up.root_head_tm(x, sw6, L6, lun, tu, Con{Hp.Rt{ca, 0n, tw}, rs}, fs, chs, hU)
  +hfvb = up.fv_zero_lab(x, Lg.St.cells(sw6), lun, U32.to_nat(Lg.St.next(sw6)), Pg.Program.name.unit(), htm_u)
  +hle5 = up.nat_le_trans(1n+List.length(&2, U32, L6), 2n+List.length(&2, U32, L6), Nat.add(3n, List.length(&2, U32, L)),
    up.nat_le_const_add(1n, 2n, List.length(&2, U32, L6), {==}), hlen6)
  +hble5 = up.bytes_le(fi, 1n+List.length(&2, U32, L6), Nat.add(3n, List.length(&2, U32, L)), hle5)
  tmake5 = up.tot_make_pair_in(funcs, x, s6, sv, L6, rs, fs, chs, 5n, Mc.M.g(4n), Mc.M.c(lun), ca, lun, tw, tu,
    hs6p, hr5, hdx6, hca, {==}, hfva, hfvb, up.word_is_data(U32.to_nat(pw), sh), {==}, up.word_vals(Hp.Cx.ds(x), U32.to_nat(pw), sh), {==}, B, hble5,
    st5 => Lg.Tot.go(funcs, True{}, Mc.M.do([mk4]), st5, B, Qrest, Lg.No),
    +st5 => +hs5 => +hag5 => +himg5 => +hstat5 => +hhw5 => +hfx5 => +hout5 => +houtn5 => +hnr5 => +est5 => (
      +a5 = R.Alloc.cell(s6)
      +cell5 = {Cr.Cir.Cell{842, 1, ca, lun} : Cr.Cir.Cell}
      +L5 = {Con{a5, L6} : List<&2, U32>}
      +sw5 = R.Regs.with(st5, sv)
      +enr5 = Equal.trans(Nat, Lg.St.nregs(st5), Lg.St.nregs(s6), 7n, hnr5, enr6)
      +hr4 = {(%Equal.sym(Nat, Lg.St.nregs(st5), 7n, enr5) : {Nat.is_lt(4n, _) == True{} : Bool}; {==}) : {Nat.is_lt(4n, Lg.St.nregs(st5)) == True{} : Bool}}
      +hreg6_5 : {Lg.Reg(st5, 6n) == Some{bits} : Maybe<&2, U32>} =
        (%Equal.sym(Cr.Cir.State, st5, R.Make.st(s6, 5n, cell5), est5) : {Lg.Reg(_, 6n) == Some{bits} : Maybe<&2, U32>};
          Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(s6, 5n, cell5), 6n), Lg.Reg(s6, 6n), Some{bits}, up.reg_make_ne(s6, 5n, cell5, 6n, hr5, {==}), hreg6_6))
      +hreg2_5 : {Lg.Reg(st5, 2n) == Some{1} : Maybe<&2, U32>} =
        (%Equal.sym(Cr.Cir.State, st5, R.Make.st(s6, 5n, cell5), est5) : {Lg.Reg(_, 2n) == Some{1} : Maybe<&2, U32>};
          Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(s6, 5n, cell5), 2n), Lg.Reg(s6, 2n), Some{1}, up.reg_make_ne(s6, 5n, cell5, 2n, hr5, {==}), hreg2_6))
      +hreg3_5 : {Lg.Reg(st5, 3n) == Some{lwc} : Maybe<&2, U32>} =
        (%Equal.sym(Cr.Cir.State, st5, R.Make.st(s6, 5n, cell5), est5) : {Lg.Reg(_, 3n) == Some{lwc} : Maybe<&2, U32>};
          Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(s6, 5n, cell5), 3n), Lg.Reg(s6, 3n), Some{lwc}, up.reg_make_ne(s6, 5n, cell5, 3n, hr5, {==}), hreg3_6))
      +hreg5_5 : {Lg.Reg(st5, 5n) == Some{a5} : Maybe<&2, U32>} =
        (%Equal.sym(Cr.Cir.State, st5, R.Make.st(s6, 5n, cell5), est5) : {Lg.Reg(_, 5n) == Some{a5} : Maybe<&2, U32>};
          up.reg_make_same(s6, 5n, cell5, hr5))
      +hB = up.bit_root(x, sw5, L5, Con{Hp.Rt{a5, 0n, P1}, rs}, fs, chs, bb, hs5)
      +hfvbit = up.bit_fv(x, sw5, L5, Con{Hp.Rt{a5, 0n, P1}, rs}, fs, chs, bb, hB)
      +hfva5 : {Hp.Fv(Lg.St.cells(sw5), a5) == 0 : U32} =
        (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(sw5), Lg.St.cells(st5), up.with_regs_cells(st5, sv)) : {Hp.Fv(_, a5) == 0 : U32};
          %Equal.sym(Cr.Cir.State, st5, R.Make.st(s6, 5n, cell5), est5) : {Hp.Fv(Lg.St.cells(_), a5) == 0 : U32}
          %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(s6, 5n, cell5)), a5), cell5, up.make_st_cell(s6, 5n, cell5)) :
            {Hs.Hd.fv(Cr.Cir.Cell.get(0n, _)) == 0 : U32}
          {==})
      +hcnd = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.and(Mc.M.g(6n), Mc.M.c(1)), st5), Some{U32.and(bits, 1)}, Some{Bool.to_u32(bb)},
        up.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.g(6n), Mc.M.c(1), st5, bits, 1, hreg6_5, {==}),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(bits, 1), Bool.to_u32(bb), up.u32_and1_bit(bits)))
      +hpick = up.eval_pick(True{}, Mc.M.and(Mc.M.g(6n), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false()), st5, bb, Mc.I.true(), Mc.I.false(), hcnd, {==}, {==})
      +hdx5 = up.hdx_of(x, st5, sv, L5, Con{Hp.Rt{a5, 0n, P1}, rs}, fs, chs, hs5)
      +hble4 = up.bytes_le(fi, 1n+List.length(&2, U32, L5), Nat.add(3n, List.length(&2, U32, L)), hlen6)
      tmake4 = up.tot_make_pair_in(funcs, x, st5, sv, L5, rs, fs, chs, 4n, pk, Mc.M.g(5n), bc, a5, tb, P1,
        hB, hr4, hdx5, hpick, hreg5_5, hfvbit, hfva5, up.bit_is_data(bb),
        K.bool.and_i(El.Term.is_data(tw), True{}, up.word_is_data(U32.to_nat(pw), sh), {==}),
        up.bit_vals(Hp.Cx.ds(x), bb),
        K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), tw, False{}), True{}, up.word_vals(Hp.Cx.ds(x), U32.to_nat(pw), sh), {==}),
        B, hble4,
        st4 => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, st4, B, Qrest, Lg.No),
        +st4 => +hs4 => +hag4 => +himg4 => +hstat4 => +hhw4 => +hfx4 => +hout4 => +houtn4 => +hnr4 => +est4 => (
          +a4 = R.Alloc.cell(st5)
          +cell4 = {Cr.Cir.Cell{842, 1, bc, a5} : Cr.Cir.Cell}
          +hreg2_4 : {Lg.Reg(st4, 2n) == Some{1} : Maybe<&2, U32>} =
            (%Equal.sym(Cr.Cir.State, st4, R.Make.st(st5, 4n, cell4), est4) : {Lg.Reg(_, 2n) == Some{1} : Maybe<&2, U32>};
              Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(st5, 4n, cell4), 2n), Lg.Reg(st5, 2n), Some{1}, up.reg_make_ne(st5, 4n, cell4, 2n, hr4, {==}), hreg2_5))
          +hreg3_4 : {Lg.Reg(st4, 3n) == Some{lwc} : Maybe<&2, U32>} =
            (%Equal.sym(Cr.Cir.State, st4, R.Make.st(st5, 4n, cell4), est4) : {Lg.Reg(_, 3n) == Some{lwc} : Maybe<&2, U32>};
              Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(st5, 4n, cell4), 3n), Lg.Reg(st5, 3n), Some{lwc}, up.reg_make_ne(st5, 4n, cell4, 3n, hr4, {==}), hreg3_5))
          +hreg4_4 : {Lg.Reg(st4, 4n) == Some{a4} : Maybe<&2, U32>} =
            (%Equal.sym(Cr.Cir.State, st4, R.Make.st(st5, 4n, cell4), est4) : {Lg.Reg(_, 4n) == Some{a4} : Maybe<&2, U32>};
              up.reg_make_same(st5, 4n, cell4, hr4))
          +enr4 = Equal.trans(Nat, Lg.St.nregs(st4), Lg.St.nregs(st5), 7n, hnr4, enr5)
          +hnregs4 = {(%Equal.sym(Nat, Lg.St.nregs(st4), 7n, enr4) : {Nat.is_eq(_, 7n) == True{} : Bool}; {==}) : {Nat.is_eq(Lg.St.nregs(st4), 7n) == True{} : Bool}}
          +N3 = Nat.add(3n, List.length(&2, U32, L))
          +hw1 = up.hw_trans(st, s6, st5, fi, n6, 1n+List.length(&2, U32, L6), N3, hhw6, hhw5, N.toLe(n6, N3, hn6), N.toLe(1n+List.length(&2, U32, L6), N3, hle5))
          +hw2 = up.hw_trans(st, st5, st4, fi, N3, 1n+List.length(&2, U32, L5), N3, hw1, hhw4, N.le_refl(N3), N.toLe(1n+List.length(&2, U32, L5), N3, hlen6))
          +hstat4p = up.nat_le_trans(R.Stat(st4), R.Stat(st5), R.Stat(st), hstat4, up.nat_le_trans(R.Stat(st5), R.Stat(s6), R.Stat(st), hstat5, hstat6))
          +hag45 = K.bool.and_r(Hp.V.same(Lg.St.cells(st5), Lg.St.cells(st4), a5), Hp.Agree(L6, Lg.St.cells(st5), Lg.St.cells(st4)), hag4)
          +hagg4p = Hp.agree.trans(L, Lg.St.cells(st), Lg.St.cells(st5), Lg.St.cells(st4),
            Hp.agree.trans(L, Lg.St.cells(st), Lg.St.cells(s6), Lg.St.cells(st5), hagg6, hagr(Lg.St.cells(s6), Lg.St.cells(st5), hag5)),
            hagr(Lg.St.cells(st5), Lg.St.cells(st4), hag45))
          +himg4p = up.imgok_agree_trans(x, Lg.St.cells(st), Lg.St.cells(st5), Lg.St.cells(st4),
            up.imgok_agree_trans(x, Lg.St.cells(st), Lg.St.cells(s6), Lg.St.cells(st5), himg6, himg5), himg4)
          +hfx4p = Equal.trans(Lg.St.Fixed, Lg.St.fixed(st4), Lg.St.fixed(st5), Lg.St.fixed(st), hfx4,
            Equal.trans(Lg.St.Fixed, Lg.St.fixed(st5), Lg.St.fixed(s6), Lg.St.fixed(st), hfx5, hfx6))
          +hout4p = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st4), Lg.St.out(st5), Lg.St.out(st), hout4,
            Equal.trans(List<&2, Word(8n)>, Lg.St.out(st5), Lg.St.out(s6), Lg.St.out(st), hout5, hout6))
          +houtn4p = Equal.trans(U32, Lg.St.outn(st4), Lg.St.outn(st5), Lg.St.outn(st), houtn4,
            Equal.trans(U32, Lg.St.outn(st5), Lg.St.outn(s6), Lg.St.outn(st), houtn5, houtn6))
          up.tot_nop(funcs, True{}, st4, B, Qrest, Lg.No,
            up.tot_pair_tail(funcs, x, st, sv, L, rs, fs, chs, Mc.N.wcon(), Pg.Program.name.wcon(), Bk.Term.Tup{Bk.Quan.Q1{}, tb, P1}, st4, a4, lwc, Con{a4, L5},
              hs4, hreg2_4, hreg3_4, hreg4_4, hnregs4, hlen6, hw2, hstat4p, hagg4p, himg4p, hfx4p, hout4p, houtn4p, {==},
              m => hf => up.fix_lab_wcon(U32.to_nat(Hp.Cx.im(x)), x, m, hf)))))
      Lg.tot.seq.go(funcs, True{}, mk4, Cr.Cir.Stmt.nop{}, st5, B, Qrest, Lg.No, tmake4)))
  Lg.tot.seq.go(funcs, True{}, mk5, Mc.M.do([mk4]), s6, B, Qrest, Lg.No, tmake5)

@@RUNS@@
