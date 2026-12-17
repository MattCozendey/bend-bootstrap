import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../../Cir/simulation_numbers.bend as Z
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ./spec.bend as R
import ../logic/impl.bend as LgP
import ../header/impl.bend as HsP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC
import ../image/impl.bend as IP
import ./prims.bend as RP
import ./nth.bend as RN
import ./walk.bend as Wk
import ./walk_prj.bend as WP

# The fast path of a T.con value (Fn.walk.prj.con)
# ------------------------------------------------

def wfc.cond_w() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())), Mc.M.ne(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con())))

def wfc.body_w() -> Cr.Cir.Stmt:
  Mc.M.set(11n, Mc.M.f(3n, Mc.M.f(3n, Mc.M.g(11n))))

def wfc.and0l(b: Bool) -> {U32.and(0, Bool.to_u32(b)) == 0 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a cell whose term's former is not a Mat has no Mat tag
def wfc.tg_ne(+m: U32, +v: U32, +htg: {Hp.V.tag.of(m) == v : U32},
  +hne: {U32.is_eq(v, 14) == False{} : Bool}) ->
  {U32.is_eq(m, 14) == False{} : Bool}:
  K.bool.case(U32.is_le(19, m) && U32.is_le(m, 22),
    {U32.is_eq(m, 14) == False{} : Bool},
    ht => (
      +h19 = K.bool.and_l(U32.is_le(19, m), U32.is_le(m, 22), ht)
      K.bool.case(U32.is_eq(m, 14), {U32.is_eq(m, 14) == False{} : Bool},
        hm => (
          +em = Wk.wk.u32_eq_ok(m, 14, hm)
          +enm = Equal.cong(U32, Nat, z => U32.to_nat(z), m, 14, em)
          +hle = Z.le.of(19, m, h19)
          +hle14 = N.le_rw_r(19n, U32.to_nat(m), 14n, enm, hle)
          +h15 = N.le_trans(15n, 19n, 14n, N.toLe(15n, 19n, {==}), hle14)
          Empty.absurd({U32.is_eq(m, 14) == False{} : Bool}, N.not_succ_le(14n, h15))),
        hf => hf)),
    hf => (
      +etm = Equal.cong(Bool, U32, z => Bool.pick(U32, z, 10, m),
        U32.is_le(19, m) && U32.is_le(m, 22), False{}, hf)
      +emv = Equal.trans(U32, m, Hp.V.tag.of(m), v, Equal.sym(U32, Hp.V.tag.of(m), m, etm), htg)
      Equal.trans(Bool, U32.is_eq(m, 14), U32.is_eq(v, 14), False{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, 14), m, v, emv), hne)))

def wfc.tag_ne(+x: Hp.Cx, +s: Cr.Cir.State, +c: U32, +t: Bk.Term,
  +hat: {Hp.V.is(Hp.V.at(x, s, c, 0n), t) == True{} : Bool},
  +hne: {U32.is_eq(Hp.V.tag(t), 14) == False{} : Bool}) ->
  {U32.is_eq(Hp.Tg(Lg.St.cells(s), c), 14) == False{} : Bool}:
  +et = Wk.wk.v_is_some(Hp.V.at(x, s, c, 0n), t, hat)
  +ht = Hp.view.tag(U32.to_nat(Lg.St.next(s)), x, Lg.St.cells(s), c, 0n, t, et)
  wfc.tg_ne(Hp.Tg(Lg.St.cells(s), c), Hp.V.tag(t), ht, hne)

def wfc.name_sym(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>) -> {Sd.Name.is_eq(a, b) == Sd.Name.is_eq(b, a) : Bool}:
  K.bool.case(Sd.Name.is_eq(a, b), {Sd.Name.is_eq(a, b) == Sd.Name.is_eq(b, a) : Bool},
    ht => (
      +eab = Wk.wk.name_eq_ok(a, b, ht)
      %eab : {Sd.Name.is_eq(a, _) == Sd.Name.is_eq(_, a) : Bool}
      {==}),
    hf => K.bool.case(Sd.Name.is_eq(b, a), {Sd.Name.is_eq(a, b) == Sd.Name.is_eq(b, a) : Bool},
      ht2 => (
        +eba = Wk.wk.name_eq_ok(b, a, ht2)
        +hf2 = {(%eba : {Sd.Name.is_eq(a, _) == False{} : Bool}; hf) : {Sd.Name.is_eq(a, a) == False{} : Bool}}
        K.bool.tf2({Sd.Name.is_eq(a, b) == Sd.Name.is_eq(b, a) : Bool}, Sd.Name.is_eq(a, a), Wk.wk.name_eq_refl(a), hf2)),
      hf2 => Equal.trans(Bool, Sd.Name.is_eq(a, b), False{}, Sd.Name.is_eq(b, a), hf, Equal.sym(Bool, Sd.Name.is_eq(b, a), False{}, hf2))))

# the mat's label is con: the name test, as Eval writes it (the argument's label first)
def wfc.mat_con(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +tc: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +ml: Bk.Term,
  +id: U32, +k0: List<&2, Word(8n)>,
  +etm: {Hp.V.tm(g, x, m, tc, 0n) == Some{Bk.Term.Mat{k, h, ml}} : Maybe<&2, Bk.Term>},
  +hlab: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, id, k0) == True{} : Bool}) ->
  {U32.is_eq(Hp.Fd(2n, m, tc), id) == Sd.Name.is_eq(k0, k) : Bool}:
  Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m, tc), id), Sd.Name.is_eq(k, k0), Sd.Name.is_eq(k0, k),
    Wk.wk.mat_name_eq_const(g, x, m, tc, k, h, ml, id, k0, etm, hlab), wfc.name_sym(k, k0))

# the image's labels from the heap invariant's Fix
def wfc.lab_con(+x: Hp.Cx, +s: Cr.Cir.State, +hfix: {Hp.Fix(x, s) == True{} : Bool}) ->
  {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), Mc.N.con(), Pg.Program.name.con()) == True{} : Bool}:
  Wk.wk.fix_lab_con(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), Wk.wk.imgok_fixed(x, Lg.St.cells(s), Wk.wk.fix_imgok(x, s, hfix)))

def wfc.lab_unit(+x: Hp.Cx, +s: Cr.Cir.State, +hfix: {Hp.Fix(x, s) == True{} : Bool}) ->
  {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), Mc.N.unit(), Pg.Program.name.unit()) == True{} : Bool}:
  Wk.wk.fix_lab_unit(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), Wk.wk.imgok_fixed(x, Lg.St.cells(s), Wk.wk.fix_imgok(x, s, hfix)))

def wfc.sz_mat_m(+kn: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term) ->
  {Nat.is_le(Pg.Term.size(mm), Pg.Term.size(Bk.Term.Mat{kn, hh, mm})) == True{} : Bool}:
  Wk.wk.fromT(Nat.is_le(Pg.Term.size(mm), Pg.Term.size(Bk.Term.Mat{kn, hh, mm})),
    N.le_succ(Pg.Term.size(mm), Nat.add(Pg.Term.size(hh), Pg.Term.size(mm)), N.le_add_l(Pg.Term.size(hh), Pg.Term.size(mm))))

# the loop of the con fast path: its end, at a term that is no Mat
def wfc.loop_exit(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, s: Cr.Cir.State, +b: Nat, -Kw: Cr.Cir.State -> Type,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +b12: U32, +b13: U32, +b14: U32, +tg: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kk: Bool, +ys: List<&2, A.Ag>,
  +hfix: {Hp.Fix(x, s) == True{} : Bool},
  +h0: Bk.Term, +c0: U32,
  +hne: {U32.is_eq(Hp.V.tag(h0), 14) == False{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(s), c0) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c0, 0n), h0) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c0), x) == True{} : Bool},
  k1: @+c1: U32 -> @+h1: Bk.Term ->
    @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} ->
    @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool} ->
    @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} ->
    @+ew: {A.AM.walk(ds, h0, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) ==
      A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) : A.AW} ->
    @+hsz: {Nat.is_le(Pg.Term.size(h1), Pg.Term.size(h0)) == True{} : Bool} ->
    Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, b12, b13, b14, tg, 0]))) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()),
    Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c0, b12, b13, b14, tg, 0]), b, Kw, Lg.No):
  match s:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c0, b12, b13, b14, tg, 0] : List<&2, U32>}
      +st = Wk.wk.with_regs(s0, RS)
      +hic = Wk.wk.fix_is_cell_img(x, s0, c0, hfix, himg)
      +hic2 = WP.wp.cell_wr(s0, RS, c0, hic)
      +eg11 = Wk.wk.wr_g(True{}, s0, RS, 11n)
      +et = Wk.wk.eval_tag(True{}, Mc.M.g(11n), st, c0, eg11, hic2)
      +ef2 = Wk.wk.eval_field(True{}, 2n, Mc.M.g(11n), st, c0, eg11, hic2)
      +tg0 = Hp.Tg(cells, c0)
      +f20 = Hp.Fd(2n, cells, c0)
      +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat()), st, tg0, 14, et, {==})
      +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con()), st, f20, 2, ef2, {==})
      +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())),
        Mc.M.ne(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con())), st,
        Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg0, 14), Cr.Cir.op.eval(Cr.Cir.Op.ne{}, f20, 2), ha, hb)
      +etg = wfc.tag_ne(x, s0, c0, h0, hat, hne)
      +hz = {(%Equal.sym(Bool, U32.is_eq(tg0, 14), False{}, etg) :
          {U32.is_zero(U32.and(Bool.to_u32(_), Bool.to_u32(U32.is_ne(f20, 2)))) == True{} : Bool};
          (%Equal.sym(U32, U32.and(0, Bool.to_u32(U32.is_ne(f20, 2))), 0, wfc.and0l(U32.is_ne(f20, 2))) :
            {U32.is_zero(_) == True{} : Bool}; {==})) :
        {U32.is_zero(U32.and(Bool.to_u32(U32.is_eq(tg0, 14)), Bool.to_u32(U32.is_ne(f20, 2)))) == True{} : Bool}}
      Lg.tot.while.done.go(funcs, True{}, wfc.cond_w(), wfc.body_w(), st, b, Kw, Lg.No,
        U32.and(Bool.to_u32(U32.is_eq(tg0, 14)), Bool.to_u32(U32.is_ne(f20, 2))), he, hz,
        k1(c0, h0, himg, hat, hwin, {==}, Wk.wk.nat_le_refl(Pg.Term.size(h0))))

# the loop at a Mat: a hit of con ends it; else it goes on to the other case
def wfc.loop_hit(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, s: Cr.Cir.State, +b: Nat, -Kw: Cr.Cir.State -> Type,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +b12: U32, +b13: U32, +b14: U32, +tg: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kk: Bool, +ys: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool},
  +kn: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term, +c0: U32,
  +ehit: {Sd.Name.is_eq(Pg.Program.name.con(), kn) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(s), c0) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c0, 0n), Bk.Term.Mat{kn, hh, mm}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c0), x) == True{} : Bool},
  k1: @+c1: U32 -> @+h1: Bk.Term ->
    @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} ->
    @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool} ->
    @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} ->
    @+ew: {A.AM.walk(ds, Bk.Term.Mat{kn, hh, mm}, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) ==
      A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) : A.AW} ->
    @+hsz: {Nat.is_le(Pg.Term.size(h1), Pg.Term.size(Bk.Term.Mat{kn, hh, mm})) == True{} : Bool} ->
    Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, b12, b13, b14, tg, 0]))) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()),
    Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c0, b12, b13, b14, tg, 0]), b, Kw, Lg.No):
  match s:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c0, b12, b13, b14, tg, 0] : List<&2, U32>}
      +st = Wk.wk.with_regs(s0, RS)
      +tm = {Bk.Term.Mat{kn, hh, mm} : Bk.Term}
      +hic = Wk.wk.fix_is_cell_img(x, s0, c0, hfix, himg)
      +hic2 = WP.wp.cell_wr(s0, RS, c0, hic)
      +eg11 = Wk.wk.wr_g(True{}, s0, RS, 11n)
      +et = Wk.wk.eval_tag(True{}, Mc.M.g(11n), st, c0, eg11, hic2)
      +ef2 = Wk.wk.eval_field(True{}, 2n, Mc.M.g(11n), st, c0, eg11, hic2)
      +tg0 = Hp.Tg(cells, c0)
      +f20 = Hp.Fd(2n, cells, c0)
      +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat()), st, tg0, 14, et, {==})
      +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con()), st, f20, 2, ef2, {==})
      +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())),
        Mc.M.ne(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con())), st,
        Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg0, 14), Cr.Cir.op.eval(Cr.Cir.Op.ne{}, f20, 2), ha, hb)
      +etm = Wk.wk.v_is_some(Hp.V.at(x, s0, c0, 0n), tm, hat)
      +etg14 = Wk.wk.tag_of(x, s0, c0, tm, 14, {==}, hat, {==})
      +etgb = {(%Equal.sym(U32, tg0, 14, etg14) : {U32.is_eq(_, 14) == True{} : Bool}; {==}) : {U32.is_eq(tg0, 14) == True{} : Bool}}
      +enm = wfc.mat_con(U32.to_nat(next), x, cells, c0, kn, hh, mm, Mc.N.con(), Pg.Program.name.con(), etm, wfc.lab_con(x, s0, hfix))
      +enm2 = Equal.trans(Bool, U32.is_eq(f20, 2), Sd.Name.is_eq(Pg.Program.name.con(), kn), True{}, enm, ehit)
      +hz = {(%Equal.sym(Bool, U32.is_eq(tg0, 14), True{}, etgb) :
          {U32.is_zero(U32.and(Bool.to_u32(_), Bool.to_u32(Bool.not(U32.is_eq(f20, 2))))) == True{} : Bool};
          (%Equal.sym(Bool, U32.is_eq(f20, 2), True{}, enm2) :
            {U32.is_zero(U32.and(1, Bool.to_u32(Bool.not(_)))) == True{} : Bool}; {==})) :
        {U32.is_zero(U32.and(Bool.to_u32(U32.is_eq(tg0, 14)), Bool.to_u32(Bool.not(U32.is_eq(f20, 2))))) == True{} : Bool}}
      Lg.tot.while.done.go(funcs, True{}, wfc.cond_w(), wfc.body_w(), st, b, Kw, Lg.No,
        U32.and(Bool.to_u32(U32.is_eq(tg0, 14)), Bool.to_u32(U32.is_ne(f20, 2))), he, hz,
        k1(c0, tm, himg, hat, hwin, {==}, Wk.wk.nat_le_refl(Pg.Term.size(tm))))

def wfc.loop_step(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, s: Cr.Cir.State, +b: Nat, -Kw: Cr.Cir.State -> Type,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +b12: U32, +b13: U32, +b14: U32, +tg: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kk: Bool, +ys: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool},
  +kn: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term, +c0: U32,
  +ehit: {Sd.Name.is_eq(Pg.Program.name.con(), kn) == False{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(s), c0) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c0, 0n), Bk.Term.Mat{kn, hh, mm}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c0), x) == True{} : Bool},
  k1: @+c1: U32 -> @+h1: Bk.Term ->
    @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} ->
    @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool} ->
    @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} ->
    @+ew: {A.AM.walk(ds, Bk.Term.Mat{kn, hh, mm}, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) ==
      A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) : A.AW} ->
    @+hsz: {Nat.is_le(Pg.Term.size(h1), Pg.Term.size(Bk.Term.Mat{kn, hh, mm})) == True{} : Bool} ->
    Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, b12, b13, b14, tg, 0])),
  krec: @+cm: U32 ->
    @+himgm: {Hp.V.img(x, Lg.St.cells(s), cm) == True{} : Bool} ->
    @+hatm: {Hp.V.is(Hp.V.at(x, s, cm, 0n), mm) == True{} : Bool} ->
    @+hwinm: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), cm), x) == True{} : Bool} ->
    (@+c1: U32 -> @+h1: Bk.Term ->
      @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} ->
      @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool} ->
      @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} ->
      @+ew: {A.AM.walk(ds, mm, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) ==
        A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) : A.AW} ->
      @+hsz: {Nat.is_le(Pg.Term.size(h1), Pg.Term.size(mm)) == True{} : Bool} ->
      Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, b12, b13, b14, tg, 0]))) ->
    Lg.Tot.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()),
      Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, cm, b12, b13, b14, tg, 0]), b, Kw, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()),
    Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c0, b12, b13, b14, tg, 0]), b, Kw, Lg.No):
  match s:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +RS = {[tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c0, b12, b13, b14, tg, 0] : List<&2, U32>}
      +st = Wk.wk.with_regs(s0, RS)
      +tm = {Bk.Term.Mat{kn, hh, mm} : Bk.Term}
      +hic = Wk.wk.fix_is_cell_img(x, s0, c0, hfix, himg)
      +hic2 = WP.wp.cell_wr(s0, RS, c0, hic)
      +eg11 = Wk.wk.wr_g(True{}, s0, RS, 11n)
      +et = Wk.wk.eval_tag(True{}, Mc.M.g(11n), st, c0, eg11, hic2)
      +ef2 = Wk.wk.eval_field(True{}, 2n, Mc.M.g(11n), st, c0, eg11, hic2)
      +tg0 = Hp.Tg(cells, c0)
      +f20 = Hp.Fd(2n, cells, c0)
      +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat()), st, tg0, 14, et, {==})
      +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con()), st, f20, 2, ef2, {==})
      +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())),
        Mc.M.ne(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con())), st,
        Cr.Cir.op.eval(Cr.Cir.Op.eq{}, tg0, 14), Cr.Cir.op.eval(Cr.Cir.Op.ne{}, f20, 2), ha, hb)
      +etm = Wk.wk.v_is_some(Hp.V.at(x, s0, c0, 0n), tm, hat)
      +etg14 = Wk.wk.tag_of(x, s0, c0, tm, 14, {==}, hat, {==})
      +etgb = {(%Equal.sym(U32, tg0, 14, etg14) : {U32.is_eq(_, 14) == True{} : Bool}; {==}) : {U32.is_eq(tg0, 14) == True{} : Bool}}
      +enm = wfc.mat_con(U32.to_nat(next), x, cells, c0, kn, hh, mm, Mc.N.con(), Pg.Program.name.con(), etm, wfc.lab_con(x, s0, hfix))
      +enm2 = Equal.trans(Bool, U32.is_eq(f20, 2), Sd.Name.is_eq(Pg.Program.name.con(), kn), False{}, enm, ehit)
      +hnz = {(%Equal.sym(Bool, U32.is_eq(tg0, 14), True{}, etgb) :
          {U32.is_zero(U32.and(Bool.to_u32(_), Bool.to_u32(Bool.not(U32.is_eq(f20, 2))))) == False{} : Bool};
          (%Equal.sym(Bool, U32.is_eq(f20, 2), False{}, enm2) :
            {U32.is_zero(U32.and(1, Bool.to_u32(Bool.not(_)))) == False{} : Bool}; {==})) :
        {U32.is_zero(U32.and(Bool.to_u32(U32.is_eq(tg0, 14)), Bool.to_u32(Bool.not(U32.is_eq(f20, 2))))) == False{} : Bool}}
      haux = Wk.wk.img_mat_aux(x, s0, c0, kn, hh, mm, h307, himg, hat, hwin, etg14)
      +p = Hp.Fd(3n, cells, c0)
      +cm = Hp.Fd(3n, cells, p)
      -IP = {Hp.V.img(x, cells, p) == True{} : Bool}
      -IH2 = {Hp.V.img(x, cells, Hp.Fd(2n, cells, p)) == True{} : Bool} &
        ({Hp.V.is(Hp.V.at(x, s0, Hp.Fd(2n, cells, p), 0n), hh) == True{} : Bool} &
         {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, Hp.Fd(2n, cells, p)), x) == True{} : Bool})
      -IM = {Hp.V.img(x, cells, cm) == True{} : Bool}
      -AM = {Hp.V.is(Hp.V.at(x, s0, cm, 0n), mm) == True{} : Bool}
      -WM = {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, cm), x) == True{} : Bool}
      -G = {Lg.Tot.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()), st, b, Kw, Lg.No) : Type}
      Wk.wk.pair_t_elim(IP, IH2 & (IM & (AM & WM)), G, haux, himgp => hrest =>
        Wk.wk.pair_tt_elim(IH2, IM & (AM & WM), G, hrest, hh2 => hmw =>
          Wk.wk.pair_t_elim(IM, AM & WM, G, hmw, himgm => haw =>
            Wk.wk.pair_t_elim(AM, WM, G, haw, hatm => hwinm => (
            +hicp = WP.wp.cell_wr(s0, RS, p, Wk.wk.fix_is_cell_img(x, s0, p, hfix, himgp))
            +ef3 = Wk.wk.eval_field(True{}, 3n, Mc.M.g(11n), st, c0, eg11, hic2)
            +ef33 = Wk.wk.eval_field(True{}, 3n, Mc.M.f(3n, Mc.M.g(11n)), st, p, ef3, hicp)
            +ag0 = {A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}} : A.Ag}
            +estep = {(%Equal.sym(Bool, El.Quan.live(q), True{}, hq) :
                {A.AM.walk.if(_, A.AM.walk.pick(Sd.Name.is_eq(Pg.Program.name.con(), kn), A.AM.walk(ds, hh, e, ys),
                  A.AM.walk(ds, mm, e, Con{ag0, ys}))) == A.AM.walk(ds, mm, e, Con{ag0, ys}) : A.AW};
                (%Equal.sym(Bool, Sd.Name.is_eq(Pg.Program.name.con(), kn), False{}, ehit) :
                  {A.AM.walk.if(True{}, A.AM.walk.pick(_, A.AM.walk(ds, hh, e, ys),
                    A.AM.walk(ds, mm, e, Con{ag0, ys}))) == A.AM.walk(ds, mm, e, Con{ag0, ys}) : A.AW}; {==})) :
              {A.AM.walk(ds, tm, e, Con{ag0, ys}) == A.AM.walk(ds, mm, e, Con{ag0, ys}) : A.AW}}
            +hszm = wfc.sz_mat_m(kn, hh, mm)
            -QW = {z => Lg.Tot.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()), z, b, Kw, Lg.No) : Cr.Cir.State -> Type}
            tnext = krec(cm, himgm, hatm, hwinm,
              c1 => h1 => hi1 => ha1 => hw1 => ew1 => hs1 =>
                k1(c1, h1, hi1, ha1, hw1,
                  Equal.trans(A.AW, A.AM.walk(ds, tm, e, Con{ag0, ys}), A.AM.walk(ds, mm, e, Con{ag0, ys}), A.AM.walk(ds, h1, e, Con{ag0, ys}), estep, ew1),
                  Wk.wk.nat_le_trans(Pg.Term.size(h1), Pg.Term.size(mm), Pg.Term.size(tm), hs1, hszm)))
            Lg.tot.while.step.go(funcs, True{}, wfc.cond_w(), wfc.body_w(), st, b, Kw, Lg.No,
              U32.and(Bool.to_u32(U32.is_eq(tg0, 14)), Bool.to_u32(U32.is_ne(f20, 2))), he, hnz,
              Wk.wk.set_wr1(funcs, True{}, 11n, Mc.M.f(3n, Mc.M.f(3n, Mc.M.g(11n))), s0, RS, b, QW, cm, ef33, {==}, tnext)))))))

def wfc.loop_mat(hit: Bool, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, s: Cr.Cir.State, +b: Nat, -Kw: Cr.Cir.State -> Type,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +b12: U32, +b13: U32, +b14: U32, +tg: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kk: Bool, +ys: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool},
  +kn: List<&2, Word(8n)>, +hh: Bk.Term, +mm: Bk.Term, +c0: U32,
  +ehit: {Sd.Name.is_eq(Pg.Program.name.con(), kn) == hit : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(s), c0) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c0, 0n), Bk.Term.Mat{kn, hh, mm}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c0), x) == True{} : Bool},
  k1: @+c1: U32 -> @+h1: Bk.Term ->
    @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} ->
    @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool} ->
    @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} ->
    @+ew: {A.AM.walk(ds, Bk.Term.Mat{kn, hh, mm}, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) ==
      A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) : A.AW} ->
    @+hsz: {Nat.is_le(Pg.Term.size(h1), Pg.Term.size(Bk.Term.Mat{kn, hh, mm})) == True{} : Bool} ->
    Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, b12, b13, b14, tg, 0])),
  krec: @+cm: U32 ->
    @+himgm: {Hp.V.img(x, Lg.St.cells(s), cm) == True{} : Bool} ->
    @+hatm: {Hp.V.is(Hp.V.at(x, s, cm, 0n), mm) == True{} : Bool} ->
    @+hwinm: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), cm), x) == True{} : Bool} ->
    (@+c1: U32 -> @+h1: Bk.Term ->
      @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} ->
      @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool} ->
      @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} ->
      @+ew: {A.AM.walk(ds, mm, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) ==
        A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) : A.AW} ->
      @+hsz: {Nat.is_le(Pg.Term.size(h1), Pg.Term.size(mm)) == True{} : Bool} ->
      Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, b12, b13, b14, tg, 0]))) ->
    Lg.Tot.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()),
      Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, cm, b12, b13, b14, tg, 0]), b, Kw, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()),
    Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c0, b12, b13, b14, tg, 0]), b, Kw, Lg.No):
  match hit:
    case True{}:
      wfc.loop_hit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys,
        hq, h307, hfix, kn, hh, mm, c0, ehit, himg, hat, hwin, k1)
    case False{}:
      wfc.loop_step(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys,
        hq, h307, hfix, kn, hh, mm, c0, ehit, himg, hat, hwin, k1, krec)

# the loop of the con fast path, by the term of register 11
def wfc.loop(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +s: Cr.Cir.State, +b: Nat, -Kw: Cr.Cir.State -> Type,
  +tc: U32, +ca: U32, +ce: U32, +nn: U32, +wx: U32, +wq: U32, +b8: U32, +b9: U32, +b10: U32,
  +b12: U32, +b13: U32, +b14: U32, +tg: U32,
  +ds: List<&2, Bk.Def>, +e: List<&2, A.Ag>, +q: Bk.Quan, +kk: Bool, +ys: List<&2, A.Ag>,
  +hq: {El.Quan.live(q) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hfix: {Hp.Fix(x, s) == True{} : Bool},
  h0: Bk.Term, +c0: U32,
  +himg: {Hp.V.img(x, Lg.St.cells(s), c0) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, s, c0, 0n), h0) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c0), x) == True{} : Bool},
  k1: @+c1: U32 -> @+h1: Bk.Term ->
    @+himg1: {Hp.V.img(x, Lg.St.cells(s), c1) == True{} : Bool} ->
    @+hat1: {Hp.V.is(Hp.V.at(x, s, c1, 0n), h1) == True{} : Bool} ->
    @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c1), x) == True{} : Bool} ->
    @+ew: {A.AM.walk(ds, h0, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) ==
      A.AM.walk(ds, h1, e, Con{A.Ag{q, kk, Bk.Term.Lab{Pg.Program.name.con()}}, ys}) : A.AW} ->
    @+hsz: {Nat.is_le(Pg.Term.size(h1), Pg.Term.size(h0)) == True{} : Bool} ->
    Kw(Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c1, b12, b13, b14, tg, 0]))) ->
  Lg.Tot.go(funcs, True{}, Mc.M.while(wfc.cond_w(), wfc.body_w()),
    Wk.wk.with_regs(s, [tc, ca, ce, nn, 0, ca, wx, wq, b8, b9, b10, c0, b12, b13, b14, tg, 0]), b, Kw, Lg.No):
  match h0:
    case Bk.Term.Mat{+kn, +hh, +mm}:
      wfc.loop_mat(Sd.Name.is_eq(Pg.Program.name.con(), kn), funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg,
        ds, e, q, kk, ys, hq, h307, hfix, kn, hh, mm, c0, {==}, himg, hat, hwin, k1,
        cm => hi => ha => hw => k1m => wfc.loop(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg,
          ds, e, q, kk, ys, hq, h307, hfix, mm, cm, hi, ha, hw, k1m))
    case Bk.Term.Var{+a1}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Var{a1}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Ref{+a1}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Ref{a1}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Ann{+a1, +a2}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Ann{a1, a2}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Let{+a1, +a2, +a3}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Let{a1, a2, a3}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Typ{+a1}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Typ{a1}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Min{+a1, +a2}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Min{a1, a2}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.All{+a1, +a2, +a3}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.All{a1, a2, a3}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Lam{+a1, +a2}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Lam{a1, a2}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.App{+a1, +a2, +a3}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.App{a1, a2, a3}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Sig{+a1, +a2, +a3}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Sig{a1, a2, a3}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Tup{+a1, +a2, +a3}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Tup{a1, a2, a3}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Prj{+a1}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Prj{a1}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Enu{+a1}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Enu{a1}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Lab{+a1}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Lab{a1}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Efq{}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Efq{}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Eql{+a1, +a2, +a3}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Eql{a1, a2, a3}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Rfl{}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Rfl{}, c0, {==}, himg, hat, hwin, k1)
    case Bk.Term.Rwt{+a1, +a2, +a3}:
      wfc.loop_exit(funcs, x, s, b, Kw, tc, ca, ce, nn, wx, wq, b8, b9, b10, b12, b13, b14, tg, ds, e, q, kk, ys, hfix,
        Bk.Term.Rwt{a1, a2, a3}, c0, {==}, himg, hat, hwin, k1)

# a new argument cell whose header hd only has the tag, quantity and flags
# of an argument (h.arg for any such header)
def wfc.h_arg_chs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +r: Nat, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +c: U32, +ln: U32, +as: List<&2, A.Ag>, +hd: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hrlt: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool},
  +hroom2: {Hp.Room(x, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0}), Con{R.Alloc.cell(st), L}) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})) == True{} : Bool},
  +hchs: {Hp.Chs(Con{Hp.Ch{ln, as}, chs}, x, st) == True{} : Bool},
  +hin_chs: {Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L) == True{} : Bool},
  +hin_vc: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hheld_c: {Hp.V.held.at(x, st, c, 0n, t) == True{} : Bool},
  +ef1_n: {Hp.Fd(1n, Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st)) == ln : U32},
  +ef2_n: {Hp.Fd(2n, Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st)) == c : U32},
  +etg_n: {Hp.Tg(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st)) == Mc.K.arg() : U32},
  +eqn_n: {Hp.Qn(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st)) == Mc.Img.quan(q) : U32},
  +ekn_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st), Mc.F.known()) == k : Bool},
  +hns_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st), Mc.F.static()) == False{} : Bool}) ->
  {Hp.Chs(Con{Hp.Ch{R.Alloc.cell(st), Con{A.Ag{q, k, t}, as}}, chs}, x, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})) == True{} : Bool}:
  +v = {Cr.Cir.Cell{hd, ln, c, 0} : Cr.Cir.Cell}
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +held1 = Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})
  +hchs_all = K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{ln, as}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)), hchs)
  +hchs_nd = K.bool.and_r(Hp.Chs.all(Con{Hp.Ch{ln, as}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)), hchs)
  +hchs_all2 = RP.pr.fresh_chs_all(Con{Hp.Ch{ln, as}, chs}, x, st, L, r, v, held1, hroom, hgo, hchs_all, hin_chs)
  +hch_as2 = K.bool.and_l(Hp.Chs.go(as, x, st2, ln), Hp.Chs.all(chs, x, st2), hchs_all2)
  +hch_rest2 = K.bool.and_r(Hp.Chs.go(as, x, st2, ln), Hp.Chs.all(chs, x, st2), hchs_all2)
  +a1 = RP.pr.fresh_own_n(x, st, L, r, v, hroom2)
  +a2 = RP.pr.make_is_cell_self(x, st, L, r, v, hroom, hrlt)
  +a3 = Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, n, Mc.F.static()), False{}, hns_n)
  +a4 = Equal.trans(Bool, U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()), U32.is_eq(Mc.K.arg(), Mc.K.arg()), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.K.arg()), Hp.Tg(m2, n), Mc.K.arg(), etg_n), {==})
  +a5 = Equal.trans(Bool, U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)), U32.is_eq(Mc.Img.quan(q), Mc.Img.quan(q)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.Img.quan(q)), Hp.Qn(m2, n), Mc.Img.quan(q), eqn_n), RP.pr.u32_eq_refl(Mc.Img.quan(q)))
  +a6 = Equal.trans(Bool, Hp.V.beq(Hp.Fl(m2, n, Mc.F.known()), k), Hp.V.beq(k, k), True{},
    Equal.cong(Bool, Bool, z => Hp.V.beq(z, k), Hp.Fl(m2, n, Mc.F.known()), k, ekn_n), RP.pr.beq_refl(k))
  +a7 = Equal.trans(Bool, Hp.V.held.at(x, st2, Hp.Fd(2n, m2, n), 0n, t), Hp.V.held.at(x, st2, c, 0n, t), True{},
    Equal.cong(U32, Bool, z => Hp.V.held.at(x, st2, z, 0n, t), Hp.Fd(2n, m2, n), c, ef2_n),
    RP.pr.fresh_held_at(x, st, L, r, v, c, 0n, t, hroom, hheld_c, hin_vc))
  +a8 = Equal.trans(Bool, Hp.Chs.go(as, x, st2, Hp.Fd(1n, m2, n)), Hp.Chs.go(as, x, st2, ln), True{},
    Equal.cong(U32, Bool, z => Hp.Chs.go(as, x, st2, z), Hp.Fd(1n, m2, n), ln, ef1_n), hch_as2)
  +p2 = K.bool.and_i(Hp.V.own(x, st2, n), Lg.St.is_cell(st2, n), a1, a2)
  +p3 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n), Bool.not(Hp.Fl(m2, n, Mc.F.static())), p2, a3)
  +p4 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())), U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()), p3, a4)
  +p5 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()),
    U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)), p4, a5)
  +p6 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m2, n, Mc.F.known()), k), p5, a6)
  +p7 = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m2, n, Mc.F.known()), k), Hp.V.held.at(x, st2, Hp.Fd(2n, m2, n), 0n, t), p6, a7)
  +hch_n_go = K.bool.and_i(Hp.V.own(x, st2, n) && Lg.St.is_cell(st2, n) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, n), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m2, n), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m2, n, Mc.F.known()), k) && Hp.V.held.at(x, st2, Hp.Fd(2n, m2, n), 0n, t),
    Hp.Chs.go(as, x, st2, Hp.Fd(1n, m2, n)), p7, a8)
  +enodes_old = RP.pr.fresh_chs_nodes(Con{Hp.Ch{ln, as}, chs}, x, st, L, r, v, hroom, hin_chs)
  +enodes2 = Equal.trans(List<&2, U32>,
    Hp.Chs.nodes(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, m2),
    Con{n, Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m2)},
    Con{n, Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)},
    Equal.cong(U32, List<&2, U32>, z => Con{n, List.append(&2, U32, Hp.Chs.nodes.go(as, m2, z), Hp.Chs.nodes(chs, m2))},
      Hp.Fd(1n, m2, n), ln, ef1_n),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, z},
      Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m2), Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), enodes_old))
  +hnm_nodes = RP.pr.all_in_not_mem_fresh(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), x, st, L, hroom,
    RP.pr.all_in_of_sub(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L,
      RP.pr.chs_nodes_sub_cells(Con{Hp.Ch{ln, as}, chs}, st), hin_chs))
  +hchs_nd2 = Equal.trans(Bool, Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, m2)),
    Hp.V.nodup(Con{n, Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)}), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z),
      Hp.Chs.nodes(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, m2), Con{n, Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)}, enodes2),
    K.bool.and_i(Bool.not(K.Mem(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), n)),
      Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)),
      Equal.cong(Bool, Bool, z => Bool.not(z), K.Mem(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m), n), False{}, hnm_nodes), hchs_nd))
  K.bool.and_i(Hp.Chs.all(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, x, st2),
    Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, m2)),
    K.bool.and_i(Hp.Chs.go(Con{A.Ag{q, k, t}, as}, x, st2, n), Hp.Chs.all(chs, x, st2), hch_n_go, hch_rest2), hchs_nd2)

def wfc.h_arg_cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +r: Nat, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +c: U32, +ln: U32, +as: List<&2, A.Ag>, +hd: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hclo: {Hp.Clo(x, st, L) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})) == True{} : Bool},
  +hstat: {Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n) == True{} : Bool},
  +hin_vc: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hin_rs: {Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L) == True{} : Bool},
  +hin_frs: {Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L) == True{} : Bool},
  +hin_chs: {Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L) == True{} : Bool},
  +ef1_n: {Hp.Fd(1n, Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st)) == ln : U32},
  +hns_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st), Mc.F.static()) == False{} : Bool},
  +hnb_n: {Hp.Fl(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st), Mc.F.build()) == False{} : Bool},
  +eptrs: {Hp.Ptrs(Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), R.Alloc.cell(st)) == [c] : List<&2, U32>},
  +ec_vc: {Hp.V.cells(U32.to_nat(Lg.St.next(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0}))),
    Lg.St.cells(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), c) == Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c) : List<&2, U32>},
  +erc2: {Hp.Rts.cells(rs, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})) == Hp.Rts.cells(rs, st) : List<&2, U32>},
  +efrc2: {Hp.Frs.cells(fs, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0}), Lg.St.reg(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0}), Mc.R.sp())) ==
    Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())) : List<&2, U32>},
  +echc_old: {Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})) ==
    Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st) : List<&2, U32>}) ->
  {Hp.Cov(x, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0}), Con{R.Alloc.cell(st), L}, rs, fs, Con{Hp.Ch{R.Alloc.cell(st), Con{A.Ag{q, k, t}, as}}, chs}) == True{} : Bool}:
  +v = {Cr.Cir.Cell{hd, ln, c, 0} : Cr.Cir.Cell}
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +vc = Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c)
  +rc = Hp.Rts.cells(rs, st)
  +fc = Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp()))
  +cc = Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st)
  +held1 = Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})
  +held2 = Hp.V.held(st2, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs})
  +held2_flat = List.append(&2, U32, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}))
  +epc = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, n), st2),
    List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, c), []), vc,
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st2), Hp.Ptrs(m2, n), [c], eptrs),
    Equal.trans(List<&2, U32>, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, c), []),
      Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, c), vc,
      RP.pr.mem_app_nil(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, c)), ec_vc))
  +echc2 = Equal.trans(List<&2, U32>,
    Hp.Chs.cells(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, st2),
    Con{n, List.append(&2, U32, vc, Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st2))},
    Con{n, List.append(&2, U32, vc, cc)},
    (
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, n), st2), vc, epc) :
        {Con{n, List.append(&2, U32, List.append(&2, U32, _, Hp.Chs.cells.go(as, st2, Hp.Fd(1n, m2, n))), Hp.Chs.cells(chs, st2))} ==
          Con{n, List.append(&2, U32, vc, List.append(&2, U32, Hp.Chs.cells.go(as, st2, ln), Hp.Chs.cells(chs, st2)))} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(1n, m2, n), ln, ef1_n) :
        {Con{n, List.append(&2, U32, List.append(&2, U32, vc, Hp.Chs.cells.go(as, st2, _)), Hp.Chs.cells(chs, st2))} ==
          Con{n, List.append(&2, U32, vc, List.append(&2, U32, Hp.Chs.cells.go(as, st2, ln), Hp.Chs.cells(chs, st2)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, z},
        List.append(&2, U32, List.append(&2, U32, vc, Hp.Chs.cells.go(as, st2, ln)), Hp.Chs.cells(chs, st2)),
        List.append(&2, U32, vc, List.append(&2, U32, Hp.Chs.cells.go(as, st2, ln), Hp.Chs.cells(chs, st2))),
        RP.pr.list_app_assoc(U32, vc, Hp.Chs.cells.go(as, st2, ln), Hp.Chs.cells(chs, st2)))),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{n, List.append(&2, U32, vc, z)},
      Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st2), cc, echc_old))
  +eheld2 = {(
    %Equal.sym(List<&2, U32>, Hp.Rts.cells(rs, st2), rc, erc2) :
      {List.append(&2, U32, _, List.append(&2, U32, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, st2))) == held2_flat : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), fc, efrc2) :
      {List.append(&2, U32, rc, List.append(&2, U32, _, Hp.Chs.cells(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, st2))) == held2_flat : List<&2, U32>}
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, rc, List.append(&2, U32, fc, z)),
      Hp.Chs.cells(Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, st2), Con{n, List.append(&2, U32, vc, cc)}, echc2)) : {held2 == held2_flat : List<&2, U32>}}
  +hmem_n2 = Equal.trans(Bool, K.Mem(held2, n), K.Mem(held2_flat, n), True{},
    Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, n), held2, held2_flat, eheld2),
    RP.pr.mem_app_r(rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}), n,
      RP.pr.mem_app_r(fc, Con{n, List.append(&2, U32, vc, cc)}, n, RP.pr.mem_con_self(n, List.append(&2, U32, vc, cc)))))
  +hsub_h = Equal.trans(Bool, R.Live.sub(held1, held2), R.Live.sub(held1, held2_flat), True{},
    Equal.cong(List<&2, U32>, Bool, z => R.Live.sub(held1, z), held2, held2_flat, eheld2),
    RP.pr.live_sub_app_i(List.append(&2, U32, vc, rc), List.append(&2, U32, fc, cc), held2_flat,
      RP.pr.live_sub_app_i(vc, rc, held2_flat,
        RP.pr.live_sub_to_app_r(vc, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}),
          RP.pr.live_sub_to_app_r(vc, fc, Con{n, List.append(&2, U32, vc, cc)},
            RP.pr.live_sub_con(vc, n, List.append(&2, U32, vc, cc),
              RP.pr.live_sub_to_app_l(vc, vc, cc, RP.pr.live_sub_refl(vc))))),
        RP.pr.live_sub_to_app_l(rc, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}), RP.pr.live_sub_refl(rc))),
      RP.pr.live_sub_app_i(fc, cc, held2_flat,
        RP.pr.live_sub_to_app_r(fc, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}),
          RP.pr.live_sub_to_app_l(fc, fc, Con{n, List.append(&2, U32, vc, cc)}, RP.pr.live_sub_refl(fc))),
        RP.pr.live_sub_to_app_r(cc, rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}),
          RP.pr.live_sub_to_app_r(cc, fc, Con{n, List.append(&2, U32, vc, cc)},
            RP.pr.live_sub_con(cc, n, List.append(&2, U32, vc, cc),
              RP.pr.live_sub_to_app_r(cc, vc, cc, RP.pr.live_sub_refl(cc))))))))
  +hgo_n = K.bool.and_i(Bool.not(Hp.Fl(m2, n, Mc.F.build())) && (Hp.Fl(m2, n, Mc.F.static()) || K.Mem(held2, n)), Hp.V.st.ok(m2, n),
    K.bool.and_i(Bool.not(Hp.Fl(m2, n, Mc.F.build())), Hp.Fl(m2, n, Mc.F.static()) || K.Mem(held2, n),
      Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, n, Mc.F.build()), False{}, hnb_n),
      K.bool.or_r(Hp.Fl(m2, n, Mc.F.static()), K.Mem(held2, n), hmem_n2)),
    K.bool.or_l(Bool.not(Hp.Fl(m2, n, Mc.F.static())),
      Hp.V.all.static(Hp.Ptrs(m2, n), m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, n))) || Bool.not(U32.is_zero(Hp.Fv(m2, n)))),
      Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, n, Mc.F.static()), False{}, hns_n)))
  +hgo2 = K.bool.and_i(Bool.not(Hp.Fl(m2, n, Mc.F.build())) && (Hp.Fl(m2, n, Mc.F.static()) || K.Mem(held2, n)) && Hp.V.st.ok(m2, n),
    Hp.Cov.go(L, m2, held2), hgo_n,
    RP.pr.fresh_cov_go(L, x, st, L, r, v, held1, held2, hroom, RP.pr.live_sub_refl(L), hclo, hsub_h, hgo))
  +hin2 = Equal.trans(Bool, Hp.V.all.in(held2, x, st2, Con{n, L}), Hp.V.all.in(held2_flat, x, st2, Con{n, L}), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st2, Con{n, L}), held2, held2_flat, eheld2),
    RP.pr.all_in_app_i(rc, List.append(&2, U32, fc, Con{n, List.append(&2, U32, vc, cc)}), x, st2, Con{n, L},
      RP.pr.fresh_all_in_mono(rc, x, st, L, r, v, hroom, hin_rs),
      RP.pr.all_in_app_i(fc, Con{n, List.append(&2, U32, vc, cc)}, x, st2, Con{n, L},
        RP.pr.fresh_all_in_mono(fc, x, st, L, r, v, hroom, hin_frs),
        K.bool.and_i(Hp.V.in(x, st2, Con{n, L}, n), Hp.V.all.in(List.append(&2, U32, vc, cc), x, st2, Con{n, L}),
          K.bool.or_l(K.Mem(Con{n, L}, n), Hp.V.img(x, m2, n), RP.pr.mem_con_self(n, L)),
          RP.pr.all_in_app_i(vc, cc, x, st2, Con{n, L},
            RP.pr.fresh_all_in_mono(vc, x, st, L, r, v, hroom, hin_vc),
            RP.pr.fresh_all_in_mono(cc, x, st, L, r, v, hroom, hin_chs))))))
  +estat = Equal.trans(Nat, Hp.V.stat(Con{n, L}, m2), Hp.V.stat(L, m2), Hp.V.stat(L, m),
    Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.V.stat(L, m2)), Hp.Fl(m2, n, Mc.F.static()), False{}, hns_n),
    RP.pr.fresh_stat_go(L, x, st, L, r, v, hroom, RP.pr.live_sub_refl(L)))
  +hstat2 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(Con{n, L}, m2), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(Con{n, L}, m2), Hp.V.stat(L, m), estat), hstat)
  RP.pr.mk_cov(x, st2, Con{n, L}, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, hgo2, hin2, hstat2)

def wfc.h_arg_hd(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +r: Nat, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +c: U32, +ln: U32, +as: List<&2, A.Ag>, +hd: U32,
  +htg: {Hs.Hd.tag(hd) == Mc.K.arg() : U32},
  +hqn: {Hs.Hd.q(hd) == Mc.Img.quan(q) : U32},
  +hkn: {Hs.Hd.has(hd, Mc.F.known()) == k : Bool},
  +hnst: {Hs.Hd.has(hd, Mc.F.static()) == False{} : Bool},
  +hnbd: {Hs.Hd.has(hd, Mc.F.build()) == False{} : Bool},
  +hs: {Hp.H(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs}) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.sp())) == True{} : Bool},
  +hn: {U32.is_le(Lg.St.next(R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0})), 268435456) == True{} : Bool}) ->
  {Hp.H(x, R.Make.st(st, r, Cr.Cir.Cell{hd, ln, c, 0}),
    Con{R.Alloc.cell(st), L}, rs, fs, Con{Hp.Ch{R.Alloc.cell(st), Con{A.Ag{q, k, t}, as}}, chs}) == True{} : Bool}:
  +v = {Cr.Cir.Cell{hd, ln, c, 0} : Cr.Cir.Cell}
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +hrlt = K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.sp())), hr)
  +eg_n = RP.pr.fresh_get_self(st, r, v)
  +ef0_n = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, n), v, eg_n)
  +ef1_n = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, n), v, eg_n)
  +ef2_n = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m2, n), v, eg_n)
  +etg_n = Equal.trans(U32, Hp.Tg(m2, n), Hs.Hd.tag(hd), Mc.K.arg(),
    Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, n), hd, ef0_n),
    htg)
  +eqn_n = Equal.trans(U32, Hp.Qn(m2, n), Hs.Hd.q(hd), Mc.Img.quan(q),
    Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3), Hp.Fd(0n, m2, n), hd, ef0_n),
    hqn)
  +ekn_n = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.known()), Hs.Hd.has(hd, Mc.F.known()), k,
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.known()), 0), Hp.Fd(0n, m2, n), hd, ef0_n),
    hkn)
  +hns_n = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.static()), Hs.Hd.has(hd, Mc.F.static()), False{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, n), hd, ef0_n),
    hnst)
  +hnb_n = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.build()), Hs.Hd.has(hd, Mc.F.build()), False{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m2, n), hd, ef0_n),
    hnbd)
  +eptrs = Equal.trans(List<&2, U32>, Hp.Ptrs(m2, n), [Hp.Fd(2n, m2, n)], [c],
    RP.pr.arg_ptrs(m2, n, hnb_n, etg_n),
    Equal.cong(U32, List<&2, U32>, z => [z], Hp.Fd(2n, m2, n), c, ef2_n))
  RP.pr.h_elim(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs},
    {Hp.H(x, st2, Con{n, L}, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}) == True{} : Bool}, hs,
    hroom => hcnt => hclo => hrts => hfrs => hchs => hcov =>
      RP.pr.cov_elim(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs},
        {Hp.H(x, st2, Con{n, L}, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}) == True{} : Bool}, hcov,
        hgo => hin_held => hstat => (
          +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
          +hroom2 = RP.pr.fresh_room(x, st, L, r, v, hroom, hrlt, hn)
          +hin_rts_all = RP.pr.all_in_app_l(Hp.Rts.cells(Con{Hp.Rt{c, 0n, t}, rs}, st),
            List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st)), x, st, L, hin_held)
          +hin_fc = RP.pr.all_in_app_r(Hp.Rts.cells(Con{Hp.Rt{c, 0n, t}, rs}, st),
            List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st)), x, st, L, hin_held)
          +hin_frs = RP.pr.all_in_app_l(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L, hin_fc)
          +hin_chs = RP.pr.all_in_app_r(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(Con{Hp.Ch{ln, as}, chs}, st), x, st, L, hin_fc)
          +hin_vc = RP.pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), Hp.Rts.cells(rs, st), x, st, L, hin_rts_all)
          +hin_rs = RP.pr.all_in_app_r(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), Hp.Rts.cells(rs, st), x, st, L, hin_rts_all)
          +hin_c = RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L, c, hin_vc,
            RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(st)), m, c, RP.pr.next_pos(x, st, hfix)))
          +hncnt_n = Equal.trans(Bool, U32.is_lt(Hp.Tg(m2, n), 25), U32.is_lt(Mc.K.arg(), 25), False{},
            Equal.cong(U32, Bool, z => U32.is_lt(z, 25), Hp.Tg(m2, n), Mc.K.arg(), etg_n), {==})
          +hcnt_n = K.bool.or_l(Bool.not(Hp.V.counted(m2, n)),
            Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, n)), Nat.add(Hp.V.refs(Con{n, L}, m2, n), Hp.Rt.count(rs, n))),
            Equal.cong(Bool, Bool, z => Bool.not(Bool.and(Bool.and(z, Bool.not(Hp.Fl(m2, n, Mc.F.static()))), Bool.not(Hp.Fl(m2, n, Mc.F.build())))),
              U32.is_lt(Hp.Tg(m2, n), 25), False{}, hncnt_n))
          +hcnt2 = K.bool.and_i(
            Bool.not(Hp.V.counted(m2, n)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, n)), Nat.add(Hp.V.refs(Con{n, L}, m2, n), Hp.Rt.count(rs, n))),
            Hp.Cnt.go(L, m2, Con{n, L}, rs), hcnt_n,
            RP.pr.cnt_go_arg(L, x, st, L, r, v, c, t, rs, hroom, RP.pr.live_sub_refl(L), hcnt, eptrs))
          +hclo_n = Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m2, n), x, st2, Con{n, L}), Hp.V.all.in([c], x, st2, Con{n, L}), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st2, Con{n, L}), Hp.Ptrs(m2, n), [c], eptrs),
            K.bool.and_i(Hp.V.in(x, st2, Con{n, L}, c), True{}, RP.pr.fresh_in_mono(x, st, L, r, v, c, hroom, hin_c), {==}))
          +hclo2 = K.bool.and_i(Hp.V.all.in(Hp.Ptrs(m2, n), x, st2, Con{n, L}), Hp.Clo.go(L, x, st2, Con{n, L}),
            hclo_n, RP.pr.fresh_clo_go(L, x, st, L, r, v, hroom, RP.pr.live_sub_refl(L), hclo))
          +hrts_c = K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, 0n, t),
            Hp.Rts(rs, x, st), hrts)
          +hheld_c = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, 0n, t), hrts_c)
          +hvis_c = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, 0n), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, 0n), hheld_c)
          +hrts_rs = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, m, c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, 0n, t),
            Hp.Rts(rs, x, st), hrts)
          +hrts2 = RP.pr.fresh_rts(rs, x, st, L, r, v, hroom, hrts_rs, hin_rs)
          +esp = RP.pr.make_sp_reg(x, st, L, r, v, hroom, hr)
          +held1 = Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, Con{Hp.Ch{ln, as}, chs})
          +hfrs_go = K.bool.and_l(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
          +hfrs_nd = K.bool.and_r(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
          +hfrs_go2 = Equal.trans(Bool, Hp.Frs.go(fs, x, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.go(fs, x, st2, Lg.St.reg(st, Mc.R.sp())), True{},
            Equal.cong(U32, Bool, z => Hp.Frs.go(fs, x, st2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
            RP.pr.fresh_frs_go(fs, x, st, L, r, v, Lg.St.reg(st, Mc.R.sp()), held1, hroom, hgo, hfrs_go, hin_frs))
          +hfrs_nd2 = Equal.trans(Bool, Hp.V.nodup(Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp()))),
            Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z),
              Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp())),
              Equal.trans(List<&2, U32>, Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.nodes(fs, m2, Lg.St.reg(st, Mc.R.sp())),
                Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp())),
                Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(fs, m2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
                RP.pr.fresh_frs_nodes(fs, x, st, L, r, v, Lg.St.reg(st, Mc.R.sp()), hroom, hin_frs))), hfrs_nd)
          +hfrs2 = K.bool.and_i(Hp.Frs.go(fs, x, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp()))), hfrs_go2, hfrs_nd2)
          +hchs2 = wfc.h_arg_chs(x, st, L, rs, fs, chs, r, q, k, t, c, ln, as, hd, hroom, hrlt, hroom2, hgo, hchs, hin_chs, hin_vc, hheld_c, ef1_n, ef2_n, etg_n, eqn_n, ekn_n, hns_n)
          +hchs_all = K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{ln, as}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ln, as}, chs}, m)), hchs)
          +ec_vc = RP.pr.fresh_vcells_eq(x, st, L, r, v, c, 0n, t, hroom, hvis_c, hin_vc)
          +erc2 = RP.pr.fresh_rts_cells(rs, x, st, L, r, v, hroom, hrts_rs, hin_rs)
          +efrc2 = Equal.trans(List<&2, U32>, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())),
            Hp.Frs.cells(fs, st2, Lg.St.reg(st, Mc.R.sp())), Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())),
            Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs, st2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
            RP.pr.fresh_frs_cells(fs, x, st, L, r, v, Lg.St.reg(st, Mc.R.sp()), held1, hroom, hgo, hfrs_go, hin_frs))
          +echc_old = RP.pr.fresh_chs_cells(Con{Hp.Ch{ln, as}, chs}, x, st, L, r, v, held1, hroom, hgo, hchs_all, hin_chs)
          +hcov2 = wfc.h_arg_cov(x, st, L, rs, fs, chs, r, q, k, t, c, ln, as, hd, hroom, hclo, hgo, hstat, hin_vc, hin_rs, hin_frs, hin_chs, ef1_n, hns_n, hnb_n, eptrs, ec_vc, erc2, efrc2, echc_old)
          RP.pr.mk_h(x, st2, Con{n, L}, rs, fs, Con{Hp.Ch{n, Con{A.Ag{q, k, t}, as}}, chs}, hroom2, hcnt2, hclo2, hrts2, hfrs2, hchs2, hcov2))))

# the continuations of the con fast path
def wfc.F(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool,
  +ax: Bk.Term, +rest: List<&2, A.Ag>) -> Cr.Cir.State -> Type:
  s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
    s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No)

def wfc.K4(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term, +e: List<&2, A.Ag>, +q: Bk.Quan, +k: Bool,
  +ax: Bk.Term, +rest: List<&2, A.Ag>) -> Cr.Cir.State -> Type:
  s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    wfc.F(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No)

# the statements after the loop
def wfc.c_hit() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con())))

def wfc.c1() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.inc(11n),
    Mc.M.inc(12n),
    Mc.M.set(1n, Mc.M.f(1n, Mc.M.g(5n))),
    Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
    Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)),
    Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(12n), Mc.M.c(0)},
    Mc.M.set(2n, Mc.M.g(10n)),
    Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(2))),
    Mc.M.set(0n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.f(2n, Mc.M.g(14n))))),
    Mc.M.dec(6n),
    Mc.M.set(16n, Mc.M.c(1))])

def wfc.c2() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.inc(11n),
    Mc.M.inc(12n),
    Mc.M.set(15n, Mc.M.f(0n, Mc.M.g(5n))),
    Cr.Cir.Stmt.make{10n, Mc.M.g(15n), Mc.M.f(1n, Mc.M.g(5n)), Mc.M.c(Mc.I.lab(Mc.N.unit())), Mc.M.c(0)},
    Cr.Cir.Stmt.make{10n, Mc.M.g(15n), Mc.M.g(10n), Mc.M.g(12n), Mc.M.c(0)},
    Mc.M.set(1n, Mc.M.g(10n)),
    Mc.M.st(1n, Mc.M.g(5n), Mc.M.g(2n)),
    Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(11n)),
    Mc.M.set(2n, Mc.M.g(5n)),
    Mc.M.set(3n, Mc.M.add(Mc.M.g(3n), Mc.M.c(1))),
    Mc.M.set(0n, Mc.M.g(14n)),
    Mc.M.dec(6n),
    Mc.M.set(16n, Mc.M.c(1))])

def wfc.c3() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.inc(11n),
    Mc.M.inc(12n),
    Mc.M.make(14n, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.data()))),
      Mc.M.shl(Mc.M.fv(Mc.M.g(12n)), Mc.M.c(13))), Mc.M.g(12n), Mc.M.c(Mc.I.lab(Mc.N.unit()))),
    Cr.Cir.Stmt.make{10n, Mc.M.f(0n, Mc.M.g(5n)), Mc.M.g(5n), Mc.M.g(11n), Mc.M.c(0)},
    Mc.M.st(2n, Mc.M.g(5n), Mc.M.g(14n)),
    Mc.M.set(1n, Mc.M.g(10n)),
    Mc.M.set(0n, Mc.M.g(13n)),
    Mc.M.dec(6n),
    Mc.M.set(16n, Mc.M.c(1))])

def wfc.lam13() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(13n)), Mc.M.c(Mc.T.lam())),
    Mc.M.and(Mc.M.ne(Mc.M.q(Mc.M.g(13n)), Mc.M.c(0)),
      Mc.M.or(Mc.M.ne(Mc.M.q(Mc.M.g(13n)), Mc.M.c(2)), Mc.M.flag(Mc.M.g(11n), Mc.F.data()))))

def wfc.lam14() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(14n)), Mc.M.c(Mc.T.lam())),
    Mc.M.and(Mc.M.ne(Mc.M.q(Mc.M.g(14n)), Mc.M.c(0)),
      Mc.M.or(Mc.M.ne(Mc.M.q(Mc.M.g(14n)), Mc.M.c(2)), Mc.M.flag(Mc.M.g(12n), Mc.F.data()))))

def wfc.matu() -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(14n))), Mc.M.c(Mc.T.mat())), Mc.M.eq(Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(14n))), Mc.M.c(Mc.N.unit())))

def wfc.z16() -> Cr.Cir.Expr:
  Mc.M.eq(Mc.M.g(16n), Mc.M.c(0))

def wfc.a14() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(14n, Mc.M.f(2n, Mc.M.g(14n))),
    Mc.M.when(wfc.lam14(), Mc.M.when(wfc.matu(), wfc.c1())),
    Mc.M.when(wfc.z16(), wfc.c2())])

def wfc.a13() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(14n, Mc.M.f(2n, Mc.M.g(13n))),
    Mc.M.when(Mc.M.eq(Mc.M.tag(Mc.M.g(14n)), Mc.M.c(Mc.T.prj())), wfc.a14())])

def wfc.prj_do() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(13n, Mc.M.f(2n, Mc.M.g(12n))),
    Mc.M.set(11n, Mc.M.f(2n, Mc.M.g(6n))),
    Mc.M.set(12n, Mc.M.f(3n, Mc.M.g(6n))),
    Mc.M.when(wfc.lam13(), wfc.a13()),
    Mc.M.when(wfc.z16(), wfc.c3())])

def wfc.hit_do() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(12n, Mc.M.f(2n, Mc.M.f(3n, Mc.M.g(11n)))),
    Mc.M.when(Mc.M.eq(Mc.M.tag(Mc.M.g(12n)), Mc.M.c(Mc.T.prj())), wfc.prj_do())])

def wfc.con_eq() -> {Mc.Fn.walk.prj.con() == Mc.M.do([Mc.M.set(11n, Mc.M.f(2n, Mc.M.g(0n))), Mc.M.while(wfc.cond_w(), wfc.body_w()),
    Mc.M.when(wfc.c_hit(), wfc.hit_do())]) : Cr.Cir.Stmt}:
  {==}

# a when whose condition is 0, then nothing
def wfc.when_skip(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, +v: U32, +he: {Cr.Cir.eval.in(True{}, c, st) == Some{v} : Maybe<&2, U32>},
  +hz: {U32.is_zero(v) == True{} : Bool}, q: Q(st)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.when(c, y), Cr.Cir.Stmt.nop{}}, st, b, Q, Lg.No):
  Lg.tot.seq.go(funcs, True{}, Mc.M.when(c, y), Cr.Cir.Stmt.nop{}, st, b, Q, Lg.No,
    Wk.wk.tot_if_f(funcs, True{}, c, y, Cr.Cir.Stmt.nop{}, st, b, z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, z, b, Q, Lg.No), Lg.No,
      v, he, hz,
      Wk.wk.tot_nop(funcs, True{}, st, b, z => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.nop{}, z, b, Q, Lg.No), Lg.No,
        Wk.wk.tot_nop(funcs, True{}, st, b, Q, Lg.No, q))))

# a field read of a register's cell, under any registers
def wfc.ef(s: Cr.Cir.State, +RS: List<&2, U32>, +k: Nat, +ec: Cr.Cir.Expr, +c: U32,
  +he: {Cr.Cir.eval.in(True{}, ec, Wk.wk.with_regs(s, RS)) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(s, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Cr.Cir.Expr.field{k, ec}, Wk.wk.with_regs(s, RS)) == Some{Hp.Fd(k, Lg.St.cells(s), c)} : Maybe<&2, U32>}:
  match s:
    case Cr.Cir.State{_, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      Wk.wk.eval_field(True{}, k, ec, Cr.Cir.State{RS, cells, free, next, first, image, pages, limit, input, out, outn}, c, he, hi)

def wfc.etg(s: Cr.Cir.State, +RS: List<&2, U32>, +ec: Cr.Cir.Expr, +c: U32,
  +he: {Cr.Cir.eval.in(True{}, ec, Wk.wk.with_regs(s, RS)) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(s, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.tag(ec), Wk.wk.with_regs(s, RS)) == Some{Hp.Tg(Lg.St.cells(s), c)} : Maybe<&2, U32>}:
  match s:
    case Cr.Cir.State{_, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      Wk.wk.eval_tag(True{}, ec, Cr.Cir.State{RS, cells, free, next, first, image, pages, limit, input, out, outn}, c, he, hi)

def wfc.and_b(a: Bool, b: Bool) -> {U32.and(Bool.to_u32(a), Bool.to_u32(b)) == Bool.to_u32(a && b) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# the eval of the hit condition: the tag and the label of register 11's cell
def wfc.ev_hit(+M: Cr.Cir.State, +RS: List<&2, U32>, +c1: U32,
  +e11: {Cr.Cir.eval.in(True{}, Mc.M.g(11n), Wk.wk.with_regs(M, RS)) == Some{c1} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(M, c1) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, wfc.c_hit(), Wk.wk.with_regs(M, RS)) ==
    Some{Bool.to_u32(U32.is_eq(Hp.Tg(Lg.St.cells(M), c1), 14) && U32.is_eq(Hp.Fd(2n, Lg.St.cells(M), c1), 2))} : Maybe<&2, U32>}:
  +tg1 = Hp.Tg(Lg.St.cells(M), c1)
  +f21 = Hp.Fd(2n, Lg.St.cells(M), c1)
  +st = Wk.wk.with_regs(M, RS)
  +ha = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat()), st, tg1, 14, wfc.etg(M, RS, Mc.M.g(11n), c1, e11, hi), {==})
  +hb = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con()), st, f21, 2, wfc.ef(M, RS, 2n, Mc.M.g(11n), c1, e11, hi), {==})
  +he = Wk.wk.eval_op(True{}, Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(11n)), Mc.M.c(Mc.T.mat())),
    Mc.M.eq(Mc.M.f(2n, Mc.M.g(11n)), Mc.M.c(Mc.N.con())), st,
    Bool.to_u32(U32.is_eq(tg1, 14)), Bool.to_u32(U32.is_eq(f21, 2)), ha, hb)
  %wfc.and_b(U32.is_eq(tg1, 14), U32.is_eq(f21, 2)) : {Cr.Cir.eval.in(True{}, wfc.c_hit(), st) == Some{_} : Maybe<&2, U32>}
  he

# a miss of the fast path: the general path (registers 11 and 12 any)
def wfc.miss(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +c2: U32, +b13: U32, +b14: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, c2, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), I.Cells.bytes(Hp.Cx.fi(x), N),
    wfc.F(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  WP.wp.prj_general(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e,
    b8, b9, b10, c1, c2, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF)

# the end of the fast path at a miss of the hit condition
def wfc.after_no(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +c1: U32, +b12: U32, +b13: U32, +b14: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool},
  +v: U32, +he: {Cr.Cir.eval.in(True{}, wfc.c_hit(), Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0])) == Some{v} : Maybe<&2, U32>},
  +hz: {U32.is_zero(v) == True{} : Bool}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.when(wfc.c_hit(), wfc.hit_do()), Cr.Cir.Stmt.nop{}},
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), Lg.No):
  wfc.when_skip(R.Funcs(extra), wfc.c_hit(), wfc.hit_do(), Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, c1, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]), I.Cells.bytes(Hp.Cx.fi(x), N), wfc.K4(extra, x, cregs, rs, fs, chs, st0, N, h, e, q, k, ax, rest), v, he, hz,
    wfc.miss(unpack_fn, dec_fn, rel_fn, extra, x, cregs, rs, fs, chs, st0, N, h, ih, hb, q, k, ax, rest, ca, M, L, tc, ce, e, b8, b9, b10, c1, b12, b13, b14, hs, himg, hat, hwin, hn, hhw, hst, hfx, hout, houtn, hzF))

def wfc.fast_con(unpack_fn: WP.wp.UnpackSpec(), dec_fn: Wk.wk.DecSpec(), rel_fn: Wk.wk.RelSpec(),
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +st0: Cr.Cir.State, +N: Nat, +h: Bk.Term,
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.Prj{h}),
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +ca: U32,
  +M: Cr.Cir.State, +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>,
  +b8: U32, +b9: U32, +b10: U32, +b11: U32, +b12: U32, +b13: U32, +b14: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, tc, 0n), Bk.Term.Prj{h}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), tc), x) == True{} : Bool},
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L), Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.Prj{h})), Wk.wk.pot(Con{A.Ag{q, k, ax}, rest}))), 2n+N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hzF: {U32.is_zero(Hp.Qn(Lg.St.cells(M), ca)) == False{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)) == 22 : U32}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.Fn.walk.prj.con(),
    Wk.wk.with_regs(M, [tc, ca, ce, U32.from_nat(List.length(&2, A.Ag, e)), 0, ca, Hp.Fd(2n, Lg.St.cells(M), ca), Hp.Qn(Lg.St.cells(M), ca), b8, b9, b10, b11, b12, b13, b14, Hp.Tg(Lg.St.cells(M), Hp.Fd(2n, Lg.St.cells(M), ca)), 0]),
    I.Cells.bytes(Hp.Cx.fi(x), N),
    s4 => Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.do([WP.wp.prj_when_u()]), s4, I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
        s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.Prj{h}, e, Con{A.Ag{q, k, ax}, rest}), s3), Lg.No), Lg.No),
    Lg.No):
  ?TODO
