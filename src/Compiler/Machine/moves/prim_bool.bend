# compiler: M.read_bool reads a Bool (helper of the prim fast paths)
# ==================================================================
# After M.read_bool(r, dst) on the cell c in r that reads as t, dst holds v;
# v < 2 means t is the Bool v.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_memory_bytes.bend as SB
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ../routines/spec.bend as R
import ../memory/spec.bend as Me
import ../prims/spec.bend as Pr
import ./spec.bend as Mv
import ./ev.bend as MvE
import ../header/impl.bend as HsP
import ../logic/impl.bend as LgP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC
import ../image/impl.bend as IP
import ../routines/prims.bend as RP
import ../routines/dec.bend as RD
import ../memory/impl.bend as MeP
import ../routines/copy.bend as RC
import ../routines/copy_slow.bend as RCS
import ../routines/walk_go.bend as RW
import ../routines/input.bend as RIn
import ./ret.bend as Ret
import ./call.bend as MvC
import ../prims/impl.bend as PrP
import ../../Codegen/sem_inline_prims.bend as IPr
import ../routines/out.bend as RO
import ./prim_paths.bend as PP

def ppb.file() -> Unit:
  Unit{}

# what dst says of t
def ppb.B(+t: Bk.Term, +v: U32) -> Type:
  Or({U32.is_lt(v, 2) == False{} : Bool}, (&bb:Bool -> Pair({v == Bool.to_u32(bb) : U32}, {t == Pr.T.bool(bb) : Bk.Term})))

# M.read_bool's parts
def ppb.s_if2(+dst: Nat) -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.true())), Mc.M.set(dst, Mc.M.c(1)),
    Mc.M.if(Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.false())), Mc.M.set(dst, Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(2))))

def ppb.s_lab(+r: Nat, +dst: Nat) -> Cr.Cir.Stmt:
  Mc.M.do([Mc.M.set(dst, Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(r)))), ppb.s_if2(dst)])

def ppb.c_lab(+r: Nat) -> Cr.Cir.Expr:
  Mc.M.and(Mc.M.last(r), Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(r))), Mc.M.c(Mc.T.lab())))

def ppb.s_pair(+r: Nat, +dst: Nat) -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.pair(r), Mc.M.if(ppb.c_lab(r), ppb.s_lab(r, dst), Mc.M.set(dst, Mc.M.c(2))), Mc.M.set(dst, Mc.M.c(2)))

# two reads of one cell give one term
def ppb.tm_uniq(+g1: Nat, +g2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t1: Bk.Term, +t2: Bk.Term,
  +e1: {Hp.V.tm(g1, x, m, c, d) == Some{t1} : Maybe<&2, Bk.Term>},
  +e2: {Hp.V.tm(g2, x, m, c, d) == Some{t2} : Maybe<&2, Bk.Term>}) -> {t1 == t2 : Bk.Term}:
  +f1 = Hp.view.more(g1, g2, x, m, c, d, t1, e1)
  +f2 = RO.out.tr(Nat, z => {Hp.V.tm(z, x, m, c, d) == Some{t2} : Maybe<&2, Bk.Term>}, Nat.add(g2, g1), Nat.add(g1, g2),
    MvC.cl.add_comm(g2, g1), Hp.view.more(g2, g1, x, m, c, d, t2, e2))
  HpV.view.maybe.inj(Bk.Term, t1, t2, Equal.trans(Maybe<&2, Bk.Term>, Some{t1}, Hp.V.tm(Nat.add(g1, g2), x, m, c, d), Some{t2},
    Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(Nat.add(g1, g2), x, m, c, d), Some{t1}, f1), f2))

# the image cells True and False read as the Bools
def ppb.img_t(+x: Hp.Cx, +m: Cr.Cir.Cells, +gl: Nat, +c: U32, +t: Bk.Term, bb: Bool,
  +hi: {Hp.ImgOK(x, m) == True{} : Bool},
  +htm: {Hp.V.tm(gl, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +ec: {c == Bool.pick(U32, bb, Mc.I.true(), Mc.I.false()) : U32}) -> {t == Pr.T.bool(bb) : Bk.Term}:
  match bb:
    case True{}:
      +g = U32.to_nat(Hp.Cx.im(x))
      +htm2 = RO.out.tr(U32, z => {Hp.V.tm(gl, x, m, z, 0n) == Some{t} : Maybe<&2, Bk.Term>}, c, Mc.I.true(), ec, htm)
      PP.pp.img_ats(x, m, hi, {t == Pr.T.bool(True{}) : Bk.Term},
        +_ => +ht => +_ => +_ => +_ => +_ => +_ =>
          +his = K.bool.and_r(Hp.Fl(m, Mc.I.true(), Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, Mc.I.true(), 0n), Pg.Program.bit(True{})),
            K.bool.and_l(Hp.Fl(m, Mc.I.true(), Mc.F.static()) && Hp.V.is(Hp.V.tm(g, x, m, Mc.I.true(), 0n), Pg.Program.bit(True{})),
              Hp.ImgOK.within(Hp.V.cells(g, m, Mc.I.true()), x), ht))
          ppb.tm_uniq(gl, g, x, m, Mc.I.true(), 0n, t, Pg.Program.bit(True{}), htm2,
            RO.out.v_is_ok(Hp.V.tm(g, x, m, Mc.I.true(), 0n), Pg.Program.bit(True{}), his)))
    case False{}:
      +g = U32.to_nat(Hp.Cx.im(x))
      +htm2 = RO.out.tr(U32, z => {Hp.V.tm(gl, x, m, z, 0n) == Some{t} : Maybe<&2, Bk.Term>}, c, Mc.I.false(), ec, htm)
      PP.pp.img_ats(x, m, hi, {t == Pr.T.bool(False{}) : Bk.Term},
        +_ => +_ => +hf => +_ => +_ => +_ => +_ =>
          +his = K.bool.and_r(Hp.Fl(m, Mc.I.false(), Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, Mc.I.false(), 0n), Pg.Program.bit(False{})),
            K.bool.and_l(Hp.Fl(m, Mc.I.false(), Mc.F.static()) && Hp.V.is(Hp.V.tm(g, x, m, Mc.I.false(), 0n), Pg.Program.bit(False{})),
              Hp.ImgOK.within(Hp.V.cells(g, m, Mc.I.false()), x), hf))
          ppb.tm_uniq(gl, g, x, m, Mc.I.false(), 0n, t, Pg.Program.bit(False{}), htm2,
            RO.out.v_is_ok(Hp.V.tm(g, x, m, Mc.I.false(), 0n), Pg.Program.bit(False{}), his)))

def ppb.q1_of(q: Bk.Quan, +h: {RO.out.is_q1(q) == True{} : Bool}) -> {q == Bk.Quan.Q1{} : Bk.Quan}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({Bk.Quan.Q0{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      K.bool.ff({Bk.Quan.Q2{} == Bk.Quan.Q1{} : Bk.Quan}, h)

def ppb.tup_elim(t: Bk.Term, +h: {RO.out.is_q1_tup(t) == True{} : Bool}, -G: Type,
  cont: @+q: Bk.Quan -> @+a1: Bk.Term -> @+a2: Bk.Term -> @+et: {t == Bk.Term.Tup{q, a1, a2} : Bk.Term} ->
    @+hq: {RO.out.is_q1(q) == True{} : Bool} -> G) -> G:
  match t:
    case Bk.Term.Tup{+q, +a1, +a2}: cont(q, a1, a2, {==}, h)
    case Bk.Term.Var{_}: K.bool.ff(G, h)
    case Bk.Term.Ref{_}: K.bool.ff(G, h)
    case Bk.Term.Ann{_, _}: K.bool.ff(G, h)
    case Bk.Term.Let{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Typ{_}: K.bool.ff(G, h)
    case Bk.Term.Min{_, _}: K.bool.ff(G, h)
    case Bk.Term.All{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Lam{_, _}: K.bool.ff(G, h)
    case Bk.Term.App{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Sig{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Prj{_}: K.bool.ff(G, h)
    case Bk.Term.Enu{_}: K.bool.ff(G, h)
    case Bk.Term.Lab{_}: K.bool.ff(G, h)
    case Bk.Term.Mat{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Efq{}: K.bool.ff(G, h)
    case Bk.Term.Eql{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Rfl{}: K.bool.ff(G, h)
    case Bk.Term.Rwt{_, _, _}: K.bool.ff(G, h)

# Tup{q, a1, a2} with q = Q1, a1 = Lab{nm}, a2 = Lab{unit} is the Bool bb
def ppb.bit_eq(+t: Bk.Term, +q: Bk.Quan, +a1: Bk.Term, +a2: Bk.Term, +kk: List<&2, Word(8n)>, +nm: List<&2, Word(8n)>, +bb: Bool,
  +et: {t == Bk.Term.Tup{q, a1, a2} : Bk.Term},
  +hq: {RO.out.is_q1(q) == True{} : Bool},
  +ea1: {a1 == Bk.Term.Lab{kk} : Bk.Term},
  +ek: {kk == nm : List<&2, Word(8n)>},
  +ea2: {a2 == Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term},
  +eb: {Pr.T.bool(bb) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{nm}, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term}) ->
  {t == Pr.T.bool(bb) : Bk.Term}:
  +T0 = {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{nm}, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term}
  +eq1 = ppb.q1_of(q, hq)
  +h0 : {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{nm}, Bk.Term.Lab{Pg.Program.name.unit()}} == T0 : Bk.Term} = {==}
  +h1 = RO.out.tr(Bk.Quan, z => {Bk.Term.Tup{z, Bk.Term.Lab{nm}, Bk.Term.Lab{Pg.Program.name.unit()}} == T0 : Bk.Term},
    Bk.Quan.Q1{}, q, Equal.sym(Bk.Quan, q, Bk.Quan.Q1{}, eq1), h0)
  +ea1n = Equal.trans(Bk.Term, a1, Bk.Term.Lab{kk}, Bk.Term.Lab{nm}, ea1,
    Equal.cong(List<&2, Word(8n)>, Bk.Term, z => Bk.Term.Lab{z}, kk, nm, ek))
  +h2 = RO.out.tr(Bk.Term, z => {Bk.Term.Tup{q, z, Bk.Term.Lab{Pg.Program.name.unit()}} == T0 : Bk.Term},
    Bk.Term.Lab{nm}, a1, Equal.sym(Bk.Term, a1, Bk.Term.Lab{nm}, ea1n), h1)
  +h3 = RO.out.tr(Bk.Term, z => {Bk.Term.Tup{q, a1, z} == T0 : Bk.Term},
    Bk.Term.Lab{Pg.Program.name.unit()}, a2, Equal.sym(Bk.Term, a2, Bk.Term.Lab{Pg.Program.name.unit()}, ea2), h2)
  Equal.trans(Bk.Term, t, Bk.Term.Tup{q, a1, a2}, Pr.T.bool(bb), et,
    Equal.trans(Bk.Term, Bk.Term.Tup{q, a1, a2}, T0, Pr.T.bool(bb), h3, Equal.sym(Bk.Term, Pr.T.bool(bb), T0, eb)))

# RO.out.eval_is_lab_expr without RO.Out.St
def ppb.eval_is_lab(+x: Hp.Cx, +st: Cr.Cir.State, +e: Cr.Cir.Expr, +g: Nat, +c: U32, +t: Bk.Term, +i: U32, +name: List<&2, Word(8n)>,
  +he: {Cr.Cir.eval(e, st) == Some{c} : Maybe<&2, U32>},
  +ho: RO.Out.OkCell(x, Lg.St.cells(st), Lg.St.next(st), Lg.St.first(st), Lg.St.image(st), g, c, t),
  +hk: RO.Out.KLab.ok(Hp.Cx.ks(x), i, name)) ->
  {Cr.Cir.eval(Mc.M.is_lab(e, i), st) == Some{Bool.to_u32(RO.out.is_lab_eq(t, name))} : Maybe<&2, U32>}:
  +m = Lg.St.cells(st)
  +htm = RO.out.ok_tm(x, m, Lg.St.next(st), Lg.St.first(st), Lg.St.image(st), g, c, t, ho)
  +hc : {Lg.St.is_cell(st, c) == True{} : Bool} = RO.out.ok_is_cell(x, m, Lg.St.next(st), Lg.St.first(st), Lg.St.image(st), g, c, t, ho)
  +ef0 = MvC.cl.eval_field(0n, e, st, c, he, hc)
  +ef2 = MvC.cl.eval_field(2n, e, st, c, he, hc)
  +etg = MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.f(0n, e), Mc.M.c(63), st, Hp.Fd(0n, m, c), 63, ef0, {==})
  +el1 = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(e), Mc.M.c(13), st, Hp.Tg(m, c), 13, etg, {==})
  +el2 = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.f(2n, e), Mc.M.c(i), st, Hp.Fd(2n, m, c), i, ef2, {==})
  +eand2 = PP.pp.ev_and(Mc.M.eq(Mc.M.tag(e), Mc.M.c(13)), Mc.M.eq(Mc.M.f(2n, e), Mc.M.c(i)), st,
    U32.is_eq(Hp.Tg(m, c), 13), U32.is_eq(Hp.Fd(2n, m, c), i), el1, el2)
  +eand3 = RO.out.tr(Bool, bq => {Cr.Cir.eval(Mc.M.is_lab(e, i), st) == Some{Bool.to_u32(Bool.and(bq, U32.is_eq(Hp.Fd(2n, m, c), i)))} : Maybe<&2, U32>},
    U32.is_eq(Hp.Tg(m, c), 13), RO.out.is_lab(t), RO.out.lab_test(x, m, g, c, t, htm), eand2)
  RO.out.eval_is_lab_fin(t, x, m, st, e, g, c, i, name, htm, hk, eand3)

# the continuation of the read
def ppb.KT(+u: Cr.Cir.State, +r: Nat, +dst: Nat, +c: U32, +t: Bk.Term, -Q: Cr.Cir.State -> Type, -P: Cr.Cir.State -> Type) -> Type:
  @+v: U32 -> @+s2: Cr.Cir.State -> P(s2) -> @+hv: {Lg.Reg(s2, dst) == Some{v} : Maybe<&2, U32>} ->
     @+hc: {Lg.St.cells(s2) == Lg.St.cells(u) : Cr.Cir.Cells} ->
     @+hr2: {Lg.Reg(s2, r) == Some{c} : Maybe<&2, U32>} ->
     Or({U32.is_lt(v, 2) == False{} : Bool}, (&bb:Bool -> Pair({v == Bool.to_u32(bb) : U32}, {t == Pr.T.bool(bb) : Bk.Term}))) -> Q(s2)

def ppb.CL(+dst: Nat, -P: Cr.Cir.State -> Type) -> Type:
  @+s: Cr.Cir.State -> @+v: U32 -> P(s) -> P(Lg.St.set(s, dst, v))

def ppb.set_set(u: Cr.Cir.State, +d: Nat, +w: U32, +v: U32) ->
  {Lg.St.set(Lg.St.set(u, d, w), d, v) == Lg.St.set(u, d, v) : Cr.Cir.State}:
  match u:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      Equal.cong(List<&2, U32>, Cr.Cir.State, z => Cr.Cir.State{z, cells, free, next, first, image, pages, limit, input, out, outn},
        List.set(&2, U32, List.set(&2, U32, regs, d, w), d, v), List.set(&2, U32, regs, d, v), MvC.cl.list_set_set(U32, regs, d, w, v))

# dst = v (a constant) in the state u0, the read so far kept
def ppb.fin(+funcs: List<&2, Cr.Cir.Func>, +u: Cr.Cir.State, +u0: Cr.Cir.State, +r: Nat, +dst: Nat, +c: U32, +t: Bk.Term, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, -P: Cr.Cir.State -> Type, +v: U32,
  +hr0: {Lg.Reg(u0, r) == Some{c} : Maybe<&2, U32>},
  +hne: {Nat.is_eq(dst, r) == False{} : Bool},
  +hlt0: {Nat.is_lt(dst, Lg.St.nregs(u0)) == True{} : Bool},
  +hc0: {Lg.St.cells(u0) == Lg.St.cells(u) : Cr.Cir.Cells},
  +ess: {Lg.St.set(u0, dst, v) == Lg.St.set(u, dst, v) : Cr.Cir.State},
  pk: Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P))),
  hb: ppb.B(t, v)) ->
  Lg.Tot.with(funcs, Mc.M.set(dst, Mc.M.c(v)), u0, b, Q, H):
  (p0, ck) = pk
  (cl, k) = ck
  MvC.cl.tot_set(funcs, dst, Mc.M.c(v), u0, b, Q, H, v, {==}, hlt0,
    k(v, Lg.St.set(u0, dst, v),
      RO.out.tr(Cr.Cir.State, P, Lg.St.set(u, dst, v), Lg.St.set(u0, dst, v),
        Equal.sym(Cr.Cir.State, Lg.St.set(u0, dst, v), Lg.St.set(u, dst, v), ess), cl(u, v, p0)), MvC.cl.reg_set_eq(u0, dst, v, hlt0),
      Equal.trans(Cr.Cir.Cells, Lg.St.cells(Lg.St.set(u0, dst, v)), Lg.St.cells(u0), Lg.St.cells(u), PP.pp.cells_set(u0, dst, v), hc0),
      PP.pp.reg_keep(u0, dst, v, r, c, hlt0, hne, hr0), hb))

# the Lab branch: dst = the name of the label in field 2, then 1, 0 or 2
def ppb.lab_case(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +r: Nat, +dst: Nat, +c: U32, +t: Bk.Term, +gl: Nat, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, -P: Cr.Cir.State -> Type,
  +hr: {Lg.Reg(u, r) == Some{c} : Maybe<&2, U32>},
  +hne: {Nat.is_eq(dst, r) == False{} : Bool},
  +hlt: {Nat.is_lt(dst, Lg.St.nregs(u)) == True{} : Bool},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +q: Bk.Quan, +a1: Bk.Term, +a2: Bk.Term, +f: Nat,
  +et: {t == Bk.Term.Tup{q, a1, a2} : Bk.Term},
  +hq: {RO.out.is_q1(q) == True{} : Bool},
  +hcell: {Lg.St.is_cell(u, c) == True{} : Bool},
  +hoa: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f, Hp.Fd(2n, Lg.St.cells(u), c), a1),
  +hl: {Bool.and(RO.out.is_lab_eq(a2, Pg.Program.name.unit()), RO.out.is_lab(a1)) == True{} : Bool},
  +kt: RO.Out.KLab.ok(Hp.Cx.ks(x), Mc.N.true(), Pg.Program.name.true()),
  +kf: RO.Out.KLab.ok(Hp.Cx.ks(x), Mc.N.false(), Pg.Program.name.false()),
  pk: Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P)))) ->
  Lg.Tot.with(funcs, ppb.s_lab(r, dst), u, b, Q, H):
  +m = Lg.St.cells(u)
  +c2 = Hp.Fd(2n, m, c)
  +hc2 : {Lg.St.is_cell(u, c2) == True{} : Bool} = RO.out.ok_is_cell(x, m, Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f, c2, a1, hoa)
  +htm1 = RO.out.ok_tm(x, m, Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), f, c2, a1, hoa)
  +ef2 = MvC.cl.eval_field(2n, Mc.M.g(r), u, c, hr, hcell)
  +w = Hp.Fd(2n, m, c2)
  +ew = MvC.cl.eval_field(2n, Mc.M.f(2n, Mc.M.g(r)), u, c2, ef2, hc2)
  +hl2 = K.bool.and_l(RO.out.is_lab_eq(a2, Pg.Program.name.unit()), RO.out.is_lab(a1), hl)
  +hl1 = K.bool.and_r(RO.out.is_lab_eq(a2, Pg.Program.name.unit()), RO.out.is_lab(a1), hl)
  +ea2 = Ret.rt.tp.is_lab_eq_true(a2, Pg.Program.name.unit(), hl2)
  +hl1t = RO.out.tr(Bool, z => {z == True{} : Bool}, RO.out.is_lab(a1), U32.is_eq(Hp.V.tag(a1), 13),
    Equal.sym(Bool, U32.is_eq(Hp.V.tag(a1), 13), RO.out.is_lab(a1), RO.out.v_tag_is_lab(a1)), hl1)
  Ret.rt.tp.term_lab_elim(a1, hl1t, Lg.Tot.with(funcs, ppb.s_lab(r, dst), u, b, Q, H), +kk => +ea1 =>
    +htm1k = RO.out.tr(Bk.Term, z => {Hp.V.tm(f, x, m, c2, 0n) == Some{z} : Maybe<&2, Bk.Term>}, a1, Bk.Term.Lab{kk}, ea1, htm1)
    +lct = RO.out.lab_cmp(f, x, m, c2, kk, Mc.N.true(), Pg.Program.name.true(), htm1k, kt)
    +lcf = RO.out.lab_cmp(f, x, m, c2, kk, Mc.N.false(), Pg.Program.name.false(), htm1k, kf)
    +u1 = Lg.St.set(u, dst, w)
    +hlt1 = RO.out.tr(Nat, z => {Nat.is_lt(dst, z) == True{} : Bool}, Lg.St.nregs(u), Lg.St.nregs(u1),
      Equal.sym(Nat, Lg.St.nregs(u1), Lg.St.nregs(u), Lg.nregs.set(u, dst, w)), hlt)
    +hr1 = PP.pp.reg_keep(u, dst, w, r, c, hlt, hne, hr)
    +hc1 = PP.pp.cells_set(u, dst, w)
    +ew1 = MvC.cl.reg_set_eq(u, dst, w, hlt)
    -F1 = Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P)))
    MvC.cl.tot_seq_set(funcs, dst, Mc.M.f(2n, Mc.M.f(2n, Mc.M.g(r))), Mc.M.do([ppb.s_if2(dst)]), u, b, Q, H, w, ew, hlt,
      PP.pp.seq_nop(funcs, ppb.s_if2(dst), u1, b, Q, H,
        PP.pp.if_bf(funcs, Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.true())), Mc.M.set(dst, Mc.M.c(1)),
          Mc.M.if(Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.false())), Mc.M.set(dst, Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(2))),
          u1, b, Q, H, U32.is_eq(w, Mc.N.true()),
          MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(dst), Mc.M.c(Mc.N.true()), u1, w, Mc.N.true(), ew1, {==}), F1,
          +hw => pk1 =>
            +hn = Equal.trans(Bool, Sd.Name.is_eq(kk, Pg.Program.name.true()), U32.is_eq(w, Mc.N.true()), True{},
              Equal.sym(Bool, U32.is_eq(w, Mc.N.true()), Sd.Name.is_eq(kk, Pg.Program.name.true()), lct), hw)
            +etb = ppb.bit_eq(t, q, a1, a2, kk, Pg.Program.name.true(), True{}, et, hq, ea1,
              RO.out.name_eq_ok(kk, Pg.Program.name.true(), hn), ea2, {==})
            ppb.fin(funcs, u, u1, r, dst, c, t, b, Q, H, P, 1, hr1, hne, hlt1, hc1, ppb.set_set(u, dst, w, 1), pk1,
              Inr{(True{}, ({==}, etb))}),
          +hw0 => pk1 =>
            PP.pp.if_bf(funcs, Mc.M.eq(Mc.M.g(dst), Mc.M.c(Mc.N.false())), Mc.M.set(dst, Mc.M.c(0)), Mc.M.set(dst, Mc.M.c(2)),
              u1, b, Q, H, U32.is_eq(w, Mc.N.false()),
              MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(dst), Mc.M.c(Mc.N.false()), u1, w, Mc.N.false(), ew1, {==}), F1,
              +hw => pk2 =>
                +hn = Equal.trans(Bool, Sd.Name.is_eq(kk, Pg.Program.name.false()), U32.is_eq(w, Mc.N.false()), True{},
                  Equal.sym(Bool, U32.is_eq(w, Mc.N.false()), Sd.Name.is_eq(kk, Pg.Program.name.false()), lcf), hw)
                +etb = ppb.bit_eq(t, q, a1, a2, kk, Pg.Program.name.false(), False{}, et, hq, ea1,
                  RO.out.name_eq_ok(kk, Pg.Program.name.false(), hn), ea2, {==})
                ppb.fin(funcs, u, u1, r, dst, c, t, b, Q, H, P, 0, hr1, hne, hlt1, hc1, ppb.set_set(u, dst, w, 0), pk2,
                  Inr{(False{}, ({==}, etb))}),
              +_ => pk2 =>
                ppb.fin(funcs, u, u1, r, dst, c, t, b, Q, H, P, 2, hr1, hne, hlt1, hc1, ppb.set_set(u, dst, w, 2), pk2, Inl{{==}}), pk1),
          pk))))

# the pair branch, once t is a Q1 Tup
def ppb.pair_tup(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +r: Nat, +dst: Nat, +c: U32, +t: Bk.Term, +gl: Nat, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, -P: Cr.Cir.State -> Type,
  +hr: {Lg.Reg(u, r) == Some{c} : Maybe<&2, U32>},
  +hne: {Nat.is_eq(dst, r) == False{} : Bool},
  +hlt: {Nat.is_lt(dst, Lg.St.nregs(u)) == True{} : Bool},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +q: Bk.Quan, +a1: Bk.Term, +a2: Bk.Term,
  +et: {t == Bk.Term.Tup{q, a1, a2} : Bk.Term},
  +hq: {RO.out.is_q1(q) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(u), c) == 10 : U32},
  +hcell: {Lg.St.is_cell(u, c) == True{} : Bool},
  +hoT: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gl, c, Bk.Term.Tup{q, a1, a2}),
  pk: Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P)))) ->
  Lg.Tot.with(funcs, Mc.M.if(ppb.c_lab(r), ppb.s_lab(r, dst), Mc.M.set(dst, Mc.M.c(2))), u, b, Q, H):
  +m = Lg.St.cells(u)
  +nx = Lg.St.next(u)
  +fi = Lg.St.first(u)
  +im = Lg.St.image(u)
  -G = Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P))) -> Lg.Tot.with(funcs, Mc.M.if(ppb.c_lab(r), ppb.s_lab(r, dst), Mc.M.set(dst, Mc.M.c(2))), u, b, Q, H)
  RO.out.ok_tup_kids(x, m, nx, fi, im, gl, c, q, a1, a2, hoT, etg, G, +f => +eg => +hoa => +hob =>
    +c2 = Hp.Fd(2n, m, c)
    +c3 = Hp.Fd(3n, m, c)
    +hc2 : {Lg.St.is_cell(u, c2) == True{} : Bool} = RO.out.ok_is_cell(x, m, nx, fi, im, f, c2, a1, hoa)
    +htm1 = RO.out.ok_tm(x, m, nx, fi, im, f, c2, a1, hoa)
    +ef2 = MvC.cl.eval_field(2n, Mc.M.g(r), u, c, hr, hcell)
    +ef3 = MvC.cl.eval_field(3n, Mc.M.g(r), u, c, hr, hcell)
    Ret.rt.tp.img_fixed(x, m, hi, G, h307 => h_unit_l => h_con_l => h_wnil_l => h_wcon_l => h_true_l => h_false_l => h_u32_l => h_zero_l => h_succ_l => h_wnil_a => h_zero_a =>
      +gi = U32.to_nat(Hp.Cx.im(x))
      +ku = RO.out.klab_of(gi, x, m, Mc.N.unit(), Pg.Program.name.unit(), h_unit_l)
      +kt = RO.out.klab_of(gi, x, m, Mc.N.true(), Pg.Program.name.true(), h_true_l)
      +kf = RO.out.klab_of(gi, x, m, Mc.N.false(), Pg.Program.name.false(), h_false_l)
      +el = ppb.eval_is_lab(x, u, Mc.M.f(3n, Mc.M.g(r)), f, c3, a2, Mc.N.unit(), Pg.Program.name.unit(), ef3, hob, ku)
      +ef20 = MvC.cl.eval_field(0n, Mc.M.f(2n, Mc.M.g(r)), u, c2, ef2, hc2)
      +etg2 = MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.f(2n, Mc.M.g(r))), Mc.M.c(63), u, Hp.Fd(0n, m, c2), 63, ef20, {==})
      +eq2 = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.f(2n, Mc.M.g(r))), Mc.M.c(Mc.T.lab()), u, Hp.Tg(m, c2), 13, etg2, {==})
      +eq2b = RO.out.tr(Bool, bq => {Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(r))), Mc.M.c(Mc.T.lab())), u) == Some{Bool.to_u32(bq)} : Maybe<&2, U32>},
        U32.is_eq(Hp.Tg(m, c2), 13), RO.out.is_lab(a1), RO.out.lab_test(x, m, f, c2, a1, htm1), eq2)
      +ec = PP.pp.ev_and(Mc.M.last(r), Mc.M.eq(Mc.M.tag(Mc.M.f(2n, Mc.M.g(r))), Mc.M.c(Mc.T.lab())), u,
        RO.out.is_lab_eq(a2, Pg.Program.name.unit()), RO.out.is_lab(a1), el, eq2b)
      pk0 =>
      PP.pp.if_bf(funcs, ppb.c_lab(r), ppb.s_lab(r, dst), Mc.M.set(dst, Mc.M.c(2)), u, b, Q, H,
        Bool.and(RO.out.is_lab_eq(a2, Pg.Program.name.unit()), RO.out.is_lab(a1)), ec, Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P))),
        +hl => pk1 => ppb.lab_case(funcs, x, u, r, dst, c, t, gl, b, Q, H, P, hr, hne, hlt, hi, q, a1, a2, f, et, hq, hcell, hoa, hl, kt, kf, pk1),
        +_ => pk1 => ppb.fin(funcs, u, u, r, dst, c, t, b, Q, H, P, 2, hr, hne, hlt, {==}, {==}, pk1, Inl{{==}}), pk0)))(pk)

# the pair branch
def ppb.pair(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +r: Nat, +dst: Nat, +c: U32, +t: Bk.Term, +gl: Nat, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, -P: Cr.Cir.State -> Type,
  +hr: {Lg.Reg(u, r) == Some{c} : Maybe<&2, U32>},
  +hne: {Nat.is_eq(dst, r) == False{} : Bool},
  +hlt: {Nat.is_lt(dst, Lg.St.nregs(u)) == True{} : Bool},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +ho: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gl, c, t),
  pk: Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P)))) ->
  Lg.Tot.with(funcs, ppb.s_pair(r, dst), u, b, Q, H):
  +m = Lg.St.cells(u)
  +nx = Lg.St.next(u)
  +fi = Lg.St.first(u)
  +im = Lg.St.image(u)
  +htm = RO.out.ok_tm(x, m, nx, fi, im, gl, c, t, ho)
  +hcell : {Lg.St.is_cell(u, c) == True{} : Bool} = RO.out.ok_is_cell(x, m, nx, fi, im, gl, c, t, ho)
  +ef0 = MvC.cl.eval_field(0n, Mc.M.g(r), u, c, hr, hcell)
  +eand = MvC.cl.eval_op(Cr.Cir.Op.and{}, Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(255), u, Hp.Fd(0n, m, c), 255, ef0, {==})
  +eeq = MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.and(Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(255)), Mc.M.c(U32.or(Mc.T.tup(), 64)), u,
    U32.and(Hp.Fd(0n, m, c), 255), 74, eand, {==})
  +ep = RO.out.tr(Bool, bq => {Cr.Cir.eval(Mc.M.pair(r), u) == Some{Bool.to_u32(bq)} : Maybe<&2, U32>},
    U32.is_eq(U32.and(Hp.Fd(0n, m, c), 255), 74), RO.out.is_tup_cell(m, c), RO.out.pair_eq(Hp.Fd(0n, m, c)), eeq)
  -G = Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P))) -> Lg.Tot.with(funcs, Mc.M.if(ppb.c_lab(r), ppb.s_lab(r, dst), Mc.M.set(dst, Mc.M.c(2))), u, b, Q, H)
  PP.pp.if_bf(funcs, Mc.M.pair(r), Mc.M.if(ppb.c_lab(r), ppb.s_lab(r, dst), Mc.M.set(dst, Mc.M.c(2))), Mc.M.set(dst, Mc.M.c(2)), u, b, Q, H,
    RO.out.is_tup_cell(m, c), ep, Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P))),
    +ht => pk1 => RO.out.pair_true(x, m, gl, c, t, htm, ht, G, +etg => +hq1 =>
      ppb.tup_elim(t, hq1, G, +q => +a1 => +a2 => +et => +hq => pk2 =>
        ppb.pair_tup(funcs, x, u, r, dst, c, t, gl, b, Q, H, P, hr, hne, hlt, hi, q, a1, a2, et, hq, etg, hcell,
          RO.out.tr(Bk.Term, z => RO.Out.OkCell(x, m, nx, fi, im, gl, c, z), t, Bk.Term.Tup{q, a1, a2}, et, ho), pk2)))(pk1),
    +_ => pk1 => ppb.fin(funcs, u, u, r, dst, c, t, b, Q, H, P, 2, hr, hne, hlt, {==}, {==}, pk1, Inl{{==}}), pk)

# LEMMA: M.read_bool(r, dst) on the cell c in r, that reads as t, sets dst to
# v; v < 2 means t is the Bool v. P (any fact kept by a set of dst) is kept.
def ppb.read_bool_tot(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +u: Cr.Cir.State, +r: Nat, +dst: Nat, +c: U32, +t: Bk.Term, +gl: Nat, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, -P: Cr.Cir.State -> Type,
  +hr: {Lg.Reg(u, r) == Some{c} : Maybe<&2, U32>},
  +hne: {Nat.is_eq(dst, r) == False{} : Bool},
  +hlt: {Nat.is_lt(dst, Lg.St.nregs(u)) == True{} : Bool},
  +hi: {Hp.ImgOK(x, Lg.St.cells(u)) == True{} : Bool},
  +ho: RO.Out.OkCell(x, Lg.St.cells(u), Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gl, c, t),
  p: P(u),
  cl: @+s: Cr.Cir.State -> @+v: U32 -> P(s) -> P(Lg.St.set(s, dst, v)),
  k: @+v: U32 -> @+s2: Cr.Cir.State -> P(s2) -> @+hv: {Lg.Reg(s2, dst) == Some{v} : Maybe<&2, U32>} ->
     @+hc: {Lg.St.cells(s2) == Lg.St.cells(u) : Cr.Cir.Cells} ->
     @+hr2: {Lg.Reg(s2, r) == Some{c} : Maybe<&2, U32>} ->
     Or({U32.is_lt(v, 2) == False{} : Bool}, (&bb:Bool -> Pair({v == Bool.to_u32(bb) : U32}, {t == Pr.T.bool(bb) : Bk.Term}))) -> Q(s2)) ->
  Lg.Tot.with(funcs, Mc.M.read_bool(r, dst), u, b, Q, H):
  +m = Lg.St.cells(u)
  +htm = RO.out.ok_tm(x, m, Lg.St.next(u), Lg.St.first(u), Lg.St.image(u), gl, c, t, ho)
  PP.pp.if_bf(funcs, Mc.M.eq(Mc.M.g(r), Mc.M.c(Mc.I.true())), Mc.M.set(dst, Mc.M.c(1)),
    Mc.M.if(Mc.M.eq(Mc.M.g(r), Mc.M.c(Mc.I.false())), Mc.M.set(dst, Mc.M.c(0)), ppb.s_pair(r, dst)),
    u, b, Q, H, U32.is_eq(c, Mc.I.true()),
    MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(r), Mc.M.c(Mc.I.true()), u, c, Mc.I.true(), hr, {==}), Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P))),
    +h1 => pk1 => ppb.fin(funcs, u, u, r, dst, c, t, b, Q, H, P, 1, hr, hne, hlt, {==}, {==}, pk1,
      Inr{(True{}, ({==}, ppb.img_t(x, m, gl, c, t, True{}, hi, htm, MvC.cl.u32_eq_ok(c, Mc.I.true(), h1))))}),
    +_ => pk1 => PP.pp.if_bf(funcs, Mc.M.eq(Mc.M.g(r), Mc.M.c(Mc.I.false())), Mc.M.set(dst, Mc.M.c(0)), ppb.s_pair(r, dst),
      u, b, Q, H, U32.is_eq(c, Mc.I.false()),
      MvC.cl.eval_op(Cr.Cir.Op.eq{}, Mc.M.g(r), Mc.M.c(Mc.I.false()), u, c, Mc.I.false(), hr, {==}), Pair(P(u), Pair(ppb.CL(dst, P), ppb.KT(u, r, dst, c, t, Q, P))),
      +h0 => pk2 => ppb.fin(funcs, u, u, r, dst, c, t, b, Q, H, P, 0, hr, hne, hlt, {==}, {==}, pk2,
        Inr{(False{}, ({==}, ppb.img_t(x, m, gl, c, t, False{}, hi, htm, MvC.cl.u32_eq_ok(c, Mc.I.false(), h0))))}),
      +_ => pk2 => ppb.pair(funcs, x, u, r, dst, c, t, gl, b, Q, H, P, hr, hne, hlt, hi, ho, pk2), pk1),
    (p, (cl, k)))
