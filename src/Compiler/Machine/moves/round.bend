# compiler: layer B7, round.sim from the move laws
# ================================================
#
# round.sim, proven: Mach.round tests the mode (MInv's mode register), then a
# move law per case of AM.move: by Val(st) (VALUE flag or table former bit) and
# term in mode 0, by the top frame and, at a redex, the function in mode 1.
# Single-step move laws are lifted to NextM/HaltM via am.ok + am.ok_to_multi.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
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
import ./spec.bend as Mv
import ../../Cir/simulation_memory_bytes.bend as SB
import ../logic/impl.bend as LgP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../heap/view.bend as HpV
import ./ev.bend as MvE
import ./ret.bend as MvR
import ./call.bend as MvC

# Kit
# ---

def rd.le_refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      rd.le_refl(p)

def rd.and_l(a: Bool, -b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def rd.or_f_r(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.bool.tf({b == False{} : Bool}, h)

def rd.bool.bang(-P: Bool -> Type, b: Bool, f: @+x: Bool -> P(x)) -> P(b):
  match b:
    case False{}:
      f(False{})
    case True{}:
      f(True{})

def rd.word.bang(+n: Nat, -P: Word(n) -> Type, w: Word(n), f: @+x: Word(n) -> P(x)) -> P(w):
  match n:
    case 0n:
      match w:
        case WNil{}:
          f(WNil{})
    case 1n+p:
      match w:
        case WCon{b, r}:
          rd.bool.bang(b1 => (@+x: Word(1n+p) -> P(x)) -> P(WCon{b1, r}), b, b1 => f1 =>
            rd.word.bang(p, r1 => (@+x: Word(1n+p) -> P(x)) -> P(WCon{b1, r1}), r, r1 => f2 => f2(WCon{b1, r1}))(f1))(f)

def rd.u32.bang(-P: U32 -> Type, u: U32, f: @+x: U32 -> P(x)) -> P(u):
  match u:
    case U32{w}:
      rd.word.bang(32n, w1 => (@+x: U32 -> P(x)) -> P(U32{w1}), w, w1 => f1 => f1(U32{w1}))(f)

# Mb.is says the register's value
def rd.mb(r: Maybe<&2, U32>, +v: U32, +h: {I.Mb.is(r, v) == True{} : Bool}) -> {r == Some{v} : Maybe<&2, U32>}:
  match r:
    case Some{+u}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, u, v, SB.U32.eq(u, v, h))
    case None{}:
      K.bool.ff({None{} == Some{v} : Maybe<&2, U32>}, h)

def rd.v_is(r: Maybe<&2, Bk.Term>, +t: Bk.Term, +h: {Hp.V.is(r, t) == True{} : Bool}) ->
  {r == Some{t} : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+u}:
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h))
    case None{}:
      K.bool.ff({None{} == Some{t} : Maybe<&2, Bk.Term>}, h)

# the mode's test, in mode 0 and in mode 1
def rd.c0(+st: Cr.Cir.State, +e: {Lg.Reg(st, Mc.R.mode()) == Some{0} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.mode()), Mc.M.c(0)), st) == Some{1} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, Mc.R.mode()), Some{0}, e) : {Cr.Cir.eval.op(Cr.Cir.Op.eq{}, _, Some{0}) == Some{1} : Maybe<&2, U32>}
  {==}

def rd.c1(+st: Cr.Cir.State, +e: {Lg.Reg(st, Mc.R.mode()) == Some{1} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.mode()), Mc.M.c(0)), st) == Some{0} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, Mc.R.mode()), Some{1}, e) : {Cr.Cir.eval.op(Cr.Cir.Op.eq{}, _, Some{0}) == Some{0} : Maybe<&2, U32>}
  {==}

# inv.vb and inv.val
# ------------------

def rd.focus_at(+x: Hp.Cx, +st: Cr.Cir.State, +ret: Bool, +t: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{ret, t, fs}) == True{} : Bool}) ->
  {Hp.V.at(x, st, Lg.St.reg(st, Mc.R.focus()), 0n) == Some{t} : Maybe<&2, Bk.Term>}:
  +L = Hp.V.Live(st)
  +c = Lg.St.reg(st, Mc.R.focus())
  +rs = {[Hp.Rt{c, 0n, t}] : List<&2, Hp.Rt>}
  +hh = K.bool.and_r(R.MInv.mode(st, ret), Hp.H(x, st, L, rs, fs, []), iv)
  +h6 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs([], x, st),
    Hp.Cov(x, st, L, rs, fs, []), hh)
  +h5 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st),
    Hp.Chs([], x, st), h6)
  +h4 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st),
    Hp.Frs(fs, x, st), h5)
  +hrts = K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L),
    Hp.Rts(rs, x, st), h4)
  +hr1 = K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) &&
    Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Hp.V.held.at(x, st, c, 0n, t),
    Hp.Rts([], x, st), hrts)
  +hheld = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) &&
    Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
    Hp.V.held.at(x, st, c, 0n, t), hr1)
  +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, 0n), t),
    Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n), hheld)
  rd.v_is(Hp.V.at(x, st, c, 0n), t, hvis)

def rd.chk_p4(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +hchk: {Hp.V.chk(x, m, c, 0n, t) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) == True{} : Bool}:
  +p4 = Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()))
  +p5 = p4 && Hp.V.q.ok(Hp.Qn(m, c), t)
  +p6 = p5 && Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), 0n, t)
  +p7 = p6 && Hp.V.fv.ok(m, c)
  +c7 = K.bool.and_l(p7, Hp.V.st.ok(m, c), hchk)
  +c6 = K.bool.and_l(p6, Hp.V.fv.ok(m, c), c7)
  +c5 = K.bool.and_l(p5, Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), 0n, t), c6)
  K.bool.and_l(p4, Hp.V.q.ok(Hp.Qn(m, c), t), c5)

def Mv.inv.vb(x, st, s, iv):
  match s:
    case A.AS{+ret, +t, +fs}:
      +c = Lg.St.reg(st, Mc.R.focus())
      +m = Lg.St.cells(st)
      +ev = rd.focus_at(x, st, ret, t, fs, iv)
      +hchk = Hp.view.chk(U32.to_nat(Lg.St.next(st)), x, m, c, 0n, t, ev)
      +h4 = rd.chk_p4(x, m, c, t, hchk)
      +h3 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
        Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()), h4)
      K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
        Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), h3)

def rd.cmp_eq_of_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), +e: {x == y : Nat}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case EQ{}:
      {==}
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, (%Equal.sym(Nat, x, y, e) : N.Le(1n+x, _); h)))
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, (%e : N.Le(1n+y, _); h)))

def rd.u32_eq_of_nat(+a: U32, +b: U32, +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  SB.U32.eq(a, b, rd.cmp_eq_of_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e))

def rd.compact_cases_go(n: Nat, +tg: U32, -G: Type,
  +en: {U32.to_nat(tg) == n : Nat},
  hlo: N.Le(19n, n), hhi: N.Le(n, 22n),
  f19: @+e: {tg == 19 : U32} -> G, f20: @+e: {tg == 20 : U32} -> G,
  f21: @+e: {tg == 21 : U32} -> G, f22: @+e: {tg == 22 : U32} -> G) -> G:
  match n:
    case 0n:
      Empty.absurd(G, hlo)
    case 1n:
      Empty.absurd(G, hlo)
    case 2n:
      Empty.absurd(G, hlo)
    case 3n:
      Empty.absurd(G, hlo)
    case 4n:
      Empty.absurd(G, hlo)
    case 5n:
      Empty.absurd(G, hlo)
    case 6n:
      Empty.absurd(G, hlo)
    case 7n:
      Empty.absurd(G, hlo)
    case 8n:
      Empty.absurd(G, hlo)
    case 9n:
      Empty.absurd(G, hlo)
    case 10n:
      Empty.absurd(G, hlo)
    case 11n:
      Empty.absurd(G, hlo)
    case 12n:
      Empty.absurd(G, hlo)
    case 13n:
      Empty.absurd(G, hlo)
    case 14n:
      Empty.absurd(G, hlo)
    case 15n:
      Empty.absurd(G, hlo)
    case 16n:
      Empty.absurd(G, hlo)
    case 17n:
      Empty.absurd(G, hlo)
    case 18n:
      Empty.absurd(G, hlo)
    case 19n:
      f19(rd.u32_eq_of_nat(tg, 19, en))
    case 20n:
      f20(rd.u32_eq_of_nat(tg, 20, en))
    case 21n:
      f21(rd.u32_eq_of_nat(tg, 21, en))
    case 22n:
      f22(rd.u32_eq_of_nat(tg, 22, en))
    case 23n+p:
      Empty.absurd(G, hhi)

def rd.compact_cases(+tg: U32, -G: Type, +hc: {U32.is_le(19, tg) && U32.is_le(tg, 22) == True{} : Bool},
  f19: @+e: {tg == 19 : U32} -> G, f20: @+e: {tg == 20 : U32} -> G,
  f21: @+e: {tg == 21 : U32} -> G, f22: @+e: {tg == 22 : U32} -> G) -> G:
  +hlo = N.rel_le(U32.cmp(19, tg), 19n, U32.to_nat(tg), N.U32.rel(19, tg),
    N.toT(U32.is_le(19, tg), K.bool.and_l(U32.is_le(19, tg), U32.is_le(tg, 22), hc)))
  +hhi = N.rel_le(U32.cmp(tg, 22), U32.to_nat(tg), 22n, N.U32.rel(tg, 22),
    N.toT(U32.is_le(tg, 22), K.bool.and_r(U32.is_le(19, tg), U32.is_le(tg, 22), hc)))
  rd.compact_cases_go(U32.to_nat(tg), tg, G, {==}, hlo, hhi, f19, f20, f21, f22)

def rd.compact_former(+tg: U32, +hc: {U32.is_le(19, tg) && U32.is_le(tg, 22) == True{} : Bool}) ->
  {Hs.Tbl.former(tg) == True{} : Bool}:
  rd.compact_cases(tg, {Hs.Tbl.former(tg) == True{} : Bool}, hc,
    e => (%Equal.sym(U32, tg, 19, e) : {Hs.Tbl.former(_) == True{} : Bool}; {==}),
    e => (%Equal.sym(U32, tg, 20, e) : {Hs.Tbl.former(_) == True{} : Bool}; {==}),
    e => (%Equal.sym(U32, tg, 21, e) : {Hs.Tbl.former(_) == True{} : Bool}; {==}),
    e => (%Equal.sym(U32, tg, 22, e) : {Hs.Tbl.former(_) == True{} : Bool}; {==}))

def rd.vals_bit(+ds: List<&2, Bk.Def>, b: Bool) -> {El.Eval.vals(ds, Pg.Program.bit(b), False{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def rd.vals_word(+ds: List<&2, Bk.Def>, n: Nat, +v: U32) -> {El.Eval.vals(ds, Hp.V.word(n, v), False{}) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +b = U32.is_ne(U32.and(v, 1), 0)
      +hb = rd.vals_bit(ds, b)
      +hp = rd.vals_word(ds, p, U32.shrn(v, 1n))
      K.bool.and_i(El.Eval.vals(ds, Pg.Program.bit(b), False{}),
        El.Eval.vals(ds, Hp.V.word(p, U32.shrn(v, 1n)), False{}) && True{},
        hb, K.bool.and_i(El.Eval.vals(ds, Hp.V.word(p, U32.shrn(v, 1n)), False{}), True{}, hp, {==}))

def rd.vals_u32(+ds: List<&2, Bk.Def>, +v: U32) -> {El.Eval.vals(ds, Hp.V.u32(v), False{}) == True{} : Bool}:
  K.bool.and_i(El.Eval.vals(ds, Hp.V.word(32n, v), False{}), True{}, rd.vals_word(ds, 32n, v), {==})

def rd.vals_nat(+ds: List<&2, Bk.Def>, n: Nat) -> {El.Eval.vals(ds, Hp.V.nat(n), False{}) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      K.bool.and_i(El.Eval.vals(ds, Hp.V.nat(p), False{}), True{}, rd.vals_nat(ds, p), {==})

def rd.vals_of_former_tag(+ds: List<&2, Bk.Def>, t: Bk.Term, +hf: {Hs.Tbl.former(Hp.V.tag(t)) == True{} : Bool}) ->
  {El.Eval.vals(ds, t, False{}) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, hf)
    case Bk.Term.Ref{_}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, hf)
    case Bk.Term.Ann{_, _}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, hf)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, hf)
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, hf)
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, hf)
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, hf)
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff({El.Eval.vals(ds, t, False{}) == True{} : Bool}, hf)

def rd.former_not_tbl(t: Bk.Term, +hf: {Hs.Tbl.former(Hp.V.tag(t)) == False{} : Bool}) ->
  {A.AM.former(t) == False{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      K.bool.tf({A.AM.former(t) == False{} : Bool}, hf)
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      K.bool.tf({A.AM.former(t) == False{} : Bool}, hf)
    case Bk.Term.Lam{_, _}:
      K.bool.tf({A.AM.former(t) == False{} : Bool}, hf)
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      K.bool.tf({A.AM.former(t) == False{} : Bool}, hf)
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      K.bool.tf({A.AM.former(t) == False{} : Bool}, hf)
    case Bk.Term.Enu{_}:
      K.bool.tf({A.AM.former(t) == False{} : Bool}, hf)
    case Bk.Term.Lab{_}:
      K.bool.tf({A.AM.former(t) == False{} : Bool}, hf)
    case Bk.Term.Mat{_, _, _}:
      K.bool.tf({A.AM.former(t) == False{} : Bool}, hf)
    case Bk.Term.Efq{}:
      K.bool.tf({A.AM.former(t) == False{} : Bool}, hf)
    case Bk.Term.Eql{_, _, _}:
      K.bool.tf({A.AM.former(t) == False{} : Bool}, hf)
    case Bk.Term.Rfl{}:
      K.bool.tf({A.AM.former(t) == False{} : Bool}, hf)
    case Bk.Term.Rwt{_, _, _}:
      {==}

def rd.vals_of_former(+x: Hp.Cx, +st: Cr.Cir.State, +ret: Bool, +t: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{ret, t, fs}) == True{} : Bool},
  +hf: {Hs.Tbl.former(Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus()))) == True{} : Bool}) ->
  {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool}:
  +c = Lg.St.reg(st, Mc.R.focus())
  +m = Lg.St.cells(st)
  +g = U32.to_nat(Lg.St.next(st))
  +tg = Hp.Tg(m, c)
  +ev = rd.focus_at(x, st, ret, t, fs, iv)
  +etg = Hp.view.tag(g, x, m, c, 0n, t, ev)
  K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22), {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool},
    hc => rd.compact_cases(tg, {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool}, hc,
      e19 => (
        +ew = Pair.snd({Hp.V.word.ok(Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)) == True{} : Bool},
          {t == Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c)) : Bk.Term},
          Hp.view.word(g, x, m, c, 0n, t, ev, e19))
        %Equal.sym(Bk.Term, t, Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c)), ew) :
          {El.Eval.vals(Hp.Cx.ds(x), _, False{}) == True{} : Bool}
        rd.vals_word(Hp.Cx.ds(x), U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c))),
      e20 => (
        +eu = Hp.view.u32(g, x, m, c, 0n, t, ev, e20)
        %Equal.sym(Bk.Term, t, Hp.V.u32(Hp.Fd(2n, m, c)), eu) :
          {El.Eval.vals(Hp.Cx.ds(x), _, False{}) == True{} : Bool}
        rd.vals_u32(Hp.Cx.ds(x), Hp.Fd(2n, m, c))),
      e21 => (
        +en = Hp.view.nat(g, x, m, c, 0n, t, ev, e21)
        %Equal.sym(Bk.Term, t, Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c))), en) :
          {El.Eval.vals(Hp.Cx.ds(x), _, False{}) == True{} : Bool}
        rd.vals_nat(Hp.Cx.ds(x), U32.to_nat(Hp.Fd(2n, m, c)))),
      e22 => (
        +hchk = Hp.view.chk(g, x, m, c, 0n, t, ev)
        +h4 = rd.chk_p4(x, m, c, t, hchk)
        +hcon = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
          (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
          Bool.not(U32.is_eq(tg, Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()), h4)
        +hvb = {(%e22 : {Bool.not(U32.is_eq(_, Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()) == True{} : Bool}; hcon) :
          {Hp.Fl(m, c, Mc.F.value()) == True{} : Bool}}
        +hinv = Mv.inv.vb(x, st, A.AS{ret, t, fs}, iv)
        (%hvb : {Bool.not(_) || El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool}; hinv))),
    hnc => (
      +et = {(%hnc : {Bool.pick(U32, _, 10, tg) == Hp.V.tag(t) : U32}; etg) : {tg == Hp.V.tag(t) : U32}}
      +hf2 = {(%et : {Hs.Tbl.former(_) == True{} : Bool}; hf) : {Hs.Tbl.former(Hp.V.tag(t)) == True{} : Bool}}
      rd.vals_of_former_tag(Hp.Cx.ds(x), t, hf2)))

def Mv.inv.val(x, st, s, iv):
  match s:
    case A.AS{+ret, +t, +fs}:
      K.bool.case(Mv.Vb(st), {Bool.not(Mv.Val(st)) || El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool},
        hvb => (
          +hinv = Mv.inv.vb(x, st, A.AS{ret, t, fs}, iv)
          +hval = {(%hvb : {Bool.not(_) || El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool}; hinv) :
            {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool}}
          K.bool.or_r(Bool.not(Mv.Val(st)), El.Eval.vals(Hp.Cx.ds(x), t, False{}), hval)),
        hnvb => (
          %Equal.sym(Bool, Mv.Vb(st), False{}, hnvb) :
            {Bool.not(_ || Hs.Tbl.former(Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())))) ||
              El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool}
          K.bool.case(Hs.Tbl.former(Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus()))),
            {Bool.not(Hs.Tbl.former(Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())))) ||
              El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool},
            hf => K.bool.or_r(Bool.not(Hs.Tbl.former(Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())))),
              El.Eval.vals(Hp.Cx.ds(x), t, False{}), rd.vals_of_former(x, st, ret, t, fs, iv, hf)),
            hnf => (%Equal.sym(Bool, Hs.Tbl.former(Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus()))), False{}, hnf) :
              {Bool.not(_) || El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool}; {==}))))

def rd.former_false(+x: Hp.Cx, +st: Cr.Cir.State, +t: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{False{}, t, fs}) == True{} : Bool},
  +hv: {Mv.Val(st) == False{} : Bool}) -> {A.AM.former(t) == False{} : Bool}:
  +c = Lg.St.reg(st, Mc.R.focus())
  +m = Lg.St.cells(st)
  +tg = Hp.Tg(m, c)
  +hf = rd.or_f_r(Mv.Vb(st), Hs.Tbl.former(tg), hv)
  +ev = rd.focus_at(x, st, False{}, t, fs, iv)
  +etg = Hp.view.tag(U32.to_nat(Lg.St.next(st)), x, m, c, 0n, t, ev)
  +et = K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22), {tg == Hp.V.tag(t) : U32},
    hc => K.bool.tf({tg == Hp.V.tag(t) : U32}, Equal.trans(Bool, True{}, Hs.Tbl.former(tg), False{},
      Equal.sym(Bool, Hs.Tbl.former(tg), True{}, rd.compact_former(tg, hc)), hf)),
    hnc => (%hnc : {Bool.pick(U32, _, 10, tg) == Hp.V.tag(t) : U32}; etg))
  +hf2 = {(%et : {Hs.Tbl.former(_) == False{} : Bool}; hf) : {Hs.Tbl.former(Hp.V.tag(t)) == False{} : Bool}}
  rd.former_not_tbl(t, hf2)

# Lifting single-step moves to NextM / HaltM
# ------------------------------------------

def rd.eq.bang(-A: Type, -a: A, -b: A, -G: Type, h: {a == b : A}) -> (@+e: {a == b : A} -> G) -> G:
  %h : (@+e: {a == _ : A} -> G) -> G
  f => f({==})

def rd.lift_next(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, o: A.AO,
  +hok: {A.AO.ok(Hp.Cx.ds(x), s, o) == True{} : Bool},
  -st2: Cr.Cir.State, h: Mv.Next(x, st, s, o, st2)) -> Mv.NextM(x, st, s, st2):
  match o:
    case A.AO.next{+s2}:
      (s2, (A.am.ok_to_multi(Hp.Cx.ds(x), s, A.AO.next{s2}, hok), h))
    case A.AO.halt{_, _}:
      rd.eq.bang(Bool, False{}, True{}, Mv.NextM(x, st, s, st2), h)(h1 => K.bool.ff(Mv.NextM(x, st, s, st2), h1))

def rd.lift_halt(+x: Hp.Cx, +s: A.AS, o: A.AO,
  +hok: {A.AO.ok(Hp.Cx.ds(x), s, o) == True{} : Bool},
  +k: U32, -st2: Cr.Cir.State, h: Mv.Halt(o, k, st2)) -> Mv.HaltM(x, s, k, st2):
  match o:
    case A.AO.next{_}:
      rd.eq.bang(Bool, False{}, True{}, Mv.HaltM(x, s, k, st2), h)(h1 => K.bool.ff(Mv.HaltM(x, s, k, st2), h1))
    case A.AO.halt{+j, +out}:
      rd.eq.bang(Bool, Mv.Halt.is(A.AO.halt{j, out}, k, st2), True{}, Mv.HaltM(x, s, k, st2), h)(h1 => (
        +ekj = SB.U32.eq(k, j, rd.and_l(U32.is_eq(k, j),
          Bool.not(U32.is_eq(j, 0)) || Sd.Name.is_eq(List.reverse(&2, Word(8n), Lg.St.out(st2)), out), h1))
        +ejk = Equal.sym(U32, k, j, ekj)
        +hok2 = {(%ejk : {A.AO.ok(Hp.Cx.ds(x), s, A.AO.halt{_, out}) == True{} : Bool}; hok) :
          {A.AO.ok(Hp.Cx.ds(x), s, A.AO.halt{k, out}) == True{} : Bool}}
        +h2 = {(%ejk : {Mv.Halt.is(A.AO.halt{_, out}, k, st2) == True{} : Bool}; h1) :
          {Mv.Halt.is(A.AO.halt{k, out}, k, st2) == True{} : Bool}}
        (out, (A.am.ok_to_multi(Hp.Cx.ds(x), s, A.AO.halt{k, out}, hok2), h2))))

def rd.lift(+extra: List<&2, Cr.Cir.Func>, +stmt: Cr.Cir.Stmt, +x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +o: A.AO,
  +hok: {A.AO.ok(Hp.Cx.ds(x), s, o) == True{} : Bool},
  t: Lg.Tot.with(R.Funcs(extra), stmt, st, Me.Budget(x, st, s), Mv.Next(x, st, s, o), Mv.Halt(o))) ->
  Lg.Tot.with(R.Funcs(extra), stmt, st, Me.Budget(x, st, s), Mv.NextM(x, st, s), Mv.HaltM(x, s)):
  Lg.tot.wk.go(R.Funcs(extra), False{}, stmt, st, Me.Budget(x, st, s), Me.Budget(x, st, s),
    Mv.Next(x, st, s, o), Mv.NextM(x, st, s), Mv.Halt(o), Mv.HaltM(x, s),
    rd.le_refl(Me.Budget(x, st, s)),
    st2 => h => rd.lift_next(x, st, s, o, hok, st2, h),
    k => st2 => h => rd.u32.bang(k1 => Mv.Halt(o, k1, st2) -> Mv.HaltM(x, s, k1, st2), k,
      k1 => h1 => rd.lift_halt(x, s, o, hok, k1, st2, h1))(h), t)

# Mode 0
# ------

# M.ev past Val(st) == False, by the focus' term
def rd.ev.t(t: Bk.Term, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{False{}, t, fs}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{False{}, t, fs}) == True{} : Bool},
  +hv: {Mv.Val(st) == False{} : Bool},
  +hf: {A.AM.former(t) == False{} : Bool},
  +hok: {A.AO.ok(Hp.Cx.ds(x), A.AS{False{}, t, fs}, A.AM.move(Hp.Cx.ds(x), False{}, A.AS{False{}, t, fs})) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, t, fs}),
    Mv.NextM(x, st, A.AS{False{}, t, fs}), Mv.HaltM(x, A.AS{False{}, t, fs})):
  match t:
    case Bk.Term.Var{+i}:
      rd.lift(extra, Mc.M.ev(), x, st, A.AS{False{}, Bk.Term.Var{i}, fs}, A.AO.halt{2, []}, hok,
        Mv.mv.ev.var(extra, x, st, i, fs, iv, hv))
    case Bk.Term.Ref{+k0}:
      Mv.mv.ev.ref(extra, x, st, k0, fs, iv, ok, hv)
    case Bk.Term.Ann{+a0, +b0}:
      rd.lift(extra, Mc.M.ev(), x, st, A.AS{False{}, Bk.Term.Ann{a0, b0}, fs}, A.AO.next{A.AS{False{}, a0, fs}}, hok,
        Mv.mv.ev.ann(extra, x, st, a0, b0, fs, iv, hv))
    case Bk.Term.Let{+q0, +v0, +f0}:
      match q0:
        case Bk.Quan.Q0{}:
          rd.lift(extra, Mc.M.ev(), x, st, A.AS{False{}, Bk.Term.Let{Bk.Quan.Q0{}, v0, f0}, fs},
            A.AO.next{A.AS{False{}, A.AM.copy(f0, [A.Ag{Bk.Quan.Q0{}, False{}, v0}]), fs}}, hok,
            Mv.mv.ev.unlet(extra, x, st, Bk.Quan.Q0{}, v0, f0, fs, iv, hv, {==}))
        case Bk.Quan.Q1{}:
          rd.lift(extra, Mc.M.ev(), x, st, A.AS{False{}, Bk.Term.Let{Bk.Quan.Q1{}, v0, f0}, fs},
            A.AO.next{A.AS{False{}, v0, Con{A.AF{A.FK.let{}, Bk.Quan.Q1{}, False{}, f0, f0}, fs}}}, hok,
            Mv.mv.ev.let(extra, x, st, Bk.Quan.Q1{}, v0, f0, fs, iv, hv, {==}))
        case Bk.Quan.Q2{}:
          rd.lift(extra, Mc.M.ev(), x, st, A.AS{False{}, Bk.Term.Let{Bk.Quan.Q2{}, v0, f0}, fs},
            A.AO.next{A.AS{False{}, v0, Con{A.AF{A.FK.let{}, Bk.Quan.Q2{}, False{}, f0, f0}, fs}}}, hok,
            Mv.mv.ev.let(extra, x, st, Bk.Quan.Q2{}, v0, f0, fs, iv, hv, {==}))
    case Bk.Term.Typ{+a0}:
      K.bool.tf(Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Typ{a0}, fs}),
        Mv.NextM(x, st, A.AS{False{}, Bk.Term.Typ{a0}, fs}), Mv.HaltM(x, A.AS{False{}, Bk.Term.Typ{a0}, fs})), hf)
    case Bk.Term.Min{+a0, +b0}:
      rd.lift(extra, Mc.M.ev(), x, st, A.AS{False{}, Bk.Term.Min{a0, b0}, fs},
        A.AO.next{A.AS{False{}, a0, Con{A.AF{A.FK.minb{}, Bk.Quan.Q0{}, False{}, b0, b0}, fs}}}, hok,
        Mv.mv.ev.min(extra, x, st, a0, b0, fs, iv, hv))
    case Bk.Term.All{+q0, +a0, +b0}:
      K.bool.tf(Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.All{q0, a0, b0}, fs}),
        Mv.NextM(x, st, A.AS{False{}, Bk.Term.All{q0, a0, b0}, fs}), Mv.HaltM(x, A.AS{False{}, Bk.Term.All{q0, a0, b0}, fs})), hf)
    case Bk.Term.Lam{+p0, +f0}:
      K.bool.tf(Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Lam{p0, f0}, fs}),
        Mv.NextM(x, st, A.AS{False{}, Bk.Term.Lam{p0, f0}, fs}), Mv.HaltM(x, A.AS{False{}, Bk.Term.Lam{p0, f0}, fs})), hf)
    case Bk.Term.App{+q0, +f0, +a0}:
      rd.lift(extra, Mc.M.ev(), x, st, A.AS{False{}, Bk.Term.App{q0, f0, a0}, fs},
        A.AO.next{A.AS{False{}, f0, Con{A.AF{A.FK.arg{}, q0, False{}, a0, a0}, fs}}}, hok,
        Mv.mv.ev.app(extra, x, st, q0, f0, a0, fs, iv, hv))
    case Bk.Term.Sig{+q0, +a0, +b0}:
      K.bool.tf(Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Sig{q0, a0, b0}, fs}),
        Mv.NextM(x, st, A.AS{False{}, Bk.Term.Sig{q0, a0, b0}, fs}), Mv.HaltM(x, A.AS{False{}, Bk.Term.Sig{q0, a0, b0}, fs})), hf)
    case Bk.Term.Tup{+q0, +a0, +b0}:
      match q0:
        case Bk.Quan.Q0{}:
          rd.lift(extra, Mc.M.ev(), x, st, A.AS{False{}, Bk.Term.Tup{Bk.Quan.Q0{}, a0, b0}, fs},
            A.AO.next{A.AS{False{}, b0, Con{A.AF{A.FK.tupa{}, Bk.Quan.Q0{}, False{}, a0, a0}, fs}}}, hok,
            Mv.mv.ev.tup0(extra, x, st, Bk.Quan.Q0{}, a0, b0, fs, iv, hv, {==}))
        case Bk.Quan.Q1{}:
          rd.lift(extra, Mc.M.ev(), x, st, A.AS{False{}, Bk.Term.Tup{Bk.Quan.Q1{}, a0, b0}, fs},
            A.AO.next{A.AS{False{}, a0, Con{A.AF{A.FK.tupb{}, Bk.Quan.Q1{}, False{}, b0, b0}, fs}}}, hok,
            Mv.mv.ev.tup(extra, x, st, Bk.Quan.Q1{}, a0, b0, fs, iv, hv, {==}))
        case Bk.Quan.Q2{}:
          rd.lift(extra, Mc.M.ev(), x, st, A.AS{False{}, Bk.Term.Tup{Bk.Quan.Q2{}, a0, b0}, fs},
            A.AO.next{A.AS{False{}, a0, Con{A.AF{A.FK.tupb{}, Bk.Quan.Q2{}, False{}, b0, b0}, fs}}}, hok,
            Mv.mv.ev.tup(extra, x, st, Bk.Quan.Q2{}, a0, b0, fs, iv, hv, {==}))
    case Bk.Term.Prj{+h0}:
      K.bool.tf(Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Prj{h0}, fs}),
        Mv.NextM(x, st, A.AS{False{}, Bk.Term.Prj{h0}, fs}), Mv.HaltM(x, A.AS{False{}, Bk.Term.Prj{h0}, fs})), hf)
    case Bk.Term.Enu{+e0}:
      K.bool.tf(Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Enu{e0}, fs}),
        Mv.NextM(x, st, A.AS{False{}, Bk.Term.Enu{e0}, fs}), Mv.HaltM(x, A.AS{False{}, Bk.Term.Enu{e0}, fs})), hf)
    case Bk.Term.Lab{+k0}:
      K.bool.tf(Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Lab{k0}, fs}),
        Mv.NextM(x, st, A.AS{False{}, Bk.Term.Lab{k0}, fs}), Mv.HaltM(x, A.AS{False{}, Bk.Term.Lab{k0}, fs})), hf)
    case Bk.Term.Mat{+j0, +h0, +m0}:
      K.bool.tf(Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Mat{j0, h0, m0}, fs}),
        Mv.NextM(x, st, A.AS{False{}, Bk.Term.Mat{j0, h0, m0}, fs}), Mv.HaltM(x, A.AS{False{}, Bk.Term.Mat{j0, h0, m0}, fs})), hf)
    case Bk.Term.Efq{}:
      K.bool.tf(Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Efq{}, fs}),
        Mv.NextM(x, st, A.AS{False{}, Bk.Term.Efq{}, fs}), Mv.HaltM(x, A.AS{False{}, Bk.Term.Efq{}, fs})), hf)
    case Bk.Term.Eql{+a0, +b0, +c0}:
      K.bool.tf(Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Eql{a0, b0, c0}, fs}),
        Mv.NextM(x, st, A.AS{False{}, Bk.Term.Eql{a0, b0, c0}, fs}), Mv.HaltM(x, A.AS{False{}, Bk.Term.Eql{a0, b0, c0}, fs})), hf)
    case Bk.Term.Rfl{}:
      K.bool.tf(Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, Bk.Term.Rfl{}, fs}),
        Mv.NextM(x, st, A.AS{False{}, Bk.Term.Rfl{}, fs}), Mv.HaltM(x, A.AS{False{}, Bk.Term.Rfl{}, fs})), hf)
    case Bk.Term.Rwt{+e0, +p0, +f0}:
      rd.lift(extra, Mc.M.ev(), x, st, A.AS{False{}, Bk.Term.Rwt{e0, p0, f0}, fs},
        A.AO.next{A.AS{False{}, e0, Con{A.AF{A.FK.rwt{}, Bk.Quan.Q0{}, False{}, p0, f0}, fs}}}, hok,
        Mv.mv.ev.rwt(extra, x, st, e0, p0, f0, fs, iv, hv))

# M.ev, by Val(st)
def rd.ev(b: Bool, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +t: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{False{}, t, fs}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{False{}, t, fs}) == True{} : Bool},
  +eb: {Mv.Val(st) == b : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, t, fs}),
    Mv.NextM(x, st, A.AS{False{}, t, fs}), Mv.HaltM(x, A.AS{False{}, t, fs})):
  match b:
    case True{}:
      +s = {A.AS{False{}, t, fs} : A.AS}
      +hinv = Mv.inv.val(x, st, s, iv)
      +hval = {(%eb : {Bool.not(_) || El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool}; hinv) :
        {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool}}
      +hok = A.am.ok(Hp.Cx.ds(x), True{}, s,
        K.bool.and_i(A.AS.ok0(Hp.Cx.ds(x), s), Bool.not(True{}) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), ok, hval))
      rd.lift(extra, Mc.M.ev(), x, st, s, A.AO.next{A.AS{True{}, t, fs}}, hok,
        Mv.mv.ev.val(extra, x, st, t, fs, iv, eb))
    case False{}:
      +s = {A.AS{False{}, t, fs} : A.AS}
      +hok = A.am.ok(Hp.Cx.ds(x), False{}, s, K.bool.and_i(A.AS.ok0(Hp.Cx.ds(x), s), True{}, ok, {==}))
      rd.ev.t(t, extra, x, st, fs, iv, ok, eb, rd.former_false(x, st, t, fs, iv, eb), hok)

# Mode 1
# ------

# App q □ a, not swapped: the redex, by the value v
def rd.redex(v: Bk.Term, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +kind: A.FK, +q: Bk.Quan, +k: Bool,
  +a: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  +hk: {Mv.Kind.is_app(kind) == True{} : Bool}, +hs: {El.Quan.live(q) && Bool.not(k) == False{} : Bool},
  +hok: {A.AO.ok(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}, A.AM.redex(Hp.Cx.ds(x), q, v, a, fs)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}),
    Mv.NextM(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}),
    Mv.HaltM(x, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}})):
  match v:
    case Bk.Term.Var{+i}:
      Mv.mv.ret.app.call(extra, x, st, Bk.Term.Var{i}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==})
    case Bk.Term.Ref{+k0}:
      Mv.mv.ret.app.call(extra, x, st, Bk.Term.Ref{k0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==})
    case Bk.Term.Ann{+a0, +b0}:
      Mv.mv.ret.app.call(extra, x, st, Bk.Term.Ann{a0, b0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==})
    case Bk.Term.Let{+q0, +v0, +f0}:
      Mv.mv.ret.app.call(extra, x, st, Bk.Term.Let{q0, v0, f0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==})
    case Bk.Term.Typ{+a0}:
      Mv.mv.ret.app.call(extra, x, st, Bk.Term.Typ{a0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==})
    case Bk.Term.Min{+a0, +b0}:
      Mv.mv.ret.app.call(extra, x, st, Bk.Term.Min{a0, b0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==})
    case Bk.Term.All{+q0, +a0, +b0}:
      Mv.mv.ret.app.call(extra, x, st, Bk.Term.All{q0, a0, b0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==})
    case Bk.Term.Lam{+p0, +f0}:
      rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, Bk.Term.Lam{p0, f0}, Con{A.AF{kind, q, k, a, b}, fs}},
        A.AM.need(El.Quan.binds(p0, q, a), A.AS{False{}, A.AM.copy(f0, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}), hok,
        Mv.mv.ret.app.lam(extra, x, st, p0, f0, kind, q, k, a, b, fs, iv, hk, hs))
    case Bk.Term.App{+q0, +f0, +a0}:
      Mv.mv.ret.app.call(extra, x, st, Bk.Term.App{q0, f0, a0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==})
    case Bk.Term.Sig{+q0, +a0, +b0}:
      Mv.mv.ret.app.call(extra, x, st, Bk.Term.Sig{q0, a0, b0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==})
    case Bk.Term.Tup{+q0, +a0, +b0}:
      Mv.mv.ret.app.call(extra, x, st, Bk.Term.Tup{q0, a0, b0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==})
    case Bk.Term.Prj{+h0}:
      rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, Bk.Term.Prj{h0}, Con{A.AF{kind, q, k, a, b}, fs}},
        A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h0}, a, fs), hok,
        Mv.mv.ret.app.prj(extra, x, st, h0, kind, q, k, a, b, fs, iv, hk, hs))
    case Bk.Term.Enu{+e0}:
      Mv.mv.ret.app.call(extra, x, st, Bk.Term.Enu{e0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==})
    case Bk.Term.Lab{+k0}:
      Mv.mv.ret.app.call(extra, x, st, Bk.Term.Lab{k0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==})
    case Bk.Term.Mat{+j0, +h0, +m0}:
      rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, Bk.Term.Mat{j0, h0, m0}, Con{A.AF{kind, q, k, a, b}, fs}},
        A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j0, h0, m0}, a, fs), hok,
        Mv.mv.ret.app.mat(extra, x, st, j0, h0, m0, kind, q, k, a, b, fs, iv, hk, hs))
    case Bk.Term.Efq{}:
      Mv.mv.ret.app.call(extra, x, st, Bk.Term.Efq{}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==})
    case Bk.Term.Eql{+a0, +b0, +c0}:
      Mv.mv.ret.app.call(extra, x, st, Bk.Term.Eql{a0, b0, c0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==})
    case Bk.Term.Rfl{}:
      Mv.mv.ret.app.call(extra, x, st, Bk.Term.Rfl{}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==})
    case Bk.Term.Rwt{+e0, +p0, +f0}:
      Mv.mv.ret.app.call(extra, x, st, Bk.Term.Rwt{e0, p0, f0}, kind, q, k, a, b, fs, iv, ok, hk, hs, {==})

# App q □ a: swap when q is live and a not KNOWN (sw); else the redex
def rd.app(sw: Bool, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +kind: A.FK, +q: Bk.Quan,
  +k: Bool, +a: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  +hk: {Mv.Kind.is_app(kind) == True{} : Bool}, +hs: {El.Quan.live(q) && Bool.not(k) == sw : Bool},
  +hok: {A.AO.ok(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}},
    A.AM.arg(Hp.Cx.ds(x), sw, q, v, a, fs)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}),
    Mv.NextM(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}),
    Mv.HaltM(x, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}})):
  match sw:
    case True{}:
      rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}},
        A.AO.next{A.AS{False{}, a, Con{A.AF{A.FK.fun{}, q, False{}, v, v}, fs}}}, hok,
        Mv.mv.ret.swap(extra, x, st, v, kind, q, k, a, b, fs, iv, hk, hs))
    case False{}:
      rd.redex(v, extra, x, st, kind, q, k, a, b, fs, iv, ok, hk, hs, hok)

# App q g □: the redex, by the function g
def rd.fun(g: Bk.Term, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool,
  +b: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}) == True{} : Bool},
  +hok: {A.AO.ok(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}},
    A.AM.redex(Hp.Cx.ds(x), q, g, v, fs)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}),
    Mv.NextM(x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}}),
    Mv.HaltM(x, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, g, b}, fs}})):
  match g:
    case Bk.Term.Var{+i}:
      Mv.mv.ret.fun.call(extra, x, st, v, q, k, Bk.Term.Var{i}, b, fs, iv, ok, {==})
    case Bk.Term.Ref{+k0}:
      Mv.mv.ret.fun.call(extra, x, st, v, q, k, Bk.Term.Ref{k0}, b, fs, iv, ok, {==})
    case Bk.Term.Ann{+a0, +b0}:
      Mv.mv.ret.fun.call(extra, x, st, v, q, k, Bk.Term.Ann{a0, b0}, b, fs, iv, ok, {==})
    case Bk.Term.Let{+q0, +v0, +f0}:
      Mv.mv.ret.fun.call(extra, x, st, v, q, k, Bk.Term.Let{q0, v0, f0}, b, fs, iv, ok, {==})
    case Bk.Term.Typ{+a0}:
      Mv.mv.ret.fun.call(extra, x, st, v, q, k, Bk.Term.Typ{a0}, b, fs, iv, ok, {==})
    case Bk.Term.Min{+a0, +b0}:
      Mv.mv.ret.fun.call(extra, x, st, v, q, k, Bk.Term.Min{a0, b0}, b, fs, iv, ok, {==})
    case Bk.Term.All{+q0, +a0, +b0}:
      Mv.mv.ret.fun.call(extra, x, st, v, q, k, Bk.Term.All{q0, a0, b0}, b, fs, iv, ok, {==})
    case Bk.Term.Lam{+p0, +f0}:
      rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, Bk.Term.Lam{p0, f0}, b}, fs}},
        A.AM.need(El.Quan.binds(p0, q, v), A.AS{False{}, A.AM.copy(f0, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}), hok,
        Mv.mv.ret.fun.lam(extra, x, st, v, q, k, p0, f0, b, fs, iv))
    case Bk.Term.App{+q0, +f0, +a0}:
      Mv.mv.ret.fun.call(extra, x, st, v, q, k, Bk.Term.App{q0, f0, a0}, b, fs, iv, ok, {==})
    case Bk.Term.Sig{+q0, +a0, +b0}:
      Mv.mv.ret.fun.call(extra, x, st, v, q, k, Bk.Term.Sig{q0, a0, b0}, b, fs, iv, ok, {==})
    case Bk.Term.Tup{+q0, +a0, +b0}:
      Mv.mv.ret.fun.call(extra, x, st, v, q, k, Bk.Term.Tup{q0, a0, b0}, b, fs, iv, ok, {==})
    case Bk.Term.Prj{+h0}:
      rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, Bk.Term.Prj{h0}, b}, fs}},
        A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h0}, v, fs), hok,
        Mv.mv.ret.fun.prj(extra, x, st, v, q, k, h0, b, fs, iv))
    case Bk.Term.Enu{+e0}:
      Mv.mv.ret.fun.call(extra, x, st, v, q, k, Bk.Term.Enu{e0}, b, fs, iv, ok, {==})
    case Bk.Term.Lab{+k0}:
      Mv.mv.ret.fun.call(extra, x, st, v, q, k, Bk.Term.Lab{k0}, b, fs, iv, ok, {==})
    case Bk.Term.Mat{+j0, +h0, +m0}:
      rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.fun{}, q, k, Bk.Term.Mat{j0, h0, m0}, b}, fs}},
        A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j0, h0, m0}, v, fs), hok,
        Mv.mv.ret.fun.mat(extra, x, st, v, q, k, j0, h0, m0, b, fs, iv))
    case Bk.Term.Efq{}:
      Mv.mv.ret.fun.call(extra, x, st, v, q, k, Bk.Term.Efq{}, b, fs, iv, ok, {==})
    case Bk.Term.Eql{+a0, +b0, +c0}:
      Mv.mv.ret.fun.call(extra, x, st, v, q, k, Bk.Term.Eql{a0, b0, c0}, b, fs, iv, ok, {==})
    case Bk.Term.Rfl{}:
      Mv.mv.ret.fun.call(extra, x, st, v, q, k, Bk.Term.Rfl{}, b, fs, iv, ok, {==})
    case Bk.Term.Rwt{+e0, +p0, +f0}:
      Mv.mv.ret.fun.call(extra, x, st, v, q, k, Bk.Term.Rwt{e0, p0, f0}, b, fs, iv, ok, {==})

# M.ret (past the mode's test), by the top frame
def rd.ret(fs: List<&2, A.AF>, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term,
  +iv: {R.MInv(x, st, A.AS{True{}, v, fs}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, fs}) == True{} : Bool},
  +hok: {A.AO.ok(Hp.Cx.ds(x), A.AS{True{}, v, fs}, A.AM.back(Hp.Cx.ds(x), v, fs)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, v, fs}),
    Mv.NextM(x, st, A.AS{True{}, v, fs}), Mv.HaltM(x, A.AS{True{}, v, fs})):
  match fs:
    case Nil{}:
      rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, []}, A.AM.out(Pg.Program.unbytes(v)), hok,
        Mv.mv.out(extra, x, st, v, iv))
    case Con{A.AF{+kind, +q, +k, +a, +b}, +rest}:
      match kind:
        case A.FK.arg{}:
          rd.app(Bool.and(El.Quan.live(q), Bool.not(k)), extra, x, st, v, A.FK.arg{}, q, k, a, b, rest, iv, ok, {==}, {==}, hok)
        case A.FK.val{}:
          rd.app(Bool.and(El.Quan.live(q), Bool.not(k)), extra, x, st, v, A.FK.val{}, q, k, a, b, rest, iv, ok, {==}, {==}, hok)
        case A.FK.fun{}:
          rd.fun(a, extra, x, st, v, q, k, b, rest, iv, ok, hok)
        case A.FK.let{}:
          rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, a, b}, rest}},
            A.AM.need(El.Quan.fits(q, v), A.AS{False{}, A.AM.copy(a, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), rest}), hok,
            Mv.mv.ret.let(extra, x, st, v, q, k, a, b, rest, iv))
        case A.FK.tupb{}:
          rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupb{}, q, k, a, b}, rest}},
            A.AO.next{A.AS{False{}, a, Con{A.AF{A.FK.tupa{}, q, False{}, v, v}, rest}}}, hok,
            Mv.mv.ret.tupb(extra, x, st, v, q, k, a, b, rest, iv))
        case A.FK.tupa{}:
          rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, rest}},
            A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, rest}}, hok,
            Mv.mv.ret.tupa(extra, x, st, v, q, k, a, b, rest, iv, ok))
        case A.FK.rwt{}:
          rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.rwt{}, q, k, a, b}, rest}},
            A.AM.need(A.AM.is_rfl(v), A.AS{False{}, b, rest}), hok,
            Mv.mv.ret.rwt(extra, x, st, v, q, k, a, b, rest, iv))
        case A.FK.minb{}:
          rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.minb{}, q, k, a, b}, rest}},
            A.AO.next{A.AS{False{}, a, Con{A.AF{A.FK.mina{}, Bk.Quan.Q0{}, False{}, v, v}, rest}}}, hok,
            Mv.mv.ret.minb(extra, x, st, v, q, k, a, b, rest, iv))
        case A.FK.mina{}:
          rd.lift(extra, Mc.M.ret(), x, st, A.AS{True{}, v, Con{A.AF{A.FK.mina{}, q, k, a, b}, rest}},
            A.AM.meet(El.Eval.meet(a, v), rest), hok,
            Mv.mv.ret.mina(extra, x, st, v, q, k, a, b, rest, iv))

# The round
# ---------

# the round, by the mode r
def rd.go(r: Bool, +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +t: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{r, t, fs}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{r, t, fs}) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.Mach.round(), st, Me.Budget(x, st, A.AS{r, t, fs}),
    Mv.NextM(x, st, A.AS{r, t, fs}), Mv.HaltM(x, A.AS{r, t, fs})):
  match r:
    case False{}:
      +em = rd.mb(Lg.Reg(st, Mc.R.mode()), 0, K.bool.and_l(R.MInv.mode(st, False{}),
        Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], fs, []), iv))
      Lg.tot.if.go(R.Funcs(extra), False{}, Mc.M.eq(Mc.M.g(Mc.R.mode()), Mc.M.c(0)), Mc.M.ev(), Mc.M.ret(), st,
        Me.Budget(x, st, A.AS{False{}, t, fs}), Mv.NextM(x, st, A.AS{False{}, t, fs}), Mv.HaltM(x, A.AS{False{}, t, fs}),
        1, rd.c0(st, em), rd.ev(Mv.Val(st), extra, x, st, t, fs, iv, ok, {==}))
    case True{}:
      +s = {A.AS{True{}, t, fs} : A.AS}
      +hok = A.am.ok(Hp.Cx.ds(x), False{}, s, K.bool.and_i(A.AS.ok0(Hp.Cx.ds(x), s), True{}, ok, {==}))
      +em = rd.mb(Lg.Reg(st, Mc.R.mode()), 1, K.bool.and_l(R.MInv.mode(st, True{}),
        Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], fs, []), iv))
      Lg.tot.if.go(R.Funcs(extra), False{}, Mc.M.eq(Mc.M.g(Mc.R.mode()), Mc.M.c(0)), Mc.M.ev(), Mc.M.ret(), st,
        Me.Budget(x, st, A.AS{True{}, t, fs}), Mv.NextM(x, st, A.AS{True{}, t, fs}), Mv.HaltM(x, A.AS{True{}, t, fs}),
        0, rd.c1(st, em), rd.ret(fs, extra, x, st, t, iv, ok, hok))

# Law
# ---

def Mv.round.sim(extra, x, st, s, iv, ok):
  match s:
    case A.AS{+r, +t, +fs}:
      rd.go(r, extra, x, st, t, fs, iv, ok)
