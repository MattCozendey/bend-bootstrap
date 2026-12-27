import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as NO
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/subst.bend as Sb
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/free_typed.bend as FT
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../store.bend as S
import ../eval.bend as E
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./state.bend as St
import ./array.bend as Ar
import ./store.bend as Sl
import ./subst.bend as Su
import ./eval.bend as El
import ./check_base.bend as B
import ./check_cod.bend as Cd
import ./check_types.bend as T
import ./check_job.bend as J
import ./check_rules.bend as R
import ./check_cx.bend as X
import ./check_step.bend as P
import ./check_want.bend as Wt
import ./check_quan.bend as Qn
import ./check_bind.bend as Bi
import ./check_lam.bend as Lm

# The type of a second part, with the value of the first
# ======================================================

# the type p with the value x
def at_valued(
  -c: St.Ctx, -w: Mg.Rows, +named: Bool, +p: U32, +e: List<&2, U32>, +K0: Bk.Term, k: B.AtIs<c, w, named, p, e, K0>, +x: U32, +X0: Bk.Term, px: St.Is(c, w, x, X0), tx: Sl.Tight(X0)
) -> B.Valued<c, w, p, Con{x, e}, Ev.Term.inst(K0, X0)>:
  match k:
    case B.AtIs{+P0, +es, pp, pe, cv, nm, eK}:
      B.Valued{P0, Con{X0, es}, pp, Su.Both{Su.Both{px, tx}, pe}, cv,
        %Equal.sym(Bk.Term, K0, Ev.Term.subst(P0, es, 1n), eK) : {Ev.Term.inst(_, X0) == Ev.Term.subst(P0, Con{X0, es}, 0n) : Bk.Term}
        Sb.subst_inst(P0, es, X0)}

# a type that does not name its value
def at_any(-c: St.Ctx, -w: Mg.Rows, +p: U32, +e: List<&2, U32>, +K0: Bk.Term, k: B.AtIs<c, w, False{}, p, e, K0>, +a: Bk.Term, +b: Bk.Term) -> {Ev.Term.inst(K0, a) == Ev.Term.inst(K0, b) : Bk.Term}:
  Cd.cod_any(c, w, Ch.Cod.at{False{}, p, e}, K0, k, a, b, {==})

def value_made(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -K0: Bk.Term, -Z: Bk.Term, p: St.Ran<c, w, m, r, X0 => Sl.Tight(X0), X0 => {X0 == Z : Bk.Term}>) -> Cd.Tupled<c, w, m, r, K0, Z>:
  match p:
    case St.Ran{w2, +m2, +x, +X0, e, ok, la, px, _, tx, q}:
      Cd.Tupled{w2, m2, x, X0, e, ok, la, px, tx, B.may_map(m2, {X0 == Z : Bk.Term}, {Ev.Term.inst(K0, X0) == Ev.Term.inst(K0, Z) : Bk.Term}, e => Equal.cong(Bk.Term, Bk.Term, x => Ev.Term.inst(K0, x), X0, Z, e), q)}

# the value of the term a of cx, or none when K0 does not need it
def cx_value(
  named: Bool, -c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, -cs: FT.Cells(), +xs: List<&2, Bk.Term>, px: B.CxIs(c, w, cx, cs, xs),
  +p: U32, +e: List<&2, U32>, +K0: Bk.Term, k: B.AtIs<c, w, named, p, e, K0>, +a: U32, +A: Bk.Term, pa: St.Is(c, w, a, A), cv: Su.Covers(A, xs)
) -> Cd.Tupled<c, w, m, Ch.Cx.value(named, St.st(m), cx, a), K0, J.At(A, xs)>:
  match named:
    case True{}:
      value_made(c, w, m, E.Inst.of(St.st(m), a, Ch.Cx.e(cx)), K0, J.At(A, xs), Su.inst(c, w, m, ok, hc, a, Ch.Cx.e(cx), A, xs, pa, X.cx_env(c, w, cx, cs, xs, px), cv))
    case False{}:
      Cd.Tupled{w, m, S.RFL(), Bk.Term.Rfl{}, {==}, ok, Sl.later_refl(w, m), Sl.is_rfl(c, w), {==}, St.May.yes{at_any(c, w, p, e, K0, k, Bk.Term.Rfl{}, J.At(A, xs))}}

# below a level
def low_inst(+l: Nat, +K0: Bk.Term, +X0: Bk.Term, +Z: Bk.Term, e: {Ev.Term.inst(K0, X0) == Ev.Term.inst(K0, Z) : Bk.Term}, hK: FT.Below(l, K0), hZ: FT.Below(l, Z)) -> FT.Below(l, Ev.Term.inst(K0, X0)):
  %Equal.sym(Bk.Term, Ev.Term.inst(K0, X0), Ev.Term.inst(K0, Z), e) : FT.Below(l, _)
  Fr.below_inst(K0, Z, l, hK, hZ)

# A let's variable
# ----------------

def is_nil(+x: U32, h: {U32.is_zero(x) == True{} : Bool}) -> {x == 0 : U32}:
  NO.eq.of(x, 0, h)

# no step is left: there is no new row
def flt_dead(+m: St.M, +l: U32, +a: U32, e: {U32.is_zero(St.M.left(m)) == True{} : Bool}) -> {S.Mk(St.st(m), S.K.FLT(), 0, l, a, 0, 0) == (St.st(m), S.RFL()) : S.St & U32}:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, +v}:
      %Equal.sym(U32, left, 0, is_nil(left, e)) : {S.Mk(S.St{Ar.arr(S.Row, rows), _, S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, St.wo(v)}}, S.K.FLT(), 0, l, a, 0, 0) == (S.St{Ar.arr(S.Row, rows), _, S.Stay{Ar.arr(S.Head, heads), mask, Ar.arr(S.Weak, weak), n, g, new, St.wo(v)}}, S.RFL()) : S.St & U32}
      {==}

def flt(
  -c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +a: U32, +A: Bk.Term,
  hl: {U32.is_lt(l, 16777216) == True{} : Bool}, pa: St.Is(c, w, a, A), ta: Sl.Tight(A), ba: St.May<m, FT.Below(U32.to_nat(l), A)>
) -> Sl.made(c, w, m, S.Mk(St.st(m), S.K.FLT(), 0, l, a, 0, 0), A):
  match ba:
    case St.May.yes{b}:
      Sl.mk_flt(c, w, m, ok, l, a, A, hl, pa, ta, b, Cd.older(c, hc, a))
    case St.May.dead{+e}:
      St.Ran{w, m, S.RFL(), Bk.Term.Rfl{}, flt_dead(m, l, a, e), ok, Sl.later_refl(w, m), Sl.is_rfl(c, w), Cd.older(c, hc, S.RFL()), Sl.Made.rfl{{==}}, St.May.dead{e}}
