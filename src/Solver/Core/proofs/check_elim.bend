import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as NO
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/subst.bend as Sb
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/free_typed.bend as FT
import ../../../Theory/proofs/typed_data.bend as TD
import ../store.bend as S
import ../eval.bend as E
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./subst_terms.bend as Ste
import ./eval_tree.bend as Etr
import ./check_base.bend as B
import ./check_job.bend as J
import ./check_rules.bend as R
import ./check_cx.bend as X
import ./check_step.bend as P
import ./check_infer.bend as In
import ./check_real.bend as Rl
import ./check_rwt.bend as Rw
import ../../../Shared/proofs/split.bend as By

# A call of a λ or a λ-match on a variable
# ========================================

# the free variables of t are in t with the values e too
def low_of(+t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +l: Nat, +h: FT.Below(l, Ev.Term.subst(t, e, d))) -> FT.Below(l, t):
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      h
    case Bk.Term.Ann{+p0, +p1}:
      K.and.i(Mg.Term.below(p0, l), Mg.Term.below(p1, l), low_of(p0, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Mg.Term.below(Ev.Term.subst(p1, e, d), l), h)), low_of(p1, e, d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Mg.Term.below(Ev.Term.subst(p1, e, d), l), h)))
    case Bk.Term.Let{_, +p1, +p2}:
      K.and.i(Mg.Term.below(p1, l), Mg.Term.below(p2, l), low_of(p1, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, 1n+d), l), h)), low_of(p2, e, 1n+d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, 1n+d), l), h)))
    case Bk.Term.Typ{+p0}:
      low_of(p0, e, d, l, h)
    case Bk.Term.Min{+p0, +p1}:
      K.and.i(Mg.Term.below(p0, l), Mg.Term.below(p1, l), low_of(p0, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Mg.Term.below(Ev.Term.subst(p1, e, d), l), h)), low_of(p1, e, d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Mg.Term.below(Ev.Term.subst(p1, e, d), l), h)))
    case Bk.Term.All{_, +p1, +p2}:
      K.and.i(Mg.Term.below(p1, l), Mg.Term.below(p2, l), low_of(p1, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, 1n+d), l), h)), low_of(p2, e, 1n+d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, 1n+d), l), h)))
    case Bk.Term.Lam{_, +p1}:
      low_of(p1, e, 1n+d, l, h)
    case Bk.Term.App{_, +p1, +p2}:
      K.and.i(Mg.Term.below(p1, l), Mg.Term.below(p2, l), low_of(p1, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), h)), low_of(p2, e, d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), h)))
    case Bk.Term.Sig{_, +p1, +p2}:
      K.and.i(Mg.Term.below(p1, l), Mg.Term.below(p2, l), low_of(p1, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, 1n+d), l), h)), low_of(p2, e, 1n+d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, 1n+d), l), h)))
    case Bk.Term.Tup{_, +p1, +p2}:
      K.and.i(Mg.Term.below(p1, l), Mg.Term.below(p2, l), low_of(p1, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), h)), low_of(p2, e, d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), h)))
    case Bk.Term.Prj{+p0}:
      low_of(p0, e, d, l, h)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, +p1, +p2}:
      K.and.i(Mg.Term.below(p1, l), Mg.Term.below(p2, l), low_of(p1, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), h)), low_of(p2, e, d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), low_of(p0, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Bool.and(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l)), h)), K.and.i(Mg.Term.below(p1, l), Mg.Term.below(p2, l), low_of(p1, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), K.and.r(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Bool.and(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l)), h))), low_of(p2, e, d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), K.and.r(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Bool.and(Mg.Term.below(Ev.Term.subst(p1, e, d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l)), h)))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+p0, +p1, +p2}:
      K.and.i(Mg.Term.below(p0, l), Bool.and(Mg.Term.below(p1, l), Mg.Term.below(p2, l)), low_of(p0, e, d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Bool.and(Mg.Term.below(Ev.Term.subst(p1, e, 2n+d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l)), h)), K.and.i(Mg.Term.below(p1, l), Mg.Term.below(p2, l), low_of(p1, e, 2n+d, l, K.and.l(Mg.Term.below(Ev.Term.subst(p1, e, 2n+d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), K.and.r(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Bool.and(Mg.Term.below(Ev.Term.subst(p1, e, 2n+d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l)), h))), low_of(p2, e, d, l, K.and.r(Mg.Term.below(Ev.Term.subst(p1, e, 2n+d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l), K.and.r(Mg.Term.below(Ev.Term.subst(p0, e, d), l), Bool.and(Mg.Term.below(Ev.Term.subst(p1, e, 2n+d), l), Mg.Term.below(Ev.Term.subst(p2, e, d), l)), h)))))

def good_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, la: St.Later<w, m, w2, m2>, +v: U32, +S0: Bk.Term, g: Etr.Good(c, w, v, S0)) -> Etr.Good(c, w2, v, S0):
  match g:
    case Su.Both{pv, tv}:
      Su.Both{Sl.is_later(c, w, m, w2, m2, la, v, S0, pv), tv}

# the variable of the cell n
def elim_cell(+c: St.Ctx, +cs: FT.Cells(), +n: Nat, +q0: Bk.Quan, +F1: Bk.Term, +S0: Bk.Term, +Y: Bk.Term, +X0: Bk.Term, +T0: Bk.Term, eg: {FT.Cells.get(cs, n) == Some{FT.Cell{X0, T0}} : Maybe<FT.Cell>}, eX: {X0 == S0 : Bk.Term}, s: J.Soft<c, cs, Bk.Term.App{q0, F1, S0}, Y>) ->
  Su.Both<FT.Below(FT.Cells.len(cs), T0), J.Holds(c, cs, S0, T0)>:
  match s:
    case J.Soft{g, x, _}:
      In.cell_typed(c, cs, n, S0, X0, T0, eg, eX, J.Soft{g, K.and.r(Mg.Term.below(F1, FT.Cells.len(cs)), Mg.Term.below(S0, FT.Cells.len(cs)), x), {==}})

def both_may(-m: St.M, -A: Data, -D: Data, a: St.May<m, A>, b: St.May<m, D>) -> St.May<m, Su.Both<A, D>>:
  B.may_two(m, A, D, Su.Both<A, D>, a => b => Su.Both{a, b}, a, b)

def elim_had(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), +V: Bk.Term, +p: U32, +R0: Bk.Term, +pr: St.Is(c, w, p, R0), cr: {Nat.is_le(Mg.Term.loose(R0), 1n) == True{} : Bool}, r: St.May<m, {Ev.Term.inst(R0, J.At(V, xs)) == Y : Bk.Term}>,
  +n: Nat, +v: U32, +pv: Etr.Good(c, w, v, J.At(V, xs)), -g: Ch.Ty, h: X.Had<c, w, g, cs, n>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Elim.type(g, (St.st(m), p), cx, f, q, v), Q>:
  match h:
    case X.Had.none{e, _}:
      %Equal.sym(Ch.Ty, g, Ch.Ty{0, 0, Nil{}}, e) : J.Stepped<c, w, m, Ch.Elim.type(_, (St.st(m), p), cx, f, q, v), Q>
      {\{False: _ => eb4 => J.no(c, w, m, ok, Q); \{True: \{Su.Both: pv4 => _ => eb4 => Empty.absurd(J.Stepped<c, w, m, Ch.Elim.if(True{}, (St.st(m), p), cx, f, q, 0, Nil{}), Q>, Mg.Is.view(St.Ctx.N(c), w, 0, J.At(V, xs), (%Equal.sym(U32, 0, v, NO.eq.of(0, v, eb4)) : St.Is(c, w, _, J.At(V, xs)); pv4), 0n, {==})); \{}}; \{}}} : @b03: Bool -> @g3: Etr.Good(c, w, v, J.At(V, xs)) -> @eb4: {U32.is_eq(0, v) == b03 : Bool} -> J.Stepped<c, w, m, Ch.Elim.if(b03, (St.st(m), p), cx, f, q, 0, Nil{}), Q>}(U32.is_eq(0, v), pv, {==})
    case X.Had.some{+v2, +d, +e, +X0, +T0, ey, +eg, B.TyOf{+p2, _, pd}}:
      %Equal.sym(Ch.Ty, g, Ch.Ty{v2, d, e}, ey) : J.Stepped<c, w, m, Ch.Elim.type(_, (St.st(m), p), cx, f, q, v), Q>
      {\{False: _ => +eb3 => u2 => J.no(c, w, m, ok, Q); \{True: \{Su.Both: +pv2 => +_ => +eb3 => \{P.ToCheck: px => cv => _ => so => back => (+z = both_may(m, J.Soft<c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Y>, {Ev.Term.inst(R0, J.At(V, xs)) == Y : Bk.Term}, so, r); J.step(c, w, m, ok, Ch.Job.check{St.st(m), cx, f, Ch.Ex.fun{q, d, e, Ch.Cod.at{Bool.not(S.Ref.is_closed(p)), p, Nil{}}}}, Q, J.JobIs.check{cx, f, Ch.Ex.fun{q, d, e, Ch.Cod.at{Bool.not(S.Ref.is_closed(p)), p, Nil{}}}, cs, xs, F, Bk.Term.All{Mg.Quan.of(q), T0, Ev.Term.subst(R0, Nil{}, 1n)}, {==}, J.Asks{px, pf, Fr.most_l(Mg.Term.loose(F), Mg.Term.loose(V), P.len(xs), cv), B.FunIs{T0, Ev.Term.subst(R0, Nil{}, 1n), hq, pd, B.AtIs{R0, Nil{}, pr, Unit{}, cr, By.bool.of(S.Ref.is_closed(p), b => {Bool.or(Bool.not(b), Mg.Term.lacks(R0, 0n)) == True{} : Bool}, eb2 => Ste.lacks_high(R0, 0n, (%Equal.sym(Nat, Mg.Term.loose(R0), 0n, Sl.is_tight(c, w, p, R0, pr, eb2)) : {Nat.is_le(_, 0n) == True{} : Bool}; {==})), eb2 => {==}), {==}}, {==}}, B.may_map(m, Su.Both<J.Soft<c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Y>, {Ev.Term.inst(R0, J.At(V, xs)) == Y : Bk.Term}>, J.Soft<c, cs, J.At(F, xs), Bk.Term.All{Mg.Quan.of(q), T0, Ev.Term.subst(R0, Nil{}, 1n)}>, z => {\{Su.Both: +s => e2 => {\{J.Soft: g2 => x => _ => \{Su.Both: bt => _ => J.Soft{g2, K.and.l(Mg.Term.below(J.At(F, xs), FT.Cells.len(cs)), Mg.Term.below(J.At(V, xs), FT.Cells.len(cs)), x), K.and.i(Mg.Term.below(T0, FT.Cells.len(cs)), Mg.Term.below(Ev.Term.subst(R0, Nil{}, 1n), FT.Cells.len(cs)), bt, {\{J.Soft: _ => _ => y2 => (%Sb.subst_nil(R0, 1n) : FT.Below(FT.Cells.len(cs), _); low_of(R0, Con{J.At(V, xs), Nil{}}, 0n, FT.Cells.len(cs), (%Equal.sym(Bk.Term, Ev.Term.inst(R0, J.At(V, xs)), Y, e2) : FT.Below(FT.Cells.len(cs), _); y2))); \{}} : @s2: J.Soft<c, cs, Bk.Term.App{Mg.Quan.of(q), J.At(F, xs), J.At(V, xs)}, Y> -> FT.Below(FT.Cells.len(cs), Ev.Term.subst(R0, Nil{}, 1n))}(s))}; \{}}; \{}} : @s3: J.Soft<c, cs, Bk.Term.App{Mg.Quan.of(q), J.At(F, xs), J.At(V, xs)}, Y> -> @h2: Su.Both<FT.Below(FT.Cells.len(cs), T0), J.Holds(c, cs, J.At(V, xs), T0)> -> J.Soft<c, cs, J.At(F, xs), Bk.Term.All{Mg.Quan.of(q), T0, Ev.Term.subst(R0, Nil{}, 1n)}>}(s, elim_cell(c, cs, n, Mg.Quan.of(q), J.At(F, xs), J.At(V, xs), Y, X0, T0, eg, Sl.is_one(c, w, m, ok, v, X0, J.At(V, xs), (%NO.eq.of(v2, v, eb3) : St.Is(c, w, _, X0); p2), pv2), s)); \{}} : @z2: Su.Both<J.Soft<c, cs, Bk.Term.App{Mg.Quan.of(q), J.At(F, xs), J.At(V, xs)}, Y>, {Ev.Term.inst(R0, J.At(V, xs)) == Y : Bk.Term}> -> J.Soft<c, cs, J.At(F, xs), Bk.Term.All{Mg.Quan.of(q), T0, Ev.Term.subst(R0, Nil{}, 1n)}>}(z), z)}, P.shown(w, m, J.Holds(c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Y), Q, back, Su.Both<J.Soft<c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Y>, {Ev.Term.inst(R0, J.At(V, xs)) == Y : Bk.Term}>, z, J.Holds(c, cs, J.At(F, xs), Bk.Term.All{Mg.Quan.of(q), T0, Ev.Term.subst(R0, Nil{}, 1n)}), z => p3 => {\{Su.Both: s4 => e3 => (%e3 : J.Holds(c, cs, Bk.Term.App{Mg.Quan.of(q), J.At(F, xs), J.At(V, xs)}, _); %Equal.sym(Bk.Term, R0, Ev.Term.subst(R0, Nil{}, 1n), Sb.subst_nil(R0, 1n)) : J.Holds(c, cs, Bk.Term.App{Mg.Quan.of(q), J.At(F, xs), J.At(V, xs)}, Ev.Term.inst(_, J.At(V, xs))); {\{Su.Both: _ => x2 => R.app(c, cs, Mg.Quan.of(q), J.At(F, xs), J.At(V, xs), T0, Ev.Term.subst(R0, Nil{}, 1n), p3, x2); \{}} : @h22: Su.Both<FT.Below(FT.Cells.len(cs), T0), J.Holds(c, cs, J.At(V, xs), T0)> -> J.Holds(c, cs, Bk.Term.App{Mg.Quan.of(q), J.At(F, xs), J.At(V, xs)}, Ev.Term.inst(Ev.Term.subst(R0, Nil{}, 1n), J.At(V, xs)))}(elim_cell(c, cs, n, Mg.Quan.of(q), J.At(F, xs), J.At(V, xs), Y, X0, T0, eg, Sl.is_one(c, w, m, ok, v, X0, J.At(V, xs), (%NO.eq.of(v2, v, eb3) : St.Is(c, w, _, X0); p2), pv2), s4))); \{}} : @z3: Su.Both<J.Soft<c, cs, Bk.Term.App{Mg.Quan.of(q), J.At(F, xs), J.At(V, xs)}, Y>, {Ev.Term.inst(R0, J.At(V, xs)) == Y : Bk.Term}> -> J.Holds(c, cs, Bk.Term.App{Mg.Quan.of(q), J.At(F, xs), J.At(V, xs)}, Y)}(z))})); \{}}; \{}}; \{}}} : @b02: Bool -> @pv3: Etr.Good(c, w, v, J.At(V, xs)) -> @+eb3: {U32.is_eq(v2, v) == b02 : Bool} -> @u2: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q> -> J.Stepped<c, w, m, Ch.Elim.if(b02, (St.st(m), p), cx, f, q, d, e), Q>}(U32.is_eq(v2, v), pv, {==}, u)

def picked_eq(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -X1: Bk.Term, -v: U32, -S0: Bk.Term, -top: U32, p: St.Ran<c, w, m, r, R0 => {Nat.is_le(Mg.Term.loose(R0), 1n) == True{} : Bool}, R0 => Su.Picked<X1, v, S0, top, R0>>) ->
  St.Ran<c, w, m, r, R0 => {Nat.is_le(Mg.Term.loose(R0), 1n) == True{} : Bool}, R0 => {Ev.Term.inst(R0, S0) == X1 : Bk.Term}>:
  match p:
    case St.Ran{w2, +m2, t, +R0, e, ok, la, pt, ol, cr, q}:
      St.Ran{w2, m2, t, R0, e, ok, la, pt, ol, cr, B.may_map(m2, Su.Picked<X1, v, S0, top, R0>, {Ev.Term.inst(R0, S0) == X1 : Bk.Term}, p => {\{Su.Picked: e2 => _ => e2; \{}} : @p2: Su.Picked<X1, v, S0, top, R0> -> {Ev.Term.inst(R0, S0) == X1 : Bk.Term}}(p), q)}

def elim_picked(
  +c: St.Ctx, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), +V: Bk.Term, +v: U32, +pv: Etr.Good(c, w, v, J.At(V, xs)), +X1: Bk.Term, e1: St.May<m, {X1 == Y : Bk.Term}>, -r: S.St & U32, z: St.Ran<c, w, m, r, R0 => {Nat.is_le(Mg.Term.loose(R0), 1n) == True{} : Bool}, R0 => {Ev.Term.inst(R0, J.At(V, xs)) == X1 : Bk.Term}>,
  +n: Nat, -g: Ch.Ty, h: @-w2: Mg.Rows -> @+m2: St.M -> @+la: St.Later<w, m, w2, m2> -> X.Had<c, w2, g, cs, n>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Elim.type(g, r, cx, f, q, v), Q>:
  match z:
    case St.Ran{w2, +m2, +p, +R0, er, +ok, +la, pr, _, cr, e2}:
      %Equal.sym(S.St & U32, r, (St.st(m2), p), er) : J.Stepped<c, w, m, Ch.Elim.type(g, _, cx, f, q, v), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Elim.type(g, (St.st(m2), p), cx, f, q, v), Q,
        elim_had(c, w2, m2, ok, cx, y, cs, xs, Y, Q, q, hq, f, F, Sl.is_later(c, w, m, w2, m2, la, f, F, pf), V, p, R0, pr, cr,
          B.may_two(m2, {Ev.Term.inst(R0, J.At(V, xs)) == X1 : Bk.Term}, {X1 == Y : Bk.Term}, {Ev.Term.inst(R0, J.At(V, xs)) == Y : Bk.Term}, a => b => Equal.trans(Bk.Term, Ev.Term.inst(R0, J.At(V, xs)), X1, Y, a, b), e2, Sl.may_later(w, m, w2, m2, {X1 == Y : Bk.Term}, la, e1)),
          n, v, good_later(c, w, m, w2, m2, la, v, J.At(V, xs), pv), g, h(w2, m2, la), P.check_later(c, w, m, w2, m2, la, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q, u)))

def elim_real(
  +c: St.Ctx, +hc: Su.Checks(c), -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), +V: Bk.Term, +v: U32, +pv: Etr.Good(c, w, v, J.At(V, xs)), -r: S.St & U32, z: St.Ran<c, w, m, r, X1 => Sl.Tight(X1), X1 => {X1 == Y : Bk.Term}>,
  +n: Nat, -g: Ch.Ty, h: @-w2: Mg.Rows -> @+m2: St.M -> @+la: St.Later<w, m, w2, m2> -> X.Had<c, w2, g, cs, n>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Elim.type(g, Ch.Elim.pick(r, v), cx, f, q, v), Q>:
  match z:
    case St.Ran{w2, +m2, +t, +X1, er, +ok, +la, pt, _, tt, e1}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), er) : J.Stepped<c, w, m, Ch.Elim.type(g, Ch.Elim.pick(_, v), cx, f, q, v), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Elim.type(g, E.Pick.of(St.st(m2), t, v, 4294967295), cx, f, q, v), Q,
        elim_picked(c, w2, m2, cx, y, cs, xs, Y, Q, q, hq, f, F, Sl.is_later(c, w, m, w2, m2, la, f, F, pf), V, v, good_later(c, w, m, w2, m2, la, v, J.At(V, xs), pv), X1, e1, E.Pick.of(St.st(m2), t, v, 4294967295),
          {\{Su.Both: pv2 => tv => picked_eq(c, w2, m2, E.Pick.of(St.st(m2), t, v, 4294967295), X1, v, J.At(V, xs), 4294967295, Su.pick(c, w2, m2, ok, hc, t, v, 4294967295, X1, J.At(V, xs), pt, tt, pv2, tv)); \{}} : @g2: Etr.Good(c, w2, v, J.At(V, xs)) -> St.Ran<c, w2, m2, E.Pick.of(St.st(m2), t, v, 4294967295), R0 => {Nat.is_le(Mg.Term.loose(R0), 1n) == True{} : Bool}, R0 => {Ev.Term.inst(R0, J.At(V, xs)) == X1 : Bk.Term}>}(good_later(c, w, m, w2, m2, la, v, J.At(V, xs), pv)),
          n, g, w3 => m3 => l3 => h(w3, m3, Sl.later_trans(w, m, w2, m2, w3, m3, la, l3)), P.check_later(c, w, m, w2, m2, la, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q, u)))

def elim_go(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), +V: Bk.Term, +v: U32, +pv: Etr.Good(c, w, v, J.At(V, xs)), +i: U32, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Elim.go(St.st(m), cx, f, q, v, i, y), Q>:
  match cx u:
    case Ch.Cx{+l, +vs, +ts} P.ToCheck{+px, _, +py, +so, _}:
      elim_real(c, hc, w, m, cx, y, cs, xs, Y, Q, q, hq, f, F, pf, V, v, pv, Ch.Real.term(St.st(m), l, y),
        Rl.real(c, hc, w, m, ok, l, y, Y, py, B.may_map(m, J.Soft<c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Y>, FT.Below(U32.to_nat(l), Y), s => Rw.at_level(c, w, cx, cs, xs, px, Y, Rw.soft_y(c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Y, s)), so)),
        U32.to_nat(i), Ch.Types.get(ts, i), w2 => m2 => la => In.cx_get(c, w2, cx, cs, xs, B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px), i), u)

def elim_row(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), +V: Bk.Term, +x: U32, pv: Etr.Good(c, w, x, J.At(V, xs)), r: P.AnyRow<m, x>, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Elim.level(S.Row.view(St.st(m), x), cx, f, q, x, y), Q>:
  match r:
    case P.AnyRow{n, +a, b, d, ev}:
      %Equal.sym(S.View, S.Row.view(St.st(m), x), S.View{St.st(m), n, a, b, d}, ev) : J.Stepped<c, w, m, Ch.Elim.level(_, cx, f, q, x, y), Q>
      elim_go(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, q, hq, f, F, pf, V, x, pv, U32.sub(Ch.Cx.l(cx), U32.inc(a)), u)

def elim_way(
  b0: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), +V: Bk.Term, +x: U32, pv: Etr.Good(c, w, E.Var.value(b0, x, Ch.Cx.e(cx)), J.At(V, xs)), u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Elim.of(Bool.pick(Nat, b0, 0n, Bool.pick(Nat, S.Ref.is(x, S.K.FVR()), 1n, 2n)), St.st(m), cx, f, q, x, y), Q>:
  match b0:
    case True{}:
      elim_go(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, q, hq, f, F, pf, V, Ch.Cx.nth(cx, S.Ref.at(x)), pv, S.Ref.at(x), u)
    case False{}:
      {\{True: elim_go(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, q, hq, f, F, pf, V, x, pv, U32.sub(Ch.Cx.l(cx), U32.inc(S.Ref.at(x))), u); \{False: elim_row(c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, q, hq, f, F, pf, V, x, pv, P.any_row(m, x), u); \{}}} : @b02: Bool -> J.Stepped<c, w, m, Ch.Elim.of(Bool.pick(Nat, b02, 1n, 2n), St.st(m), cx, f, q, x, y), Q>}(S.Ref.is(x, S.K.FVR()))

def elim(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +y: Ch.Ex, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, +q: U32, +hq: B.IsQuan(q), +f: U32, +F: Bk.Term, +pf: St.Is(c, w, f, F), +V: Bk.Term, +x: U32, px: St.Is(c, w, x, V), hx: {Bool.or(S.Ref.is(x, S.K.VAR()), S.Ref.is_free(x)) == True{} : Bool}, u: P.ToCheck<c, w, m, cx, y, cs, xs, Bk.Term.App{Mg.Quan.of(q), F, V}, Y, Q>
) -> J.Stepped<c, w, m, Ch.Elim.of(Bool.pick(Nat, S.Ref.is(x, S.K.VAR()), 0n, Bool.pick(Nat, S.Ref.is(x, S.K.FVR()), 1n, 2n)), St.st(m), cx, f, q, x, y), Q>:
  match u:
    case P.ToCheck{+pc, +cv, _, _, _}:
      elim_way(S.Ref.is(x, S.K.VAR()), c, hc, ba, w, m, ok, cx, y, cs, xs, Y, Q, q, hq, f, F, pf, V, x,
        Etr.var_value(c, w, S.Ref.is(x, S.K.VAR()), x, V, Ch.Cx.e(cx), xs, px, X.cx_env(c, w, cx, cs, xs, pc), Fr.most_r(Mg.Term.loose(F), Mg.Term.loose(V), P.len(xs), cv), {==}, hx),
        u)
