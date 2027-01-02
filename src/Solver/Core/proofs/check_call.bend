import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as NO
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/free_typed.bend as FT
import ../../../Theory/proofs/meta_fits.bend as MF
import ../store.bend as S
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check_base.bend as B
import ./check_types.bend as T
import ./check_job.bend as J
import ./check_rules.bend as R
import ./check_step.bend as P
import ./check_quan.bend as Qn
import ./check_lam.bend as Lm
import ./check_let.bend as Le
import ./check_rwt.bend as Rw
import ../../../Theory/proofs/act.bend as Ac
import ./eval_tree.bend as Eva
import ../../../Shared/proofs/split.bend as Spl

# The type of a function that is not known by its parts
# ===================================================

type AllGot<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Ch.Fun, -R: Bk.Term> is Data:
  AllGot.no{-w2: Mg.Rows, m2: St.M, named: Bool, d: U32, p: U32, e: List<&2, U32>, er: {r == Ch.Fun{St.st(m2), 4, d, e, Ch.Cod.at{named, p, e}} : Ch.Fun}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>}
  AllGot.yes{
    -w2: Mg.Rows, m2: St.M, q: U32, named: Bool, d: U32, p: U32, e: List<&2, U32>, D: Bk.Term, K0: Bk.Term, er: {r == Ch.Fun{St.st(m2), q, d, e, Ch.Cod.at{named, p, e}} : Ch.Fun},
    ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, hq: B.IsQuan(q), pd: B.Valued<c, w2, d, e, D>, pk: B.AtIs<c, w2, named, p, e, K0>,
    so: St.May<m2, MF.Run<St.Ctx.ds(c), R, Bk.Term.All{Mg.Quan.of(q), D, K0}>>}

def all_row(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +e: List<&2, U32>, -R: Bk.Term, +T0: Bk.Term, +es: List<&2, Bk.Term>, +pe: Su.Env(c, w, e, es),
  +cv: Su.Covers(T0, es), eT: {R == Ev.Term.subst(T0, es, 0n) : Bk.Term}, r: T.Row2<c, w, m, t, 17n, T0>
) -> AllGot<c, w, m, Ch.Fun.view(S.Row.view(St.st(m), t), e), R>:
  match r:
    case T.Row2{+n, +a, +b, +d, +X, +Y, ev, px, py, ko, +eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), n, a, b, d}, ev) : AllGot<c, w, m, Ch.Fun.view(_, e), R>
      AllGot.yes{w, m, S.Quan.of(n), S.Mask.named(n), a, b, e, Ev.Term.subst(X, es, 0n), Ev.Term.subst(Y, es, 1n), {==}, ok, Sl.later_refl(w, m),
        T.quan_is(n), B.Valued{X, es, px, pe, T.bind_a(X, Y, List.length(&2, Bk.Term, es), (%eq : Su.Covers(_, es); cv)), {==}},
        B.AtIs{Y, es, py, pe, T.bind_b(X, Y, List.length(&2, Bk.Term, es), (%eq : Su.Covers(_, es); cv)), ko, {==}},
        St.May.yes{
          %Equal.sym(Bk.Quan, Mg.Quan.of(S.Quan.of(n)), Mg.Quan.of(n), Eva.quan_row(n)) : MF.Run<St.Ctx.ds(c), R, Bk.Term.All{_, Ev.Term.subst(X, es, 0n), Ev.Term.subst(Y, es, 1n)}>
          MF.Run.refl{(%eq : {R == Ev.Term.subst(_, es, 0n) : Bk.Term}; eT)}}}

def all_if(
  b: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, eb: {S.Ref.is(t, 17) == b : Bool}, +e: List<&2, U32>, +R: Bk.Term, p: B.Valued<c, w, t, e, R>
) -> AllGot<c, w, m, Ch.Fun.if(b, St.st(m), t, e), R>:
  match b p:
    case True{} B.Valued{+T0, +es, pt, pe, cv, eT}:
      all_row(c, w, m, ok, t, e, R, T0, es, pe, cv, eT, T.row2(c, w, m, ok, t, T0, pt, 17n, Eva.kind_of(t, 17, eb), {==}))
    case False{} _:
      AllGot.no{w, m, b, S.RFL(), S.RFL(), Nil{}, {==}, ok, Sl.later_refl(w, m)}

def all_next(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, +la: St.Later<w, m, w1, m1>, -r: Ch.Fun, -R: Bk.Term, -R1: Bk.Term, q: St.May<m1, MF.Run<St.Ctx.ds(c), R, R1>>,
  p: AllGot<c, w1, m1, r, R1>
) -> AllGot<c, w, m, r, R>:
  match p:
    case AllGot.no{w2, +m2, nm, d, k, e, er, ok, l2}:
      AllGot.no{w2, m2, nm, d, k, e, er, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2)}
    case AllGot.yes{w2, +m2, +q0, +nm, +d, +k, +e, +D, +K0, er, ok, +l2, hq, pd, pk, so}:
      AllGot.yes{w2, m2, q0, nm, d, k, e, D, K0, er, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), hq, pd, pk,
        T.run_next(St.Ctx.ds(c), w1, m1, w2, m2, l2, R, R1, Bk.Term.All{Mg.Quan.of(q0), D, K0}, q, so)}

def all_got(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: Ch.Got, -R: Bk.Term, p: T.GotIs<c, w, m, r, R>) -> AllGot<c, w, m, Ch.Fun.got(r), R>:
  match p:
    case T.GotIs{w2, +m2, +t, +e, +R2, er, +ok, la, pv, so}:
      %Equal.sym(Ch.Got, r, Ch.Got{St.st(m2), t, e}, er) : AllGot<c, w, m, Ch.Fun.got(_), R>
      all_next(c, w, m, w2, m2, la, Ch.Fun.if(S.Ref.is(t, 17), St.st(m2), t, e), R, R2, so, all_if(S.Ref.is(t, 17), c, w2, m2, ok, t, {==}, e, R2, pv))

# A call
# ------

type CallIs<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -cx: Ch.Cx, -x: U32, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -q: U32, -F: Bk.Term, -V: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data> is Type:
  CallIs{
    hq: B.IsQuan(q), px: B.CxIs(c, w, cx, cs, xs), pa: St.Is(c, w, x, V), cv: Su.Covers(Bk.Term.App{Mg.Quan.of(q), F, V}, xs),
    so: St.May<m, J.Soft<c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Bk.Term.Rfl{}>>, back: J.FinT(c, w, m, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Q)}

def call_later(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +cx: Ch.Cx, +x: U32, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: U32, +F: Bk.Term, +V: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  u: CallIs<c, w, m, cx, x, cs, xs, q, F, V, Q>
) -> CallIs<c, w2, m2, cx, x, cs, xs, q, F, V, Q>:
  match u:
    case CallIs{hq, px, pa, cv, so, back}:
      CallIs{hq, B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px), Sl.is_later(c, w, m, w2, m2, la, x, V, pa), cv, Sl.may_later(w, m, w2, m2, J.Soft<c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Bk.Term.Rfl{}>, la, so),
        J.fint_later(c, w, m, w2, m2, la, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Q, back)}

# what the job of the argument knows
def Argd(-c: St.Ctx, -cs: FT.Cells(), -V: Bk.Term, -F: Bk.Term, -q: Bk.Quan, -D: Bk.Term, -K0: Bk.Term) -> Data:
  Su.Both<J.Soft<c, cs, V, D>, Su.Both<FT.Below(FT.Cells.len(cs), K0), J.Holds(c, cs, F, Bk.Term.All{q, D, K0})>>

def call_none(+q: U32, hq: B.IsQuan(q), -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, -cx: Ch.Cx, -x: U32, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, -d: U32, -e: List<&2, U32>, -named: Bool, -k: U32) ->
  J.Stepped<c, w, m, Ch.Call.if(U32.is_eq(4, q), St.st(m), cx, x, d, e, Ch.Cod.at{named, k, e}), Q>:
  %{{\{Qn.Two: +b0 => +b1 => e => (%Equal.sym(U32, q, Qn.V2(b0, b1), e) : {False{} == U32.is_eq(4, _) : Bool}; Spl.bool(b0, b02 => {False{} == U32.is_eq(4, Qn.V2(b02, b1)) : Bool}, Spl.bool(b1, b12 => {False{} == U32.is_eq(4, Qn.V2(True{}, b12)) : Bool}, {==}, {==}), Spl.bool(b1, b12 => {False{} == U32.is_eq(4, Qn.V2(False{}, b12)) : Bool}, {==}, {==}))); \{}} : @s2: Qn.Two<q> -> {False{} == U32.is_eq(4, q) : Bool}}(Qn.two(q, hq)) : {False{} == U32.is_eq(4, q) : Bool}} : J.Stepped<c, w, m, Ch.Call.if(_, St.st(m), cx, x, d, e, Ch.Cod.at{named, k, e}), Q>
  J.no(c, w, m, ok, Q)

def call_fun(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +x: U32, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: U32, +F: Bk.Term, +V: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +R0: Bk.Term, +a: St.May<m, Le.Typ1(c, cs, J.At(F, xs), R0)>, -r: Ch.Fun, p: AllGot<c, w, m, r, R0>, u: CallIs<c, w, m, cx, x, cs, xs, q, F, V, Q>
) -> J.Stepped<c, w, m, Ch.Call.fun(r, q, cx, x), Q>:
  match p u:
    case AllGot.no{w2, +m2, named, d, k, e, er, ok, la} CallIs{hq, _, _, _, _, _}:
      %Equal.sym(Ch.Fun, r, Ch.Fun{St.st(m2), 4, d, e, Ch.Cod.at{named, k, e}}, er) : J.Stepped<c, w, m, Ch.Call.fun(_, q, cx, x), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Call.if(U32.is_eq(4, q), St.st(m2), cx, x, d, e, Ch.Cod.at{named, k, e}), Q, call_none(q, hq, c, w2, m2, ok, cx, x, Q, d, e, named, k))
    case AllGot.yes{+w2, +m2, +p, +named, +d, +k, +e, +D, +K0, er, +ok, +la, _, pd, pk, r2} u:
      +t4: Bk.Term = Bk.Term.All{Mg.Quan.of(q), D, K0}
      -t3 = Argd(c, cs, J.At(V, xs), J.At(F, xs), Mg.Quan.of(q), D, K0)
      -t2 = J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs)
      -t1 = Le.Typ1(c, cs, J.At(F, xs), R0)
      %Equal.sym(Ch.Fun, r, Ch.Fun{St.st(m2), p, d, e, Ch.Cod.at{named, k, e}}, er) : J.Stepped<c, w, m, Ch.Call.fun(_, q, cx, x), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Call.if(U32.is_eq(p, q), St.st(m2), cx, x, d, e, Ch.Cod.at{named, k, e}), Q,
        {\{False: eb2 => _ => J.no(c, w2, m2, ok, Q); \{True: eb2 => \{CallIs: _ => px => pa => cv => so => back => J.step(c, w2, m2, ok, Ch.Job.arg{St.st(m2), cx, x, named, d, k, e}, Q, J.JobIs.arg{cx, x, named, d, k, e, cs, xs, Mg.Quan.of(q), J.At(F, xs), V, D, K0, {==}, px, pa, K.most_r(Mg.Term.loose(F), Mg.Term.loose(V), P.len(xs), cv), pd, pk, B.may_two(m2, Su.Both<t1, J.Soft<c, cs, t2, Bk.Term.Rfl{}>>, MF.Run<St.Ctx.ds(c), R0, t4>, t3, a3 => +r3 => {\{Su.Both: \{Su.Both: b2 => p2 => \{J.Soft: g => x2 => _ => (+ba2 = Fr.run_below(St.Ctx.ds(c), R0, t4, r3, P.solid(c, ba), FT.Cells.len(cs), b2); Su.Both{J.Soft{g, K.and.r(Mg.Term.below(J.At(F, xs), FT.Cells.len(cs)), Mg.Term.below(J.At(V, xs), FT.Cells.len(cs)), x2), Lm.all_dom(FT.Cells.len(cs), Mg.Quan.of(q), D, K0, ba2)}, Su.Both{Lm.all_cod(FT.Cells.len(cs), Mg.Quan.of(q), D, K0, ba2), R.run(c, P.solid(c, ba), cs, J.At(F, xs), R0, t4, r3, p2)}}); \{}}; \{}}; \{}} : @a2: Su.Both<t1, J.Soft<c, cs, Bk.Term.App{Mg.Quan.of(q), J.At(F, xs), J.At(V, xs)}, Bk.Term.Rfl{}>> -> t3}(a3), B.may_two(m2, t1, J.Soft<c, cs, t2, Bk.Term.Rfl{}>, Su.Both<t1, J.Soft<c, cs, t2, Bk.Term.Rfl{}>>, a3 => b => Su.Both{a3, b}, Sl.may_later(w, m, w2, m2, t1, la, a), so), (%NO.eq.of(p, q, eb2) : St.May<m2, MF.Run<St.Ctx.ds(c), R0, Bk.Term.All{Mg.Quan.of(_), D, K0}>>; r2)), back}); \{}}; \{}}} : @b02: Bool -> @eb2: {U32.is_eq(p, q) == b02 : Bool} -> @u2: CallIs<c, w2, m2, cx, x, cs, xs, q, F, V, Q> -> J.Stepped<c, w2, m2, Ch.Call.if(b02, St.st(m2), cx, x, d, e, Ch.Cod.at{named, k, e}), Q>}(U32.is_eq(p, q), {==}, call_later(c, w, m, w2, m2, la, cx, x, cs, xs, q, F, V, Q, u)))

def call_got(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +x: U32, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: U32, +F: Bk.Term, +V: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +t: U32, +e: List<&2, U32>, p: J.NZ<t, J.Inferred<c, w, m, t, e, cs, J.At(F, xs)>>, u: CallIs<c, w, m, cx, x, cs, xs, q, F, V, Q>
) -> J.Stepped<c, w, m, Ch.Call.fun(Ch.Fun.got(Ch.Got.type(St.st(m), t, e)), q, cx, x), Q>:
  match p u:
    case J.NZ.no{h} CallIs{hq, _, _, _, _, _}:
      -t1 = Ch.Got.type(St.st(m), 0, e)
      %Equal.sym(U32, t, 0, h) : J.Stepped<c, w, m, Ch.Call.fun(Ch.Fun.got(Ch.Got.type(St.st(m), _, e)), q, cx, x), Q>
      {\{Rw.Idle: +m2 => t2 => e2 => eg => ok2 => la => hf => _ => (%Equal.sym(Ch.Got, t1, Ch.Got{St.st(m2), t2, e2}, eg) : J.Stepped<c, w, m, Ch.Call.fun(Ch.Fun.got(_), q, cx, x), Q>; %Equal.sym(Bool, S.Ref.is(t2, 17), False{}, hf) : J.Stepped<c, w, m, Ch.Call.fun(Ch.Fun.if(_, St.st(m2), t2, e2), q, cx, x), Q>; J.step_from(c, w, m, w, m2, la, Ch.Call.if(U32.is_eq(4, q), St.st(m2), cx, x, S.RFL(), Nil{}, Ch.Cod.at{False{}, S.RFL(), Nil{}}), Q, call_none(q, hq, c, w, m2, ok2, cx, x, Q, S.RFL(), Nil{}, False{}, S.RFL()))); \{}} : @p2: Rw.Idle<c, w, m, t1> -> J.Stepped<c, w, m, Ch.Call.fun(Ch.Fun.got(t1), q, cx, x), Q>}(Rw.idle(c, w, m, ok, e, 0, {==}))
    case J.NZ.yes{J.Inferred{+R0, pr, a}} u:
      call_fun(c, ba, w, m, cx, x, cs, xs, q, F, V, Q, R0, a, Ch.Fun.got(Ch.Got.type(St.st(m), t, e)), all_got(c, w, m, Ch.Got.type(St.st(m), t, e), R0, T.got_type(c, w, m, ok, hc, ba, t, e, R0, pr)), u)

def call_next(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +x: U32, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: U32, +F: Bk.Term, +V: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  -g: Ch.Got, p: J.Res<c, w, m, g, Le.Typed1(c, cs, J.At(F, xs))>, u: CallIs<c, w, m, cx, x, cs, xs, q, F, V, Q>
) -> J.Stepped<c, w, m, Ch.Call.next(g, cx, q, x), Q>:
  match p:
    case J.Res{w2, +m2, +t, +e, eg, +ok, +la, p}:
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), t, e}, eg) : J.Stepped<c, w, m, Ch.Call.next(_, cx, q, x), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Call.fun(Ch.Fun.got(Ch.Got.type(St.st(m2), t, e)), q, cx, x), Q,
        call_got(c, hc, ba, w2, m2, ok, cx, x, cs, xs, q, F, V, Q, t, e, p, call_later(c, w, m, w2, m2, la, cx, x, cs, xs, q, F, V, Q, u)))
