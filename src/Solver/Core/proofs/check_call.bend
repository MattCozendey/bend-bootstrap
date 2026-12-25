import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as NO
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/free_typed.bend as FT
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/meta_fits.bend as MF
import ../store.bend as S
import ../eval.bend as E
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./state.bend as St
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
import ./check_let.bend as Le
import ./check_value.bend as V
import ./check_rwt.bend as Rw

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
          %Equal.sym(Bk.Quan, Mg.Quan.of(S.Quan.of(n)), Mg.Quan.of(n), T.quan_same(n)) : MF.Run<St.Ctx.ds(c), R, Bk.Term.All{_, Ev.Term.subst(X, es, 0n), Ev.Term.subst(Y, es, 1n)}>
          MF.Run.refl{(%eq : {R == Ev.Term.subst(_, es, 0n) : Bk.Term}; eT)}}}

def all_if(
  b: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, eb: {S.Ref.is(t, 17) == b : Bool}, +e: List<&2, U32>, +R: Bk.Term, p: B.Valued<c, w, t, e, R>
) -> AllGot<c, w, m, Ch.Fun.if(b, St.st(m), t, e), R>:
  match b p:
    case True{} B.Valued{+T0, +es, pt, pe, cv, eT}:
      all_row(c, w, m, ok, t, e, R, T0, es, pe, cv, eT, T.row2(c, w, m, ok, t, T0, pt, 17n, T.kind_is(t, 17, eb), {==}))
    case False{} _:
      AllGot.no{w, m, False{}, S.RFL(), S.RFL(), Nil{}, {==}, ok, Sl.later_refl(w, m)}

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

def argd_of(
  +c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +V: Bk.Term, +F: Bk.Term, +q: Bk.Quan, +D: Bk.Term, +K0: Bk.Term, +R0: Bk.Term,
  a: Su.Both<Le.Typ1(c, cs, F, R0), J.Soft<c, cs, Bk.Term.App{q, F, V}, Bk.Term.Rfl{}>>, +r: MF.Run<St.Ctx.ds(c), R0, Bk.Term.All{q, D, K0}>
) -> Argd(c, cs, V, F, q, D, K0):
  match a:
    case Su.Both{Su.Both{b, p}, J.Soft{g, x, _}}:
      +ba = Fr.run_below(St.Ctx.ds(c), R0, Bk.Term.All{q, D, K0}, r, so, FT.Cells.len(cs), b)
      Su.Both{J.Soft{g, K.and.r(Mg.Term.below(F, FT.Cells.len(cs)), Mg.Term.below(V, FT.Cells.len(cs)), x), Lm.all_dom(FT.Cells.len(cs), q, D, K0, ba)},
        Su.Both{Lm.all_cod(FT.Cells.len(cs), q, D, K0, ba), R.run(c, so, cs, F, R0, Bk.Term.All{q, D, K0}, r, p)}}

def call_if(
  b0: Bool, +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +cx: Ch.Cx, +x: U32, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: U32, +F: Bk.Term, +V: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +p: U32, eb: {U32.is_eq(p, q) == b0 : Bool}, +named: Bool, +d: U32, +k: U32, +e: List<&2, U32>, +D: Bk.Term, +K0: Bk.Term, +R0: Bk.Term, pd: B.Valued<c, w, d, e, D>, pk: B.AtIs<c, w, named, k, e, K0>,
  +a: St.May<m, Le.Typ1(c, cs, J.At(F, xs), R0)>, r: St.May<m, MF.Run<St.Ctx.ds(c), R0, Bk.Term.All{Mg.Quan.of(p), D, K0}>>, u: CallIs<c, w, m, cx, x, cs, xs, q, F, V, Q>
) -> J.Stepped<c, w, m, Ch.Call.if(b0, St.st(m), cx, x, d, e, Ch.Cod.at{named, k, e}), Q>:
  match b0 u:
    case False{} _:
      J.no(c, w, m, ok, Q)
    case True{} CallIs{hq, px, pa, cv, so, back}:
      J.step(c, w, m, ok, Ch.Job.arg{St.st(m), cx, x, named, d, k, e}, Q,
        J.JobIs.arg{cx, x, named, d, k, e, cs, xs, Mg.Quan.of(q), J.At(F, xs), V, D, K0, {==}, px, pa, Fr.most_r(Mg.Term.loose(F), Mg.Term.loose(V), P.len(xs), cv), pd, pk,
          B.may_two(m, Su.Both<Le.Typ1(c, cs, J.At(F, xs), R0), J.Soft<c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Bk.Term.Rfl{}>>, MF.Run<St.Ctx.ds(c), R0, Bk.Term.All{Mg.Quan.of(q), D, K0}>, Argd(c, cs, J.At(V, xs), J.At(F, xs), Mg.Quan.of(q), D, K0),
            a => r => argd_of(c, P.solid(c, ba), cs, J.At(V, xs), J.At(F, xs), Mg.Quan.of(q), D, K0, R0, a, r),
            B.may_two(m, Le.Typ1(c, cs, J.At(F, xs), R0), J.Soft<c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Bk.Term.Rfl{}>, Su.Both<Le.Typ1(c, cs, J.At(F, xs), R0), J.Soft<c, cs, J.At(Bk.Term.App{Mg.Quan.of(q), F, V}, xs), Bk.Term.Rfl{}>>, a => b => Su.Both{a, b}, a, so),
            (%NO.eq.of(p, q, eb) : St.May<m, MF.Run<St.Ctx.ds(c), R0, Bk.Term.All{Mg.Quan.of(_), D, K0}>>; r)),
          back})

def call_none(+q: U32, hq: B.IsQuan(q), -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, -cx: Ch.Cx, -x: U32, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, -d: U32, -e: List<&2, U32>, -named: Bool, -k: U32) ->
  J.Stepped<c, w, m, Ch.Call.if(U32.is_eq(4, q), St.st(m), cx, x, d, e, Ch.Cod.at{named, k, e}), Q>:
  %Qn.four_not(q, hq) : J.Stepped<c, w, m, Ch.Call.if(_, St.st(m), cx, x, d, e, Ch.Cod.at{named, k, e}), Q>
  J.no(c, w, m, ok, Q)

def call_fun(
  +c: St.Ctx, +ba: Sl.Base<c>, -w: Mg.Rows, -m: St.M, +cx: Ch.Cx, +x: U32, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: U32, +F: Bk.Term, +V: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +R0: Bk.Term, a: St.May<m, Le.Typ1(c, cs, J.At(F, xs), R0)>, -r: Ch.Fun, p: AllGot<c, w, m, r, R0>, u: CallIs<c, w, m, cx, x, cs, xs, q, F, V, Q>
) -> J.Stepped<c, w, m, Ch.Call.fun(r, q, cx, x), Q>:
  match p u:
    case AllGot.no{w2, +m2, named, d, k, e, er, ok, la} CallIs{hq, _, _, _, _, _}:
      %Equal.sym(Ch.Fun, r, Ch.Fun{St.st(m2), 4, d, e, Ch.Cod.at{named, k, e}}, er) : J.Stepped<c, w, m, Ch.Call.fun(_, q, cx, x), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Call.if(U32.is_eq(4, q), St.st(m2), cx, x, d, e, Ch.Cod.at{named, k, e}), Q, call_none(q, hq, c, w2, m2, ok, cx, x, Q, d, e, named, k))
    case AllGot.yes{w2, +m2, +p, +named, +d, +k, +e, +D, +K0, er, +ok, +la, hp, pd, pk, r2} u:
      %Equal.sym(Ch.Fun, r, Ch.Fun{St.st(m2), p, d, e, Ch.Cod.at{named, k, e}}, er) : J.Stepped<c, w, m, Ch.Call.fun(_, q, cx, x), Q>
      J.step_from(c, w, m, w2, m2, la, Ch.Call.if(U32.is_eq(p, q), St.st(m2), cx, x, d, e, Ch.Cod.at{named, k, e}), Q,
        call_if(U32.is_eq(p, q), c, ba, w2, m2, ok, cx, x, cs, xs, q, F, V, Q, p, {==}, named, d, k, e, D, K0, R0, pd, pk, Sl.may_later(w, m, w2, m2, Le.Typ1(c, cs, J.At(F, xs), R0), la, a), r2, call_later(c, w, m, w2, m2, la, cx, x, cs, xs, q, F, V, Q, u)))

def call_idle(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -cx: Ch.Cx, -x: U32, +q: U32, hq: B.IsQuan(q), -g: Ch.Got, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data, p: Rw.Idle<c, w, m, g>
) -> J.Stepped<c, w, m, Ch.Call.fun(Ch.Fun.got(g), q, cx, x), Q>:
  match p:
    case Rw.Idle{+m2, t, e, eg, ok, la, hf, _}:
      %Equal.sym(Ch.Got, g, Ch.Got{St.st(m2), t, e}, eg) : J.Stepped<c, w, m, Ch.Call.fun(Ch.Fun.got(_), q, cx, x), Q>
      %Equal.sym(Bool, S.Ref.is(t, 17), False{}, hf) : J.Stepped<c, w, m, Ch.Call.fun(Ch.Fun.if(_, St.st(m2), t, e), q, cx, x), Q>
      J.step_from(c, w, m, w, m2, la, Ch.Call.if(U32.is_eq(4, q), St.st(m2), cx, x, S.RFL(), Nil{}, Ch.Cod.at{False{}, S.RFL(), Nil{}}), Q, call_none(q, hq, c, w, m2, ok, cx, x, Q, S.RFL(), Nil{}, False{}, S.RFL()))

def call_zero(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, -cx: Ch.Cx, -x: U32, +q: U32, hq: B.IsQuan(q), -t: U32, h: {t == 0 : U32}, -e: List<&2, U32>, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data
) -> J.Stepped<c, w, m, Ch.Call.fun(Ch.Fun.got(Ch.Got.type(St.st(m), t, e)), q, cx, x), Q>:
  %Equal.sym(U32, t, 0, h) : J.Stepped<c, w, m, Ch.Call.fun(Ch.Fun.got(Ch.Got.type(St.st(m), _, e)), q, cx, x), Q>
  call_idle(c, w, m, cx, x, q, hq, Ch.Got.type(St.st(m), 0, e), Q, Rw.idle(c, w, m, ok, e, 0, {==}))

def call_got(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +x: U32, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +q: U32, +F: Bk.Term, +V: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  +t: U32, +e: List<&2, U32>, p: J.NZ<t, J.Inferred<c, w, m, t, e, cs, J.At(F, xs)>>, u: CallIs<c, w, m, cx, x, cs, xs, q, F, V, Q>
) -> J.Stepped<c, w, m, Ch.Call.fun(Ch.Fun.got(Ch.Got.type(St.st(m), t, e)), q, cx, x), Q>:
  match p u:
    case J.NZ.no{h} CallIs{hq, _, _, _, _, _}:
      call_zero(c, w, m, ok, cx, x, q, hq, t, h, e, Q)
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
