import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as K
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

# A binder: its domain is Data when its quantity asks that
# ========================================================

# a head of D is a type of Data, if q asks that
type DataOf<-c: St.Ctx, -cs: FT.Cells(), -q: Bk.Quan, -D: Bk.Term> is Data:
  DataOf{W: Bk.Term, r: MF.Run<St.Ctx.ds(c), D, W>, p: TD.TypedD.data(St.Ctx.ds(c), FT.Ctx(cs), q, FT.Bd(FT.Cells.len(cs), W, 0n))}

def data_here(+q: Bk.Quan, -c: St.Ctx, -cs: FT.Cells(), +D: Bk.Term, e: {Qn.Is.q2(q) == False{} : Bool}) -> DataOf<c, cs, q, D>:
  DataOf{D, MF.Run.refl{{==}}, Qn.data_unit(q, e, St.Ctx.ds(c), FT.Ctx(cs), FT.Bd(FT.Cells.len(cs), D, 0n))}

def data_enum(-c: St.Ctx, -cs: FT.Cells(), -w: Mg.Rows, -d: U32, +q: Bk.Quan, +D: Bk.Term, p: Wt.Enumed<c, w, d, D>) -> DataOf<c, cs, q, D>:
  match p:
    case Wt.Enumed{+ks, _, eD}:
      DataOf{Bk.Term.Enu{ks}, MF.Run.refl{eD}, Qn.data_any(q, St.Ctx.ds(c), FT.Ctx(cs), Bk.Term.Enu{ks}, R.enu(c, cs, ks))}

def not_false(b: Bool, h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  P.not_not(b, h)

def data_free(-c: St.Ctx, -cs: FT.Cells(), -w: Mg.Rows, +d: U32, +e: List<&2, U32>, +q: Bk.Quan, +D: Bk.Term, pd: B.Valued<c, w, d, e, D>, f: Qn.Free<q, Bool.not(S.Ref.is(d, S.K.ENU()))>) -> DataOf<c, cs, q, D>:
  match f:
    case Qn.Free.quan{e}:
      data_here(q, c, cs, D, e)
    case Qn.Free.other{h}:
      data_enum(c, cs, w, d, q, D, Wt.enum_of(c, w, d, e, D, not_false(S.Ref.is(d, S.K.ENU()), h), pd))

# the soft facts of a domain
def Dom(-c: St.Ctx, -cs: FT.Cells(), -D: Bk.Term) -> Data:
  J.Soft<c, cs, D, Bk.Term.Rfl{}>

# a head R of D
def dom_run(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +D: Bk.Term, +D2: Bk.Term, +R0: Bk.Term, +tr: Sl.Tight(R0), s: Dom(c, cs, D), e: {D2 == D : Bk.Term}, r: MF.Run<St.Ctx.ds(c), D2, R0>) -> J.Soft<c, cs, J.At(R0, Nil{}), Th.Term.T2()>:
  match s:
    case J.Soft{g, b, _}:
      %R.at_tight(R0, Nil{}, tr) : J.Soft<c, cs, _, Th.Term.T2()>
      J.Soft{g, Fr.run_below(St.Ctx.ds(c), D2, R0, r, so, FT.Cells.len(cs), (%Equal.sym(Bk.Term, D2, D, e) : FT.Below(FT.Cells.len(cs), _); b)), {==}}

def data_asked(+c: St.Ctx, +cs: FT.Cells(), +q: Bk.Quan, +D: Bk.Term, +D2: Bk.Term, +R0: Bk.Term, tr: Sl.Tight(R0), e: {D2 == D : Bk.Term}, r: MF.Run<St.Ctx.ds(c), D2, R0>, p: J.Holds(c, cs, J.At(R0, Nil{}), Th.Term.T2())) -> DataOf<c, cs, q, D>:
  DataOf{R0, (%e : MF.Run<St.Ctx.ds(c), _, R0>; r), Qn.data_any(q, St.Ctx.ds(c), FT.Ctx(cs), FT.Bd(FT.Cells.len(cs), R0, 0n), (%Equal.sym(Bk.Term, R0, J.At(R0, Nil{}), R.at_tight(R0, Nil{}, tr)) : J.Holds(c, cs, _, Th.Term.T2()); p))}

type Heads<-c: St.Ctx, -D: Bk.Term, -R0: Bk.Term> is Data:
  Heads{D2: Bk.Term, e: {D2 == D : Bk.Term}, r: MF.Run<St.Ctx.ds(c), D2, R0>}

def heads_dom(+c: St.Ctx, +so: Fr.Solid(St.Ctx.ds(c)), +cs: FT.Cells(), +D: Bk.Term, +R0: Bk.Term, tr: Sl.Tight(R0), s: Dom(c, cs, D), h: Heads<c, D, R0>) -> J.Soft<c, cs, J.At(R0, Nil{}), Th.Term.T2()>:
  match h:
    case Heads{+D2, e, r}:
      dom_run(c, so, cs, D, D2, R0, tr, s, e, r)

def heads_data(+c: St.Ctx, +cs: FT.Cells(), +q: Bk.Quan, +D: Bk.Term, +R0: Bk.Term, tr: Sl.Tight(R0), h: Heads<c, D, R0>, p: J.Holds(c, cs, J.At(R0, Nil{}), Th.Term.T2())) -> DataOf<c, cs, q, D>:
  match h:
    case Heads{+D2, e, r}:
      data_asked(c, cs, q, D, D2, R0, tr, e, r, p)

# d with e in its weak head
def head_of(
  -c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +d: U32, +e: List<&2, U32>, +D: Bk.Term, pd: B.Valued<c, w, d, e, D>, -G: Type, -r: S.St & U32, er: {r == E.Inst.of(St.st(m), d, e) : S.St & U32},
  k: @-w2: Mg.Rows -> @+m2: St.M -> @+t: U32 -> @+R0: Bk.Term -> @+e: {Ch.Weak.next(r) == (St.st(m2), t) : S.St & U32} -> @+ok: St.Ok<c, w2, m2> -> @+la: St.Later<w, m, w2, m2> -> @+pt: St.Is(c, w2, t, R0) -> @+tt: Sl.Tight(R0) -> @+q: St.May<m2, Heads<c, D, R0>> -> G
) -> G:
  P.ran_use(c, w, m, E.Inst.of(St.st(m), d, e), D2 => Sl.Tight(D2), D2 => {D2 == D : Bk.Term}, G, T.inst_valued(c, w, m, ok, hc, d, e, D, pd),
    w1 => m1 => +t1 => +D2 => +e1 => +ok1 => +la1 => +p1 => ol1 => +tt1 => +q1 =>
      P.ran_use(c, w1, m1, E.Weak.of(St.st(m1), t1), R0 => Sl.Tight(R0), R0 => MF.Run<St.Ctx.ds(c), D2, R0>, G, El.weak(c, w1, m1, ok1, hc, ba, t1, D2, p1, tt1),
        w2 => m2 => +t2 => +R0 => +e2 => +ok2 => +la2 => +p2 => ol2 => +tt2 => +q2 =>
          k(w2, m2, t2, R0,
            (%Equal.sym(S.St & U32, r, (St.st(m1), t1), Equal.trans(S.St & U32, r, E.Inst.of(St.st(m), d, e), (St.st(m1), t1), er, e1)) : {Ch.Weak.next(_) == (St.st(m2), t2) : S.St & U32};
              (%T.weak_next(St.st(m1), t1) : {_ == (St.st(m2), t2) : S.St & U32}; e2)),
            ok2, Sl.later_trans(w, m, w1, m1, w2, m2, la1, la2), p2, tt2,
            B.may_two(m2, {D2 == D : Bk.Term}, MF.Run<St.Ctx.ds(c), D2, R0>, Heads<c, D, R0>, a => b => Heads{D2, a, b}, Sl.may_later(w1, m1, w2, m2, {D2 == D : Bk.Term}, la2, q1), q2))))

# What a binder's body still needs
type Body<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -cx: Ch.Cx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, -d: U32, -e: List<&2, U32>, -q: Bk.Quan, -D: Bk.Term, -cx2: Ch.Cx, -t: U32, -y: Ch.Ex, -cs2: FT.Cells(), -xs2: List<&2, Bk.Term>, -T: Bk.Term, -Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data> is Type:
  Body{
    px: B.CxIs(c, w, cx, cs, xs), pd: B.Valued<c, w, d, e, D>, so: St.May<m, Dom(c, cs, D)>, p: J.Asks<c, w, m, cx2, t, y, cs2, xs2, T, Y>,
    back: J.Fin(w, m, Su.Both<DataOf<c, cs, q, D>, J.Holds(c, cs2, J.At(T, xs2), Y)>, Q)}

def body_free(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, -cx: Ch.Cx, +cs: FT.Cells(), -xs: List<&2, Bk.Term>, +d: U32, +e: List<&2, U32>, +q: Bk.Quan, +D: Bk.Term, +cx2: Ch.Cx, +t: U32, +y: Ch.Ex, +cs2: FT.Cells(), +xs2: List<&2, Bk.Term>, +T0: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  f: Qn.Free<q, Bool.not(S.Ref.is(d, S.K.ENU()))>, u: Body<c, w, m, cx, cs, xs, d, e, q, D, cx2, t, y, cs2, xs2, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Job.check{St.st(m), cx2, t, y}, Q>:
  match u:
    case Body{px, pd, so, p, back}:
      J.step(c, w, m, ok, Ch.Job.check{St.st(m), cx2, t, y}, Q, J.JobIs.check{cx2, t, y, cs2, xs2, T0, Y, {==}, p,
        P.shown(w, m, Su.Both<DataOf<c, cs, q, D>, J.Holds(c, cs2, J.At(T0, xs2), Y)>, Q, back, DataOf<c, cs, q, D>, St.May.yes{data_free(c, cs, w, d, e, q, D, pd, f)},
          J.Holds(c, cs2, J.At(T0, xs2), Y), a => b => Su.Both{a, b})})

def body_both(
  +c: St.Ctx, +cs: FT.Cells(), +q: Bk.Quan, +D: Bk.Term, +R0: Bk.Term, tr: Sl.Tight(R0), h: Heads<c, D, R0>, -Z: Data, p: Su.Both<J.Holds(c, cs, J.At(R0, Nil{}), Th.Term.T2()), Z>
) -> Su.Both<DataOf<c, cs, q, D>, Z>:
  match p:
    case Su.Both{p, z}:
      Su.Both{heads_data(c, cs, q, D, R0, tr, h, p), z}

def body_ask(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +d: U32, +e: List<&2, U32>, +q: Bk.Quan, +D: Bk.Term, +cx2: Ch.Cx, +t: U32, +y: Ch.Ex, +cs2: FT.Cells(), +xs2: List<&2, Bk.Term>, +T0: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  u: Body<c, w, m, cx, cs, xs, d, e, q, D, cx2, t, y, cs2, xs2, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Job.bind.dom(Ch.Weak.next(E.Inst.of(St.st(m), d, e)), cx, cx2, t, y), Q>:
  match u:
    case Body{+px, +pd, +so, +p, back}:
      head_of(c, hc, ba, w, m, ok, d, e, D, pd, J.Stepped<c, w, m, Ch.Job.bind.dom(Ch.Weak.next(E.Inst.of(St.st(m), d, e)), cx, cx2, t, y), Q>, E.Inst.of(St.st(m), d, e), {==},
        w2 => m2 => +t2 => +R0 => +er => +ok2 => +la => +pr => +tr => +qr =>
          %Equal.sym(S.St & U32, Ch.Weak.next(E.Inst.of(St.st(m), d, e)), (St.st(m2), t2), er) : J.Stepped<c, w, m, Ch.Job.bind.dom(_, cx, cx2, t, y), Q>
          J.step_from(c, w, m, w2, m2, la, Ch.Job.both{St.st(m2), Ch.Cx.closed(cx), t2, Ch.Ex.of(S.T2()), cx2, t, y}, Q,
            J.step(c, w2, m2, ok2, Ch.Job.both{St.st(m2), Ch.Cx.closed(cx), t2, Ch.Ex.of(S.T2()), cx2, t, y}, Q,
              J.JobIs.both{Ch.Cx.closed(cx), t2, Ch.Ex.of(S.T2()), cs, Nil{}, R0, Th.Term.T2(), cx2, t, y, cs2, xs2, T0, Y, {==},
                J.Asks{X.cx_closed(c, w2, cx, cs, xs, B.cx_later(c, w, m, w2, m2, la, cx, cs, xs, px)), pr, T.tight_covers(R0, tr), P.ty_t2(c, w2, m2, ok2, ba),
                  B.may_two(m2, Dom(c, cs, D), Heads<c, D, R0>, J.Soft<c, cs, J.At(R0, Nil{}), Th.Term.T2()>, s => h => heads_dom(c, P.solid(c, ba), cs, D, R0, tr, s, h), Sl.may_later(w, m, w2, m2, Dom(c, cs, D), la, so), qr)},
                J.asks_later(c, w, m, w2, m2, la, cx2, t, y, cs2, xs2, T0, Y, p),
                P.shown(w2, m2, Su.Both<DataOf<c, cs, q, D>, J.Holds(c, cs2, J.At(T0, xs2), Y)>, Q, J.fin_later(w, m, w2, m2, la, Su.Both<DataOf<c, cs, q, D>, J.Holds(c, cs2, J.At(T0, xs2), Y)>, Q, back),
                  Heads<c, D, R0>, qr, Su.Both<J.Holds(c, cs, J.At(R0, Nil{}), Th.Term.T2()), J.Holds(c, cs2, J.At(T0, xs2), Y)>,
                  h => p => body_both(c, cs, q, D, R0, tr, h, J.Holds(c, cs2, J.At(T0, xs2), Y), p))})))

def body_if(
  b: Bool, +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +d: U32, +e: List<&2, U32>, +q: U32, hq: B.IsQuan(q),
  eb: {Bool.and(U32.is_gt(q, 1), Bool.not(S.Ref.is(d, S.K.ENU()))) == b : Bool}, +D: Bk.Term, +cx2: Ch.Cx, +t: U32, +y: Ch.Ex, +cs2: FT.Cells(), +xs2: List<&2, Bk.Term>, +T0: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  u: Body<c, w, m, cx, cs, xs, d, e, Mg.Quan.of(q), D, cx2, t, y, cs2, xs2, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Job.bind.if(b, St.st(m), cx, d, e, cx2, t, y), Q>:
  match b:
    case True{}:
      body_ask(c, hc, ba, w, m, ok, cx, cs, xs, d, e, Mg.Quan.of(q), D, cx2, t, y, cs2, xs2, T0, Y, Q, u)
    case False{}:
      body_free(c, w, m, ok, cx, cs, xs, d, e, Mg.Quan.of(q), D, cx2, t, y, cs2, xs2, T0, Y, Q, Qn.asks_no(q, hq, Bool.not(S.Ref.is(d, S.K.ENU())), eb), u)

def bind(
  +c: St.Ctx, +hc: Su.Checks(c), +ba: Sl.Base<c>, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +cx: Ch.Cx, +cs: FT.Cells(), +xs: List<&2, Bk.Term>, +d: U32, +e: List<&2, U32>, +q: U32, hq: B.IsQuan(q),
  +D: Bk.Term, +cx2: Ch.Cx, +t: U32, +y: Ch.Ex, +cs2: FT.Cells(), +xs2: List<&2, Bk.Term>, +T0: Bk.Term, +Y: Bk.Term, -Q: Mg.Rows -> St.M -> U32 -> List<&2, U32> -> Data,
  u: Body<c, w, m, cx, cs, xs, d, e, Mg.Quan.of(q), D, cx2, t, y, cs2, xs2, T0, Y, Q>
) -> J.Stepped<c, w, m, Ch.Job.bind(St.st(m), q, cx, d, e, cx2, t, y), Q>:
  body_if(Bool.and(U32.is_gt(q, 1), Bool.not(S.Ref.is(d, S.K.ENU()))), c, hc, ba, w, m, ok, cx, cs, xs, d, e, q, hq, {==}, D, cx2, t, y, cs2, xs2, T0, Y, Q, u)
