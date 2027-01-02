import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Shared/proofs/numop.bend as Nq
import ../store.bend as S
import ../conv.bend as Cv
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./conv_ask.bend as Ca
import ./conv_parts.bend as Cp
import ./conv_start.bend as Cg
import ./conv_table.bend as Ct
import ../../../Shared/proofs/split.bend as By
import ./check_step.bend as Che

# The run of conversion
# =====================

def said_from(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, -r: S.St & Bool, -Q: Data, x: St.Said<c, w2, m2, r, Q>) -> St.Said<c, w, m, r, Q>:
  match x:
    case St.Said{w3, +m3, +b, +e, +ok, +lb, +q}:
      St.Said{w3, m3, b, e, ok, Sl.later_trans(w, m, w2, m2, w3, m3, la, lb), q}

# what follows from the claim. i holds in the first state
def said_by(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & Bool, -A: Data, -Q: Data, i: Ca.Mays<m, A -> Q>, x: St.Said<c, w, m, r, A>) -> St.Said<c, w, m, r, Q>:
  match x:
    case St.Said{w2, +m2, +b, +e, +ok, +la, +q}:
      St.Said{w2, m2, b, e, ok, la, {\{St.If.no: w3178 => St.If.no{w3178}; \{St.If.yes: x2 => St.If.yes{Ca.mays_use(m2, A, Q, Ca.mays_later(w, m, w2, m2, A -> Q, la, i), x2)}; \{}}} : @q2: St.If<b, St.May<m2, A>> -> St.If<b, St.May<m2, Q>>}(q)}
def halted(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -Q: Data, h: Sl.Halted<c, w, m, S.St.halt(St.st(m))>) -> St.Said<c, w, m, (S.St.halt(St.st(m)), False{}), Q>:
  match h:
    case Sl.Halted{+m2, +e, +ok, +la, _}:
      St.Said{w, m2, False{}, (%e : {(S.St.halt(St.st(m)), False{}) == (_, False{}) : S.St & Bool}; {==}), ok, la, St.If.no{{==}}}

# a run of fewer steps
def Runs(+c: St.Ctx, -p: Nat) -> Type:
  @-w: Mg.Rows -> @+m: St.M -> @+ok: St.Ok<c, w, m> -> @-k: Cv.Ask -> @-Q: Data -> Ca.Ask.Of<c, w, m, k, Q> -> St.Said<c, w, m, Cv.Ask.run(p, k), Q>

def run_asked(+c: St.Ctx, -w: Mg.Rows, -m: St.M, -p: Nat, ih: Runs(c, p), -r: Cv.Ask, -Q: Data, x: Ca.Asked<c, w, m, r, Q>) -> St.Said<c, w, m, Cv.Ask.run(p, r), Q>:
  match x:
    case Ca.Asked{w2, +m2, +ok, +la, o}:
      said_from(c, w, m, w2, m2, la, Cv.Ask.run(p, r), Q, ih(w2, m2, ok, r, Q, o))

def rest(
  +c: St.Ctx, -w: Mg.Rows, -m: St.M, +l: U32, +gs: Cv.Goals, +es: List<&2, Ca.Eq>, +g: Ca.Goals.Of<c, w, m, l, gs, es>, -Q: Data, -H: Data, i: Ca.Mays<m, H -> Ca.Imp(St.Ctx.ds(c), es, Q)>, -r: S.St & Bool, x: St.Said<c, w, m, r, H>
) -> Ca.Asked<c, w, m, Cv.Ask.rest(r, l, gs), Q>:
  match x:
    case St.Said{+w2, +m2, +y, +e, +ok, +la, +q}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), y), e) : Ca.Asked<c, w, m, Cv.Ask.rest(_, l, gs), Q>
      Ca.asked_from(c, w, m, w2, m2, la, Cv.Ask.when(y, St.st(m2), l, gs), Q,
        By.bool(y, y2 => @q2: St.If<y2, St.May<m2, H>> -> Ca.Asked<c, w2, m2, Cv.Ask.when(y2, St.st(m2), l, gs), Q>, q2 => Cp.ask_all(c, w2, m2, ok, l, Q, gs, es, Ca.goals_later(c, w, m, w2, m2, la, l, gs, es, g), Ca.mays_app(m2, H, Ca.Imp(St.Ctx.ds(c), es, Q), Ca.mays_later(w, m, w2, m2, H -> Ca.Imp(St.Ctx.ds(c), es, Q), la, i), Che.if_get(St.May<m2, H>, q2))), q2 => Ca.ask_no(c, w2, m2, ok, Q))(q))

def run_all(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +gs: Cv.Goals, +es: List<&2, Ca.Eq>, g: Ca.Goals.Of<c, w, m, l, gs, es>, -Q: Data, i: Ca.Mays<m, Ca.Imp(St.Ctx.ds(c), es, Q)>, -p: Nat, ih: Runs(c, p), ih2: Runs(c, p)
) -> St.Said<c, w, m, Cv.Ask.run(1n+p, Cv.Ask.all{St.st(m), l, gs}), Q>:
  match g:
    case Ca.Goals.Of.nil{+e, +h}:
      %Equal.sym(Cv.Goals, gs, Cv.Goals.nil{}, e) : St.Said<c, w, m, Cv.Ask.run(1n+p, Cv.Ask.all{St.st(m), l, _}), Q>
      St.Said{w, m, True{}, {==}, ok, Sl.later_refl(w, m), St.If.yes{Ca.mays_out(m, Q, (%h : Ca.Mays<m, Ca.Imp(St.Ctx.ds(c), _, Q)>; i))}}
    case Ca.Goals.Of.skip{+a, +more, +e, +g2}:
      -t1 = Cv.Ask.of(St.st(m), l, a, a)
      %Equal.sym(Cv.Goals, gs, Cv.Goals.eq{a, a, more}, e) : St.Said<c, w, m, Cv.Ask.run(1n+p, Cv.Ask.all{St.st(m), l, _}), Q>
      run_asked(c, w, m, p, ih, Cv.Ask.rest(Cv.Ask.run(p, t1), l, more), Q,
        rest(c, w, m, l, more, es, g2, Q, Unit, Cp.mays_map(m, Ca.Imp(St.Ctx.ds(c), es, Q), Unit -> Ca.Imp(St.Ctx.ds(c), es, Q), i, x => _ => x), Cv.Ask.run(p, t1),
          run_asked(c, w, m, p, ih2, t1, Unit,
            (%Equal.sym(Bool, U32.is_eq(a, a), True{}, Nq.eq.same(a)) : Ca.Asked<c, w, m, Cv.Ask.if(_, St.st(m), l, U32.min(a, a), U32.max(a, a)), Unit>; Ca.ask_yes(c, w, m, ok, Unit, St.May.yes{Unit{}})))))
    case Ca.Goals.Of.eq{+a, +b, +more, +A, +B, +fs, +e, +oa, +ob, +g2, +h}:
      -t2 = Cv.Ask.of(St.st(m), l, a, b)
      %Equal.sym(Cv.Goals, gs, Cv.Goals.eq{a, b, more}, e) : St.Said<c, w, m, Cv.Ask.run(1n+p, Cv.Ask.all{St.st(m), l, _}), Q>
      run_asked(c, w, m, p, ih, Cv.Ask.rest(Cv.Ask.run(p, t2), l, more), Q,
        rest(c, w, m, l, more, fs, g2, Q, TD.ConvD<St.Ctx.ds(c), A, B>, (%h : Ca.Mays<m, Ca.Imp(St.Ctx.ds(c), _, Q)>; i), Cv.Ask.run(p, t2),
          run_asked(c, w, m, p, ih2, t2, TD.ConvD<St.Ctx.ds(c), A, B>, Ca.ask_of(c, w, m, ok, l, a, b, A, B, oa, ob, TD.ConvD<St.Ctx.ds(c), A, B>, Ca.Mays.yes{x => x}))))

def step(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, -k: Cv.Ask, -Q: Data, -p: Nat, ih: Runs(c, p), ih2: Runs(c, p), o: Ca.Ask.Of<c, w, m, k, Q>
) -> St.Said<c, w, m, Cv.Ask.run(1n+p, k), Q>:
  match o:
    case Ca.Ask.Of.done{+y, +e, +q}:
      %Equal.sym(Cv.Ask, k, Cv.Ask.done{St.st(m), y}, e) : St.Said<c, w, m, Cv.Ask.run(1n+p, _), Q>
      St.Said{w, m, y, {==}, ok, Sl.later_refl(w, m), q}
    case Ca.Ask.Of.pair{+l, +a, +b, +A, +B, +e, +oa, +ob, i}:
      -t1 = Cv.Ask.start(St.st(m), l, a, b)
      -t2 = Cv.Ask.run(p, t1)
      %Equal.sym(Cv.Ask, k, Cv.Ask.pair{St.st(m), l, a, b}, e) : St.Said<c, w, m, Cv.Ask.run(1n+p, _), Q>
      said_by(c, w, m, Cv.Ask.keep(t2, a, b), TD.ConvD<St.Ctx.ds(c), A, B>, Q, i,
        {\{St.Said: w2 => +m2 => +y2 => e2 => ok2 => +la => q2 => (%Equal.sym(S.St & Bool, t2, (St.st(m2), y2), e2) : St.Said<c, w, m, Cv.Ask.keep(_, a, b), TD.ConvD<St.Ctx.ds(c), A, B>>; said_from(c, w, m, w2, m2, la, Cv.Ask.keep((St.st(m2), y2), a, b), TD.ConvD<St.Ctx.ds(c), A, B>, Ct.keep(c, w2, hc, m2, ok2, a, b, A, B, Sl.is_later(c, w, m, w2, m2, la, a, A, Ca.one_p(c, w, m, l, a, A, oa)), Sl.is_later(c, w, m, w2, m2, la, b, B, Ca.one_p(c, w, m, l, b, B, ob)), y2, q2))); \{}} : @x2: St.Said<c, w, m, t2, TD.ConvD<St.Ctx.ds(c), A, B>> -> St.Said<c, w, m, Cv.Ask.keep(t2, a, b), TD.ConvD<St.Ctx.ds(c), A, B>>}(run_asked(c, w, m, p, ih, t1, TD.ConvD<St.Ctx.ds(c), A, B>, {\{Cg.Stays: +x3 => ex => \{Cg.Stays: +y => ey => (%Equal.sym(S.St & U32, Cv.Call.head(St.st(m), a), (St.st(m), x3), ex) : Ca.Asked<c, w, m, Cv.Ask.start.a(_, l, a, b), (TD.ConvD<St.Ctx.ds(c), A, B>)>; %Equal.sym(S.St & U32, Cv.Call.head(St.st(m), b), (St.st(m), y), ey) : Ca.Asked<c, w, m, Cv.Ask.start.b(_, l, a, b, x3), (TD.ConvD<St.Ctx.ds(c), A, B>)>; {\{True: Cg.calls_of(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, (TD.ConvD<St.Ctx.ds(c), A, B>), Ca.Mays.yes{x => x}, a, b, A, B, oa, ob, Ca.Mays.yes{x2 => x2}); \{False: Cg.heads(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, (TD.ConvD<St.Ctx.ds(c), A, B>), Ca.Mays.yes{x => x}); \{}}} : @y2: Bool -> Ca.Asked<c, w, m, Cv.Ask.start.if(y2, St.st(m), l, a, b), (TD.ConvD<St.Ctx.ds(c), A, B>)>}(Bool.and(S.Ref.is(x3, S.K.REF()), U32.is_eq(x3, y)))); \{}}; \{}} : @ha2: Cg.Stays<m, Cv.Call.head(St.st(m), a)> -> @hb2: Cg.Stays<m, Cv.Call.head(St.st(m), b)> -> Ca.Asked<c, w, m, t1, (TD.ConvD<St.Ctx.ds(c), A, B>)>}(Cg.call_head(m, a), Cg.call_head(m, b)))))
    case Ca.Ask.Of.all{+l, +gs, +es, +e, +g, i}:
      %Equal.sym(Cv.Ask, k, Cv.Ask.all{St.st(m), l, gs}, e) : St.Said<c, w, m, Cv.Ask.run(1n+p, _), Q>
      run_all(c, w, m, ok, l, gs, es, g, Q, i, p, ih, ih2)
    case Ca.Ask.Of.calls{+l, +f, +x, +g, +y, +a, +b, +F, +X, +G, +Y, +A, +B, +e, +of, +ox, +og, +oy, +oa, +ob, j, i}:
      -t3 = Cv.Ask.run(p, Cv.Ask.of(St.st(m), l, x, y))
      %Equal.sym(Cv.Ask, k, Cv.Ask.calls{St.st(m), l, f, x, g, y, a, b}, e) : St.Said<c, w, m, Cv.Ask.run(1n+p, _), Q>
      run_asked(c, w, m, p, ih, Cv.Calls.next(t3, l, f, g, a, b), Q,
        {\{St.Said: +w22 => +m22 => +y3 => e3 => +ok3 => +la2 => q3 => (%Equal.sym(S.St & Bool, t3, (St.st(m22), y3), e3) : Ca.Asked<c, w, m, Cv.Calls.next(_, l, f, g, a, b), Q>; Ca.asked_from(c, w, m, w22, m22, la2, Cv.Calls.next.if(y3, St.st(m22), l, f, g, a, b), Q, {\{True: q22 => Cg.calls_of(c, w22, m22, ok3, hc, ba, l, a, b, A, B, Ca.one_later(c, w, m, w22, m22, la2, l, a, A, oa), Ca.one_later(c, w, m, w22, m22, la2, l, b, B, ob), Q, Ca.mays_later(w, m, w22, m22, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, la2, i), f, g, F, G, Ca.one_later(c, w, m, w22, m22, la2, l, f, F, of), Ca.one_later(c, w, m, w22, m22, la2, l, g, G, og), Ca.mays_app(m22, TD.ConvD<St.Ctx.ds(c), X, Y>, TD.ConvD<St.Ctx.ds(c), F, G> -> TD.ConvD<St.Ctx.ds(c), A, B>, Ca.mays_later(w, m, w22, m22, (TD.ConvD<St.Ctx.ds(c), X, Y>) -> TD.ConvD<St.Ctx.ds(c), F, G> -> TD.ConvD<St.Ctx.ds(c), A, B>, la2, Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), F, G> -> TD.ConvD<St.Ctx.ds(c), X, Y> -> TD.ConvD<St.Ctx.ds(c), A, B>, TD.ConvD<St.Ctx.ds(c), X, Y> -> TD.ConvD<St.Ctx.ds(c), F, G> -> TD.ConvD<St.Ctx.ds(c), A, B>, j, h => s => t => h(t, s))), Che.if_get(St.May<m22, (TD.ConvD<St.Ctx.ds(c), X, Y>)>, q22))); \{False: q22 => Cg.heads(c, w22, m22, ok3, hc, ba, l, a, b, A, B, Ca.one_later(c, w, m, w22, m22, la2, l, a, A, oa), Ca.one_later(c, w, m, w22, m22, la2, l, b, B, ob), Q, Ca.mays_later(w, m, w22, m22, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, la2, i)); \{}}} : @y22: Bool -> @q22: St.If<y22, St.May<m22, (TD.ConvD<St.Ctx.ds(c), X, Y>)>> -> Ca.Asked<c, w22, m22, Cv.Calls.next.if(y22, St.st(m22), l, f, g, a, b), Q>}(y3, q3))); \{}} : @x3: St.Said<c, w, m, t3, (TD.ConvD<St.Ctx.ds(c), X, Y>)> -> Ca.Asked<c, w, m, Cv.Calls.next(t3, l, f, g, a, b), Q>}(run_asked(c, w, m, p, ih2, Cv.Ask.of(St.st(m), l, x, y), TD.ConvD<St.Ctx.ds(c), X, Y>, Ca.ask_of(c, w, m, ok, l, x, y, X, Y, ox, oy, TD.ConvD<St.Ctx.ds(c), X, Y>, Ca.Mays.yes{z => z}))))

# a run gives the answer to its question
def run(n: Nat, +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, -k: Cv.Ask, -Q: Data, o: Ca.Ask.Of<c, w, m, k, Q>) -> St.Said<c, w, m, Cv.Ask.run(n, k), Q>:
  match n:
    case 0n:
      match o:
        case Ca.Ask.Of.done{+y, +e, _}:
          %Equal.sym(Cv.Ask, k, Cv.Ask.done{St.st(m), y}, e) : St.Said<c, w, m, Cv.Ask.halt(_), Q>
          halted(c, w, m, Q, Sl.halt(c, w, m, ok))
        case Ca.Ask.Of.pair{+l, +a, +b, +A, +B, +e, _, _, _}:
          %Equal.sym(Cv.Ask, k, Cv.Ask.pair{St.st(m), l, a, b}, e) : St.Said<c, w, m, Cv.Ask.halt(_), Q>
          halted(c, w, m, Q, Sl.halt(c, w, m, ok))
        case Ca.Ask.Of.all{+l, +gs, _, +e, _, _}:
          %Equal.sym(Cv.Ask, k, Cv.Ask.all{St.st(m), l, gs}, e) : St.Said<c, w, m, Cv.Ask.halt(_), Q>
          halted(c, w, m, Q, Sl.halt(c, w, m, ok))
        case Ca.Ask.Of.calls{+l, +f, +x, +g, +y, +a, +b, +F, +X, +G, +Y, +A, +B, +e, +of, _, _, _, _, _, _, _}:
          %Equal.sym(Cv.Ask, k, Cv.Ask.calls{St.st(m), l, f, x, g, y, a, b}, e) : St.Said<c, w, m, Cv.Ask.halt(_), Q>
          halted(c, w, m, Q, Sl.halt(c, w, m, ok))
    case 1n++p:
      step(c, w, m, ok, hc, ba, k, Q, p,
        w2 => m2 => ok2 => k2 => Q2 => o2 => run(p, c, w2, m2, ok2, hc, ba, k2, Q2, o2),
        w2 => m2 => ok2 => k2 => Q2 => o2 => run(p, c, w2, m2, ok2, hc, ba, k2, Q2, o2), o)

def conv_of(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>) -> St.Said<c, w, m, Cv.Conv.of(St.st(m), l, a, b), TD.ConvD<St.Ctx.ds(c), A, B>>:
  run_asked(c, w, m, S.Steps.of(a), w2 => m2 => ok2 => k2 => Q2 => o2 => run(S.Steps.of(a), c, w2, m2, ok2, hc, ba, k2, Q2, o2), Cv.Ask.of(St.st(m), l, a, b), TD.ConvD<St.Ctx.ds(c), A, B>, Ca.ask_of(c, w, m, ok, l, a, b, A, B, oa, ob, TD.ConvD<St.Ctx.ds(c), A, B>, Ca.Mays.yes{x => x}))
