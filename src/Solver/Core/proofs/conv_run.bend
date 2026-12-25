import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/par.bend as Pr
import ../../../Theory/proofs/meta_par.bend as MP
import ../../../Theory/proofs/meta_fits.bend as MF
import ../../../Theory/proofs/meta_conv.bend as MC
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as Nq
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/sums.bend as Us
import ../../../Compiler/Link/proofs/num_nat.bend as Nn
import ../../../Compiler/Link/proofs/num_long.bend as Nl
import ../store.bend as S
import ../eval.bend as E
import ../conv.bend as Cv
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./conv_ask.bend as Ca
import ./conv_open.bend as Co
import ./conv_parts.bend as Cp
import ./conv_kinds.bend as Ck
import ./conv_sucs.bend as Cs
import ./eval.bend as El
import ./conv_heads.bend as Ch
import ./conv_start.bend as Cg
import ./conv_table.bend as Ct

# The run of conversion
# =====================

def said_use(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & Bool, -Q: Data, -G: Type, x: St.Said<c, w, m, r, Q>,
  k: @-w2: Mg.Rows -> @+m2: St.M -> @+b: Bool -> @+e: {r == (St.st(m2), b) : S.St & Bool} -> @+ok: St.Ok<c, w2, m2> -> @+la: St.Later<w, m, w2, m2> -> @+q: St.If<b, St.May<m2, Q>> -> G
) -> G:
  match x:
    case St.Said{w2, +m2, +b, +e, +ok, +la, +q}:
      k(w2, m2, b, e, ok, la, q)

def said_from(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, -r: S.St & Bool, -Q: Data, x: St.Said<c, w2, m2, r, Q>) -> St.Said<c, w, m, r, Q>:
  match x:
    case St.Said{w3, +m3, +b, +e, +ok, +lb, +q}:
      St.Said{w3, m3, b, e, ok, Sl.later_trans(w, m, w2, m2, w3, m3, la, lb), q}

def if_map(-m: St.M, -A: Data, -Q: Data, b: Bool, i: Ca.Mays<m, A -> Q>, q: St.If<b, St.May<m, A>>) -> St.If<b, St.May<m, Q>>:
  match q:
    case St.If.no{e}:
      St.If.no{e}
    case St.If.yes{x}:
      St.If.yes{Ca.mays_use(m, A, Q, i, x)}

# what follows from the claim. i holds in the first state
def said_by(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & Bool, -A: Data, -Q: Data, i: Ca.Mays<m, A -> Q>, x: St.Said<c, w, m, r, A>) -> St.Said<c, w, m, r, Q>:
  match x:
    case St.Said{w2, +m2, +b, +e, +ok, +la, +q}:
      St.Said{w2, m2, b, e, ok, la, if_map(m2, A, Q, b, Ca.mays_later(w, m, w2, m2, A -> Q, la, i), q)}

def if_true(-Q: Data, q: St.If<True{}, Q>) -> Q:
  match q:
    case St.If.no{e}:
      Ar.no(Q, Equal.sym(Bool, True{}, False{}, e))
    case St.If.yes{x}:
      x

def halted(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -Q: Data, h: Sl.Halted<c, w, m, S.St.halt(St.st(m))>) -> St.Said<c, w, m, (S.St.halt(St.st(m)), False{}), Q>:
  match h:
    case Sl.Halted{+m2, +e, +ok, +la, +o}:
      St.Said{w, m2, False{}, Equal.cong(S.St, S.St & Bool, s => (s, False{}), S.St.halt(St.st(m)), St.st(m2), e), ok, la, St.If.no{{==}}}

def halt(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -k: Cv.Ask, -Q: Data, o: Ca.Ask.Of<c, w, m, k, Q>) -> St.Said<c, w, m, Cv.Ask.halt(k), Q>:
  match o:
    case Ca.Ask.Of.done{+y, +e, +q}:
      %Equal.sym(Cv.Ask, k, Cv.Ask.done{St.st(m), y}, e) : St.Said<c, w, m, Cv.Ask.halt(_), Q>
      halted(c, w, m, Q, Sl.halt(c, w, m, ok))
    case Ca.Ask.Of.pair{+l, +a, +b, +A, +B, +e, +oa, +ob, i}:
      %Equal.sym(Cv.Ask, k, Cv.Ask.pair{St.st(m), l, a, b}, e) : St.Said<c, w, m, Cv.Ask.halt(_), Q>
      halted(c, w, m, Q, Sl.halt(c, w, m, ok))
    case Ca.Ask.Of.all{+l, +gs, +es, +e, +g, i}:
      %Equal.sym(Cv.Ask, k, Cv.Ask.all{St.st(m), l, gs}, e) : St.Said<c, w, m, Cv.Ask.halt(_), Q>
      halted(c, w, m, Q, Sl.halt(c, w, m, ok))
    case Ca.Ask.Of.calls{+l, +f, +x, +g, +y, +a, +b, +F, +X, +G, +Y, +A, +B, +e, +of, +ox, +og, +oy, +oa, +ob, j, i}:
      %Equal.sym(Cv.Ask, k, Cv.Ask.calls{St.st(m), l, f, x, g, y, a, b}, e) : St.Said<c, w, m, Cv.Ask.halt(_), Q>
      halted(c, w, m, Q, Sl.halt(c, w, m, ok))

# a run of fewer steps
def Runs(+c: St.Ctx, -p: Nat) -> Type:
  @-w: Mg.Rows -> @+m: St.M -> @+ok: St.Ok<c, w, m> -> @-k: Cv.Ask -> @-Q: Data -> Ca.Ask.Of<c, w, m, k, Q> -> St.Said<c, w, m, Cv.Ask.run(p, k), Q>

def run_asked(+c: St.Ctx, -w: Mg.Rows, -m: St.M, -p: Nat, ih: Runs(c, p), -r: Cv.Ask, -Q: Data, x: Ca.Asked<c, w, m, r, Q>) -> St.Said<c, w, m, Cv.Ask.run(p, r), Q>:
  match x:
    case Ca.Asked{w2, +m2, +ok, +la, o}:
      said_from(c, w, m, w2, m2, la, Cv.Ask.run(p, r), Q, ih(w2, m2, ok, r, Q, o))

# the answer goes to the table
def keeps(
  +c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>,
  -r: S.St & Bool, x: St.Said<c, w, m, r, TD.ConvD<St.Ctx.ds(c), A, B>>
) -> St.Said<c, w, m, Cv.Ask.keep(r, a, b), TD.ConvD<St.Ctx.ds(c), A, B>>:
  match x:
    case St.Said{w2, +m2, +y, +e, +ok, +la, +q}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), y), e) : St.Said<c, w, m, Cv.Ask.keep(_, a, b), TD.ConvD<St.Ctx.ds(c), A, B>>
      said_from(c, w, m, w2, m2, la, Cv.Ask.keep((St.st(m2), y), a, b), TD.ConvD<St.Ctx.ds(c), A, B>,
        Ct.keep(c, w2, hc, m2, ok, a, b, A, B, Sl.is_later(c, w, m, w2, m2, la, a, A, Ca.one_p(c, w, m, l, a, A, oa)), Sl.is_later(c, w, m, w2, m2, la, b, B, Ca.one_p(c, w, m, l, b, B, ob)), y, q))

# after the first goal, whose claim is H
def rest_if(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +gs: Cv.Goals, +es: List<&2, Ca.Eq>, g: Ca.Goals.Of<c, w, m, l, gs, es>, -Q: Data, -H: Data, i: Ca.Mays<m, H -> Ca.Imp(St.Ctx.ds(c), es, Q)>, y: Bool, q: St.If<y, St.May<m, H>>
) -> Ca.Asked<c, w, m, Cv.Ask.when(y, St.st(m), l, gs), Q>:
  match y:
    case True{}:
      Cp.ask_all(c, w, m, ok, l, Q, gs, es, g, Ca.mays_app(m, H, Ca.Imp(St.Ctx.ds(c), es, Q), i, if_true(St.May<m, H>, q)))
    case False{}:
      Ca.ask_no(c, w, m, ok, Q)

def rest(
  +c: St.Ctx, -w: Mg.Rows, -m: St.M, +l: U32, +gs: Cv.Goals, +es: List<&2, Ca.Eq>, +g: Ca.Goals.Of<c, w, m, l, gs, es>, -Q: Data, -H: Data, i: Ca.Mays<m, H -> Ca.Imp(St.Ctx.ds(c), es, Q)>, -r: S.St & Bool, x: St.Said<c, w, m, r, H>
) -> Ca.Asked<c, w, m, Cv.Ask.rest(r, l, gs), Q>:
  match x:
    case St.Said{w2, +m2, +y, +e, +ok, +la, +q}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), y), e) : Ca.Asked<c, w, m, Cv.Ask.rest(_, l, gs), Q>
      Ca.asked_from(c, w, m, w2, m2, la, Cv.Ask.when(y, St.st(m2), l, gs), Q,
        rest_if(c, w2, m2, ok, l, gs, es, Ca.goals_later(c, w, m, w2, m2, la, l, gs, es, g), Q, H, Ca.mays_later(w, m, w2, m2, H -> Ca.Imp(St.Ctx.ds(c), es, Q), la, i), y, q))

def run_all(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +gs: Cv.Goals, +es: List<&2, Ca.Eq>, g: Ca.Goals.Of<c, w, m, l, gs, es>, -Q: Data, i: Ca.Mays<m, Ca.Imp(St.Ctx.ds(c), es, Q)>, -p: Nat, ih: Runs(c, p), ih2: Runs(c, p)
) -> St.Said<c, w, m, Cv.Ask.run(1n+p, Cv.Ask.all{St.st(m), l, gs}), Q>:
  match g:
    case Ca.Goals.Of.nil{+e, +h}:
      %Equal.sym(Cv.Goals, gs, Cv.Goals.nil{}, e) : St.Said<c, w, m, Cv.Ask.run(1n+p, Cv.Ask.all{St.st(m), l, _}), Q>
      St.Said{w, m, True{}, {==}, ok, Sl.later_refl(w, m), St.If.yes{Ca.mays_out(m, Q, (%h : Ca.Mays<m, Ca.Imp(St.Ctx.ds(c), _, Q)>; i))}}
    case Ca.Goals.Of.skip{+a, +more, +e, +g2}:
      %Equal.sym(Cv.Goals, gs, Cv.Goals.eq{a, a, more}, e) : St.Said<c, w, m, Cv.Ask.run(1n+p, Cv.Ask.all{St.st(m), l, _}), Q>
      run_asked(c, w, m, p, ih, Cv.Ask.rest(Cv.Ask.run(p, Cv.Ask.of(St.st(m), l, a, a)), l, more), Q,
        rest(c, w, m, l, more, es, g2, Q, Unit, Cp.mays_map(m, Ca.Imp(St.Ctx.ds(c), es, Q), Unit -> Ca.Imp(St.Ctx.ds(c), es, Q), i, x => _ => x), Cv.Ask.run(p, Cv.Ask.of(St.st(m), l, a, a)),
          run_asked(c, w, m, p, ih2, Cv.Ask.of(St.st(m), l, a, a), Unit,
            (%Equal.sym(Bool, U32.is_eq(a, a), True{}, Nq.eq.same(a)) : Ca.Asked<c, w, m, Cv.Ask.if(_, St.st(m), l, U32.min(a, a), U32.max(a, a)), Unit>; Ca.ask_yes(c, w, m, ok, Unit, St.May.yes{Unit{}})))))
    case Ca.Goals.Of.eq{+a, +b, +more, +A, +B, +fs, +e, +oa, +ob, +g2, +h}:
      %Equal.sym(Cv.Goals, gs, Cv.Goals.eq{a, b, more}, e) : St.Said<c, w, m, Cv.Ask.run(1n+p, Cv.Ask.all{St.st(m), l, _}), Q>
      run_asked(c, w, m, p, ih, Cv.Ask.rest(Cv.Ask.run(p, Cv.Ask.of(St.st(m), l, a, b)), l, more), Q,
        rest(c, w, m, l, more, fs, g2, Q, TD.ConvD<St.Ctx.ds(c), A, B>, (%h : Ca.Mays<m, Ca.Imp(St.Ctx.ds(c), _, Q)>; i), Cv.Ask.run(p, Cv.Ask.of(St.st(m), l, a, b)),
          run_asked(c, w, m, p, ih2, Cv.Ask.of(St.st(m), l, a, b), TD.ConvD<St.Ctx.ds(c), A, B>, Ca.ask_of(c, w, m, ok, l, a, b, A, B, oa, ob, TD.ConvD<St.Ctx.ds(c), A, B>, Ca.Mays.yes{x => x}))))

def calls_next_if(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +f: U32, +g: U32, +a: U32, +b: U32, +F: Bk.Term, +G: Bk.Term, +A: Bk.Term, +B: Bk.Term,
  +of: Ca.One<c, w, m, l, f, F>, +og: Ca.One<c, w, m, l, g, G>, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -H: Data,
  j: Ca.Mays<m, H -> TD.ConvD<St.Ctx.ds(c), F, G> -> TD.ConvD<St.Ctx.ds(c), A, B>>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, y: Bool, q: St.If<y, St.May<m, H>>
) -> Ca.Asked<c, w, m, Cv.Calls.next.if(y, St.st(m), l, f, g, a, b), Q>:
  match y:
    case True{}:
      Cg.calls_of(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i, f, g, F, G, of, og, Ca.mays_app(m, H, TD.ConvD<St.Ctx.ds(c), F, G> -> TD.ConvD<St.Ctx.ds(c), A, B>, j, if_true(St.May<m, H>, q)))
    case False{}:
      Cg.heads(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, Q, i)

# after the arguments of two calls
def calls_next(
  +c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +f: U32, +g: U32, +a: U32, +b: U32, +F: Bk.Term, +G: Bk.Term, +A: Bk.Term, +B: Bk.Term,
  +of: Ca.One<c, w, m, l, f, F>, +og: Ca.One<c, w, m, l, g, G>, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>, -H: Data,
  j: Ca.Mays<m, H -> TD.ConvD<St.Ctx.ds(c), F, G> -> TD.ConvD<St.Ctx.ds(c), A, B>>, -Q: Data, i: Ca.Mays<m, TD.ConvD<St.Ctx.ds(c), A, B> -> Q>, -r: S.St & Bool, x: St.Said<c, w, m, r, H>
) -> Ca.Asked<c, w, m, Cv.Calls.next(r, l, f, g, a, b), Q>:
  match x:
    case St.Said{w2, +m2, +y, +e, +ok, +la, +q}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), y), e) : Ca.Asked<c, w, m, Cv.Calls.next(_, l, f, g, a, b), Q>
      Ca.asked_from(c, w, m, w2, m2, la, Cv.Calls.next.if(y, St.st(m2), l, f, g, a, b), Q,
        calls_next_if(c, w2, m2, ok, hc, ba, l, f, g, a, b, F, G, A, B, Ca.one_later(c, w, m, w2, m2, la, l, f, F, of), Ca.one_later(c, w, m, w2, m2, la, l, g, G, og),
          Ca.one_later(c, w, m, w2, m2, la, l, a, A, oa), Ca.one_later(c, w, m, w2, m2, la, l, b, B, ob), H,
          Ca.mays_later(w, m, w2, m2, H -> TD.ConvD<St.Ctx.ds(c), F, G> -> TD.ConvD<St.Ctx.ds(c), A, B>, la, j), Q, Ca.mays_later(w, m, w2, m2, TD.ConvD<St.Ctx.ds(c), A, B> -> Q, la, i), y, q))

def step(
  +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, -k: Cv.Ask, -Q: Data, -p: Nat, ih: Runs(c, p), ih2: Runs(c, p), o: Ca.Ask.Of<c, w, m, k, Q>
) -> St.Said<c, w, m, Cv.Ask.run(1n+p, k), Q>:
  match o:
    case Ca.Ask.Of.done{+y, +e, +q}:
      %Equal.sym(Cv.Ask, k, Cv.Ask.done{St.st(m), y}, e) : St.Said<c, w, m, Cv.Ask.run(1n+p, _), Q>
      St.Said{w, m, y, {==}, ok, Sl.later_refl(w, m), q}
    case Ca.Ask.Of.pair{+l, +a, +b, +A, +B, +e, +oa, +ob, i}:
      %Equal.sym(Cv.Ask, k, Cv.Ask.pair{St.st(m), l, a, b}, e) : St.Said<c, w, m, Cv.Ask.run(1n+p, _), Q>
      said_by(c, w, m, Cv.Ask.keep(Cv.Ask.run(p, Cv.Ask.start(St.st(m), l, a, b)), a, b), TD.ConvD<St.Ctx.ds(c), A, B>, Q, i,
        keeps(c, w, m, hc, l, a, b, A, B, oa, ob, Cv.Ask.run(p, Cv.Ask.start(St.st(m), l, a, b)),
          run_asked(c, w, m, p, ih, Cv.Ask.start(St.st(m), l, a, b), TD.ConvD<St.Ctx.ds(c), A, B>, Cg.start(c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob, TD.ConvD<St.Ctx.ds(c), A, B>, Ca.Mays.yes{x => x}))))
    case Ca.Ask.Of.all{+l, +gs, +es, +e, +g, i}:
      %Equal.sym(Cv.Ask, k, Cv.Ask.all{St.st(m), l, gs}, e) : St.Said<c, w, m, Cv.Ask.run(1n+p, _), Q>
      run_all(c, w, m, ok, l, gs, es, g, Q, i, p, ih, ih2)
    case Ca.Ask.Of.calls{+l, +f, +x, +g, +y, +a, +b, +F, +X, +G, +Y, +A, +B, +e, +of, +ox, +og, +oy, +oa, +ob, j, i}:
      %Equal.sym(Cv.Ask, k, Cv.Ask.calls{St.st(m), l, f, x, g, y, a, b}, e) : St.Said<c, w, m, Cv.Ask.run(1n+p, _), Q>
      run_asked(c, w, m, p, ih, Cv.Calls.next(Cv.Ask.run(p, Cv.Ask.of(St.st(m), l, x, y)), l, f, g, a, b), Q,
        calls_next(c, w, m, hc, ba, l, f, g, a, b, F, G, A, B, of, og, oa, ob, TD.ConvD<St.Ctx.ds(c), X, Y>,
          Cp.mays_map(m, TD.ConvD<St.Ctx.ds(c), F, G> -> TD.ConvD<St.Ctx.ds(c), X, Y> -> TD.ConvD<St.Ctx.ds(c), A, B>, TD.ConvD<St.Ctx.ds(c), X, Y> -> TD.ConvD<St.Ctx.ds(c), F, G> -> TD.ConvD<St.Ctx.ds(c), A, B>, j, h => s => t => h(t, s)), Q, i,
          Cv.Ask.run(p, Cv.Ask.of(St.st(m), l, x, y)),
          run_asked(c, w, m, p, ih2, Cv.Ask.of(St.st(m), l, x, y), TD.ConvD<St.Ctx.ds(c), X, Y>, Ca.ask_of(c, w, m, ok, l, x, y, X, Y, ox, oy, TD.ConvD<St.Ctx.ds(c), X, Y>, Ca.Mays.yes{z => z}))))

# a run gives the answer to its question
def run(n: Nat, +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, -k: Cv.Ask, -Q: Data, o: Ca.Ask.Of<c, w, m, k, Q>) -> St.Said<c, w, m, Cv.Ask.run(n, k), Q>:
  match n:
    case 0n:
      halt(c, w, m, ok, k, Q, o)
    case 1n++p:
      step(c, w, m, ok, hc, ba, k, Q, p,
        w2 => m2 => ok2 => k2 => Q2 => o2 => run(p, c, w2, m2, ok2, hc, ba, k2, Q2, o2),
        w2 => m2 => ok2 => k2 => Q2 => o2 => run(p, c, w2, m2, ok2, hc, ba, k2, Q2, o2), o)

# whether a and b convert, in n steps
def conv_run(n: Nat, +c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>) -> St.Said<c, w, m, Cv.Ask.run(n, Cv.Ask.of(St.st(m), l, a, b)), TD.ConvD<St.Ctx.ds(c), A, B>>:
  run_asked(c, w, m, n, w2 => m2 => ok2 => k2 => Q2 => o2 => run(n, c, w2, m2, ok2, hc, ba, k2, Q2, o2), Cv.Ask.of(St.st(m), l, a, b), TD.ConvD<St.Ctx.ds(c), A, B>,
    Ca.ask_of(c, w, m, ok, l, a, b, A, B, oa, ob, TD.ConvD<St.Ctx.ds(c), A, B>, Ca.Mays.yes{x => x}))

def conv_of(+c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +ba: Sl.Base<c>, +l: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +oa: Ca.One<c, w, m, l, a, A>, +ob: Ca.One<c, w, m, l, b, B>) -> St.Said<c, w, m, Cv.Conv.of(St.st(m), l, a, b), TD.ConvD<St.Ctx.ds(c), A, B>>:
  conv_run(S.Steps.of(a), c, w, m, ok, hc, ba, l, a, b, A, B, oa, ob)
