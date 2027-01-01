# One dispatch: the lanes end, the state holds again, and the count is ready to go down
# =====================================================================================
#
# LEMMA down: from the state a0 between two dispatches, with the first lane at j in its call. It puts together: the offers of the board get their lanes (./lanes_open.bend, ./lanes_deal_free.bend), the lanes have their turns in any order (walk of ./lanes_stay_dispatch.bend), and the last ones close
# the dispatch (./lanes_close.bend). Parts has all that `leads` of ./lanes_turn_leads.bend asks for.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Machine/group.bend as G
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/together_seq.bend as Sq
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_went.bend as W
import ./lanes_main.bend as M
import ./lanes_main_proof.bend as Mp
import ./lanes_main_stay.bend as St
import ./lanes_stay_one.bend as So
import ./lanes_stay_cells.bend as Cc
import ./lanes_most_over.bend as Ov
import ./lanes_stay_dispatch.bend as Sd
import ./lanes_far_plain.bend as Fp
import ./lanes_open.bend as Op
import ./lanes_deal_free.bend as De
import ./lanes_close.bend as Cl
import ./lanes_turn_leads.bend as Tl
import ./lanes_open_now.bend as Ls

# The offers get their lanes
# --------------------------

def Free(+t: N.Turn, +a0: S.All, +q: Nat, +bs: Mm.Buffers, +a: S.All) -> Data:
  Gc.Alt({a == a0 : S.All}, Hp.Ex(Bool, m => W.Moved(m, t, a0, q, bs, a, q, bs)))

def Starts(+t: N.Turn, +w0: Nat, +most: Nat, +a0: S.All, +j: N.Far, +bs: Mm.Buffers) -> Type:
  Sigma<&2, &1, S.All, a => N.Means(t, a) & Gc.And(N.Within.far(Some{j}, t, 0n, w0, a, bs), Gc.And(Cl.Grounded(M.Turn.two(t), N.All.check(a), bs), Free(t, a0, W.Left(most, j), bs, a)))>

def was.of(+j: N.Far, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w0: Nat, +a0: S.All, +bs: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(bs, 1), h: N.Works.now.far(Some{j}, N.Turn{g, x, s, r, e, w0}, a0, bs), +ts: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +q: {a0 == S.All{ts, ss, ck} : S.All}) -> De.Was(ts, ss, ck, bs):
  match h:
    case Tuple{+cs, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{+b, _}}}}}}:
      Tuple{Some{j}, Tuple{g, Tuple{x, Tuple{s, Tuple{r, Tuple{e, Tuple{w0, Tuple{cs, Tuple{m, Tuple{p, Tuple{k, Tuple{c, Tuple{sm, Tuple{wh, (%q : N.Body.far(Some{j}, N.Turn{g, x, s, r, e, w0}, w0, _, cs, bs, m, p, k, c); b)}}}}}}}}}}}}}}

def starts.works(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j: N.Far, +bs: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(bs, 1), +gr: Cl.Grounded(N.Prog.two(g), N.All.check(a0), bs), +y: N.Works.now.far(Some{j}, N.Turn{g, x, s, N.Other(r), e, w0}, a0, bs),
  h: Op.Begun(Some{j}, N.Turn{g, x, s, r, e, w}, w0, bs, a0)) -> Starts(N.Turn{g, x, s, r, e, w}, w0, most, a0, j, bs):
  match h:
    case Tuple{+a, Tuple{m, Tuple{+wi, +co}}}:
      (a, (m, (wi, ((%De.checks(a0, a, bs, N.Prog.two(g), r, w, co) : Cl.Grounded(N.Prog.two(g), _, bs); gr),
        De.begun(g, x, s, r, e, w, a0, a, W.Left(most, j), bs, N.Prog.two(g), r, w, co, +ts => +ss => +ck => +q => was.of(j, g, x, s, N.Other(r), e, w0, a0, bs, sm, wh, y, ts, ss, ck, q))))))

def loads.of(+j: N.Far, +t: N.Turn, +a: S.All, +bs: Mm.Buffers, h: N.Between.far(Some{j}, t, a, bs)) -> N.Loaded(t, bs):
  match h:
    case Tuple{_, Tuple{+l, _}}:
      l

def starts(t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a0: S.All, +j: N.Far, +bs: Mm.Buffers, +o: Gc.Le(1n, w0), +f: M.Fits(d, M.Turn.two(t), M.Turn.w(t), bs), +wh: M.Whole(bs, 1), m: N.Means(t, a0), +h: N.Between.far(Some{j}, M.Turn.last(t, w0), a0, bs)) -> Starts(t, w0, most, a0, j, bs):
  match t h:
    case N.Turn{+g, +x, +s, +r, +e, +w} Tuple{Inl{+y}, +k}:
      +gr = {Tl.works.ground(Some{j}, N.Turn{g, x, s, N.Other(r), e, w0}, a0, bs, y) : Cl.Grounded(N.Prog.two(g), N.All.check(a0), bs)}
      starts.works(g, x, s, r, e, w, w0, most, a0, j, bs, Op.small.of(d, N.Prog.two(g), w, bs, f), wh, gr, y, Op.opens.from(Some{j}, N.Turn{g, x, s, r, e, w}, d, w0, a0, bs, o, f, m, Tuple{Inl{y}, k}))
    case N.Turn{+g, +x, +s, +r, +e, +w} Tuple{Inr{+y}, Tuple{+l, _}}:
      +gr = {Tl.stops.ground(Some{j}, N.Turn{g, x, s, N.Other(r), e, w0}, a0, bs, y) : Cl.Grounded(N.Prog.two(g), N.All.check(a0), bs)}
      (a0, (m, (((Inr{Inr{Op.stops(Some{j}, g, x, s, r, e, w, w0, o, a0, bs, y)}}, Inl{{==}}), Op.loaded(g, x, s, r, e, w, w0, bs, Op.wide(d, N.Prog.two(g), w, bs, f), l)), (gr, Inl{{==}}))))

# The lanes have their turns
# --------------------------

# what a dispatch did to the state: a at its start, b after its lanes, a1 when it is over
def Parts(+t: N.Turn, +most: Nat, +a0: S.All, +j: N.Far, +bs: Mm.Buffers, +u: Mm.Buffers, +e2: U32, +i: N.Far, +a1: S.All) -> Data:
  Gc.And(Gc.And(N.Between.far(Some{i}, M.Turn.next(t, e2), a1, u), Gc.And(W.Near(most, i), N.Question.now(u, M.Turn.two(t)))),
    Hp.Ex(S.All, a => Hp.Ex(S.All, b => Gc.And(Gc.And(Cl.Grounded(M.Turn.two(t), N.All.check(a), bs), Free(t, a0, W.Left(most, j), bs, a)), Gc.And(Sd.Moved(True{}, t, most, a, j, bs, b, i, u), Cl.Rose(M.Turn.two(t), b, a1, e2, u))))))

def After(+t: N.Turn, +most: Nat, +a0: S.All, +j: N.Far, +bs: Mm.Buffers, +u: Mm.Buffers) -> Type:
  Sigma<&2, &1, U32, e2 => Sigma<&2, &1, S.All, a1 => Sigma<&2, &1, N.Far, i => N.Means(t, a1) & Parts(t, most, a0, j, bs, u, e2, i, a1)>>>

# the buffers as the state has them at the start: Started of ./lanes_now.bend
def from(+t: N.Turn, +bs: Mm.Buffers) -> Mm.Buffers:
  N.Started(M.Turn.two(t), bs)

def Down(+t: N.Turn, +d: M.Disp, +most: Nat, +a0: S.All, +j: N.Far, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>) -> Type:
  Sigma<Mm.Buffers, u => Od.Done(Nat.mul(M.Disp.n(d), r), c, u, Ds.Run.on{ls, Mm.Buffers.settle(bs)}, order) & (Gc.And(St.Module(u, Mm.Buffers.settle(bs)), St.Ended(d, Mm.Buffers.settle(bs), u)) & After(t, most, a0, j, from(t, Mm.Buffers.settle(bs)), u))>

# the lanes one after the other, for the deal ds
def Ran(+t: N.Turn, +d: M.Disp, +most: Nat, +ds: D.Deals(), +a0: S.All, +j: N.Far, +bs: Mm.Buffers) -> Type:
  Sigma<&2, &1, Mm.Buffers, v => Gc.And({Mp.Runs(M.Disp.n(d), 0n, d, bs) == Some{v} : Maybe<&2, Mm.Buffers>}, St.Stays(M.Disp.n(d), 0n, d, ds, bs)) & After(t, most, a0, j, from(t, bs), v)>

def ran.close(+t: N.Turn, +most: Nat, +a0: S.All, +a: S.All, +j: N.Far, +bs: Mm.Buffers, +v: Mm.Buffers, +b: S.All, +i: N.Far, +ne: W.Near(most, i), +gr: Cl.Grounded(M.Turn.two(t), N.All.check(a), bs), +fr: Free(t, a0, W.Left(most, j), bs, a), +mv: Sd.Moved(True{}, t, most, a, j, bs, b, i, v),
  h: Sigma<U32, e => Sigma<S.All, a1 => N.Means(t, a1) & Gc.And(N.Between.far(Some{i}, M.Turn.next(t, e), a1, v), Cl.Rose(M.Turn.two(t), b, a1, e, v))>> & N.Question.now(v, M.Turn.two(t))) -> After(t, most, a0, j, bs, v):
  match h:
    case Tuple{Tuple{+e2, Tuple{+a1, Tuple{m, Tuple{+bt, +ro}}}}, +qn}:
      (e2, (a1, (i, (m, ((bt, (ne, qn)), (a, (b, ((gr, fr), (mv, ro)))))))))

def ran.of(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +ds: D.Deals(), +a0: S.All, +a: S.All, +j: N.Far, +bs: Mm.Buffers, +e: {Nat.add(M.Turn.w(t), Nat.sub(M.Disp.n(d), M.Turn.w(t))) == M.Disp.n(d) : Nat}, +w1: Gc.Le(1n, M.Turn.w(t)), +gr: Cl.Grounded(M.Turn.two(t), N.All.check(a), from(t, bs)), +fr: Free(t, a0, W.Left(most, j), from(t, bs), a),
  h: Sd.Gone(M.Turn.w(t), 0n, Nat.sub(M.Disp.n(d), M.Turn.w(t)), t, d, w0, most, ds, a, j, bs)) -> Ran(t, d, most, ds, a0, j, bs):
  match h:
    case Tuple{+v, Tuple{Tuple{+r, +s}, Tuple{+b, Tuple{+i, Tuple{Tuple{means, Tuple{+wn, Tuple{_, +ne}}}, +mn}}}}}:
      +lt = {Ls.later(M.Turn.w(t), M.Turn.two(t), v, w1) : {N.Now(M.Turn.w(t), M.Turn.two(t), v) == v : Mm.Buffers}}
      +wi = {(%lt : N.Within.far(Some{i}, t, M.Turn.w(t), w0, b, _); wn) : N.Within.far(Some{i}, t, M.Turn.w(t), w0, b, v)}
      +m = {(%lt : Sd.Moved(Sd.First(M.Turn.w(t), 0n), t, most, a, j, from(t, bs), b, i, _); mn) : Sd.Moved(Sd.First(M.Turn.w(t), 0n), t, most, a, j, from(t, bs), b, i, v)}
      +mv = {(%Sd.first.on(M.Turn.w(t), w1) : Sd.Moved(_, t, most, a, j, from(t, bs), b, i, v); m) : Sd.Moved(True{}, t, most, a, j, from(t, bs), b, i, v)}
      (v, (((%e : {Mp.Runs(_, 0n, d, bs) == Some{v} : Maybe<&2, Mm.Buffers>}; r), (%e : St.Stays(_, 0n, d, ds, bs); s)), ran.close(t, most, a0, a, j, from(t, bs), v, b, i, ne, gr, fr, mv, Cl.closes.rose(Some{i}, t, w0, b, v, w1, means, wi))))

# in any order of their steps
def ordered.to(+t: N.Turn, +d: M.Disp, +most: Nat, +a0: S.All, +j: N.Far, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, g: Mp.Goal(G.Group.shader(), M.Vars(d), M.Disp.k(d), c, r, M.Disp.n(d), ls, Mm.Buffers.settle(bs), order), +v: Mm.Buffers, +k: {Mp.Runs(M.Disp.n(d), 0n, d, Mm.Buffers.settle(bs)) == Some{v} : Maybe<&2, Mm.Buffers>},
  +one: St.Module(v, Mm.Buffers.settle(bs)), h: After(t, most, a0, j, from(t, Mm.Buffers.settle(bs)), v)) -> Down(t, d, most, a0, j, bs, ls, c, r, order):
  match g:
    case Tuple{+u, Tuple{+cl, Tuple{+e, done}}}:
      +q = {Mp.one.end(v, u, Mp.Runs(M.Disp.n(d), 0n, d, Mm.Buffers.settle(bs)), k, e) : {v == u : Mm.Buffers}}
      (u, (done, (((%q : St.Module(_, Mm.Buffers.settle(bs)); one), (cl, e)), (%q : After(t, most, a0, j, from(t, Mm.Buffers.settle(bs)), _); h))))

def ordered(+t: N.Turn, +d: M.Disp, +most: Nat, +ds: D.Deals(), +a0: S.All, +j: N.Far, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, m: M.Starts(d, ls, c, r, Mm.Buffers.settle(bs)), +fine: So.Yes(D.Deals.fine(ds)), +no: Sq.Nobody(M.Disp.n(d), 0n, ds, 0, 1), h: Ran(t, d, most, ds, a0, j, Mm.Buffers.settle(bs))) -> Down(t, d, most, a0, j, bs, ls, c, r, order):
  match h:
    case Tuple{+v, Tuple{Tuple{+k, +y}, x}}:
      +cs = {Mm.Buffers.settle(bs) : Mm.Buffers}
      +n = {M.Disp.n(d) : Nat}
      +q = {St.seq(n, 0n, d, ds, cs, v, k, y) : St.Seq(n, 0n, d, ds, cs)}
      ordered.to(t, d, most, a0, j, bs, ls, c, r, order,
        Mp.ordered(d, bs, ls, c, r, order, St.stands(n, 0n, ls, d, c, r, cs, Sq.alone(n, G.Group.shader(), M.Vars(d), M.Disp.k(d), ds, cs, fine, q), m), Sq.apart(n, G.Group.shader(), M.Vars(d), M.Disp.k(d), ds, cs, fine, q)), v, k,
        Sq.still(n, 0n, G.Group.shader(), M.Vars(d), M.Disp.k(d), ds, cs, v, 0, 1, q, no, k), x)

def walked(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, -Of: So.Rel(), +ds: D.Deals(), +a: S.All, +j: N.Far, +bs: Mm.Buffers, ones: Sd.Ones(M.Turn.w(t), t, d, Of), rests: M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))), rests2: M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))), outs: So.Outs(Nat.sub(M.Disp.n(d), M.Turn.w(t)), Of),
  +bo: Ov.Bound(most), +f: Mp.Fits(t, d, bs), +y: M.Answered(M.Turn.two(t), bs), +s: So.Start(t, d, w0, a, bs, ds, Of), +ce: Hp.Ex(Maybe<&2, S.Cells>, c => Cc.Begun(c, t, w0, a, j, bs, ds)), h: Sd.At(t, d, 0n, w0, most, a, j, bs)) -> Sd.Gone(M.Turn.w(t), 0n, Nat.sub(M.Disp.n(d), M.Turn.w(t)), t, d, w0, most, ds, a, j, bs):
  +w = M.Turn.w(t)
  +n = M.Disp.n(d)
  +sum = K.le.sub(w, n, Mp.fits.le(d, M.Turn.two(t), w, bs, f))
  Sd.walks(Nat.sub(n, w), Of, t, d, ones, rests, rests2, outs, w0, most, ds, bs, a, j, K.add.zero(w), Equal.trans(Nat, Nat.add(Nat.sub(n, w), w), Nat.add(w, Nat.sub(n, w)), n, K.add.comm(Nat.sub(n, w), w), sum), s, y, bo, ce, h)

# what the walk starts with: the laws of its lanes, and the facts of a (a call takes few arguments)
def Tools(+t: N.Turn, +d: M.Disp, -Of: So.Rel()) -> Type:
  Sd.Ones(M.Turn.w(t), t, d, Of) & (M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))) & M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))) & So.Outs(Nat.sub(M.Disp.n(d), M.Turn.w(t)), Of))

def Knows(+t: N.Turn, +d: M.Disp, +most: Nat, +a0: S.All, +a: S.All, +j: N.Far, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.And(Mp.Fits(t, d, bs), Ov.Bound(most)), M.Answered(M.Turn.two(t), bs)), Gc.And(Cl.Grounded(M.Turn.two(t), N.All.check(a), from(t, bs)), Free(t, a0, W.Left(most, j), from(t, bs), a)))

def Dealt(+t: N.Turn, +d: M.Disp, +most: Nat, +a0: S.All, +j: N.Far, +bs: Mm.Buffers) -> Type:
  Sigma<&2, &1, D.Deals(), ds => Gc.And(So.Yes(D.Deals.fine(ds)), Sq.Nobody(M.Disp.n(d), 0n, ds, 0, 1)) & Ran(t, d, most, ds, a0, j, bs)>

def dealt.ran(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, -Of: So.Rel(), +a0: S.All, +ds: D.Deals(), +a: S.All, +j: N.Far, +bs: Mm.Buffers, tools: Tools(t, d, Of), +kn: Knows(t, d, most, a0, a, j, bs), +s: So.Start(t, d, w0, a, bs, ds, Of), +ce: Hp.Ex(Maybe<&2, S.Cells>, c => Cc.Begun(c, t, w0, a, j, bs, ds)), h: Sd.At(t, d, 0n, w0, most, a, j, bs)) -> Ran(t, d, most, ds, a0, j, bs):
  match tools kn:
    case Tuple{ones, Tuple{rests, Tuple{rests2, outs}}} Tuple{Tuple{Tuple{+f, +bo}, +y}, Tuple{+gr, +fr}}:
      ran.of(t, d, w0, most, ds, a0, a, j, bs, K.le.sub(M.Turn.w(t), M.Disp.n(d), Mp.fits.le(d, M.Turn.two(t), M.Turn.w(t), bs, f)), Mp.fits.one(d, M.Turn.two(t), M.Turn.w(t), bs, f), gr, fr, walked(t, d, w0, most, Of, ds, a, j, bs, ones, rests, rests2, outs, bo, f, y, s, ce, h))

def dealt(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, -Of: So.Rel(), +a0: S.All, +a: S.All, +j: N.Far, +bs: Mm.Buffers, tools: Tools(t, d, Of), +kn: Knows(t, d, most, a0, a, j, bs), h: Sd.At(t, d, 0n, w0, most, a, j, bs),
  k: Sigma<&2, &2, D.Deals(), ds => Gc.And(Gc.And(So.Start(t, d, w0, a, bs, ds, Of), Sq.Nobody(M.Disp.n(d), 0n, ds, 0, 1)), Hp.Ex(Maybe<&2, S.Cells>, c => Cc.Begun(c, t, w0, a, j, bs, ds)))>) -> Dealt(t, d, most, a0, j, bs):
  match k:
    case Tuple{+ds, Tuple{Tuple{+s, +no}, +ce}}:
      (ds, ((So.fine.of(t, d, w0, a, bs, ds, Of, s), no), dealt.ran(t, d, w0, most, Of, a0, ds, a, j, bs, tools, kn, s, ce, h)))

def dealt.to(+t: N.Turn, +d: M.Disp, +most: Nat, +a0: S.All, +j: N.Far, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, m: M.Starts(d, ls, c, r, Mm.Buffers.settle(bs)), h: Dealt(t, d, most, a0, j, Mm.Buffers.settle(bs))) -> Down(t, d, most, a0, j, bs, ls, c, r, order):
  match h:
    case Tuple{+ds, Tuple{Tuple{+fine, +no}, x}}:
      ordered(t, d, most, ds, a0, j, bs, ls, c, r, order, m, fine, no, x)

def begun(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, -Of: So.Rel(), +a0: S.All, +j: N.Far, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, laws: Sd.Laws(t, d, Of), +f: Mp.Fits(t, d, Mm.Buffers.settle(bs)), +y: M.Answered(M.Turn.two(t), Mm.Buffers.settle(bs)), m: M.Starts(d, ls, c, r, Mm.Buffers.settle(bs)), +bo: Ov.Bound(most), +ne: W.Near(most, j),
  h: Starts(t, w0, most, a0, j, from(t, Mm.Buffers.settle(bs)))) -> Down(t, d, most, a0, j, bs, ls, c, r, order):
  match laws h:
    case Tuple{ones, Tuple{Tuple{rests, Tuple{rests2, outs}}, Tuple{deal, _}}} Tuple{+a, Tuple{means, Tuple{+wi, Tuple{+gr, +fr}}}}:
      dealt.to(t, d, most, a0, j, bs, ls, c, r, order, m, dealt(t, d, w0, most, Of, a0, a, j, Mm.Buffers.settle(bs), Tuple{ones, Tuple{rests, Tuple{rests2, outs}}}, Tuple{Tuple{Tuple{f, bo}, y}, Tuple{gr, fr}}, Tuple{means, Tuple{wi, Tuple{f, ne}}}, deal(t)(d)(w0)(a)(j)(Mm.Buffers.settle(bs))(f)(y)(wi)))

# LEMMA
def down(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, -Of: So.Rel(), +a0: S.All, +j: N.Far, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, laws: Sd.Laws(t, d, Of), +o: Gc.Le(1n, w0), +f: Mp.Fits(t, d, Mm.Buffers.settle(bs)), +wh: M.Whole(Mm.Buffers.settle(bs), 1), +y: M.Answered(M.Turn.two(t), Mm.Buffers.settle(bs)), m: M.Starts(d, ls, c, r, Mm.Buffers.settle(bs)),
  +bo: Ov.Bound(most), +ne: W.Near(most, j), means: N.Means(t, a0), +h: N.Between.far(Some{j}, M.Turn.last(t, w0), a0, from(t, Mm.Buffers.settle(bs)))) -> Down(t, d, most, a0, j, bs, ls, c, r, order):
  begun(t, d, w0, most, Of, a0, j, bs, ls, c, r, order, laws, f, y, m, bo, ne, starts(t, d, w0, most, a0, j, from(t, Mm.Buffers.settle(bs)), o, Ls.fits(d, M.Turn.two(t), M.Turn.w(t), Mm.Buffers.settle(bs), f), Ls.whole(M.Turn.two(t), Mm.Buffers.settle(bs), 1, wh), means, h))
