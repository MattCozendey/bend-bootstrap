# A dispatch, from the law of one lane
# ====================================
#
# lanes_main_stay.bend asks that all lanes, one after the other, stay in one deal of the start. Here this follows from One.law of ./lanes_stay_lane.bend, which is about one lane and gives the state behind it too. LAW dispatch: a dispatch keeps
# the state and the word 1 of control, and says what the first lane moved (Went of ./lanes_went.bend). The deal comes from Deal.law, and a lane that takes no part has Out.law, both of ./lanes_stay_one.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/together_seq.bend as Sq
import ../../Machine/proofs/together_law.bend as Tl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_went.bend as We
import ./lanes_main.bend as M
import ./lanes_main_proof.bend as Mp
import ./lanes_main_stay.bend as St
import ./lanes_stay_one.bend as So
import ./lanes_lane.bend as L
import ./lanes_lane_proof.bend as Lj
import ./lanes_inside_law.bend as I
import ./lanes_means_two.bend as Mt
import ./lanes_stay_ways.bend as Wy
import ./lanes_null_chain.bend as Ch
import ./lanes_null_agree.bend as Ag
import ./lanes_stay_cells.bend as Cc
import ./lanes_stay_laws.bend as Ws
import ./lanes_stay_lane.bend as Sl

def Mst() -> Data:
  Maybe<&2, Me.St>

# The laws that one lane needs: that it stays in its zones, in a state in which no lane before it had a turn (One.law of ./lanes_stay_lane.bend), that it gives the state behind it from the real one (Lane.law of ./lanes_lane.bend),
# and those that give the next state without turns
def One(-Of: So.Rel()) -> Type:
  Sl.One.law(Ws.Seen(Of)) & L.Lane.law() & Wy.Start.law() & (@+q: L.Way -> Wy.Way.at(q)) & (@+l: Nat -> Ag.Kepts(l, Of))

def Rights(+t: N.Turn, +d: M.Disp) -> Type:
  L.Rights(3n+M.Disp.k(d), t) & M.Right(t) & Sl.Rights(3n+M.Disp.k(d), t)

def Ones(n: Nat, +t: N.Turn, +d: M.Disp, -Of: So.Rel()) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      (One(Of) & Rights(t, d)) & Ones(p, t, d, Of)

# The lanes that take part
# ------------------------

# whether the first lane is one of the p lanes from l on
def First(p: Nat, +l: Nat) -> Bool:
  match p:
    case 0n:
      False{}
    case 1n+q:
      Bool.or(Nat.is_eq(l, 0n), First(q, 1n+l))

# the state after o lanes, for the call that the first lane is in
def At(+t: N.Turn, +d: M.Disp, +o: Nat, +w0: Nat, +most: Nat, +b: S.All, +i: N.Far, +v: Mm.Buffers) -> Type:
  N.Means(t, b) & Gc.And(N.Within.far(Some{i}, t, o, w0, b, N.Now(o, M.Turn.two(t), v)), Gc.And(Mp.Fits(t, d, v), We.Near(most, i)))

# the buffers that the lane l finds, as the state has them
def now(+t: N.Turn, +l: Nat, +u: Mm.Buffers) -> Mm.Buffers:
  N.Now(l, M.Turn.two(t), u)

# what the lanes moved, for the turns that the first lane has left in its call
def Moved(+moved: Bool, +t: N.Turn, +most: Nat, +a: S.All, +j: N.Far, +u: Mm.Buffers, +b: S.All, +i: N.Far, +v: Mm.Buffers) -> Data:
  We.Moved(moved, t, We.Seen(M.Turn.two(t), a, u), We.Left(most, j), u, We.Seen(M.Turn.two(t), b, v), We.Left(most, i), v)

# p lanes from l on went from u to v, and stayed in the deal. All that is left are the lanes that take no part
def Gone(+p: Nat, +l: Nat, +q: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +ds: D.Deals(), +a: S.All, +j: N.Far, +u: Mm.Buffers) -> Type:
  Sigma<&2, &1, Mm.Buffers, v => Gc.And({Mp.Runs(Nat.add(p, q), l, d, u) == Some{v} : Maybe<&2, Mm.Buffers>}, St.Stays(Nat.add(p, q), l, d, ds, u)) & Sigma<&2, &1, S.All, b => Sigma<&2, &1, N.Far, i => At(t, d, M.Turn.w(t), w0, most, b, i, v) & Moved(First(p, l), t, most, a, j, now(t, l, u), b, i, now(t, M.Turn.w(t), v))>>>

def here(+t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +u: Mm.Buffers) -> L.Here:
  L.Here{t, d, l, w0, most, a, j, u}

def gone.more(+p: Nat, +l: Nat, +q: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +ds: D.Deals(), +a: S.All, +j: N.Far, +u: Mm.Buffers, +x: Me.St, +e: {M.Run(d, l, u) == Some{x} : Mst()}, i: Zo.Inside(So.Touched(d, l, u), D.Zones(l, ds)), +c: S.All, +k: N.Far, m: We.Went(t, l, We.Seen(M.Turn.two(t), a, now(t, l, u)), We.Left(most, j), now(t, l, u), We.Seen(M.Turn.two(t), c, T.St.buffers(x)), We.Left(most, k), T.St.buffers(x)),
  h: Gone(p, 1n+l, q, t, d, w0, most, ds, c, k, T.St.buffers(x))) -> Gone(1n+p, l, q, t, d, w0, most, ds, a, j, u):
  (+v, ((+r, s), (+b, (+n, (z, m2))))) = h
  (v, ((Tl.bind.some(M.Run(d, l, u), x, y => Mp.Runs(Nat.add(p, q), 1n+l, d, T.St.buffers(y)), Some{v}, e, r), So.stays.more(Nat.add(p, q), l, d, ds, u, x, e, i, s)), (b, (n, (z, We.after(Nat.is_eq(l, 0n), First(p, 1n+l), t, We.Seen(M.Turn.two(t), a, now(t, l, u)), We.Left(most, j), now(t, l, u), We.Seen(M.Turn.two(t), c, T.St.buffers(x)), We.Left(most, k), T.St.buffers(x), We.Seen(M.Turn.two(t), b, now(t, M.Turn.w(t), v)), We.Left(most, n), now(t, M.Turn.w(t), v), m, m2))))))

# The state beside, in which no lane had a turn
# ---------------------------------------------

def Stood(-Of: So.Rel(), +h: L.Here, +ds: D.Deals(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(L.Here, h0 => Hp.Ex(Maybe<&2, S.Cells>, c0 => Hp.Ex(Maybe<&2, S.Cells>, w => Gc.And(Gc.And({L.Here.bs(h0) == bs : Mm.Buffers}, L.Bounds(h)), Gc.And(Gc.And(Ag.Root(Of, h0, c0, ds), Ch.Chain(L.Here.l(h), h0, c0, h, w)), Ch.Stands(w, h))))))

def Beside(-Of: So.Rel(), +t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +ds: D.Deals(), +bs: Mm.Buffers) -> Type:
  Sigma<&2, &1, S.All, a => Sigma<&2, &1, N.Far, j => Sigma<&2, &1, Mm.Buffers, v => N.Means(t, a) & Stood(Of, here(t, d, l, w0, most, a, j, v), ds, bs)>>>

def first.cells(-Of: So.Rel(), +t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +ds: D.Deals(), +bs: Mm.Buffers, +s: So.Start(t, d, w0, a, bs, ds, Of), +f: Mp.Fits(t, d, bs), +y: M.Answered(M.Turn.two(t), bs), +ne: We.Near(most, j), +bo: L.Bounds(here(t, d, 0n, w0, most, a, j, bs)), m: Hp.Ex(Maybe<&2, S.Cells>, c => Cc.Begun(c, t, w0, a, j, bs, ds))) -> Stood(Of, here(t, d, 0n, w0, most, a, j, bs), ds, bs):
  match m:
    case Tuple{+w, Tuple{+mi, +fr}}:
      +h = {here(t, d, 0n, w0, most, a, j, bs) : L.Here}
      +st = {((mi, ne), (f, Inr{y})) : Ch.Stands(w, h)}
      (h, (w, (w, (({==}, bo), (((({==}, s), ((st, bo), fr)), ({==}, {==})), st)))))

def beside.first(-Of: So.Rel(), +t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +ds: D.Deals(), +bs: Mm.Buffers, +s: So.Start(t, d, w0, a, bs, ds, Of), +y: M.Answered(M.Turn.two(t), bs), +bo: L.Bounds(here(t, d, 0n, w0, most, a, j, bs)), +ce: Hp.Ex(Maybe<&2, S.Cells>, c => Cc.Begun(c, t, w0, a, j, bs, ds)), h: At(t, d, 0n, w0, most, a, j, bs)) -> Beside(Of, t, d, 0n, w0, most, ds, bs):
  match h:
    case Tuple{me, Tuple{_, Tuple{+f, +ne}}}:
      (a, (j, (bs, (me, first.cells(Of, t, d, w0, most, a, j, ds, bs, s, f, y, ne, bo, ce)))))

def ran(+h: L.Here, +zs: Zo.Zones(), w: Sl.Whole(h, zs)) -> Ag.Ran(h, zs):
  match w:
    case Tuple{Tuple{+x, Tuple{+e, _}}, +i}:
      ((x, e), i)

def before(+h: L.Here, +w: Maybe<&2, S.Cells>, me: N.Means(L.Here.t(h), L.Here.a(h)), b: Wy.Before(w, h)) -> L.Before(h, L.Here.bs(h)):
  match b:
    case Tuple{mi, ne}:
      (me, (Wy.within(w, Some{L.Here.j(h)}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), L.Here.a(h), N.Now(L.Here.l(h), L.Here.two(h), L.Here.bs(h)), mi), ne))

def null.ran(+h: L.Here, +zs: Zo.Zones(), -Of: So.Rel(), one: Sl.One.law(Ws.Seen(Of)), rights: Sl.Rights(3n+M.Disp.k(L.Here.d(h)), L.Here.t(h)), +le: I.Wide(h), +w: Maybe<&2, S.Cells>, +sw: Ws.Saw(Of, h, zs), me: N.Means(L.Here.t(h), L.Here.a(h)), s: Ch.Stands(w, h)) -> Ag.Ran(h, zs):
  match s:
    case Tuple{b, Tuple{+f, +y}}:
      ran(h, zs, one(h)(zs)(rights)(le)(f)(y)(sw)(before(h, w, me, b)))

def beside.next(-Of: So.Rel(), +t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +v: Mm.Buffers, +ds: D.Deals(), +bs: Mm.Buffers, +h0: L.Here, +c0: Maybe<&2, S.Cells>, +w: Maybe<&2, S.Cells>, +e: {L.Here.bs(h0) == bs : Mm.Buffers}, +bo: L.Bounds(here(t, d, l, w0, most, a, j, v)), +r: Ag.Root(Of, h0, c0, ds), +c: Ch.Chain(l, h0, c0, here(t, d, l, w0, most, a, j, v), w), +st: Ch.Stands(w, here(t, d, l, w0, most, a, j, v)), +le: Gc.Le(1n+l, M.Turn.w(t)),
  g: Ch.Step(here(t, d, l, w0, most, a, j, v), w)) -> Beside(Of, t, d, 1n+l, w0, most, ds, bs):
  match g:
    case Tuple{+u, Tuple{+b, Tuple{+i, Tuple{+n, Tuple{me, Tuple{+did, +st2}}}}}}:
      (b, (i, (n, (me, (h0, (c0, (u, ((e, bo), ((r, Ch.more(h0, c0, here(t, d, l, w0, most, a, j, v), w, u, b, i, n, st, le, did, c)), st2)))))))))

# the touches of the lane l in the real buffers u, and the next state beside
def Both(-Of: So.Rel(), +t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +ds: D.Deals(), +bs: Mm.Buffers, +u: Mm.Buffers) -> Type:
  Zo.Inside(So.Touched(d, l, u), D.Zones(l, ds)) & Beside(Of, t, d, 1n+l, w0, most, ds, bs)

def both.of(-Of: So.Rel(), +t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +v: Mm.Buffers, +ds: D.Deals(), +bs: Mm.Buffers, +u: Mm.Buffers, one: Sl.One.law(Ws.Seen(Of)), start: Wy.Start.law(), way: @+q: L.Way -> Wy.Way.at(q), kept: Ag.Kepts(l, Of), rights: Sl.Rights(3n+M.Disp.k(d), t), right: M.Right(t), +le: Gc.Le(1n+l, M.Turn.w(t)), +past: So.Past(l, d, ds, bs, u),
  me: N.Means(t, a) & N.Means(t, a), k: Stood(Of, here(t, d, l, w0, most, a, j, v), ds, bs)) -> Both(Of, t, d, l, w0, most, ds, bs, u):
  match me k:
    case Tuple{m1, m2} Tuple{+h0, Tuple{+c0, Tuple{+w, Tuple{Tuple{+e, +bo}, Tuple{Tuple{+r, +c}, +st}}}}}:
      +h = {here(t, d, l, w0, most, a, j, v) : L.Here}
      +kn = {((r, c), (st, le)) : Ag.Knows(Of, h0, c0, ds, h, w)}
      (Ag.real(Of, h0, c0, ds, h, w, kn, kept, u, (%Equal.sym(Mm.Buffers, L.Here.bs(h0), bs, e) : So.Past(l, d, ds, _, u); past), null.ran(h, D.Zones(l, ds), Of, one, rights, le, w, (h0, (c0, (ds, (w, ({==}, (kn, bo)))))), m1, st)),
        beside.next(Of, t, d, l, w0, most, a, j, v, ds, bs, h0, c0, w, e, bo, r, c, st, le, Ch.step(h, w, start, way, right, le, m2, st)))

def both(-Of: So.Rel(), +t: N.Turn, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +ds: D.Deals(), +bs: Mm.Buffers, +u: Mm.Buffers, one: Sl.One.law(Ws.Seen(Of)), start: Wy.Start.law(), way: @+q: L.Way -> Wy.Way.at(q), kept: Ag.Kepts(l, Of), rights: Sl.Rights(3n+M.Disp.k(d), t), right: M.Right(t), +le: Gc.Le(1n+l, M.Turn.w(t)), +past: So.Past(l, d, ds, bs, u), b: Beside(Of, t, d, l, w0, most, ds, bs)) -> Both(Of, t, d, l, w0, most, ds, bs, u):
  match b:
    case Tuple{+a, Tuple{+j, Tuple{+v, Tuple{me, +k}}}}:
      both.of(Of, t, d, l, w0, most, a, j, v, ds, bs, u, one, start, way, kept, rights, right, le, past, Mt.means(t, a, me), k)

# The walk
# --------

def Go(+p: Nat, +l: Nat, +q: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +ds: D.Deals(), +bs: Mm.Buffers) -> Type:
  @+c: S.All -> @+k: N.Far -> @+v: Mm.Buffers -> So.Past(1n+l, d, ds, bs, v) -> At(t, d, 1n+l, w0, most, c, k, v) -> Gone(p, 1n+l, q, t, d, w0, most, ds, c, k, v)

def lane.of(+p: Nat, +l: Nat, +q: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +ds: D.Deals(), +bs: Mm.Buffers, +a: S.All, +j: N.Far, +u: Mm.Buffers, +past: So.Past(l, d, ds, bs, u), +x: Me.St, +e: {M.Run(d, l, u) == Some{x} : Mst()}, +i: Zo.Inside(So.Touched(d, l, u), D.Zones(l, ds)),
  h: L.After(here(t, d, l, w0, most, a, j, u), T.St.buffers(x)), go: Go(p, l, q, t, d, w0, most, ds, bs)) -> Gone(1n+p, l, q, t, d, w0, most, ds, a, j, u):
  (+c, (+k, (means, (w, (f, (_, (s, m))))))) = h
  gone.more(p, l, q, t, d, w0, most, ds, a, j, u, x, e, i, c, k, m, go(c)(k)(T.St.buffers(x))(So.past.more(l, d, ds, bs, u, x, past, e, i))((means, (w, (f, s)))))

def lane(+p: Nat, +l: Nat, +q: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +ds: D.Deals(), +bs: Mm.Buffers, +a: S.All, +j: N.Far, +u: Mm.Buffers, +past: So.Past(l, d, ds, bs, u), h: Sl.Whole(here(t, d, l, w0, most, a, j, u), D.Zones(l, ds)), go: Go(p, l, q, t, d, w0, most, ds, bs)) -> Gone(1n+p, l, q, t, d, w0, most, ds, a, j, u):
  ((+x, (+e, r)), +i) = h
  lane.of(p, l, q, t, d, w0, most, ds, bs, a, j, u, past, x, e, i, (%Sq.buffers.of(x) : L.After(here(t, d, l, w0, most, a, j, u), _); r), go)

# the rest of the dispatch, when the lane l has ended
def Rest(+p: Nat, +l: Nat, +q: Nat, -Of: So.Rel(), +t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +ds: D.Deals(), +bs: Mm.Buffers) -> Type:
  Beside(Of, t, d, 1n+l, w0, most, ds, bs) -> Go(p, l, q, t, d, w0, most, ds, bs)

def one.more(+p: Nat, +l: Nat, +q: Nat, -Of: So.Rel(), +t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +ds: D.Deals(), +bs: Mm.Buffers, +a: S.All, +j: N.Far, +u: Mm.Buffers, +past: So.Past(l, d, ds, bs, u), w: Lj.Whole(here(t, d, l, w0, most, a, j, u)), b: Both(Of, t, d, l, w0, most, ds, bs, u), rest: Rest(p, l, q, Of, t, d, w0, most, ds, bs)) -> Gone(1n+p, l, q, t, d, w0, most, ds, a, j, u):
  match b:
    case Tuple{+i, next}:
      lane(p, l, q, t, d, w0, most, ds, bs, a, j, u, past, (w, i), rest(next))

def one.lane(+p: Nat, +l: Nat, +q: Nat, -Of: So.Rel(), +t: N.Turn, +d: M.Disp, o: One(Of), rights: Rights(t, d), +w0: Nat, +most: Nat, +ds: D.Deals(), +bs: Mm.Buffers, +a: S.All, +j: N.Far, +u: Mm.Buffers, +le: Gc.Le(1n+l, M.Turn.w(t)), +bo: L.Bounds(here(t, d, l, w0, most, a, j, u)), +y: M.Ready(l, M.Turn.two(t), u), +past: So.Past(l, d, ds, bs, u), b: Beside(Of, t, d, l, w0, most, ds, bs), h: At(t, d, l, w0, most, a, j, u), rest: Rest(p, l, q, Of, t, d, w0, most, ds, bs)) -> Gone(1n+p, l, q, t, d, w0, most, ds, a, j, u):
  match o rights h:
    case Tuple{one, Tuple{real, Tuple{start, Tuple{way, kept}}}} Tuple{r1, Tuple{right, r2}} Tuple{means, Tuple{+w, Tuple{+f, +si}}}:
      one.more(p, l, q, Of, t, d, w0, most, ds, bs, a, j, u, past, real(here(t, d, l, w0, most, a, j, u))(r1)(le)(bo)(f)(y)((means, (w, si))), both(Of, t, d, l, w0, most, ds, bs, u, one, start, way, kept(l), r2, right, le, past, b), rest)

# LEMMA: p lanes from l on have their turn, then q lanes take no part
def walk(p: Nat, +q: Nat, -Of: So.Rel(), +t: N.Turn, +d: M.Disp, ones: Ones(p, t, d, Of), rests: M.Rest.laws(q), rests2: M.Rest.laws(q), outs: So.Outs(q, Of), +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +ds: D.Deals(), +bs: Mm.Buffers, +a: S.All, +j: N.Far, +u: Mm.Buffers, +e: {Nat.add(p, l) == M.Turn.w(t) : Nat},
  +n: {Nat.add(q, M.Turn.w(t)) == M.Disp.n(d) : Nat}, +s: So.Start(t, d, w0, a0, bs, ds, Of), +past: So.Past(l, d, ds, bs, u), +y: M.Ready(l, M.Turn.two(t), u), +bo: L.Bounds(here(t, d, 0n, w0, most, a0, j, bs)), b: Beside(Of, t, d, l, w0, most, ds, bs), h: At(t, d, l, w0, most, a, j, u)) -> Gone(p, l, q, t, d, w0, most, ds, a, j, u):
  match p ones h:
    case 0n _ Tuple{means, Tuple{+w, Tuple{+f, +si}}}:
      %Equal.sym(Nat, l, M.Turn.w(t), e) : Gone(0n, _, q, t, d, w0, most, ds, a, j, u)
      (u, ((Mp.rest(q, rests, t, d, M.Turn.w(t), u, K.le.refl(M.Turn.w(t)), n, f), So.out(q, rests2, Of, outs, t, d, M.Turn.w(t), w0, a0, bs, u, ds, K.le.refl(M.Turn.w(t)), n, s, f)), (a, (j, ((means, ((%e : N.Within.far(Some{j}, t, _, w0, a, now(t, _, u)); w), (f, si))), (Nil{}, ({==}, ({==}, ({==}, {==})))))))))
    case 1n++p1 Tuple{Tuple{one, rights}, more} h:
      one.lane(p1, l, q, Of, t, d, one, rights, w0, most, ds, bs, a, j, u, Mp.next.le(p1, l, M.Turn.w(t), e), bo, y, past, b, h,
        b2 => c => k => v => pv => z => walk(p1, q, Of, t, d, more, rests, rests2, outs, 1n+l, w0, most, a0, ds, bs, c, k, v, Mp.next.sum(p1, l, M.Turn.w(t), e), n, s, pv, Inl{K.le.both(0n, l, K.le.of_zero(l))}, bo, b2, z))

def begins(+q: Nat, -Of: So.Rel(), +t: N.Turn, +d: M.Disp, ones: Ones(M.Turn.w(t), t, d, Of), rests: M.Rest.laws(q), rests2: M.Rest.laws(q), outs: So.Outs(q, Of), +w0: Nat, +most: Nat, +ds: D.Deals(), +bs: Mm.Buffers, +a: S.All, +j: N.Far, +e: {Nat.add(M.Turn.w(t), 0n) == M.Turn.w(t) : Nat}, +n: {Nat.add(q, M.Turn.w(t)) == M.Disp.n(d) : Nat}, +s: So.Start(t, d, w0, a, bs, ds, Of), +y: M.Answered(M.Turn.two(t), bs), +bo: L.Bounds(here(t, d, 0n, w0, most, a, j, bs)), +ce: Hp.Ex(Maybe<&2, S.Cells>, c => Cc.Begun(c, t, w0, a, j, bs, ds)),
  m: N.Means(t, a) & N.Means(t, a), +k: Gc.And(N.Within.far(Some{j}, t, 0n, w0, a, now(t, 0n, bs)), Gc.And(Mp.Fits(t, d, bs), We.Near(most, j)))) -> Gone(M.Turn.w(t), 0n, q, t, d, w0, most, ds, a, j, bs):
  match m:
    case Tuple{m1, m2}:
      walk(M.Turn.w(t), q, Of, t, d, ones, rests, rests2, outs, 0n, w0, most, a, ds, bs, a, j, bs, e, n, s, {==}, Inr{y}, bo, beside.first(Of, t, d, w0, most, a, j, ds, bs, s, y, bo, ce, (m1, k)), (m2, k))

# LEMMA: the walk from the start
def walks(+q: Nat, -Of: So.Rel(), +t: N.Turn, +d: M.Disp, ones: Ones(M.Turn.w(t), t, d, Of), rests: M.Rest.laws(q), rests2: M.Rest.laws(q), outs: So.Outs(q, Of), +w0: Nat, +most: Nat, +ds: D.Deals(), +bs: Mm.Buffers, +a: S.All, +j: N.Far, +e: {Nat.add(M.Turn.w(t), 0n) == M.Turn.w(t) : Nat}, +n: {Nat.add(q, M.Turn.w(t)) == M.Disp.n(d) : Nat}, +s: So.Start(t, d, w0, a, bs, ds, Of), +y: M.Answered(M.Turn.two(t), bs), +bo: L.Bounds(here(t, d, 0n, w0, most, a, j, bs)), +ce: Hp.Ex(Maybe<&2, S.Cells>, c => Cc.Begun(c, t, w0, a, j, bs, ds)), h: At(t, d, 0n, w0, most, a, j, bs)) ->
  Gone(M.Turn.w(t), 0n, q, t, d, w0, most, ds, a, j, bs):
  match h:
    case Tuple{me, +k}:
      begins(q, Of, t, d, ones, rests, rests2, outs, w0, most, ds, bs, a, j, e, n, s, y, bo, ce, Mt.means(t, a, me), k)

# The dispatch
# ------------

def Laws(+t: N.Turn, +d: M.Disp, -Of: So.Rel()) -> Type:
  Ones(M.Turn.w(t), t, d, Of) & (M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))) & M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))) & So.Outs(Nat.sub(M.Disp.n(d), M.Turn.w(t)), Of)) & Cc.Deal.law(Of) & M.Close.law()

def first.on(w: Nat, h: Gc.Le(1n, w)) -> {First(w, 0n) == True{} : Bool}:
  match w h:
    case 0n h:
      K.ff({First(0n, 0n) == True{} : Bool}, h)
    case 1n+_ _:
      {==}

