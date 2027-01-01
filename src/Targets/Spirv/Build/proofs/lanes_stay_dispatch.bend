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
import ./lanes_stay_lane.bend as Sl

def Mst() -> Data:
  Maybe<&2, Me.St>

# What a lane knows when it begins: the state at the start of the dispatch, its deal ds, and that the lanes before it stayed in it. zs: what the deal gives this lane
def Seen(-Of: So.Rel()) -> Sl.Known():
  h => +zs => Hp.Ex(S.All, a => Hp.Ex(Mm.Buffers, bs => Hp.Ex(D.Deals(), ds => Gc.And({zs == D.Zones(L.Here.l(h), ds) : Zo.Zones()}, Gc.And(So.Start(L.Here.t(h), L.Here.d(h), L.Here.w0(h), a, bs, ds, Of), So.Past(L.Here.l(h), L.Here.d(h), ds, bs, L.Here.bs(h)))))))

def Ones(n: Nat, +t: N.Turn, +d: M.Disp, -Of: So.Rel()) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      (Sl.One.law(Seen(Of)) & L.Rights(3n+M.Disp.k(d), t)) & Ones(p, t, d, Of)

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

def Go(+p: Nat, +l: Nat, +q: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +ds: D.Deals(), +bs: Mm.Buffers) -> Type:
  @+c: S.All -> @+k: N.Far -> @+v: Mm.Buffers -> So.Past(1n+l, d, ds, bs, v) -> At(t, d, 1n+l, w0, most, c, k, v) -> Gone(p, 1n+l, q, t, d, w0, most, ds, c, k, v)

def lane.of(+p: Nat, +l: Nat, +q: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +ds: D.Deals(), +bs: Mm.Buffers, +a: S.All, +j: N.Far, +u: Mm.Buffers, +past: So.Past(l, d, ds, bs, u), +x: Me.St, +e: {M.Run(d, l, u) == Some{x} : Mst()}, +i: Zo.Inside(So.Touched(d, l, u), D.Zones(l, ds)),
  h: L.After(here(t, d, l, w0, most, a, j, u), T.St.buffers(x)), go: Go(p, l, q, t, d, w0, most, ds, bs)) -> Gone(1n+p, l, q, t, d, w0, most, ds, a, j, u):
  (+c, (+k, (means, (w, (f, (_, (s, m))))))) = h
  gone.more(p, l, q, t, d, w0, most, ds, a, j, u, x, e, i, c, k, m, go(c)(k)(T.St.buffers(x))(So.past.more(l, d, ds, bs, u, x, past, e, i))((means, (w, (f, s)))))

def lane(+p: Nat, +l: Nat, +q: Nat, +t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +ds: D.Deals(), +bs: Mm.Buffers, +a: S.All, +j: N.Far, +u: Mm.Buffers, +past: So.Past(l, d, ds, bs, u), h: Sl.Whole(here(t, d, l, w0, most, a, j, u), D.Zones(l, ds)), go: Go(p, l, q, t, d, w0, most, ds, bs)) -> Gone(1n+p, l, q, t, d, w0, most, ds, a, j, u):
  ((+x, (+e, r)), +i) = h
  lane.of(p, l, q, t, d, w0, most, ds, bs, a, j, u, past, x, e, i, (%Sq.buffers.of(x) : L.After(here(t, d, l, w0, most, a, j, u), _); r), go)

# LEMMA: p lanes from l on have their turn, then q lanes take no part
def walk(p: Nat, +q: Nat, -Of: So.Rel(), +t: N.Turn, +d: M.Disp, ones: Ones(p, t, d, Of), rests: M.Rest.laws(q), rests2: M.Rest.laws(q), outs: So.Outs(q, Of), +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +ds: D.Deals(), +bs: Mm.Buffers, +a: S.All, +j: N.Far, +u: Mm.Buffers, +e: {Nat.add(p, l) == M.Turn.w(t) : Nat},
  +n: {Nat.add(q, M.Turn.w(t)) == M.Disp.n(d) : Nat}, +s: So.Start(t, d, w0, a0, bs, ds, Of), +past: So.Past(l, d, ds, bs, u), +y: M.Ready(l, M.Turn.two(t), u), h: At(t, d, l, w0, most, a, j, u)) -> Gone(p, l, q, t, d, w0, most, ds, a, j, u):
  match p ones h:
    case 0n _ Tuple{means, Tuple{+w, Tuple{+f, +si}}}:
      %Equal.sym(Nat, l, M.Turn.w(t), e) : Gone(0n, _, q, t, d, w0, most, ds, a, j, u)
      (u, ((Mp.rest(q, rests, t, d, M.Turn.w(t), u, K.le.refl(M.Turn.w(t)), n, f), So.out(q, rests2, Of, outs, t, d, M.Turn.w(t), w0, a0, bs, u, ds, K.le.refl(M.Turn.w(t)), n, s, f)), (a, (j, ((means, ((%e : N.Within.far(Some{j}, t, _, w0, a, now(t, _, u)); w), (f, si))), (Nil{}, ({==}, ({==}, ({==}, {==})))))))))
    case 1n++p1 Tuple{Tuple{one, right}, more} Tuple{means, Tuple{+w, Tuple{+f, +si}}}:
      lane(p1, l, q, t, d, w0, most, ds, bs, a, j, u, past, one(here(t, d, l, w0, most, a, j, u))(D.Zones(l, ds))(right)(Mp.next.le(p1, l, M.Turn.w(t), e))(f)(y)((a0, (bs, (ds, ({==}, (s, past))))))((means, (w, si))),
        c => k => v => pv => z => walk(p1, q, Of, t, d, more, rests, rests2, outs, 1n+l, w0, most, a0, ds, bs, c, k, v, Mp.next.sum(p1, l, M.Turn.w(t), e), n, s, pv, Inl{K.le.both(0n, l, K.le.of_zero(l))}, z))

# The dispatch
# ------------

def Laws(+t: N.Turn, +d: M.Disp, -Of: So.Rel()) -> Type:
  Ones(M.Turn.w(t), t, d, Of) & (M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))) & M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))) & So.Outs(Nat.sub(M.Disp.n(d), M.Turn.w(t)), Of)) & So.Deal.law(Of) & M.Close.law()

def first.on(w: Nat, h: Gc.Le(1n, w)) -> {First(w, 0n) == True{} : Bool}:
  match w h:
    case 0n h:
      K.ff({First(0n, 0n) == True{} : Bool}, h)
    case 1n+_ _:
      {==}

