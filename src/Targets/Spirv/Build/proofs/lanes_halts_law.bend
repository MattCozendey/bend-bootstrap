# The stop, from what is open of it
# =================================
#
# LEMMA law.of: Ln.Halts.at of ./lanes_lane_named.bend. The kinds MINE and STATE of the premises are those of handover/worker/round.txt. The count is no premise: LEMMA went, from Called.first of ./lanes_lane_call.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Machine/group.bend as G
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_main.bend as M
import ./lanes_inside_law.bend as I
import ./lanes_stay_kind.bend as Sk
import ./lanes_went.bend as We
import ./lanes_halts_went.bend as Hw
import ./lanes_boots.bend as Bo
import ./lanes_next_opens.bend as Nx
import ./lanes_turn_last.bend as Tl
import ./lanes_lane_named.bend as Ln
import ./lanes_halts_facts.bend as Fa
import ./lanes_after_quiet.bend as Aq
import ./lanes_close.bend as Cw
import ./lanes_sizes_on.bend as Sz

# What is given
# -------------

def Given(+h: L.Here, +z: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, +w: Me.St) -> Data:
  Gc.And(Lc.Bound(h), Gc.And(Ln.Called.vars(Lc.After.code(), h, z), Gc.And(Ln.Called.runs(h, z, w), Gc.And(Ln.Called.open(h, z, ds, b, i, w), Gc.And({Lc.Known.fn(L.Here.n(h), z) == True{} : Bool}, Gc.And({L.Is(G.Due(), L.Here.n(h), z) == True{} : Bool}, Lc.Called.first(h, b, C.St.bs(w))))))))

# the number of the first lane when it has stopped
def Zero() -> N.Far:
  N.Far.on{0n, False{}}

# the run of the rest of the pass, and the save
def Ran(+h: L.Here, +z: Me.St, +y: Me.St, +z2: Me.St) -> Data:
  Gc.And(Gc.And(Lc.Rest(h, z, y), I.Saves(h, y, z2)), Gc.And(Gc.And(L.Stopped(L.Here.n(h), y), Gc.And(L.Known(h, y), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), y))),
    Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), C.St.bs(z2)), Bo.Sizes(L.Here.bs(h), C.St.bs(z2)))))

# what the first lane says to the others: its place, at the collector
def Root(+g: N.Prog, +q: Ss.Fix, +e: U32, +b: S.All, +ds: S.Cells, +v: Mm.Buffers) -> Data:
  L.Root.stood.far(Some{Zero()}, g, q, e, b, ds, v)

# the other lanes, which did nothing in this pass
def Lanes(+t: N.Turn, +w0: Nat, +b: S.All, +ds: S.Cells, +v: Mm.Buffers, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(N.Others.now(t, 1n, b, S.Tasks.rest(N.All.tasks(b)), ds, v, p, k, c), Gc.And(N.Read.now(t, 1n, w0, N.All.tasks(b), v), Gc.And(N.Deal.now(t, 1n, w0, N.All.tasks(b), ds, v), N.Old.pieces(v, N.Turn.two(t), N.Other(L.Turn.r(t)), p, k, c, ds))))

def Links(+g: N.Prog, +r: U32, +e: U32, +wd: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), U32.inc(e)), N.Root.now(v, N.Prog.two(g))), Gc.And(N.Banks.now(v, N.Prog.two(g), r, 0n, wd), Gc.And(S.Yes(U32.is_lt(e, 4294967294)), S.Yes(U32.is_lt(U32.inc(e), N.Epoch.end())))))

def Asks(+t: N.Turn, +b: S.All, +v: Mm.Buffers) -> Data:
  Gc.And(L.Question.open(v, N.Turn.two(t)), Gc.And(N.Asks.fit(N.Turn.stuck(t), N.Turn.two(t), b, v), N.Loaded(t, v)))

# the program is at hand
def First.runs(b: S.All) -> Data:
  match b:
    case S.All{Con{S.Task{_, S.Hand.runs{_}, _, _}, _}, _, _}:
      Unit
    case _:
      Empty

# the words that the count reads are behind the stop as the pass without it leaves them
def Stays(+two: Nat, +b: S.All, +w: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(First.runs(b), Gc.And({We.Seen(two, b, w) == We.Seen(two, b, v) : S.All}, Hw.Alike(two, We.Seen(two, b, w), w, v)))

# The premises
# ------------

# MINE: the run, and the place of the first lane behind it
def Runs.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+d: M.Disp -> @+w0: Nat -> @+most: Nat -> @+a: S.All -> @+j: N.Far -> @+bs: Mm.Buffers -> @+z: Me.St -> @+ds: S.Cells -> @+b: S.All -> @+i: N.Far -> @+w: Me.St -> Given(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, ds, b, i, w) -> N.Means(N.Turn{g, q, s, r, e, wd}, b) -> N.Means(N.Turn{g, q, s, r, e, wd}, b) & Sigma<&2, &2, Me.St, y => Sigma<&2, &2, Me.St, z2 => Gc.And(Ran(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, y, z2), Gc.And(Root(g, q, e, b, ds, C.St.bs(z2)), Stays(N.Prog.two(g), b, C.St.bs(w), C.St.bs(z2))))>>

# MINE: the other lanes are as they were
def Lanes.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+d: M.Disp -> @+w0: Nat -> @+most: Nat -> @+a: S.All -> @+j: N.Far -> @+bs: Mm.Buffers -> @+z: Me.St -> @+ds: S.Cells -> @+b: S.All -> @+i: N.Far -> @+w: Me.St -> @+y: Me.St -> @+z2: Me.St -> Given(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, ds, b, i, w) -> Ran(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, y, z2) -> Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c => Lanes(N.Turn{g, q, s, r, e, wd}, w0, b, ds, C.St.bs(z2), p, k, c))))

# MINE
def Links.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+d: M.Disp -> @+w0: Nat -> @+most: Nat -> @+a: S.All -> @+j: N.Far -> @+bs: Mm.Buffers -> @+z: Me.St -> @+ds: S.Cells -> @+b: S.All -> @+i: N.Far -> @+w: Me.St -> @+y: Me.St -> @+z2: Me.St -> Given(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, ds, b, i, w) -> Ran(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, y, z2) -> Links(g, r, e, wd, C.St.bs(z2))

# STATE: no question of the mode asked is open (the wish 2 is of the mode none)
def Asks.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+d: M.Disp -> @+w0: Nat -> @+most: Nat -> @+a: S.All -> @+j: N.Far -> @+bs: Mm.Buffers -> @+z: Me.St -> @+ds: S.Cells -> @+b: S.All -> @+i: N.Far -> @+w: Me.St -> @+y: Me.St -> @+z2: Me.St -> Given(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, ds, b, i, w) -> Ran(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, y, z2) -> Asks(N.Turn{g, q, s, r, e, wd}, b, C.St.bs(z2))

# The join
# --------

def near(+most: Nat) -> We.Near(most, Zero()):
  %Equal.sym(Nat, Nat.sub(most, 0n), most, Cw.sub.zero(most)) : Gc.Le(1n+Nat.add(most, _), We.Top(most))
  K.le.both(Nat.add(most, most), Nat.add(most, Nat.add(most, most)), K.le.mono(most, most, Nat.add(most, most), K.le.add(most, most)))

def off(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +b: S.All, +ds: S.Cells, +v: Mm.Buffers, +p: U32, +k: U32, +c: U32, ro: Root(g, q, e, b, ds, v), la: Lanes(N.Turn{g, q, s, r, e, wd}, w0, b, ds, v, p, k, c), li: Links(g, r, e, wd, v)) -> Lc.Off.with(Some{Zero()}, N.Turn{g, q, s, r, e, wd}, 0n, w0, b, v, ds):
  (ot, (re, (de, ol))) = la
  (p, (k, (c, (ot, ((re, (de, ol)), (ro, li))))))

def wide(+i: N.Far, +t: N.Turn, +w0: Nat, +b: S.All, +u: Mm.Buffers, h: L.Open.far(Some{i}, t, 0n, w0, b, u)) -> Gc.Le(w0, N.Lanes.most()):
  (_, (_, (x, _))) = h
  x

def open.w0(+h: L.Here, +z: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, +w: Me.St, o: Ln.Called.open(h, z, ds, b, i, w)) -> L.Open.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), b, C.St.bs(w)):
  ((x, _), _) = o
  x

def open.of(+h: L.Here, +z: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, +w: Me.St, x: Given(h, z, ds, b, i, w)) -> Ln.Called.open(h, z, ds, b, i, w):
  (_, (_, (_, (o, _)))) = x
  o

def over(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +bs: Mm.Buffers, +z: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, +w: Me.St, +y: Me.St, +z2: Me.St, +x: Given(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, ds, b, i, w), ra: Ran(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, y, z2), +ro: Root(g, q, e, b, ds, C.St.bs(z2)), la: Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c => Lanes(N.Turn{g, q, s, r, e, wd}, w0, b, ds, C.St.bs(z2), p, k, c)))), li: Links(g, r, e, wd, C.St.bs(z2)), as: Asks(N.Turn{g, q, s, r, e, wd}, b, C.St.bs(z2)), we: I.Went(True{}, L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, b, Zero(), C.St.bs(z2))) -> Ln.Over(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, ds, w, y, z2, b, Zero()):
  ((_, sa), ((st, (kn, ly)), (ft, sz))) = ra
  (+p, (+k, (+c, la))) = la
  (qu, (fi, lo)) = as
  +o = {open.of(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, ds, b, i, w, x) : Ln.Called.open(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, ds, b, i, w)}
  +of = {off(g, q, s, r, e, wd, w0, b, ds, C.St.bs(z2), p, k, c, ro, la, li) : Lc.Off.with(Some{Zero()}, N.Turn{g, q, s, r, e, wd}, 0n, w0, b, C.St.bs(z2), ds)}
  (Some{ds}, ((Inr{of}, Aq.self(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, ds, b, i, w, C.St.bs(w), o)), (st, ((kn, ly), (sa, ((((Inr{Inl{(ds, of)}}, (qu, fi)), (Unit{}, (wide(i, N.Turn{g, q, s, r, e, wd}, w0, b, C.St.bs(w), open.w0(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, ds, b, i, w, o)), lo)))), (ft, (sz, ((near(most), {==}), we)))))))))

# LEMMA. The number of the dispatches falls also when this turn ends in a stop
def at.hand(b: S.All, -X: Data, f: First.runs(b), h: We.When.runs(b, X)) -> X:
  match b f h:
    case S.All{Con{S.Task{_, S.Hand.runs{_}, _, _}, _}, _, _} _ h:
      h
    case S.All{Con{S.Task{_, S.Hand.parks{}, _, _}, _}, _, _} f _:
      Empty.absurd(X, f)
    case S.All{Con{S.Task{_, S.Hand.leaves{_}, _, _}, _}, _, _} f _:
      Empty.absurd(X, f)
    case S.All{Con{S.Task{_, S.Hand.left{}, _, _}, _}, _, _} f _:
      Empty.absurd(X, f)
    case S.All{Nil{}, _, _} f _:
      Empty.absurd(X, f)

def first.of(+h: L.Here, +z: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, +w: Me.St, x: Given(h, z, ds, b, i, w)) -> Lc.Called.first(h, b, C.St.bs(w)):
  (_, (_, (_, (_, (_, (_, f)))))) = x
  f

def went(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +bs: Mm.Buffers, +b: S.All, +w: Mm.Buffers, +v: Mm.Buffers, f: Lc.Called.first(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, b, w), t: Stays(N.Prog.two(g), b, w, v)) -> I.Went(True{}, L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, b, Zero(), v):
  (fr, (+e1, al)) = t
  %e1 : We.Went(N.Turn{g, q, s, r, e, wd}, 0n, We.Seen(N.Prog.two(g), a, N.Now(0n, N.Prog.two(g), bs)), We.Left(most, j), N.Now(0n, N.Prog.two(g), bs), _, We.Left(most, Zero()), v)
  Hw.stop(g, q, s, r, e, wd, We.Seen(N.Prog.two(g), a, N.Now(0n, N.Prog.two(g), bs)), We.Left(most, j), N.Now(0n, N.Prog.two(g), bs), We.Seen(N.Prog.two(g), b, w), w, We.Left(most, Zero()), v, al,
    at.hand(b, We.Goes(N.Turn{g, q, s, r, e, wd}, We.Seen(N.Prog.two(g), a, N.Now(0n, N.Prog.two(g), bs)), We.Left(most, j), N.Now(0n, N.Prog.two(g), bs), We.Seen(N.Prog.two(g), b, w), w), fr, f))

def rest(+h: L.Here, +z: Me.St, +y: Me.St, +z2: Me.St, x: Ran(h, z, y, z2)) -> Lc.Rest(h, z, y):
  ((a, _), _) = x
  a

def goal(lanes: Lanes.law(), links: Links.law(), asks: Asks.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +bs: Mm.Buffers, +z: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, +w: Me.St, +x: Given(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, ds, b, i, w), ru: N.Means(N.Turn{g, q, s, r, e, wd}, b) & Sigma<&2, &2, Me.St, y => Sigma<&2, &2, Me.St, z2 => Gc.And(Ran(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, y, z2), Gc.And(Root(g, q, e, b, ds, C.St.bs(z2)), Stays(N.Prog.two(g), b, C.St.bs(w), C.St.bs(z2))))>>) -> Ln.Over.at(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, ds, w):
  (me2, (+y, (+z2, (+ra, (+ro, ss))))) = ru
  (y, (z2, (b, (Zero(), (me2, ((rest(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, y, z2, ra)), over(g, q, s, r, e, wd, d, w0, most, a, j, bs, z, ds, b, i, w, y, z2, x, ra, ro, lanes(g)(q)(s)(r)(e)(wd)(d)(w0)(most)(a)(j)(bs)(z)(ds)(b)(i)(w)(y)(z2)(x)(ra), links(g)(q)(s)(r)(e)(wd)(d)(w0)(most)(a)(j)(bs)(z)(ds)(b)(i)(w)(y)(z2)(x)(ra), asks(g)(q)(s)(r)(e)(wd)(d)(w0)(most)(a)(j)(bs)(z)(ds)(b)(i)(w)(y)(z2)(x)(ra), went(g, q, s, r, e, wd, d, w0, most, a, j, bs, b, C.St.bs(w), C.St.bs(z2), first.of(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, ds, b, i, w, x), ss))))))))

def split(runs: Runs.law(), lanes: Lanes.law(), links: Links.law(), asks: Asks.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +bs: Mm.Buffers, +z: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, +w: Me.St, +x: Given(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, ds, b, i, w), me: N.Means(N.Turn{g, q, s, r, e, wd}, b)) -> Ln.Over.at(L.Here{N.Turn{g, q, s, r, e, wd}, d, 0n, w0, most, a, j, bs}, z, ds, w):
  goal(lanes, links, asks, g, q, s, r, e, wd, d, w0, most, a, j, bs, z, ds, b, i, w, x, runs(g)(q)(s)(r)(e)(wd)(d)(w0)(most)(a)(j)(bs)(z)(ds)(b)(i)(w)(x)(me))

def kn.len(+h: L.Here, +z: Me.St, x: L.Known(h, z)) -> Tl.Long(z):
  (_, (_, (_, (_, e)))) = x
  Equal.trans(Nat, List.length(&2, U32, C.St.vs(z)), List.length(&2, U32, M.Vars(L.Here.d(h))), Nat.add(U32.to_nat(G.Vars()), 2n), e, Sz.vars.long(L.Here.d(h)))

def zero(+h: L.Here, +z: Me.St, h1: Ln.Called.vars(Lc.After.code(), h, z), +due: {L.Is(G.Due(), L.Here.n(h), z) == True{} : Bool}) -> {L.Here.l(h) == 0n : Nat}:
  ((((+kn, _), (wa, _)), _), _) = h1
  Fa.first(L.Here.l(h), L.Here.two(h), L.Here.n(h), z, kn.len(h, z, kn), due, wa)

# LEMMA
def at(runs: Runs.law(), lanes: Lanes.law(), links: Links.law(), asks: Asks.law(), +h: L.Here, +z: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, +w: Me.St, +l0: {L.Here.l(h) == 0n : Nat}, x: Given(h, z, ds, b, i, w), me: N.Means(L.Here.t(h), b)) -> Ln.Over.at(h, z, ds, w):
  match h l0 x me:
    case L.Here{N.Turn{+g, +q, +s, +r, +e, +wd}, +d, +l, +w0, +most, +a, +j, +bs} +l0 x me:
      %Equal.sym(Nat, l, 0n, l0) : Ln.Over.at(L.Here{N.Turn{g, q, s, r, e, wd}, d, _, w0, most, a, j, bs}, z, ds, w)
      split(runs, lanes, links, asks, g, q, s, r, e, wd, d, w0, most, a, j, bs, z, ds, b, i, w, (%l0 : Given(L.Here{N.Turn{g, q, s, r, e, wd}, d, _, w0, most, a, j, bs}, z, ds, b, i, w); x), me)

def all(runs: Runs.law(), lanes: Lanes.law(), links: Links.law(), asks: Asks.law(), +h: L.Here, +z: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, +w: Me.St, +bd: Lc.Bound(h), ca: Ln.Called.at(Lc.After.code(), h, z, ds, b, i, w), +kn: {Lc.Known.fn(L.Here.n(h), z) == True{} : Bool}, +due: {L.Is(G.Due(), L.Here.n(h), z) == True{} : Bool}) -> Ln.Over.at(h, z, ds, w):
  (me, ((_, fi), (+va, (+ru, +op)))) = ca
  at(runs, lanes, links, asks, h, z, ds, b, i, w, zero(h, z, va, due), (bd, (va, (ru, (op, (kn, (due, fi)))))), me)

def law.of(runs: Runs.law(), lanes: Lanes.law(), links: Links.law(), asks: Asks.law()) -> Ln.Halts.at():
  h => z => ds => b => i => w => bd => ca => kn => due => all(runs, lanes, links, asks, h, z, ds, b, i, w, bd, ca, kn, due)
