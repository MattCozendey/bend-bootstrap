# A turn with its cells named
# ===========================
#
# L.Turn.law of ./lanes_lane.bend says that there are cells before a turn and cells behind it, and not how the two belong together. For the touches of a lane (./lanes_stay_lane.bend) this is asked: what the lane shows, notes and gets in
# its turn was its own before. So the owner of a kind shows Kind.law, and no touches. LEMMA turn: then L.Turn.law holds.
#
#   With       the state for these cells. None: the state of a stop, which has no cells
#   Turned     how the cells behind the turn belong to those before (Cells.step and Gone.right of ./lanes_rest.bend)
#   Tasked     how the tasks do: the task of the lane goes on with entries that it had or that are new, or the lane took the task that waited for its value and was left (Adopt of ../../Machine/group.bend). Every other task was there before
#   Kind.law   PREMISE, one for each kind q

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ./lanes_state.bend as S
import ./lanes_all.bend as Tl
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_lane_call.bend as Lc
import ./lanes_next_call.bend as Nc
import ./lanes_next_opens.bend as Nx
import ./lanes_inside_law.bend as I

def Cells() -> Data:
  Maybe<&2, S.Cells>

def Tasks() -> Data:
  List<&2, S.Task>

def Prog(+h: L.Here) -> N.Prog:
  Nc.Prog.of(L.Here.t(h))

# The state for some cells
# ------------------------

# u: the buffers when the lane has saved its words
def With(+w: Cells(), +h: L.Here, +i: N.Far, +a: S.All, +u: Mm.Buffers) -> Data:
  L.With(w, h, i, a, u)

# From one to the next
# --------------------

# each place of ps is in one place of qs
def Places.in(ps: List<&2, Gc.Spot>, +qs: List<&2, Gc.Spot>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(S.In(qs, a, n), Places.in(rest, qs))

# The memory of the first lane may get a new end, but each place that it has behind the step is in one where it could write before it. No other lane gets more than its piece (Gone.right)
def Grows(+h: L.Here, +cs: S.Cells, +ds: S.Cells) -> Data:
  Gc.Alt({Nat.is_eq(L.Here.l(h), 0n) == False{} : Bool}, Places.in(Re.Own.spans(N.Cells.lanes(ds), 0n, N.Prog.layout(Prog(h))), Re.Own.all(N.Cells.lanes(cs), 0n, N.Prog.layout(Prog(h)))))

# one step. u: the buffers before
def Moved(+h: L.Here, +u: Mm.Buffers, +cs: S.Cells, +ds: S.Cells) -> Data:
  Hp.Ex(Re.Recs(), rs => Hp.Ex(List<&2, Gc.Spot>, gone => Gc.And(Re.Cells.step(N.Prog.layout(Prog(h)), L.Here.l(h), rs, gone, cs, ds), Gc.And(Re.Gone.right(L.Here.l(h), Prog(h), gone, cs, u), Grows(h, cs, ds)))))

# one step after the other, over the cells ms. Each is of a lane that has its space, so nothing is gone. The memory of the first lane can end later behind a step than before it, and then the next step writes where the lane had no room before the first one
def Steps(ms: List<&2, S.Cells>, +h: L.Here, +cs: S.Cells, +ds: S.Cells) -> Data:
  match ms:
    case Nil{}:
      Hp.Ex(Re.Recs(), rs => Gc.And(Re.Cells.step(N.Prog.layout(Prog(h)), L.Here.l(h), rs, Nil{}, cs, ds), Grows(h, cs, ds)))
    case Con{+m, rest}:
      Gc.And(Hp.Ex(Re.Recs(), rs => Gc.And(Re.Cells.step(N.Prog.layout(Prog(h)), L.Here.l(h), rs, Nil{}, cs, m), Grows(h, cs, m))), Steps(rest, h, m, ds))

# A turn that ends in a stop, or that the lane makes alone in a stop, has nothing to say
def Turned(w: Cells(), z: Cells(), +h: L.Here, +u: Mm.Buffers) -> Data:
  match w z:
    case Some{+cs} Some{+ds}:
      Gc.Alt(Moved(h, u, cs, ds), Hp.Ex(List<&2, S.Cells>, ms => Steps(ms, h, cs, ds)))
    case _ _:
      Unit

# LEMMA: one step is enough
def moved(+h: L.Here, +u: Mm.Buffers, +cs: S.Cells, +ds: S.Cells, k: Moved(h, u, cs, ds)) -> Turned(Some{cs}, Some{ds}, h, u):
  Inl{k}

def Has(ts: Tasks(), +t: S.Task) -> Data:
  match ts:
    case Nil{}:
      Empty
    case Con{+x, rest}:
      Gc.Alt({x == t : S.Task}, Has(rest, t))

# each task of ts is in the hand of the lane l, or it is one of us
def Others(ts: Tasks(), +l: Nat, +us: Tasks()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Gc.And(Gc.Alt({Tl.Task.hand(x) == S.Hand.runs{l} : S.Hand}, Has(us, x)), Others(rest, l, us))

# each of these offers is one of js, or its record is apart from the notes of the cells
def Old(ids: List<&2, Nat>, +js: List<&2, Nat>, +cs: S.Cells) -> Data:
  match ids:
    case Nil{}:
      Unit
    case Con{+id, rest}:
      Gc.And(Gc.Alt(S.Yes(S.Nats.has(js, id)), S.Yes(S.Spots.miss(N.Cells.notes(cs), Gc.Spot{id, S.Record.words()}))), Old(rest, js, cs))

# the lane had the task of own with the entries es, and now it has that of own2 with fs
def Same(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +own2: Maybe<&2, S.Own>, +fs: List<&2, S.Entry>, +cs: S.Cells) -> Data:
  Gc.And({own2 == own : Maybe<&2, S.Own>}, Old(S.Entries.ids(fs), S.Entries.ids(es), cs))

# nobody goes on with the task
def Is.left(h: S.Hand) -> Data:
  match h:
    case S.Hand.left{}:
      Unit
    case S.Hand.leaves{_}:
      Unit
    case _:
      Empty

# it took the task t that waited for the value of its offer, and that is left
def Took(own: Maybe<&2, S.Own>, t: S.Task, +own2: Maybe<&2, S.Own>, +fs: List<&2, S.Entry>) -> Data:
  match own t:
    case Some{S.Own{+id, +o, _}} S.Task{+own3, +k, S.Point.waits{+jd, +q, _, _}, +es}:
      Gc.And(Gc.And(Is.left(k), {jd == id : Nat}), Gc.And({q == o : S.Offer}, Gc.And({own2 == own3 : Maybe<&2, S.Own>}, {fs == es : List<&2, S.Entry>})))
    case _ _:
      Empty

def Tasked.on(+l: Nat, +cs: S.Cells, +ts: Tasks(), +us: Tasks()) -> Data:
  Hp.Ex(Maybe<&2, S.Own>, own => Hp.Ex(Ss.Call, c => Hp.Ex(List<&2, S.Entry>, es => Hp.Ex(Maybe<&2, S.Own>, own2 => Hp.Ex(Ss.Call, e => Hp.Ex(List<&2, S.Entry>, fs =>
    Gc.And(Gc.And(Has(ts, Nc.Runs(l, own, c, es)), Has(us, Nc.Runs(l, own2, e, fs))), Gc.And(Others(us, l, ts), Gc.Alt(Same(own, es, own2, fs, cs), Hp.Ex(S.Task, t => Gc.And(Has(ts, t), Took(own, t, own2, fs))))))))))))

# asked only of a lane that works on
def Tasked(w: Cells(), +l: Nat, +ts: Tasks(), +us: Tasks()) -> Data:
  match w:
    case Some{+cs}:
      Gc.Alt({us == ts : Tasks()}, Tasked.on(l, cs, ts, us))
    case None{}:
      Unit

# The law
# -------

def Ends(+h: L.Here, +w: Cells(), +a: S.All, +u: Me.St, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far) -> Data:
  Hp.Ex(Cells(), v => Gc.And(Gc.And(With(v, h, i, b, C.St.bs(z)), Turned(w, v, h, C.St.bs(u))), Gc.Alt(Gc.And(Gc.And(I.Works(h, y), I.New(False{}, h, y, z, b, i)), Gc.And(Tasked(w, L.Here.l(h), N.All.tasks(a), N.All.tasks(b)), L.Looks(v, h, i, b, y, C.St.bs(z)))), Gc.And(L.Stopped(L.Here.n(h), y), I.New(True{}, h, y, z, b, i)))))

# as L.Goes, with the cells. w: those before, a: what the lanes did, u: the buffers when the lane saves at x
def Goes(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +w: Cells()) -> Type:
  Sigma<&2, &1, Nat, j => Sigma<&2, &1, Me.St, y => Sigma<&2, &1, Me.St, z => Sigma<&2, &1, S.All, b => Sigma<&2, &1, N.Far, i => N.Means(L.Here.t(h), b) & Gc.And(L.Turns(1n+j, L.Here.n(h), x, y), Ends(h, w, a, u, y, z, b, i))>>>>>

# LAW, open, of each kind
def Kind.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+w: Cells() -> M.Right(L.Here.t(h)) -> N.Means(L.Here.t(h), a) -> I.Wide(h) -> L.Bounds(h) -> {L.Deed.of(L.Here.n(h), x) == q : L.Deed} -> I.Works(h, x) -> I.Saves(h, x, u) -> I.Old(h, a, i, C.St.bs(u)) ->
    With(w, h, i, a, C.St.bs(u)) -> L.Looks(w, h, i, a, x, C.St.bs(u)) -> Goes(h, x, u, a, w)

# It is the law of the lane
# -------------------------

# what the lane says at the state behind the pass, with its cells
def works(+h: L.Here, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far, +v: Cells(), me: N.Means(L.Here.t(h), b), +k: I.Works(h, y), n: I.New(False{}, h, y, z, b, i), +wi: With(v, h, i, b, C.St.bs(z)), +lk: L.Looks(v, h, i, b, y, C.St.bs(z))) -> L.Works(h, y):
  (+kn, (+sv, +r)) = n
  (k, (kn, (z, (sv, (b, (i, (me, (r, (v, (wi, lk))))))))))

def goal(+h: L.Here, +w: Cells(), +a: S.All, +u: Me.St, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far, me: N.Means(L.Here.t(h), b), e: Ends(h, w, a, u, y, z, b, i)) -> L.Goal(h, y):
  match e:
    case Tuple{+v, Tuple{Tuple{+wi, _}, Inl{Tuple{Tuple{+k, +n}, Tuple{_, +lk}}}}}:
      Inl{works(h, y, z, b, i, v, me, k, n, wi, lk)}
    case Tuple{_, Tuple{_, Inr{Tuple{+s, +n}}}}:
      Inr{(s, I.saved(True{}, h, y, z, b, i, me, n))}

def goes(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +w: Cells(), g: Goes(h, x, u, a, w)) -> L.Goes(h, x):
  (+j, (+y, (+z, (+b, (+i, (me, (+p, +e))))))) = g
  (j, (y, (p, goal(h, w, a, u, y, z, b, i, me, e))))

# the state has some cells
def With.any(+h: L.Here, +i: N.Far, +a: S.All, +u: Mm.Buffers) -> Data:
  Hp.Ex(Cells(), w => With(w, h, i, a, u))

def some.on(+h: L.Here, +i: N.Far, +a: S.All, +u: Mm.Buffers, k: Hp.Ex(S.Cells, cs => Lc.On.with(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), a, u, cs))) -> With.any(h, i, a, u):
  (+cs, +e) = k
  (Some{cs}, Inl{e})

def some.off(+h: L.Here, +i: N.Far, +a: S.All, +u: Mm.Buffers, k: Hp.Ex(S.Cells, cs => Lc.Off.with(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), a, u, cs))) -> With.any(h, i, a, u):
  (+cs, +e) = k
  (Some{cs}, Inr{e})

def cells.of(+h: L.Here, +i: N.Far, +a: S.All, +u: Mm.Buffers, o: L.Open.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), a, u)) -> With.any(h, i, a, u):
  match o:
    case Tuple{Tuple{Inl{+k}, _}, _}:
      some.on(h, i, a, u, Nx.on.cells(i, L.Here.t(h), L.Here.l(h), L.Here.w0(h), a, u, k))
    case Tuple{Tuple{Inr{Inl{+k}}, _}, _}:
      some.off(h, i, a, u, Nx.off.cells(i, L.Here.t(h), L.Here.l(h), L.Here.w0(h), a, u, k))
    case Tuple{Tuple{Inr{Inr{+k}}, _}, _}:
      (None{}, k)

def with(+q: L.Deed, rule: Kind.law(q), +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, right: M.Right(L.Here.t(h)), me: N.Means(L.Here.t(h), a), +le: I.Wide(h), +bd: L.Bounds(h), +d: {L.Deed.of(L.Here.n(h), x) == q : L.Deed}, +wk: I.Works(h, x), +su: I.Saves(h, x, u), +old: I.Old(h, a, i, C.St.bs(u)), c: Hp.Ex(Cells(), w => Gc.And(With(w, h, i, a, C.St.bs(u)), L.Looks(w, h, i, a, x, C.St.bs(u))))) -> L.Goes(h, x):
  (+w, (+k, +lk)) = c
  goes(h, x, u, a, w, rule(h)(x)(u)(a)(i)(w)(right)(me)(le)(bd)(d)(wk)(su)(old)(k)(lk))

def state(+q: L.Deed, rule: Kind.law(q), +h: L.Here, +x: Me.St, right: M.Right(L.Here.t(h)), +le: I.Wide(h), +bd: L.Bounds(h), +d: {L.Deed.of(L.Here.n(h), x) == q : L.Deed}, w: L.Works(h, x)) -> L.Goes(h, x):
  (+wk, k) = w
  (_, k1) = k
  (+u, k2) = k1
  (+su, k3) = k2
  (+a, k4) = k3
  (+i, k5) = k4
  (me, k6) = k5
  ((+o1, (+o2, (+o3, ((+o4, _), +o5)))), +c) = k6
  +old = {(o1, (o2, (o3, (o4, o5)))) : I.Old(h, a, i, C.St.bs(u))}
  with(q, rule, h, x, u, a, i, right, me, le, bd, d, wk, su, old, c)

# LEMMA
def turn(+q: L.Deed, rule: Kind.law(q)) -> L.Turn.law(q):
  +h => +x => right => +le => +bd => +d => w => state(q, rule, h, x, right, le, bd, d, w)
