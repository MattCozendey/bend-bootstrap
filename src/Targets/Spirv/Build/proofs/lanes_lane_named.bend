# The lane at the start of a call, with its cells named
# =====================================================
#
# ./lanes_lane_call.bend says what is behind a jump (Called) and what may come then (Halts.law, Wants.law, Shows.law). There the cells are hidden. Goes of ./lanes_stay_kind.bend asks how the cells behind a turn belong to those before it, so here the same
# is said with names: ds the cells, b the tasks, i the way of the lane, and w what the lane would save if nothing more came in this pass.
#
#   Called.at   Called, with the names
#   After.at    the end of the pass from there: Ends of ./lanes_stay_kind.bend, from the cells ds, the tasks b and the buffers of w
#   Halts.at, Wants.at, Shows.at   LAWS, open, as the three of ./lanes_lane_call.bend
#   halts, wants, shows            LEMMAS: the three of ./lanes_lane_call.bend follow from them

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/group.bend as G
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_boots.bend as Bo
import ./lanes_grown.bend as Gw
import ./lanes_inside_law.bend as I
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_main.bend as M
import ./lanes_next_opens.bend as Nx
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk
import ./lanes_went.bend as We

# The state
# ---------

# what the state says, when the lane is at the start of a call
def Opens.at(+i: N.Far, +t: N.Turn, +l: Nat, +w0: Nat, +ds: S.Cells, +b: S.All, +u: Mm.Buffers, +z: Me.St) -> Data:
  Gc.And(L.Open.far(Some{i}, t, l, w0, b, u), Gc.And(Nx.Open.with(i, t, l, w0, b, u, ds), Lc.Starts(Some{i}, t, l, b, ds, u, z)))

def Called.vars(+c: Sh.Code, +h: L.Here, +z: Me.St) -> Data:
  Gc.And(Gc.And(Lc.Lane.vars(h, z), L.Busy(h, z)), Gc.And(Lc.Looks.by(c, L.Here.n(h), z), Gc.And(Lc.Slot(L.Here.two(h), z), Lc.Few(z))))

# without more in this pass the lane goes on at y, and saves w there
def Called.runs(+h: L.Here, +z: Me.St, +w: Me.St) -> Data:
  Hp.Ex(Me.St, y => Gc.And({L.Does(Lc.Quiet.code(), L.Here.n(h), z) == Some{y} : Maybe<&2, Me.St>}, {L.Does(L.Save.code(), L.Here.n(h), y) == Some{w} : Maybe<&2, Me.St>}))

def Called.open(+h: L.Here, +z: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, +w: Me.St) -> Data:
  Gc.And(Opens.at(i, L.Here.t(h), L.Here.l(h), L.Here.w0(h), ds, b, C.St.bs(w), z), Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), C.St.bs(w)),
    Gc.And(Bo.Sizes(L.Here.bs(h), C.St.bs(w)), Gc.And(Gc.And(We.Near(L.Here.most(h), i), L.Walked(True{}, L.Here.l(h), i)), L.Went.now(True{}, L.Here.t(h), L.Here.l(h), We.Seen(L.Here.two(h), L.Here.a(h), L.Here.now(h)), We.Left(L.Here.most(h), L.Here.j(h)), L.Here.now(h), We.Seen(L.Here.two(h), b, C.St.bs(w)), We.Left(L.Here.most(h), i), C.St.bs(w))))))

def Called.grown(+h: L.Here, +b: S.All, +i: N.Far, +w: Me.St) -> Type:
  Gw.Grown(L.Here.t(h), L.Here.l(h), We.Seen(L.Here.two(h), L.Here.a(h), L.Here.now(h)), We.Left(L.Here.most(h), L.Here.j(h)), L.Here.now(h), b, We.Left(L.Here.most(h), i), C.St.bs(w))

# THE STATE BEHIND THE OPERATION. c: what comes in this pass
def Called.at(+c: Sh.Code, +h: L.Here, +z: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, +w: Me.St) -> Type:
  N.Means(L.Here.t(h), b) & Lc.Called.moved(h, b, i, C.St.bs(w)) & Gc.And(Called.vars(c, h, z), Gc.And(Called.runs(h, z, w), Called.open(h, z, ds, b, i, w)))

# What may come
# -------------

# the pass ends at y, and the lane works on or is done
def After.at(+h: L.Here, +z: Me.St, +ds: S.Cells, +b: S.All, +w: Me.St) -> Type:
  Sigma<&2, &1, Me.St, y => Sigma<&2, &1, Me.St, z2 => Sigma<&2, &1, S.All, b2 => Sigma<&2, &1, N.Far, i2 => N.Means(L.Here.t(h), b2) & Gc.And(Lc.Rest(h, z, y), Sk.Ends(h, Some{ds}, b, w, y, z2, b2, i2))>>>>

# the lane is done with this dispatch
def Over(+h: L.Here, +ds: S.Cells, +w: Me.St, +y: Me.St, +z2: Me.St, +b2: S.All, +i2: N.Far) -> Data:
  Hp.Ex(Sk.Cells(), v => Gc.And(Gc.And(Sk.With(v, h, i2, b2, C.St.bs(z2)), Sk.Turned(Some{ds}, v, h, C.St.bs(w))), Gc.And(L.Stopped(L.Here.n(h), y), I.New(True{}, h, y, z2, b2, i2))))

def Over.at(+h: L.Here, +z: Me.St, +ds: S.Cells, +w: Me.St) -> Type:
  Sigma<&2, &1, Me.St, y => Sigma<&2, &1, Me.St, z2 => Sigma<&2, &1, S.All, b2 => Sigma<&2, &1, N.Far, i2 => N.Means(L.Here.t(h), b2) & Gc.And(Lc.Rest(h, z, y), Over(h, ds, w, y, z2, b2, i2))>>>>

# LAW, open: the first lane stops the others, and is done with this dispatch
def Halts.at() -> Type:
  @+h: L.Here -> @+z: Me.St -> @+ds: S.Cells -> @+b: S.All -> @+i: N.Far -> @+w: Me.St -> Lc.Bound(h) -> Called.at(Lc.After.code(), h, z, ds, b, i, w) -> {Lc.Known.fn(L.Here.n(h), z) == True{} : Bool} -> {L.Is(G.Due(), L.Here.n(h), z) == True{} : Bool} -> Over.at(h, z, ds, w)

# LAW, open: the first lane gets ready to make the pieces, or asks for the memory for them
def Wants.at() -> Type:
  @+h: L.Here -> @+z: Me.St -> @+ds: S.Cells -> @+b: S.All -> @+i: N.Far -> @+w: Me.St -> Lc.Bound(h) -> Called.at(Lc.After.code(), h, z, ds, b, i, w) -> {Lc.Known.fn(L.Here.n(h), z) == True{} : Bool} -> {L.Is(G.Due(), L.Here.n(h), z) == False{} : Bool} ->
    {L.Is(G.Soon(), L.Here.n(h), z) && L.Is(G.Bare(), L.Here.n(h), z) == True{} : Bool} -> After.at(h, z, ds, b, w)

# LAW, open: the lane shows its cells and offers its calls, or has no room for this
def Shows.at() -> Type:
  @+h: L.Here -> @+z: Me.St -> @+ds: S.Cells -> @+b: S.All -> @+i: N.Far -> @+w: Me.St -> Lc.Bound(h) -> Called.at(Lc.After.code(), h, z, ds, b, i, w) -> M.Knows(L.Here.t(h)) -> {Lc.Known.fn(L.Here.n(h), z) == True{} : Bool} -> {L.Is(G.Due(), L.Here.n(h), z) == False{} : Bool} -> {L.Is(G.Soon(), L.Here.n(h), z) == True{} : Bool} ->
    {L.Is(G.Bare(), L.Here.n(h), z) == False{} : Bool} -> After.at(h, z, ds, b, w)

# The old laws
# ------------

# Called, with any names
def Named(+c: Sh.Code, +h: L.Here, +z: Me.St) -> Type:
  Sigma<&2, &1, S.Cells, ds => Sigma<&2, &1, S.All, b => Sigma<&2, &1, N.Far, i => Sigma<&2, &1, Me.St, w => Called.at(c, h, z, ds, b, i, w)>>>>

def named.cells(+c: Sh.Code, +h: L.Here, +z: Me.St, +b: S.All, +i: N.Far, +w: Me.St, me: N.Means(L.Here.t(h), b), gr: Lc.Called.moved(h, b, i, C.St.bs(w)), +v: Called.vars(c, h, z), +r: Called.runs(h, z, w), +op: L.Open.far(Some{i}, L.Here.t(h), L.Here.l(h), L.Here.w0(h), b, C.St.bs(w)),
  k: Hp.Ex(S.Cells, cs => Gc.And(Nx.Open.with(i, L.Here.t(h), L.Here.l(h), L.Here.w0(h), b, C.St.bs(w), cs), Lc.Starts(Some{i}, L.Here.t(h), L.Here.l(h), b, cs, C.St.bs(w), z))),
  +m: Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), C.St.bs(w)), Gc.And(Bo.Sizes(L.Here.bs(h), C.St.bs(w)), Gc.And(Gc.And(We.Near(L.Here.most(h), i), L.Walked(True{}, L.Here.l(h), i)), L.Went.now(True{}, L.Here.t(h), L.Here.l(h), We.Seen(L.Here.two(h), L.Here.a(h), L.Here.now(h)), We.Left(L.Here.most(h), L.Here.j(h)), L.Here.now(h), We.Seen(L.Here.two(h), b, C.St.bs(w)), We.Left(L.Here.most(h), i), C.St.bs(w)))))) -> Named(c, h, z):
  (+ds, +o) = k
  (ds, (b, (i, (w, (me, (gr, (v, (r, ((op, o), m)))))))))

# LEMMA
def named(+c: Sh.Code, +h: L.Here, +z: Me.St, q: Lc.Called.by(c, h, z)) -> Named(c, h, z):
  (+v, (+y, (+ry, (+w, (+rw, (+b, (+i, (me, (gr, ((+op, k), +m)))))))))) = q
  named.cells(c, h, z, b, i, w, me, gr, v, (y, (ry, rw)), op, k, m)

def goal(+h: L.Here, +z: Me.St, +ds: S.Cells, +b: S.All, +w: Me.St, g: After.at(h, z, ds, b, w)) -> Sigma<&2, &1, Me.St, y => Lc.Rest(h, z, y) & L.Goal(h, y)>:
  (+y, (+z2, (+b2, (+i2, (me, (+r, +e)))))) = g
  (y, (r, Sk.goal(h, Some{ds}, b, w, y, z2, b2, i2, me, e)))

def over.of(+h: L.Here, +ds: S.Cells, +w: Me.St, +y: Me.St, +z2: Me.St, +b2: S.All, +i2: N.Far, me: N.Means(L.Here.t(h), b2), o: Over(h, ds, w, y, z2, b2, i2)) -> L.Over(h, y):
  match o:
    case Tuple{_, Tuple{_, Tuple{+s, +n}}}:
      (s, I.saved(True{}, h, y, z2, b2, i2, me, n))

def over(+h: L.Here, +z: Me.St, +ds: S.Cells, +w: Me.St, g: Over.at(h, z, ds, w)) -> Sigma<&2, &1, Me.St, y => Lc.Rest(h, z, y) & L.Over(h, y)>:
  (+y, (+z2, (+b2, (+i2, (me, (+r, +e)))))) = g
  (y, (r, over.of(h, ds, w, y, z2, b2, i2, me, e)))

def halts.of(rule: Halts.at(), +h: L.Here, +z: Me.St, +bd: Lc.Bound(h), +on: {Lc.Known.fn(L.Here.n(h), z) == True{} : Bool}, +due: {L.Is(G.Due(), L.Here.n(h), z) == True{} : Bool}, q: Named(Lc.After.code(), h, z)) -> Sigma<&2, &1, Me.St, y => Lc.Rest(h, z, y) & L.Over(h, y)>:
  (+ds, (+b, (+i, (+w, k)))) = q
  over(h, z, ds, w, rule(h)(z)(ds)(b)(i)(w)(bd)(k)(on)(due))

# LEMMA
def halts(rule: Halts.at()) -> Lc.Halts.law():
  +h => +z => +bd => q => +on => +due => halts.of(rule, h, z, bd, on, due, named(Lc.After.code(), h, z, q))

def wants.of(rule: Wants.at(), +h: L.Here, +z: Me.St, +bd: Lc.Bound(h), +on: {Lc.Known.fn(L.Here.n(h), z) == True{} : Bool}, +due: {L.Is(G.Due(), L.Here.n(h), z) == False{} : Bool}, +so: {L.Is(G.Soon(), L.Here.n(h), z) && L.Is(G.Bare(), L.Here.n(h), z) == True{} : Bool}, q: Named(Lc.After.code(), h, z)) ->
  Sigma<&2, &1, Me.St, y => Lc.Rest(h, z, y) & L.Goal(h, y)>:
  (+ds, (+b, (+i, (+w, k)))) = q
  goal(h, z, ds, b, w, rule(h)(z)(ds)(b)(i)(w)(bd)(k)(on)(due)(so))

# LEMMA
def wants(rule: Wants.at()) -> Lc.Wants.law():
  +h => +z => +bd => q => +on => +due => +so => wants.of(rule, h, z, bd, on, due, so, named(Lc.After.code(), h, z, q))

def shows.of(rule: Shows.at(), +h: L.Here, +z: Me.St, +bd: Lc.Bound(h), kn: M.Knows(L.Here.t(h)), +on: {Lc.Known.fn(L.Here.n(h), z) == True{} : Bool}, +due: {L.Is(G.Due(), L.Here.n(h), z) == False{} : Bool}, +so: {L.Is(G.Soon(), L.Here.n(h), z) == True{} : Bool}, +ba: {L.Is(G.Bare(), L.Here.n(h), z) == False{} : Bool}, q: Named(Lc.After.code(), h, z)) ->
  Sigma<&2, &1, Me.St, y => Lc.Rest(h, z, y) & L.Goal(h, y)>:
  (+ds, (+b, (+i, (+w, k)))) = q
  goal(h, z, ds, b, w, rule(h)(z)(ds)(b)(i)(w)(bd)(k)(kn)(on)(due)(so)(ba))

# LEMMA
def shows(rule: Shows.at()) -> Lc.Shows.law():
  +h => +z => +bd => q => kn => +on => +due => +so => +ba => shows.of(rule, h, z, bd, kn, on, due, so, ba, named(Lc.After.code(), h, z, q))
