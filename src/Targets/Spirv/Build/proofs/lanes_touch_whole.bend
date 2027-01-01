# Each touch of a lane, as a whole
# ================================
#
# The round (handover/worker/round.txt): Turn.touch, Back.touch, Resume.touch, Decide.touch and End.touch of ./lanes_stay_mine.bend, each from named premises. The texts that they need and that the state does not say yet stand here as defs, so that they are well
# said: handover/gaps/TOUCH.txt tells why.
#
#   Near      GAP 1, a clause for Ki.Kind.law and the ways: what the lane may come to was shown before the first lane, or by itself
#   Last      GAP 2, a premise for End.touch: the pass that came to this end
#   Gone.sole GAP 3, a clause of the state: no two lanes leave the same offer
#   *.parts   PREMISES, mine: what one pass touches in the memory (buffer 1), and in the others

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as Cd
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
import ./lanes_boots.bend as Bo
import ./lanes_went.bend as We
import ./lanes_sees.bend as Se
import ./lanes_pieces.bend as P
import ../../Machine/group.bend as G
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/impl.bend as Ma
import ./lanes_stay_kind.bend as Ki
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_still_state.bend as As
import ./lanes_end_law.bend as El
import ./lanes_null_tells.bend as Nl
import ./lanes_null_land.bend as La
import ./lanes_stay_ways.bend as Wy
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/together_same.bend as Sa
import ../../Machine/proofs/together_seq.bend as Sq
import ./lanes_stay_one.bend as So
import ./lanes_null_chain.bend as Ch
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_means_two.bend as Mt
import ./lanes_lane_proof.bend as Lj
import ./lanes_stay_lane.bend as Sl
import ./lanes_null_agree.bend as Ag
import ./lanes_stay_mine.bend as Mi
import ./lanes_stay_places.bend as Pl
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ./lanes_stay_deal.bend as De

# THE TEXTS THAT ARE ASKED (handover/gaps/TOUCH.txt)
# --------------------------------------------------

def Spots() -> Data:
  List<&2, Gc.Spot>

def Cells() -> Data:
  Maybe<&2, S.Cells>

def Nats() -> Data:
  List<&2, Nat>

# GAP 1: the cells c, where only the places ps are shown
def Only(+ps: Spots(), c: S.Cells) -> S.Cells:
  match c:
    case S.Cells{m, _, notes, ss}:
      S.Cells{m, ps, notes, ss}

# another lane than l has the task. The first lane may have parked its place in this dispatch, and only that lane comes to it
def Away(+l: Nat, t: S.Task) -> Data:
  match t:
    case S.Task{_, S.Hand.runs{+k}, _, _}:
      {Nat.is_eq(k, l) == False{} : Bool}
    case S.Task{_, S.Hand.leaves{+k}, _, _}:
      {Nat.is_eq(k, l) == False{} : Bool}
    case S.Task{_, S.Hand.parks{}, _, _}:
      Unit
    case _:
      Empty

# what the lane l may come to, its own task and those that are left, lies in the places ps, and not only in what is shown now
def Near.tasks(ts: List<&2, S.Task>, +ps: Spots(), +t: N.Turn, +l: Nat, +said: Nats(), +cs: S.Cells, +u: Mm.Buffers) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Gc.And(Gc.Alt(Away(l, x), N.Task.now.far(None{}, t, l, said, Only(ps, cs), u, x)), Near.tasks(rest, ps, t, l, said, cs, u))

# the same for a value, but when the bank that this dispatch reads does not say it yet
def Near.said(+ps: Spots(), t: N.Turn, cs: S.Cells, +u: Mm.Buffers, x: S.Said) -> Data:
  match t cs x:
    case N.Turn{_, _, _, +r, _, _} S.Cells{+m, _, _, _} S.Said{+id, _, +y}:
      Gc.Alt(Hp.Ex(U32, q => Gc.And(S.Note.is(u, id, U32.add(2, N.Other(r)), q), {U32.is_eq(q, 2) == False{} : Bool})), S.Holds.shown(m, ps, Rl.Tree.of(y), Nat.add(2n, id)))

def Near.saids(ss: List<&2, S.Said>, +ps: Spots(), +t: N.Turn, +cs: S.Cells, +u: Mm.Buffers) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{+x, rest}:
      Gc.And(Near.said(ps, t, cs, u, x), Near.saids(rest, ps, t, cs, u))

# no lane is before the first one, and in a stop only the first one works
def Near(l: Nat, c: Cells(), +ps: Spots(), +t: N.Turn, +a: S.All, +u: Mm.Buffers) -> Data:
  match l c:
    case 1n+k Some{+cs}:
      Gc.And(Near.tasks(N.All.tasks(a), ps, t, 1n+k, S.Said.ids(N.All.said(a)), cs, u), Near.saids(N.All.said(a), ps, t, cs, u))
    case _ _:
      Unit

# ps: what the lane knew at the cells w. qs: what it knows at the cells v: this, and what it has shown since
def Shown.more(w: Cells(), v: Cells(), +ps: Spots(), +qs: Spots()) -> Data:
  match w v:
    case Some{+cs} Some{+ds}:
      Hp.Ex(Spots(), js => Gc.And({Se.Cells.shown(ds) == List.append(&2, Gc.Spot, js, Se.Cells.shown(cs)) : Spots()}, {qs == List.append(&2, Gc.Spot, js, ps) : Spots()}))
    case _ _:
      {qs == ps : Spots()}

# the new last clause of Ki.Ends and Wy.Went.ends, which get ps
def Nearer(+h: L.Here, +w: Cells(), +v: Cells(), +ps: Spots(), +b: S.All, +z: Mm.Buffers) -> Data:
  Hp.Ex(Spots(), qs => Gc.And(Shown.more(w, v, ps, qs), Near(L.Here.l(h), v, qs, L.Here.t(h), b, z)))

def Ends(+h: L.Here, +w: Cells(), +ps: Spots(), +a: S.All, +u: Me.St, +y: Me.St, +z: Me.St, +b: S.All, +k: N.Far) -> Data:
  Hp.Ex(Cells(), v => Gc.And(Gc.And(Ki.With(v, h, k, b, Cd.St.bs(z)), Gc.And(Ki.Turned(w, v, h, Cd.St.bs(u)), Nearer(h, w, v, ps, b, Cd.St.bs(z)))),
    Gc.Alt(Gc.And(Gc.And(I.Works(h, y), I.New(False{}, h, y, z, b, k)), Ki.Tasked(w, L.Here.l(h), N.All.tasks(a), N.All.tasks(b))), Gc.And(L.Stopped(L.Here.n(h), y), I.New(True{}, h, y, z, b, k)))))

def Goes(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +w: Cells(), +ps: Spots()) -> Type:
  Sigma<&2, &1, Nat, j => Sigma<&2, &1, Me.St, y => Sigma<&2, &1, Me.St, z => Sigma<&2, &1, S.All, b => Sigma<&2, &1, N.Far, i => N.Means(L.Here.t(h), b) & Gc.And(L.Turns(1n+j, L.Here.n(h), x, y), Ends(h, w, ps, a, u, y, z, b, i))>>>>>

# Ki.Kind.law with this clause. Wy.Way.at and Wy.Back.at, Wy.Resume.at get it in the same way
def Kind.law(+q: L.Deed) -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+w: Cells() -> @+ps: Spots() -> M.Right(L.Here.t(h)) -> N.Means(L.Here.t(h), a) -> I.Wide(h) -> L.Bounds(h) -> {L.Deed.of(L.Here.n(h), x) == q : L.Deed} -> I.Works(h, x) -> I.Saves(h, x, u) -> I.Old(h, a, i, Cd.St.bs(u)) ->
    Ki.With(w, h, i, a, Cd.St.bs(u)) -> Near(L.Here.l(h), w, ps, L.Here.t(h), a, Cd.St.bs(u)) -> Goes(h, x, u, a, w, ps)

# what was shown before the first lane
def Root.shown(c0: Cells()) -> Spots():
  match c0:
    case Some{+cs}:
      Se.Cells.shown(cs)
    case None{}:
      Nil{}

# the lane has this clause at the cells c, when it began with w
def Sees(+c0: Cells(), +h: L.Here, +w: Cells(), +c: Cells(), +a: S.All, +u: Mm.Buffers) -> Data:
  Nearer(h, w, c, Root.shown(c0), a, u)

# GAP 2: how the lane came to its last state x. By the pass that decides, or by its last step
def Last(-Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +x: Me.St, +z: Me.St, +b: S.All, +k: N.Far) -> Data:
  Gc.Alt(Hp.Ex(Me.St, y => Hp.Ex(Me.St, u => Hp.Ex(Cells(), c => Gc.And(Ch.Began(h, w, y, u, c), Gc.And(L.Pass(L.Here.n(h), y, x), Wy.Ends(h, u, c, x, z, b, k)))))),
    Hp.Ex(Me.St, y => Hp.Ex(Me.St, u => Hp.Ex(Cells(), c => Hp.Ex(S.All, a => Hp.Ex(N.Far, i => Hp.Ex(Nat, j => Gc.And(Gc.And(Mi.Stand(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i), Sees(c0, h, w, c, a, Cd.St.bs(u))), Gc.And(Gc.Alt(Gc.And(I.Works(h, y), I.New(False{}, h, y, u, a, i)), Gc.Alt(Mi.At.back()(h)(y)(u)(a)(i), Mi.At.resume()(h)(y)(u)(a)(i))),
      Gc.And(L.Turns(1n+j, L.Here.n(h), y, x), Gc.Alt(Ki.Ends(h, c, a, u, x, z, b, k), Wy.Went.ends(h, c, a, u, x, z, b, k))))))))))))

# End.touch with it
def End.touch(-Of: So.Rel()) -> Type:
  @+e: Bool -> @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+x: Me.St -> @+u: Me.St -> @+c: Cells() -> @+a: S.All -> @+i: N.Far -> Mi.Stand(e, Of, h0, c0, ds, h, w, zs, u, c, a, i) ->
    Last(Of, h0, c0, ds, h, w, zs, x, u, a, i) -> L.Stopped(L.Here.n(h), x) -> I.New(True{}, h, x, u, a, i) -> Sl.Ending(h, x, zs)

# GAP 3: beside Sole of ./lanes_touch_record.bend
def Gone.sole(+bs: Mm.Buffers, +two: Nat, +e: U32) -> Data:
  {S.Nats.once(Pl.Ids(Pl.Gones(N.Lanes.most(), bs, two, e))) == True{} : Bool}

# The memory, and the rest
# ------------------------

# the touches of the memory, or the others
def Part(ts: T.Touches(), +m: Bool) -> T.Touches():
  match ts:
    case Nil{}:
      Nil{}
    case Con{T.Touch{+v, +b, +i}, rest}:
      +more = Part(rest, m)
      Bool.pick(T.Touches(), Bool.xor(m, U32.is_eq(b, 1)), more, Con{T.Touch{v, b, i}, more})

def Parts(+ts: T.Touches(), +zs: Zo.Zones()) -> Data:
  Gc.And(Zo.Inside(Part(ts, True{}), zs), Zo.Inside(Part(ts, False{}), zs))

def both.on(+zs: Zo.Zones(), +x: T.Touch, +rest: T.Touches(), h: Gc.And({Zo.Zones.have(zs, x) == True{} : Bool}, Gc.And(Zo.Inside(Part(rest, True{}), zs), Zo.Inside(Part(rest, False{}), zs))), k: Zo.Inside(Part(rest, True{}), zs) -> Zo.Inside(Part(rest, False{}), zs) -> Zo.Inside(rest, zs)) -> Zo.Inside(Con{x, rest}, zs):
  match h:
    case Tuple{x, Tuple{a, b}}:
      (x, k(a)(b))

def both.if(q: Bool, +x: T.Touch, +tm: T.Touches(), +tr: T.Touches(), +zs: Zo.Zones(), a: Zo.Inside(Bool.pick(T.Touches(), Bool.xor(True{}, q), tm, Con{x, tm}), zs), b: Zo.Inside(Bool.pick(T.Touches(), Bool.xor(False{}, q), tr, Con{x, tr}), zs)) ->
  Gc.And({Zo.Zones.have(zs, x) == True{} : Bool}, Gc.And(Zo.Inside(tm, zs), Zo.Inside(tr, zs))):
  match q a b:
    case True{} Tuple{x, a} b:
      (x, (a, b))
    case False{} a Tuple{x, b}:
      (x, (a, b))

def both(ts: T.Touches(), +zs: Zo.Zones(), a: Zo.Inside(Part(ts, True{}), zs), b: Zo.Inside(Part(ts, False{}), zs)) -> Zo.Inside(ts, zs):
  match ts:
    case Nil{}:
      Unit{}
    case Con{T.Touch{+v, +b1, +i}, +rest}:
      both.on(zs, T.Touch{v, b1, i}, rest, both.if(U32.is_eq(b1, 1), T.Touch{v, b1, i}, Part(rest, True{}), Part(rest, False{}), zs, a, b), a => b => both(rest, zs, a, b))

def parts(+ts: T.Touches(), +zs: Zo.Zones(), h: Parts(ts, zs)) -> Zo.Inside(ts, zs):
  match h:
    case Tuple{a, b}:
      both(ts, zs, a, b)

# The laws
# --------

# PREMISE, mine: the first pass
def First.parts(-Of: So.Rel(), -Knows: L.Here -> Me.St -> Me.St -> S.All -> N.Far -> Data) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+x: Me.St -> @+u: Me.St -> @+c: Cells() -> @+a: S.All -> @+i: N.Far -> Mi.Stand(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i) -> Sees(c0, h, w, c, a, Cd.St.bs(u)) -> Knows(h)(x)(u)(a)(i) ->
    @+z: Me.St -> L.Pass(L.Here.n(h), x, z) -> Parts(Tt.Of(L.Here.n(h), x), zs)

# PREMISE, mine: the passes of a walk behind it, which are no turns
def Walk.parts(-Of: So.Rel(), -Knows: L.Here -> Me.St -> Me.St -> S.All -> N.Far -> Data) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+x: Me.St -> @+u: Me.St -> @+c: Cells() -> @+a: S.All -> @+i: N.Far -> Mi.Stand(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i) -> Sees(c0, h, w, c, a, Cd.St.bs(u)) -> Knows(h)(x)(u)(a)(i) ->
    @+z: Me.St -> @+j: Nat -> @+y: Me.St -> L.Pass(L.Here.n(h), x, z) -> L.Between(j, L.Here.n(h), z, y) -> Sl.Within(j, L.Here.n(h), z, y, zs)

def within(j: Nat, +n: U32, +zs: Zo.Zones(), +x: Me.St, +y: Me.St, first: @+z: Me.St -> L.Pass(n, x, z) -> Parts(Tt.Of(n, x), zs), walk: @+z: Me.St -> @+j: Nat -> @+y: Me.St -> L.Pass(n, x, z) -> L.Between(j, n, z, y) -> Sl.Within(j, n, z, y, zs), h: L.Turns(1n+j, n, x, y)) -> Sl.Within(1n+j, n, x, y, zs):
  match h:
    case Tuple{+z, Tuple{+p, +r}}:
      (z, ((parts(Tt.Of(n, x), zs, first(z)(p)), p), walk(z)(j)(y)(p)(r)))

# Back.touch and Resume.touch, with GAP 1. Knows: Mi.At.back() or Mi.At.resume()
def Passes.touch(-Of: So.Rel(), -Knows: L.Here -> Me.St -> Me.St -> S.All -> N.Far -> Data) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+x: Me.St -> @+u: Me.St -> @+c: Cells() -> @+a: S.All -> @+i: N.Far -> Mi.Stand(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i) -> Sees(c0, h, w, c, a, Cd.St.bs(u)) -> Knows(h)(x)(u)(a)(i) ->
    @+j: Nat -> @+y: Me.St -> @+z: Me.St -> @+b: S.All -> @+k: N.Far -> L.Turns(1n+j, L.Here.n(h), x, y) -> Wy.Went.ends(h, c, a, u, y, z, b, k) -> Sl.Within(1n+j, L.Here.n(h), x, y, zs)

# LAW
def passes.touch(-Of: So.Rel(), -Knows: L.Here -> Me.St -> Me.St -> S.All -> N.Far -> Data, first: First.parts(Of, Knows), walk: Walk.parts(Of, Knows)) -> Passes.touch(Of, Knows):
  +h0 => +c0 => +ds => +h => +w => +zs => +x => +u => +c => +a => +i => +st => +se => +kn => +j => +y => +z => +b => +k => ts => en =>
    within(j, L.Here.n(h), zs, x, y, first(h0)(c0)(ds)(h)(w)(zs)(x)(u)(c)(a)(i)(st)(se)(kn), walk(h0)(c0)(ds)(h)(w)(zs)(x)(u)(c)(a)(i)(st)(se)(kn), ts)

# Turn.touch, with GAP 1
def Turn.touch(-Of: So.Rel(), +q: L.Deed) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+x: Me.St -> @+u: Me.St -> @+c: Cells() -> @+a: S.All -> @+i: N.Far -> M.Right(L.Here.t(h)) -> N.Means(L.Here.t(h), a) -> Mi.Stand(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i) -> Sees(c0, h, w, c, a, Cd.St.bs(u)) -> Mi.At.turn(q, h, x, u, a, i) ->
    @+j: Nat -> @+y: Me.St -> @+z: Me.St -> @+b: S.All -> @+k: N.Far -> L.Turns(1n+j, L.Here.n(h), x, y) -> Ki.Ends(h, c, a, u, y, z, b, k) -> Sl.Within(1n+j, L.Here.n(h), x, y, zs)

# PREMISE, mine: the turn. The program is right
def Turn.parts(-Of: So.Rel(), +q: L.Deed) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+x: Me.St -> @+u: Me.St -> @+c: Cells() -> @+a: S.All -> @+i: N.Far -> M.Right(L.Here.t(h)) -> N.Means(L.Here.t(h), a) -> Mi.Stand(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i) -> Sees(c0, h, w, c, a, Cd.St.bs(u)) -> Mi.At.turn(q, h, x, u, a, i) ->
    @+z: Me.St -> L.Pass(L.Here.n(h), x, z) -> Parts(Tt.Of(L.Here.n(h), x), zs)

def At(+q: L.Deed) -> L.Here -> Me.St -> Me.St -> S.All -> N.Far -> Data:
  +h => +x => +u => +a => +i => Mi.At.turn(q, h, x, u, a, i)

# LAW
def turn.touch(-Of: So.Rel(), +q: L.Deed, first: Turn.parts(Of, q), walk: Walk.parts(Of, At(q))) -> Turn.touch(Of, q):
  +h0 => +c0 => +ds => +h => +w => +zs => +x => +u => +c => +a => +i => right => means => +st => +se => +kn => +j => +y => +z => +b => +k => ts => en =>
    within(j, L.Here.n(h), zs, x, y, first(h0)(c0)(ds)(h)(w)(zs)(x)(u)(c)(a)(i)(right)(means)(st)(se)(kn), walk(h0)(c0)(ds)(h)(w)(zs)(x)(u)(c)(a)(i)(st)(se)(kn), ts)

# PREMISE, mine: the clause holds at the start of a lane, from the state before the first one
def Sees.start(-Of: So.Rel()) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+y: Me.St -> @+u: Me.St -> @+c: Cells() -> Mi.Place(Of, h0, c0, ds, h, w, zs) -> Ch.Began(h, w, y, u, c) -> Sees(c0, h, w, c, L.Here.a(h), Cd.St.bs(u))

# PREMISE, mine, for each way
def Decide.parts(-Of: So.Rel(), +q: L.Way) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+y: Me.St -> @+u: Me.St -> @+c: Cells() -> Mi.Place(Of, h0, c0, ds, h, w, zs) -> Ch.Began(h, w, y, u, c) -> Sees(c0, h, w, c, L.Here.a(h), Cd.St.bs(u)) ->
    {L.Way.of(h, y) == q : L.Way} -> @+p: Me.St -> L.Pass(L.Here.n(h), y, p) -> Parts(Tt.Of(L.Here.n(h), y), zs)

# LAW: the text of ./lanes_stay_mine.bend as it is
def decide.touch(-Of: So.Rel(), +q: L.Way, sees: Sees.start(Of), all: Decide.parts(Of, q)) -> Mi.Decide.touch(Of, q):
  +h0 => +c0 => +ds => +h => +w => +zs => +y => +u => +c => +p => +z => +b => +i => +pl => +be => +e => +ps => en =>
    parts(Tt.Of(L.Here.n(h), y), zs, all(h0)(c0)(ds)(h)(w)(zs)(y)(u)(c)(pl)(be)(sees(h0)(c0)(ds)(h)(w)(zs)(y)(u)(c)(pl)(be))(e)(p)(ps))

# PREMISE, mine: the last code
def End.parts(-Of: So.Rel()) -> Type:
  @+e: Bool -> @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+x: Me.St -> @+u: Me.St -> @+c: Cells() -> @+a: S.All -> @+i: N.Far -> Mi.Stand(e, Of, h0, c0, ds, h, w, zs, u, c, a, i) ->
    Last(Of, h0, c0, ds, h, w, zs, x, u, a, i) -> L.Stopped(L.Here.n(h), x) -> I.New(True{}, h, x, u, a, i) -> Parts(T.Code.touches(L.End(), L.Here.n(h), 0, 0, Cd.St.vs(x), Cd.St.bs(x)), zs)

# LAW
def end.touch(-Of: So.Rel(), all: End.parts(Of)) -> End.touch(Of):
  +e => +h0 => +c0 => +ds => +h => +w => +zs => +x => +u => +c => +a => +i => st => la => +sp => +nw => parts(T.Code.touches(L.End(), L.Here.n(h), 0, 0, Cd.St.vs(x), Cd.St.bs(x)), zs, all(e)(h0)(c0)(ds)(h)(w)(zs)(x)(u)(c)(a)(i)(st)(la)(sp)(nw))
