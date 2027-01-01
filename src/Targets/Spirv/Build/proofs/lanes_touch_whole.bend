# Each touch of a lane, as a whole
# ================================
#
# The round (handover/worker/round.txt): Turn.touch, Back.touch, Resume.touch, Decide.touch and End.touch of ./lanes_stay_mine.bend, each from named premises. The texts that the state does not say yet stand here as defs, so that they are well
# said: handover/gaps/TOUCH.txt tells why.
#
#   Gone.sole Number 45, a clause of the state: no two lanes leave the same offer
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

# Number 45: beside Sole of ./lanes_touch_record.bend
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
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+x: Me.St -> @+u: Me.St -> @+c: Cells() -> @+a: S.All -> @+i: N.Far -> Mi.Stand(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i) -> Knows(h)(x)(u)(a)(i) ->
    @+z: Me.St -> L.Pass(L.Here.n(h), x, z) -> Parts(Tt.Of(L.Here.n(h), x), zs)

# PREMISE, mine: the passes of a walk behind it, which are no turns
def Walk.parts(-Of: So.Rel(), -Knows: L.Here -> Me.St -> Me.St -> S.All -> N.Far -> Data) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+x: Me.St -> @+u: Me.St -> @+c: Cells() -> @+a: S.All -> @+i: N.Far -> Mi.Stand(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i) -> Knows(h)(x)(u)(a)(i) ->
    @+z: Me.St -> @+j: Nat -> @+y: Me.St -> L.Pass(L.Here.n(h), x, z) -> L.Between(j, L.Here.n(h), z, y) -> Sl.Within(j, L.Here.n(h), z, y, zs)

def within(j: Nat, +n: U32, +zs: Zo.Zones(), +x: Me.St, +y: Me.St, first: @+z: Me.St -> L.Pass(n, x, z) -> Parts(Tt.Of(n, x), zs), walk: @+z: Me.St -> @+j: Nat -> @+y: Me.St -> L.Pass(n, x, z) -> L.Between(j, n, z, y) -> Sl.Within(j, n, z, y, zs), h: L.Turns(1n+j, n, x, y)) -> Sl.Within(1n+j, n, x, y, zs):
  match h:
    case Tuple{+z, Tuple{+p, +r}}:
      (z, ((parts(Tt.Of(n, x), zs, first(z)(p)), p), walk(z)(j)(y)(p)(r)))

# LAW: Back.touch and Resume.touch. Knows: Mi.At.back() or Mi.At.resume()
def passes.touch(-Of: So.Rel(), -Knows: L.Here -> Me.St -> Me.St -> S.All -> N.Far -> Data, first: First.parts(Of, Knows), walk: Walk.parts(Of, Knows)) -> Mi.Passes.touch(Of, Knows):
  +h0 => +c0 => +ds => +h => +w => +zs => +x => +u => +c => +a => +i => +st => +kn => +j => +y => +z => +b => +k => ts => en =>
    within(j, L.Here.n(h), zs, x, y, first(h0)(c0)(ds)(h)(w)(zs)(x)(u)(c)(a)(i)(st)(kn), walk(h0)(c0)(ds)(h)(w)(zs)(x)(u)(c)(a)(i)(st)(kn), ts)

# PREMISE, mine: the turn. The program is right
def Turn.parts(-Of: So.Rel(), +q: L.Deed) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+x: Me.St -> @+u: Me.St -> @+c: Cells() -> @+a: S.All -> @+i: N.Far -> M.Right(L.Here.t(h)) -> N.Means(L.Here.t(h), a) -> Mi.Stand(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i) -> Mi.At.turn(q, h, x, u, a, i) ->
    @+z: Me.St -> L.Pass(L.Here.n(h), x, z) -> Parts(Tt.Of(L.Here.n(h), x), zs)

def At(+q: L.Deed) -> L.Here -> Me.St -> Me.St -> S.All -> N.Far -> Data:
  +h => +x => +u => +a => +i => Mi.At.turn(q, h, x, u, a, i)

# LAW
def turn.touch(-Of: So.Rel(), +q: L.Deed, first: Turn.parts(Of, q), walk: Walk.parts(Of, At(q))) -> Mi.Turn.touch(Of, q):
  +h0 => +c0 => +ds => +h => +w => +zs => +x => +u => +c => +a => +i => right => means => +st => +kn => +j => +y => +z => +b => +k => ts => en =>
    within(j, L.Here.n(h), zs, x, y, first(h0)(c0)(ds)(h)(w)(zs)(x)(u)(c)(a)(i)(right)(means)(st)(kn), walk(h0)(c0)(ds)(h)(w)(zs)(x)(u)(c)(a)(i)(st)(kn), ts)

# PREMISE, mine, for each way
def Decide.parts(-Of: So.Rel(), +q: L.Way) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+y: Me.St -> @+u: Me.St -> @+c: Cells() -> Mi.Place(Of, h0, c0, ds, h, w, zs) -> Ch.Began(h, w, y, u, c) ->
    {L.Way.of(h, y) == q : L.Way} -> @+p: Me.St -> L.Pass(L.Here.n(h), y, p) -> Parts(Tt.Of(L.Here.n(h), y), zs)

# LAW: the text of ./lanes_stay_mine.bend as it is
def decide.touch(-Of: So.Rel(), +q: L.Way, all: Decide.parts(Of, q)) -> Mi.Decide.touch(Of, q):
  +h0 => +c0 => +ds => +h => +w => +zs => +y => +u => +c => +p => +z => +b => +i => +pl => +be => +e => +ps => en =>
    parts(Tt.Of(L.Here.n(h), y), zs, all(h0)(c0)(ds)(h)(w)(zs)(y)(u)(c)(pl)(be)(e)(p)(ps))

# PREMISE, mine: the last code
def End.parts(-Of: So.Rel()) -> Type:
  @+e: Bool -> @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+x: Me.St -> @+u: Me.St -> @+c: Cells() -> @+a: S.All -> @+i: N.Far -> Mi.Stand(e, Of, h0, c0, ds, h, w, zs, u, c, a, i) ->
    Mi.Last(Of, h0, c0, ds, h, w, zs, x, u, a, i) -> L.Stopped(L.Here.n(h), x) -> I.New(True{}, h, x, u, a, i) -> Parts(T.Code.touches(L.End(), L.Here.n(h), 0, 0, Cd.St.vs(x), Cd.St.bs(x)), zs)

# LAW
def end.touch(-Of: So.Rel(), all: End.parts(Of)) -> Mi.End.touch(Of):
  +e => +h0 => +c0 => +ds => +h => +w => +zs => +x => +u => +c => +a => +i => st => la => +sp => +nw => parts(T.Code.touches(L.End(), L.Here.n(h), 0, 0, Cd.St.vs(x), Cd.St.bs(x)), zs, all(e)(h0)(c0)(ds)(h)(w)(zs)(x)(u)(c)(a)(i)(st)(la)(sp)(nw))
