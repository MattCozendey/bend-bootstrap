# What a lane knows of its past, and the laws of its touches
# ==========================================================
#
# ./lanes_stay_lane.bend asks for the next state and for the touches of each pass in one law. The next state is in Kind.law of ./lanes_stay_kind.bend and in the laws of ./lanes_stay_ways.bend. Here are the touches alone, each as a PREMISE about passes that
# are known: what they come from, where they go, and the whole past of the lane. LEMMA laws: both together are the laws of ./lanes_stay_lane.bend.
#
#   Place      the lane, in a state in which no lane before it had a turn (Knows of ./lanes_null_agree.bend), and what the deal gives it
#   Links      from the cells and the tasks with which the lane decided to those of now, pass by pass
#   Stand      the lane at x. u: what it saves there
#   *.touch    PREMISES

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

def Cells() -> Data:
  Maybe<&2, S.Cells>

def Place(-Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones()) -> Data:
  Gc.And({zs == D.Zones(L.Here.l(h), ds) : Zo.Zones()}, Gc.And(Ag.Knows(Of, h0, c0, ds, h, w), L.Bounds(h)))

# The past of the lane
# --------------------

# The word with the pieces that the lanes of the other bank read. It is in the slice of the first lane, and no other lane writes it
def Spare(+h: L.Here, +u: Mm.Buffers) -> Maybe<&2, U32>:
  S.Link(u, L.Here.two(h), U32.add(G.At.pieces(), N.Other(L.Turn.r(L.Here.t(h)))))

def Same.as(+h: L.Here, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  L.Either.lane(L.Here.l(h), Unit, {Spare(h, v) == Spare(h, u) : Maybe<&2, U32>})

# it is in u as it was when the lane started
def Same(+h: L.Here, +u: Mm.Buffers) -> Data:
  Same.as(h, L.Here.bs(h), u)

# e: whether the lane works on, as only then the tasks have a next one
def Turn.tasks(e: Bool, +c: Cells(), +l: Nat, +a: S.All, +b: S.All) -> Data:
  match e:
    case True{}:
      Ki.Tasked(c, l, N.All.tasks(a), N.All.tasks(b))
    case False{}:
      Unit

def Pass.tasks(e: Bool, +c: Cells(), +l: Nat, +a: S.All, +b: S.All) -> Data:
  match e:
    case True{}:
      Wy.Tasked(c, l, N.All.tasks(a), N.All.tasks(b))
    case False{}:
      Unit

# One pass in which the lane decides, or takes a task up again, or some with a turn. From the cells c, the state a and the buffers u
def Link(+e: Bool, +h: L.Here, +c: Cells(), +a: S.All, +u: Mm.Buffers, +d: Cells(), +b: S.All) -> Data:
  Gc.Alt(Gc.And(Wy.Moved(c, d, h, u), Pass.tasks(e, c, L.Here.l(h), a, b)), Gc.And(Ki.Turned(c, d, h, u), Turn.tasks(e, c, L.Here.l(h), a, b)))

# A state on the way, after k links. Of the first one Began says the cells (Wy.Came)
def On(k: Nat, +h: L.Here, +c: Cells(), +a: S.All, +u: Mm.Buffers) -> Data:
  match k:
    case 0n:
      Same(h, u)
    case 1n+_:
      Gc.And(Same(h, u), Hp.Ex(N.Far, i => Ki.With(c, h, i, a, u)))

def Links(k: Nat, +e: Bool, +h: L.Here, +c: Cells(), +a: S.All, +u: Mm.Buffers, +d: Cells(), +b: S.All, +v: Mm.Buffers) -> Data:
  match k:
    case 0n:
      Gc.And({c == d : Cells()}, Gc.And({a == b : S.All}, {u == v : Mm.Buffers}))
    case 1n++p:
      Hp.Ex(Cells(), m => Hp.Ex(S.All, g => Hp.Ex(Mm.Buffers, z => Gc.And(Gc.And(Links(p, True{}, h, c, a, u, m, g, z), On(p, h, m, g, z)), Link(e, h, m, g, z, d, b)))))

# y: where the lane decided, with the cells c and the saved state z
def Past(+e: Bool, +h: L.Here, +w: Cells(), +d: Cells(), +b: S.All, +v: Mm.Buffers) -> Data:
  Hp.Ex(Me.St, y => Hp.Ex(Me.St, z => Hp.Ex(Cells(), c => Gc.And(Ch.Began(h, w, y, z, c), Hp.Ex(Nat, k => Links(k, e, h, c, L.Here.a(h), Cd.St.bs(z), d, b, v))))))

def Stand(+e: Bool, -Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +u: Me.St, +c: Cells(), +a: S.All, +i: N.Far) -> Data:
  Gc.And(Place(Of, h0, c0, ds, h, w, zs), Gc.And(Gc.And(Ki.With(c, h, i, a, Cd.St.bs(u)), Same(h, Cd.St.bs(u))), Past(e, h, w, c, a, Cd.St.bs(u))))

# The word stays
# --------------

def Fits(+h: L.Here, +x: Me.St) -> Data:
  M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), Cd.St.bs(x))

# the lane is at x, and a code of ./lanes_lane.bend that saves goes from x to u
def Saves(+h: L.Here, +x: Me.St, +u: Me.St) -> Data:
  Gc.And(L.Known(h, x), Gc.Alt(Gc.And({L.Does(L.Kept.code(), L.Here.n(h), x) == Some{u} : Maybe<&2, Me.St>}, Fits(h, x)), Gc.Alt(Gc.And({L.Does(L.Save.code(), L.Here.n(h), x) == Some{u} : Maybe<&2, Me.St>}, Fits(h, u)), Gc.And({L.Does(L.Left.code(), L.Here.n(h), x) == Some{u} : Maybe<&2, Me.St>}, Fits(h, u)))))

def Starts(+h: L.Here, +zs: Zo.Zones(), +x: Me.St) -> Data:
  Gc.And({Me.Code.run(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)) == Some{x} : Maybe<&2, Me.St>}, Zo.Inside(T.Code.touches(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)), zs))

# From the buffers u to v: the first code, or passes of the lane in the zones zs, or what it saves. Two states have the same word when one saves the other, so that one goes both ways
def Change(+h: L.Here, +zs: Zo.Zones(), +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.Alt(Hp.Ex(Me.St, x => Gc.And(Starts(h, zs, x), Gc.And({u == L.Here.bs(h) : Mm.Buffers}, {v == Cd.St.bs(x) : Mm.Buffers}))),
    Gc.Alt(Hp.Ex(Nat, j => Hp.Ex(Me.St, x => Hp.Ex(Me.St, y => Gc.And(Sl.Within(j, L.Here.n(h), x, y, zs), Gc.And({u == Cd.St.bs(x) : Mm.Buffers}, {v == Cd.St.bs(y) : Mm.Buffers}))))),
      Hp.Ex(Me.St, x => Hp.Ex(Me.St, y => Gc.And(Saves(h, x, y), Gc.Alt(Gc.And({u == Cd.St.bs(x) : Mm.Buffers}, {v == Cd.St.bs(y) : Mm.Buffers}), Gc.And({u == Cd.St.bs(y) : Mm.Buffers}, {v == Cd.St.bs(x) : Mm.Buffers})))))))

def Changes(k: Nat, +h: L.Here, +zs: Zo.Zones(), +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match k:
    case 0n:
      {u == v : Mm.Buffers}
    case 1n++p:
      Hp.Ex(Mm.Buffers, m => Gc.And(Change(h, zs, u, m), Changes(p, h, zs, m, v)))

# LAW, open
def Same.law(-Of: So.Rel()) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> Place(Of, h0, c0, ds, h, w, zs) -> @+k: Nat -> @+u: Mm.Buffers -> @+v: Mm.Buffers -> Changes(k, h, zs, u, v) -> Same.as(h, u, v)

# The touches
# -----------

# LAW, open. The first code, and the passes that read the board
def Start.touch(-Of: So.Rel()) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+x: Me.St -> @+j: Nat -> @+y: Me.St -> @+u: Me.St -> @+c: Cells() -> Place(Of, h0, c0, ds, h, w, zs) ->
    {Me.Code.run(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)) == Some{x} : Maybe<&2, Me.St>} -> L.Passes(j, L.Here.n(h), x, y) -> Wy.Decides(c, h, y, u) -> Wy.Moved(w, c, h, N.Now(L.Here.l(h), L.Here.two(h), L.Here.bs(h))) ->
      Gc.And(Zo.Inside(T.Code.touches(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)), zs), Sl.Within(j, L.Here.n(h), x, y, zs))

# LAW, open, of each way
def Decide.touch(-Of: So.Rel(), +q: L.Way) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+y: Me.St -> @+u: Me.St -> @+c: Cells() -> @+p: Me.St -> @+z: Me.St -> @+b: S.All -> @+i: N.Far -> Place(Of, h0, c0, ds, h, w, zs) ->
    Ch.Began(h, w, y, u, c) -> {L.Way.of(h, y) == q : L.Way} -> L.Pass(L.Here.n(h), y, p) -> Wy.Ends(h, u, c, p, z, b, i) -> Tt.Touches(L.Here.n(h), y, zs)

def At.turn(+q: L.Deed, +h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far) -> Data:
  Gc.And({L.Deed.of(L.Here.n(h), x) == q : L.Deed}, Gc.And(I.Works(h, x), I.New(False{}, h, x, u, a, i)))

# LAW, open, of each kind. The program is right: a number of a wrong one may be any address, and then a turn reads what another lane has
def Turn.touch(-Of: So.Rel(), +q: L.Deed) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+x: Me.St -> @+u: Me.St -> @+c: Cells() -> @+a: S.All -> @+i: N.Far -> M.Right(L.Here.t(h)) -> N.Means(L.Here.t(h), a) -> Stand(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i) -> At.turn(q, h, x, u, a, i) ->
    @+j: Nat -> @+y: Me.St -> @+z: Me.St -> @+b: S.All -> @+k: N.Far -> L.Turns(1n+j, L.Here.n(h), x, y) -> Ki.Ends(h, c, a, u, y, z, b, k) -> Sl.Within(1n+j, L.Here.n(h), x, y, zs)

# what the passes touch in which the lane takes a task up again. Knows: what the lane is at x
def Passes.touch(-Of: So.Rel(), -Knows: L.Here -> Me.St -> Me.St -> S.All -> N.Far -> Data) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+x: Me.St -> @+u: Me.St -> @+c: Cells() -> @+a: S.All -> @+i: N.Far -> Stand(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i) -> Knows(h)(x)(u)(a)(i) ->
    @+j: Nat -> @+y: Me.St -> @+z: Me.St -> @+b: S.All -> @+k: N.Far -> L.Turns(1n+j, L.Here.n(h), x, y) -> Wy.Went.ends(h, c, a, u, y, z, b, k) -> Sl.Within(1n+j, L.Here.n(h), x, y, zs)

def At.back() -> L.Here -> Me.St -> Me.St -> S.All -> N.Far -> Data:
  +h => +x => +u => +a => +i => Gc.And(Wy.Backs(h, x), I.New(False{}, h, x, u, a, i))

def At.resume() -> L.Here -> Me.St -> Me.St -> S.All -> N.Far -> Data:
  +h => +x => +u => +a => +i => Gc.And(Wy.Resumes(h, x), Wy.Left(h, x, u, a, i))

# LAW, open
def Back.touch(-Of: So.Rel()) -> Type:
  Passes.touch(Of, At.back())

# LAW, open
def Resume.touch(-Of: So.Rel()) -> Type:
  Passes.touch(Of, At.resume())

# what the lane is at x, when it goes on from there
def Goes.on(+h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far) -> Data:
  Gc.Alt(Gc.And(I.Works(h, x), I.New(False{}, h, x, u, a, i)), Gc.Alt(At.back()(h)(x)(u)(a)(i), At.resume()(h)(x)(u)(a)(i)))

# How the lane came to x, its last state: by the pass that decides, or by its last step. z: what it saves there. When its work failed, the last code writes the records of its entries, and only the state before says which ones these are
def Last(-Of: So.Rel(), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +h: L.Here, +w: Cells(), +zs: Zo.Zones(), +x: Me.St, +z: Me.St, +b: S.All, +k: N.Far) -> Data:
  Gc.Alt(Hp.Ex(Me.St, y => Hp.Ex(Me.St, u => Hp.Ex(Cells(), c => Gc.And(Ch.Began(h, w, y, u, c), Gc.And(L.Pass(L.Here.n(h), y, x), Wy.Ends(h, u, c, x, z, b, k)))))),
    Hp.Ex(Me.St, y => Hp.Ex(Me.St, u => Hp.Ex(Cells(), c => Hp.Ex(S.All, a => Hp.Ex(N.Far, i => Hp.Ex(Nat, j => Gc.And(Stand(True{}, Of, h0, c0, ds, h, w, zs, u, c, a, i), Gc.And(Goes.on(h, y, u, a, i), Gc.And(L.Turns(1n+j, L.Here.n(h), y, x), Gc.Alt(Ki.Ends(h, c, a, u, x, z, b, k), Wy.Went.ends(h, c, a, u, x, z, b, k))))))))))))

# LAW, open. The last code
def End.touch(-Of: So.Rel()) -> Type:
  @+e: Bool -> @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+zs: Zo.Zones() -> @+x: Me.St -> @+u: Me.St -> @+c: Cells() -> @+a: S.All -> @+i: N.Far -> Stand(e, Of, h0, c0, ds, h, w, zs, u, c, a, i) ->
    Last(Of, h0, c0, ds, h, w, zs, x, u, a, i) -> L.Stopped(L.Here.n(h), x) -> I.New(True{}, h, x, u, a, i) -> Sl.Ending(h, x, zs)
