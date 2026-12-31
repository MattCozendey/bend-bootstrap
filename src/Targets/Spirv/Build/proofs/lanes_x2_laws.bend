# X2: the laws that it takes from the other tracks
# ================================================
#
# UNFINISHED: statements only, each with its owner. With them lanes_x2.bend has its two laws, a dispatch and the host.
#   Module.law      lanesslice    what the host starts for the module of many lanes
#   Works.law       simrow        X1 of lanes_main.bend, and what the next dispatch and the host need: what the first lane asks for (codec), that the rank falls (simrole), room (codec), one more epoch (stop), the sizes
#   Works.host.law  codec         the host after such a dispatch
#   Right.law       lanesmajor    M.Right at the start of each turn of a session
#   Turn.law, Host.law, Done.law  lanesorder    lanes_boots.bend, as they are there

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Machine/proofs/host/one.bend as On
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_loop.bend as Lo
import ./lanes_x2.bend as X

# A dispatch of many lanes
# ------------------------

# the lanes that the host starts, for the round of ts
def Started(+z: X.Fixed, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers) -> Type:
  +b1 = {On.Fresh(bs, Sv.Spirv.turn(ts)) : Mm.Buffers}
  Sigma<M.Disp, d => Sigma<Od.Lanes(), ls => Sigma<Ln.Code, c => Sigma<Nat, r =>
    Gc.And({Sv.Spirv.dispatch(X.Fixed.host(z), bs, order, ts, gs, xs, qs) == Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.on{ls, Mm.Buffers.settle(b1)}, c, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}} : Sv.Spirv.Next}, Lo.Le(Nat.mul(M.Disp.n(d), r), X.Fixed.b(z))) &
      M.Starts(d, ls, c, r, Mm.Buffers.settle(b1)) & M.Fits(d, X.Fixed.two(z), M.Wide(M.Disp.n(d)), Mm.Buffers.settle(b1))>>>>

def Module.law() -> Type:
  @+z: X.Fixed -> @+order: List<&2, Nat> -> @+ts: X.Rounds() -> @+gs: X.Grows() -> @+xs: X.Bs() -> @+qs: X.Bs() -> @+bs: Mm.Buffers -> X.Fixed.fine(z) -> {Sv.Spirv.control(bs, 1) == 1 : U32} ->
    X.Sized(X.Fixed.two(z), X.Fixed.most(z), Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts)))) -> Started(z, order, ts, gs, xs, qs, bs)

# the turn is at its last call, with the value v, and no other lane has work
def Over(+t: N.Turn, +u: Mm.Buffers) -> Type:
  Sigma<Fl.Val, v => N.Means(t, N.Alone(Ss.Call.done{v}, None{})) & N.Works.now(t, N.Alone(Ss.Call.done{v}, None{}), u)>

# What a dispatch leaves in the buffers u, all without marks. t: the turn with the epoch as it is now. n: the rank before
def Left(+t: N.Turn, +most: U32, +free: Bool, +n: Nat, +u: Mm.Buffers) -> Type:
  (Over(t, u) | N.State(t, u) & X.Asked(M.Turn.two(t), free, u) & X.Room(free, t, u)) & Gc.And(X.Sized(M.Turn.two(t), most, u), Gc.And({Sv.Spirv.control(u, 1) == 1 : U32}, Hp.Ex(Nat, m => Gc.And(Lo.Le(1n+m, n), X.Rank(t, u, m)))))

def Epoch.few(+e: U32) -> Data:
  S.Yes(U32.is_lt(U32.inc(e), 4294967294))

def Turn.e(t: N.Turn) -> U32:
  match t:
    case N.Turn{_, _, _, _, e, _}:
      e

# LAW, X1 as X2 wants it. The premises up to Starts are those of M.X1.law. The rank: with any n that is right before
def Works.law() -> Type:
  @+t: N.Turn -> @+d: M.Disp -> @+w0: Nat -> @+bs: Mm.Buffers -> @+ls: Od.Lanes() -> @+c: Ln.Code -> @+r: Nat -> @+order: List<&2, Nat> -> @+free: Bool -> @+most: U32 ->
    M.Right(t) -> Gc.Le(1n, w0) -> N.State(M.Turn.last(t, w0), bs) -> M.Fits(d, M.Turn.two(t), M.Turn.w(t), Mm.Buffers.settle(bs)) -> M.Answered(M.Turn.two(t), Mm.Buffers.settle(bs)) -> M.Starts(d, ls, c, r, Mm.Buffers.settle(bs)) ->
      X.Sized(M.Turn.two(t), most, Mm.Buffers.settle(bs)) -> X.Room(free, M.Turn.last(t, w0), Mm.Buffers.settle(bs)) -> Epoch.few(Turn.e(t)) -> {Sv.Spirv.control(bs, 1) == 1 : U32} ->
        Sigma<Mm.Buffers, u => Od.Done(Nat.mul(M.Disp.n(d), r), c, u, Ds.Run.on{ls, Mm.Buffers.settle(bs)}, order) & Sigma<U32, e => Epoch.few(e) & (@+n: Nat -> X.Rank(M.Turn.last(t, w0), Mm.Buffers.settle(bs), n) -> Left(M.Turn.next(t, e), most, free, n, u))>>

# The host
# --------

# the buffers w that the host goes on with, for the status q: the same, or those with more pages
def Answer(+q: U32, +bs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +w: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And({q == 0 : U32}, {w == bs : Mm.Buffers}), Gc.And({q == 4 : U32}, {Sv.Spirv.grow(bs, Sv.Spirv.control(bs, 3), Sv.Spirv.control(bs, 4), x, most) == Some{w} : Maybe<&2, Mm.Buffers>}))

# before the next dispatch, whose round has n turns, less 1
def Before(+t: N.Turn, +most: U32, +free: Bool, +m: Nat, +w: Mm.Buffers) -> Type:
  N.State(t, w) & Gc.And(M.Answered(M.Turn.two(t), Mm.Buffers.settle(w)), Gc.And(X.Room(free, t, Mm.Buffers.settle(w)), Gc.And(X.Sized(M.Turn.two(t), most, Mm.Buffers.settle(w)), Gc.And({Sv.Spirv.control(w, 1) == 1 : U32}, X.Rank(t, Mm.Buffers.settle(w), m)))))

# LAW, codec: bs is what the lanes left, with or without marks. With the status 5 the run ends: that is not in it
def Works.host.law() -> Type:
  @+t: N.Turn -> @+free: Bool -> @+most: U32 -> @+x: Maybe<&2, Nat> -> @+m: Nat -> @+bs: Mm.Buffers -> S.Yes(U32.is_lt(most, 65536)) -> Gc.Alt({free == False{} : Bool}, S.Yes(Maybe.is_some(&2, Nat, x))) -> Epoch.few(Turn.e(t)) -> N.State(t, bs) ->
    X.Asked(M.Turn.two(t), free, Mm.Buffers.settle(bs)) -> X.Room(free, t, Mm.Buffers.settle(bs)) -> X.Sized(M.Turn.two(t), most, Mm.Buffers.settle(bs)) -> {Sv.Spirv.control(bs, 1) == 1 : U32} -> X.Rank(t, Mm.Buffers.settle(bs), m) ->
      Gc.And({Sv.Spirv.control(bs, 0) == 5 : U32}, {free == False{} : Bool}) | Sigma<Mm.Buffers, w => Answer(Sv.Spirv.control(bs, 0), bs, x, most, w) & (@+n: Nat -> Before(t, most, free, m, On.Fresh(w, n)))>

# The program
# -----------

# LAW, lanesmajor: spirv.right of lanes_right_turn.bend, for the blocks of z
def Right.law() -> Type:
  @+z: X.Fixed -> @+t: Nat -> @+n: Nat -> @+us: X.Bs() -> @+asked: X.Bs() -> @+k: F.Fn() -> @+j: T.Bytes() -> @+r: U32 -> @+e: U32 -> @+w: Nat -> X.Fixed.fine(z) ->
    F.At(t, n, X.Fixed.blocks(z), None{}, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), us, asked, k, j) -> M.Right(N.Turn{X.Fixed.g(z), X.Fixed.x(z), X.Start(k, j), r, e, w})
