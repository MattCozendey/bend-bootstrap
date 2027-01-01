import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ./lanes_main.bend as M

import ./lanes_lane.bend as L
import ./lanes_now.bend as N
import ../../Machine/proofs/passes.bend as Pa
import ./lanes_owner_begins.bend as Be
import ./lanes_stay_ways.bend as Wy

# The first lane starts its dispatch
# ==================================
#
# Start.law of ./lanes_stay_ways.bend for the lane 0, from three premises: how it runs up to where it decides (Runs.law), that the state is the same one behind its writes (State.law), and that Kept.code changes nothing there (Kept.law).

# The buffers u are those before, with the new clock and the half of a record that the lane owed
def Wrote(+h: L.Here, +u: Mm.Buffers) -> Data:
  Hp.Ex(Bool, b => Hp.Ex(List<&2, U32>, vs => Hp.Ex(Mm.Buffers, cs => Be.Began(L.Here.two(h), b, vs, L.Here.bs(h), cs, u))))

# THE RUN. Open
def Runs.law() -> Type:
  @+h: L.Here -> @+w: Wy.Cells() -> {L.Here.l(h) == 0n : Nat} -> Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))) -> M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), L.Here.bs(h)) -> M.Ready(L.Here.l(h), L.Here.two(h), L.Here.bs(h)) -> Wy.Before(w, h) ->
    Hp.Ex(Me.St, x => Hp.Ex(Nat, j => Hp.Ex(Me.St, y => Gc.And({Me.Code.run(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)) == Some{x} : Maybe<&2, Me.St>}, Gc.And(L.Passes(j, L.Here.n(h), x, y), Gc.And(Wy.Reads(h, y), Wrote(h, C.St.bs(y))))))))

# THE STATE BEHIND ITS WRITES. Open
def State.law() -> Type:
  @+h: L.Here -> @+w: Wy.Cells() -> @+u: Mm.Buffers -> {L.Here.l(h) == 0n : Nat} -> Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))) -> M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), L.Here.bs(h)) -> M.Ready(L.Here.l(h), L.Here.two(h), L.Here.bs(h)) -> Wy.Before(w, h) -> Wrote(h, u) ->
    Hp.Ex(Wy.Cells(), v => Gc.And(Wy.Came(v, h, u), Wy.Moved(w, v, h, N.Now(L.Here.l(h), L.Here.two(h), L.Here.bs(h)))))

# THE WORDS THAT IT KEEPS FOR ITSELF ARE WHAT IT READ. Open
def Kept.law() -> Type:
  @+h: L.Here -> @+y: Me.St -> {L.Here.l(h) == 0n : Nat} -> Wy.Reads(h, y) -> Wrote(h, C.St.bs(y)) -> Wy.Kept(h, y, y)

def join(+h: L.Here, +w: Wy.Cells(), +x: Me.St, +j: Nat, +y: Me.St, +e: {Me.Code.run(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)) == Some{x} : Maybe<&2, Me.St>}, +p: L.Passes(j, L.Here.n(h), x, y), +r: Wy.Reads(h, y), +k: Wy.Kept(h, y, y),
  s: Hp.Ex(Wy.Cells(), v => Gc.And(Wy.Came(v, h, C.St.bs(y)), Wy.Moved(w, v, h, N.Now(L.Here.l(h), L.Here.two(h), L.Here.bs(h)))))) -> Wy.Started(h, w):
  match s:
    case Tuple{+v, Tuple{+c, +m}}:
      (x, (e, (j, (y, (y, (v, (p, ((r, (k, c)), m))))))))

def ran(state: State.law(), kept: Kept.law(), +h: L.Here, +w: Wy.Cells(), +l0: {L.Here.l(h) == 0n : Nat}, +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), +f: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), L.Here.bs(h)), +r: M.Ready(L.Here.l(h), L.Here.two(h), L.Here.bs(h)), +b: Wy.Before(w, h),
  g: Hp.Ex(Me.St, x => Hp.Ex(Nat, j => Hp.Ex(Me.St, y => Gc.And({Me.Code.run(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)) == Some{x} : Maybe<&2, Me.St>}, Gc.And(L.Passes(j, L.Here.n(h), x, y), Gc.And(Wy.Reads(h, y), Wrote(h, C.St.bs(y))))))))) -> Wy.Started(h, w):
  match g:
    case Tuple{+x, Tuple{+j, Tuple{+y, Tuple{+e, Tuple{+p, Tuple{+rd, +wr}}}}}}:
      join(h, w, x, j, y, e, p, rd, kept(h)(y)(l0)(rd)(wr), state(h)(w)(C.St.bs(y))(l0)(le)(f)(r)(b)(wr))

# LAW: Start.law of ./lanes_stay_ways.bend, for the first lane
def start(runs: Runs.law(), state: State.law(), kept: Kept.law(), +h: L.Here, +w: Wy.Cells(), +l0: {L.Here.l(h) == 0n : Nat}, +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), +f: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), L.Here.bs(h)), +r: M.Ready(L.Here.l(h), L.Here.two(h), L.Here.bs(h)), +b: Wy.Before(w, h)) -> Wy.Started(h, w):
  ran(state, kept, h, w, l0, le, f, r, b, runs(h)(w)(l0)(le)(f)(r)(b))
