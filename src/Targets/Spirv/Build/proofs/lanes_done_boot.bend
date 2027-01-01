# The start of a program, up to its first question
# ================================================
#
# For Ahead.law of ./lanes_x2_first.bend: how many steps the first lane needs to its first call of all. Boot.out of ../group.bend is before Turn.out: it asks for the pages, fills the registers, and may ask for the slices of all lanes. Before it control may be shorter than one
# slice, so nothing here is a part of ./lanes_done_parts.bend. From its last jump on the parts go on, as behind a question 3 (Asks.law).
#
# LAW Boot.law, open: the start of a program comes to that jump, or the run ends.
# WHAT THE PROOF NEEDS: the same lines are run for the plain machine in ./lanes_boot.bend (LAW start, in 91 steps: Ln.goes of ../../Link/proofs/boot_line.bend), with a driver that is there from the start on. Here a dispatch may end behind each step, so each turn and each answer is one step of So.Early. The state between two steps is
# Ln.Means with the cpu of the line; So.Near keeps it.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_boots.bend as B
import ./lanes_done_parts.bend as Dp
import ./lanes_done_state.bend as Ds
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_solo.bend as So
import ./lanes_done_stand.bend as St
import ./lanes_x2.bend as X
import ../../Machine/group.bend as G
import ./lanes_x2_one.bend as O
import ./lanes_x2_first.bend as Fi

def Two(+z: X.Fixed) -> Nat:
  N.Prog.two(X.Fixed.g(z))

# the first turn has the input of the run, and the host has all of them
def First(+z: X.Fixed) -> Fl.Step:
  X.Start(None{}, X.Run.i(X.Fixed.run(z)))

def Inputs(+z: X.Fixed) -> X.Bs():
  Con{X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))}

# The end of the start
# --------------------

# THE LAST JUMP of Boot.out is next, and the memory is there. m: what the first lane sees, v: the buffers, as they are or as it sees them
def Begun(+z: X.Fixed, +zc: S.Cpu, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Dp.Rests(z, None{}, Dp.Enter(), zc, m), Gc.And(S.Placed(zc), Ds.Inv(Two(z), Ds.Base(), False{}, False{}, m, v)))

# without the slices of all lanes: the word 52 is 0 for ever
def Alone(+z: X.Fixed, +zc: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Control.is(v, G.Wait.wide(), 0), So.Roomy(Two(z), v)), Hp.Ex(Mm.Buffers, m => Begun(z, zc, m, v)))

# From there on
# -------------

# k steps are enough from the last jump to the first call, and more steps are as good
def Alone.goes(+z: X.Fixed, +k: Nat) -> Type:
  @+j: Nat -> Gc.Le(k, j) -> @+zc: S.Cpu -> @+v: Mm.Buffers -> Alone(z, zc, v) -> So.Early(j, True{}, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), First(z), False{}, B.Says.wants{}, Inputs(z), zc, v)

def Slices.goes(+z: X.Fixed, +k: Nat) -> Type:
  @+j: Nat -> Gc.Le(k, j) -> @+zc: S.Cpu -> @+v: Mm.Buffers -> Begun(z, zc, v, v) -> So.Way(j, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), First(z), False{}, B.Says.wants{}, Inputs(z), zc, v)

# LAW, open. b steps more are enough from the first buffers on, whatever the round of the first dispatch is
def Boot.law() -> Type:
  @+z: X.Fixed -> X.Fixed.fine(z) -> Sigma<Nat, b => @+k: Nat -> @+n: Nat -> Alone.goes(z, k) -> Slices.goes(z, k) ->
    X.Ahead.early(True{}, False{}, Nat.add(b, k), X.Fixed.driver(z), B.Says.wants{}, X.Fixed.g(z), X.Fixed.x(z), First(z), Inputs(z), Md.Ready(Sv.Spirv.first(O.Fixed.code(z)), n))>

# what the parts of ./lanes_done_parts.bend give
def Goes.law() -> Type:
  @+z: X.Fixed -> X.Fixed.fine(z) -> Sigma<Nat, k => Alone.goes(z, k) & Slices.goes(z, k)>

def ahead.of(+z: X.Fixed, +b: Nat, +k: Nat, +n: Nat, h: Alone.goes(z, k) & Slices.goes(z, k),
  f: Alone.goes(z, k) -> Slices.goes(z, k) -> X.Ahead.early(True{}, False{}, Nat.add(b, k), X.Fixed.driver(z), B.Says.wants{}, X.Fixed.g(z), X.Fixed.x(z), First(z), Inputs(z), Md.Ready(Sv.Spirv.first(O.Fixed.code(z)), n))) ->
  X.Ahead(True{}, False{}, Nat.add(b, k), z, B.Says.wants{}, First(z), Inputs(z), Md.Ready(Sv.Spirv.first(O.Fixed.code(z)), n)):
  (x, y) = h
  Inr{f(x)(y)}

def ahead.at(+z: X.Fixed, bo: Sigma<Nat, b => @+k: Nat -> @+n: Nat -> Alone.goes(z, k) -> Slices.goes(z, k) ->
    X.Ahead.early(True{}, False{}, Nat.add(b, k), X.Fixed.driver(z), B.Says.wants{}, X.Fixed.g(z), X.Fixed.x(z), First(z), Inputs(z), Md.Ready(Sv.Spirv.first(O.Fixed.code(z)), n))>,
  go: Sigma<Nat, k => Alone.goes(z, k) & Slices.goes(z, k)>) ->
  Sigma<Nat, k => @+n: Nat -> X.Ahead(True{}, False{}, k, z, B.Says.wants{}, First(z), Inputs(z), Md.Ready(Sv.Spirv.first(O.Fixed.code(z)), n))>:
  (+b, f) = bo
  (+k, g) = go
  (Nat.add(b, k), +n => ahead.of(z, b, k, n, g, f(k)(n)))

# LEMMA: then the first call comes
def ahead(bo: Boot.law(), go: Goes.law()) -> Fi.Ahead.law():
  +z => +fi => ahead.at(z, bo(z)(fi), go(z)(fi))
