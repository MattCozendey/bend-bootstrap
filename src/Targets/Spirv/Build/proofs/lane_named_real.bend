# The names of a program with new blocks: an example
# ==================================================
#
# A home with a frame that comes in time: with its new blocks its names are not those of the places (are_named is False), and it is fine for lanes. So the premise of ./lane_named.bend can hold where that of the ordinary compiler cannot.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../group.bend as Gb
import ../../proofs/layout.bend as La
import ./lane_named.bend as Ld
import ./lane_named_bridge.bend as Br

def Key() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(102)]

def H() -> Nt.Home:
  Nt.Home.def{Nt.Side.call{}, Key()}

def F(+u: Nat) -> Nt.Fn:
  Nt.Fn.def{Nt.Side.call{}, Key(), u}

def L(i: Nat) -> Fl.Atom:
  Fl.Atom.loc{i}

# 0: calls itself, and F(1) waits. F(1) pushes F(2), which does not need the value, and calls again with it. F(2) pushes F(3), and calls with what it has
def Bs() -> List<&2, Fl.Block>:
  [Fl.Block{F(0n), Fl.Way.run{}, 1n, Fl.Code.push{F(1n), [L(0n)], Fl.Code.jump{F(0n), [L(0n)]}}},
    Fl.Block{F(1n), Fl.Way.frame{}, 2n, Fl.Code.push{F(2n), [L(1n)], Fl.Code.jump{F(0n), [L(0n)]}}},
    Fl.Block{F(2n), Fl.Way.frame{}, 2n, Fl.Code.push{F(3n), [L(0n)], Fl.Code.jump{F(0n), [L(1n)]}}},
    Fl.Block{F(3n), Fl.Way.frame{}, 2n, Fl.Code.ret{L(1n)}}]

def New() -> List<&2, Fl.Block>:
  Gb.Blocks.early(Bs(), Gb.Blocks.hoists(Bs()))

def two() -> {List.length(&2, Fl.Block, New()) == 2n : Nat}:
  {==}

# the start calls f
def Start() -> List<&2, Fl.Block>:
  [Fl.Block{Nt.Fn.rt{Fs.Prog.start()}, Fl.Way.run{}, 1n, Fl.Code.jump{F(0n), [L(0n)]}}]

def Both() -> List<&2, Fs.Part>:
  [Fs.Part{H(), List.append(&2, Fl.Block, Bs(), New())}]

def X() -> Ss.Fix:
  Ss.Fix{Tune.layout(), Gc.Lim.none{}, U32.to_nat(65536), Start(), Both()}

def not.named() -> {Fs.Parts.are_named(Both()) == False{} : Bool}:
  {==}

def layout.of(h: Gc.And(Gc.Layout.fine(Tune.layout()), Gc.Le(Gc.Need.fixed(Tune.layout()), U32.to_nat(1050000)))) -> Gc.Layout.fine(Tune.layout()):
  (a, _) = h
  a

def named() -> Ld.Named(Start(), Both()):
  ({==}, {==})

def ok() -> Ss.T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, Start(), Fs.Parts.blocks(Both())), Fs.Prog.blocks(Fs.Prog{Start(), Both()}))):
  {==}

def fine() -> Ld.Fix.fine(X()):
  (layout.of(La.layout()), (named(), ok()))

# The premises of ./lane_named_bridge.bend
# ----------------------------------------

def Q() -> Ss.Fix:
  Ss.Fix{Tune.layout(), Gc.Lim.none{}, U32.to_nat(65536), Start(), [Fs.Part{H(), Bs()}]}

def old.ok() -> Ss.T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, Start(), Fs.Parts.blocks([Fs.Part{H(), Bs()}])), Fs.Prog.blocks(Fs.Prog{Start(), [Fs.Part{H(), Bs()}]}))):
  {==}

def old.fine() -> Ss.Fix.fine(Q()):
  (layout.of(La.layout()), (({==}, {==}), old.ok()))

def asked() -> Br.Asked(Q()):
  (({==}, Unit{}), ({==}, Unit{}))

def with.fine() -> Ld.Fix.fine(Br.With(Q())):
  Br.fine(Q(), old.fine(), asked())
