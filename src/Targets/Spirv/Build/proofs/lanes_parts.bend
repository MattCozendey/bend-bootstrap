# The two modules of a program with forks, as the host takes them
# ================================================================
#
# Built of ./lanes_x2.bend asks that Sv.Spirv.part gives a part for the words of each module. It does: they are valid (../../Machine/proofs/wait_valid.bend and
# ../../Machine/proofs/group_sound.bend), they decode, and their buffers are those that the host has.

import Base
import ../../Model/impl.bend as Sv
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/decode.bend as De
import ../../Model/shared/valid.bend as Va
import ../../Model/shared/dispatch.bend as Ds
import ../../Machine/group.bend as G
import ../../Machine/proofs/dispatch_valid.bend as Dv
import ../../Machine/proofs/wait_valid.bend as Wv
import ../../Machine/proofs/group_sound.bend as Gs
import ../../Machine/proofs/group_tree.bend as Gt
import ../../Link/proofs/decode_prog.bend as Dp

def Part(+m: Sx.Module) -> Sv.Spirv.Part:
  Sv.Spirv.Part{m, Ds.Code.of(m)}

def bound(+words: Nat, s: Dv.Whole) -> {Sv.Spirv.are_bound(Va.Globals.bindings(Sv.Spirv.globals(Dv.Module(words, s)))) == True{} : Bool}:
  match s:
    case Dv.Whole{_, _, _, _, _, _, _}:
      {==}

# the words are a parameter, so that nobody computes them
def part(+ws: List<&2, U32>, +s: Dv.Whole, +v: {Va.Module.is_valid(ws, [1852399981, 0]) == True{} : Bool}, +d: {De.Module.decode(ws, [1852399981, 0]) == Some{Dv.Module(List.length(&2, U32, ws), s)} : Maybe<&2, Sx.Module>}) ->
  {Sv.Spirv.part(ws) == Some{Part(Dv.Module(List.length(&2, U32, ws), s))} : Maybe<&2, Sv.Spirv.Part>}:
  Dp.part.of(ws, Dv.Module(List.length(&2, U32, ws), s), v, d, bound(List.length(&2, U32, ws), s))

def Wait() -> Sv.Spirv.Part:
  Part(Dv.Module(List.length(&2, U32, G.Wait.words()), Wv.Whole()))

def Group() -> Sv.Spirv.Part:
  Part(Dv.Module(List.length(&2, U32, G.Group.words()), Gs.Whole()))

# LAW: the module that a program with forks starts in
def wait() -> {Sv.Spirv.part(G.Wait.words()) == Some{Wait()} : Maybe<&2, Sv.Spirv.Part>}:
  part(G.Wait.words(), Wv.Whole(), Wv.valid(), Wv.tree())

# LAW: the module of all lanes
def group() -> {Sv.Spirv.part(G.Group.words()) == Some{Group()} : Maybe<&2, Sv.Spirv.Part>}:
  part(G.Group.words(), Gs.Whole(), Gs.valid(), Gt.tree())
