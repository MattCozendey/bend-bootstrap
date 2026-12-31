# The premises of Turns.law on a state that is written down
# =========================================================
#
# UNFINISHED. The state of ./lanes_arrives_real.bend: the first lane at the call of A, in 18 pages. Here is what Stands of ./lanes_turns.bend asks beside N.Prog.calls: the words of the frame, the places, the engine and the buffers.
# NOT YET: Regs.fit, since the word 28 of control is 0 there, where a real lane has the place of its old space (Reg.slide of ../../Machine/group.bend); Lane.tight; and Prog.has, for which the buffer 3 must have the code of a program.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as Rg
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_turns_way.bend as Tu
import ./lanes_follow.bend as Fo
import ./lanes_real_offer.bend as Ro
import ./lanes_arrives_real.bend as Re

def Place() -> Bl.Where:
  Bl.Where{Rg.Places{1024n, 1472n, 1536n}, Nil{}, Nil{}, 64n, 24n, None{}}

def Engine() -> Hp.Eng:
  Hp.Eng{18n, N.Pages.most(), Nil{}}

def calls() -> N.Prog.calls(Ro.Prog(), 0n, Re.Call(), Ro.Bottom(), Ro.Cpu(6), Re.Bs(), Re.Cs(), Re.Root()):
  Re.call()

def words() -> Tu.Words.at(Ro.Prog(), Ro.Cpu(6), Re.Bs(), Re.Args()):
  (False{}, (({==}, {==}), Re.args()))

def place() -> Bl.Where.is(0n, N.Prog.layout(Ro.Prog()), Re.Cs(), Re.Root(), Place()):
  ({==}, ({==}, ({==}, ({==}, Inl{({==}, {==})}))))

def engine() -> Tu.Engine.is(0n, Place(), Re.Bs(), Engine()):
  ((18n, ({==}, ({==}, ({==}, ((Re.at(32, 18, {==}), Re.at(33, 0, {==})), (Re.at(34, 18, {==}), Re.at(35, 0, {==}))))))), {==})

def buffers() -> Tu.Buffers.fit(0n, N.Prog.two(Ro.Prog()), Re.Bs(), Re.Mem()):
  (({==}, {==}), ({==}, (Unit{}, ((18, (({==}, {==}), {==})), (1, (({==}, {==}), {==}))))))
