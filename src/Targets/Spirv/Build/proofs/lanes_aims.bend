# A jump puts its value into the words of the function that it enters
# ===================================================================
#
# The machine writes the values of a jump into the frame, from the word on that the instruction says, and no test looks whether the function has this word. Aims says that it has it: a fact of the compiled program. It speaks only of the words of the instruction, so it is the same for the walk and for the lane.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# how many values the jump with the word k gives
def Many(+k: U32) -> Nat:
  Bool.pick(Nat, U32.is_eq(U32.and(k, 127), 64), 2n, 1n)

# which one it is the first of
def First(+k: U32) -> U32:
  U32.shrn(k, 12n)

# the function takes n words: a goto_one says it (p) and stops when it is not so, and the other jumps name the function
def Takes(+v: Mm.Buffers, +k: U32, +p: U32, +n: U32) -> Data:
  Gc.Alt(Gc.And({U32.is_eq(U32.and(k, 255), 66) == True{} : Bool}, {n == p : U32}), Gc.And({U32.is_eq(U32.and(k, 255), 66) == False{} : Bool}, {Me.Read(v, 3, p) == Some{n} : Mu()}))

# the values of the jump at d lie in the words of the function, and a frame has room for them
def Aims(+top: Nat, d: S.Cpu, +v: Mm.Buffers) -> Data:
  match d:
    case S.Cpu{+pc, _, _, _, _}:
      Hp.Ex(U32, k => Hp.Ex(U32, p => Hp.Ex(U32, n => Gc.And(Gc.And({Me.Read(v, 3, pc) == Some{k} : Mu()}, {Me.Read(v, 3, U32.add(pc, 3)) == Some{p} : Mu()}), Gc.And(Takes(v, k, p, n), Gc.And(Gc.Le(Nat.add(Many(k), U32.to_nat(First(k))), U32.to_nat(n)), Gc.Le(U32.to_nat(n), top)))))))

def Top(g: N.Prog) -> Nat:
  match g:
    case N.Prog{_, _, _, +top, _, _}:
      top

# what the last turn of an arrival says: when its jump is sure, it aims
def Aimed(+g: N.Prog, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.Alt(Tr.Jumps(False{}, N.Prog.two(g), d, v), Aims(Top(g), d, v))

# The lane and the walk have the same program
def aims.to(+top: Nat, d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +e: {Mm.Buffers.at(v, 3) == Mm.Buffers.at(w, 3) : Maybe<&2, Mm.Buffer>}, h: Aims(top, d, v)) -> Aims(top, d, w):
  match d h:
    case S.Cpu{+pc, _, _, _, _} Tuple{+k, Tuple{+p, Tuple{+n, Tuple{Tuple{+a, +b}, Tuple{Inl{+t}, +r}}}}}:
      (k, (p, (n, (((%e : {W.Read.at(_, pc) == Some{k} : Mu()}; a), (%e : {W.Read.at(_, U32.add(pc, 3)) == Some{p} : Mu()}; b)), (Inl{t}, r)))))
    case S.Cpu{+pc, _, _, _, _} Tuple{+k, Tuple{+p, Tuple{+n, Tuple{Tuple{+a, +b}, Tuple{Inr{Tuple{+t, +q}}, +r}}}}}:
      (k, (p, (n, (((%e : {W.Read.at(_, pc) == Some{k} : Mu()}; a), (%e : {W.Read.at(_, U32.add(pc, 3)) == Some{p} : Mu()}; b)), (Inr{(t, (%e : {W.Read.at(_, p) == Some{n} : Mu()}; q))}, r)))))
