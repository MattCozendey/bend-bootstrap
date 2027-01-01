# A call of a lane that ends with nothing
# =======================================
#
# UNFINISHED: the statement only. Turns.law of lanes_block.bend is about a function that comes to another call. Here it has no result, or there is no more memory. Then the turns come to a return
# that is in no call, with this status. What the lane does with it:
#   for an offer       it gives up: lent of ../../Machine/proofs/group_quits.bend, proven. The host gets no question
#   for the program    it is the return of one lane, and the code of the turn (../../Link/impl.bend) asks the host for the end. In a turn with many lanes the first lane goes back to its
#                      checkpoint when there is no more memory (Asked of ../../Machine/group.bend)
# A function that gets another number of words than it takes is a trap. The machine says 6 to the host at once. For the first lane that is the end of the program. NOT SAID HERE: a lane that works
# for an offer. The machine of today does not make it give up, and it goes on behind that instruction in the next dispatch.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as Mr
import ../../Link/proofs/rel.bend as Lr
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_block.bend as Bl
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_placed.bend as Pd
import ./lanes_words.bend as Lw

# r is the end of a function that comes to no other call. t: whether it may be a trap
def Is.end(r: Nt.Res, +t: Nat) -> Data:
  match r:
    case Nt.Res.ret{+w, _}:
      Gc.Alt({w == Nt.Status.none() : Nt.Wd}, {w == Nt.Status.memory() : Nt.Wd})
    case Nt.Res.trap{}:
      {t == 0n : Nat}
    case _:
      Empty

# the function has made no array, or it is the first lane: as Bl.Same.arrays
def End.arrays(+l: Nat, +m: Bl.Words(), r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{_, Nt.State{+k, _, _, _, _}}:
      Gc.Alt({l == 0n : Nat}, {Nt.Mem.get(k, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd})
    case _:
      Unit

# the machine z is before a return of the word w, and is in no call of the runtime
def Returns(+n: Lr.Nums, +two: Nat, z: S.Cpu, +u: Mm.Buffers, +w: Nt.Wd) -> Data:
  match z:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      Hp.Ex(Gt.Vars(), xs => Hp.Ex(U32, lo => Hp.Ex(U32, hi => Gc.And({sp == 1 : U32}, Gc.And(Gt.Runs(Ks.Turn.head(), 0, 0, S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two)), u, xs, u),
        Gc.And(Mr.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, u, 69), Gc.And(Mr.Is(Ma.X(), xs, u, lo), Gc.And(Mr.Is(Ma.XH(), xs, u, hi), Lr.Is(n, w, lo, hi)))))))))

# where the machine is at the end r. Before a return the lane asks for nothing: the turn that comes next does that return, and the frame 0 says where it goes
def Quits(+g: N.Prog, +l: Nat, +z: S.Cpu, +u: Mm.Buffers, r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{+w, _}:
      Gc.And(Gc.And(S.Control.is(u, 0, 0), N.Ground.frame(l, N.Prog.nums(g), Pd.Top(g), u)), Returns(N.Prog.nums(g), N.Prog.two(g), z, u, w))
    case Nt.Res.trap{}:
      {Me.Read(u, 0, 0) == Some{6} : Maybe<&2, U32>}
    case _:
      Empty

# m are the words of the memory in the buffers u
def Memory.is(g: N.Prog, +m: Bl.Words(), +u: Mm.Buffers) -> Data:
  match g:
    case N.Prog{_, +n, _, _, _, +ms}:
      Lw.Words(m, n, ms, u, 1, 0n)

# LAW, open: when the function of the call c in Native ends with nothing, some turns of the machine on the slice v come to that end, and the places of the others stay.
# No turn at all when the code of c is only this return
def Quits.law() -> Type:
  @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+n: Nat -> @+w: Nt.Wd -> @+r: Nt.Res ->
    {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()} -> N.Prog.calls(g, l, c, w, z, v, cs, s) -> Bl.Where.is(l, N.Prog.layout(g), cs, s, p) ->
      Bl.Lane.tight(x, p, Bl.Space.here(s, S.Cells.mem(cs), e), zs) -> Bl.Lane.all(p, Bl.Space.here(s, S.Cells.mem(cs), e), Ss.Call.trees(c), ws) -> {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>} -> {Ss.Go.suits(o, c) == True{} : Bool} ->
        {r == Ss.Go.run(n, o, ws, Bl.Lane.state(p, Bl.Space.here(s, S.Cells.mem(cs), e)), Bl.Lane.fs(x)) : Nt.Res} -> Is.end(r, l) -> End.arrays(l, S.Cells.mem(cs), r) ->
          Hp.Ex(Nat, i => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Bl.Words(), m => Hp.Ex(N.Halfs(), hs => Gc.And(N.Walk(i, N.Prog.two(g), z, v, z2, u, hs),
            Gc.And(Quits(g, l, z2, u, r), Gc.And(Memory.is(g, m, u), N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs))))))))))
