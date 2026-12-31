# The walk of the state meets the next call
# =========================================
#
# UNFINISHED: statements, no proof. For each jump that ends a call (Own.next of ./lanes_next_call.bend): the state says of a lane that it made some turns since its call c (N.Since). When one more turn comes to the start of a function
# of the program, then this is the start of the call e that the program makes there: the machine, its words, its memory and its watched forks are as N.Prog.calls says it, and Flow goes from c to e.
# NOT EACH START IS A NEW CALL: after a collection the function starts again, and Rt.eval, Rt.apply and Rt.call go over into one another where Flow makes no step. Then the call goes on (Later), and the lane has no fork yet: so the walk of the state gets one turn longer (lanes_since.bend).
#
#   Next        what is so at a call d that the lane comes to from the call c, with one block of Flow
#   First.law   a premise here. When a lane is at the start of a function, it came to the next call, or it has no fork and will come to the next call or to the end. Turns.law of ./lanes_turns.bend and Block.law of
#               ./lanes_block.bend give the call; that a lane with a fork is at no start before it is new
#   Meets.law   the law that a jump uses. The walk may go through more calls than one, as long as it has no fork (N.Since.go): so Flow goes from c to e by some blocks

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../Model/shared/memory.bend as Mm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_turns.bend as Tu
import ./lanes_quits.bend as Qt

# Blocks
# ------

# From the start of the call c, where Flow is at s, to the state u, which goes over into the call d by one step: as Ends.call of ./lanes_block.bend. It is Far of ./lanes_far.bend, but for Ends.in: u may also evaluate a pair, and then
# d is Rt.eval of its value, which is no call at the end of a block. Rt.eval, Rt.apply and Rt.call may go over into one another with no step of Flow: such a call is no new one here, for Flow stands where it was
def Goes(+bs: S.Blocks(), +i: Nat, +u: Fl.State, +s: Fl.Step, +d: Ss.Call) -> Data:
  Gc.And(Ss.Path(i, bs, s, u), Gc.And({Fl.State.step(bs, u) == Ss.Call.step(bs, d) : Fl.Step}, Th.Ends.in(u, d)))

# from the call c to the call e by n blocks, each of which ends with a good call
def Blocks(n: Nat, +bs: S.Blocks(), +c: Ss.Call, +e: Ss.Call) -> Data:
  match n:
    case 0n:
      {c == e : Ss.Call}
    case 1n+k:
      Hp.Ex(Ss.Call, d => Gc.And(Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Goes(bs, i, u, Ss.Call.step(bs, c), d))), Gc.And({Ss.Call.is_good(d) == True{} : Bool}, Blocks(k, bs, d, e))))

# no run from c on is wrong: of M.Right, for a call of a real task (never of ./lanes_jump_proof.bend)
def Never(+x: Ss.Fix, +c: Ss.Call) -> Type:
  Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c)) -> Empty

# The next call
# -------------

# as Tu.Stands, for some place, some words and some engine
def Here(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space) -> Data:
  Hp.Ex(Bl.Where, p => Hp.Ex(Hp.Eng, e => Hp.Ex(Gc.Tree, zs => Hp.Ex(Bl.Words(), ws => Hp.Ex(Ss.Go, o => Tu.Stands(g, x, l, c, z, v, cs, s, p, e, zs, ws, o))))))

# The lane is at the call d: the machine z, the slice u, the memory m of now and the space s. hs: the forks that it pushed since the call before, which all wait at d. The places of others are as they were in cs
def At(+g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +d: Ss.Call, +z: S.Cpu, +u: Mm.Buffers, +m: Bl.Words(), +s: S.Space, +hs: N.Halfs()) -> Data:
  Gc.And(Hp.Ex(Nt.Wd, w => Gc.And(N.Prog.calls(g, l, d, w, z, u, S.Cells.with(cs, m), s), Bl.Forks.at(hs, N.Prog.nums(g), d, m, w, 0n))),
    Gc.And(N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs)), Here(g, x, l, d, z, u, S.Cells.with(cs, m), s)))

# after n blocks
def Next(+n: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +cs: S.Cells, +d: Ss.Call, +z: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs()) -> Data:
  Gc.And(Blocks(n, N.Prog.blocks(g), c, d), Hp.Ex(Bl.Words(), m => Hp.Ex(S.Space, s => At(g, x, l, cs, d, z, u, m, s, hs))))

# the steps as are one part of the way: the lane goes on, one step or more, to the next call, or to the end of the run
def Later(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tu.Acts()) -> Data:
  Gc.Alt(Hp.Ex(Tu.Act, a => Hp.Ex(Tu.Acts(), r => Hp.Ex(Ss.Call, d => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs =>
    Gc.And(Tu.Way(List.append(&2, Tu.Act, as, Con{a, r}), N.Prog.two(g), z, v, z2, u, hs), Next(1n, g, x, l, c, cs, d, z2, u, hs)))))))),
      Hp.Ex(Nt.Res, r => Gc.And(Qt.Is.end(r, l), Tu.Ends(g, l, z, v, cs, as, r))))

# some first steps bs of as came to the next call
def Arrived(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tu.Acts()) -> Data:
  Hp.Ex(Tu.Acts(), bs => Hp.Ex(Tu.Acts(), r => Hp.Ex(Ss.Call, d => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And({as == List.append(&2, Tu.Act, bs, r) : Tu.Acts()},
    Gc.And(Gc.Le(1n, List.length(&2, Tu.Act, bs)), Gc.And(Tu.Way(bs, N.Prog.two(g), z, v, z2, u, hs), Next(1n, g, x, l, c, cs, d, z2, u, hs))))))))))

# PREMISE: a lane at the call c made the steps as, one or more, and is at the start of a function
def First.law() -> Type:
  @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+as: Tu.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() ->
    Here(g, x, l, c, z, v, cs, s) -> Never(x, c) -> Tu.Way(as, N.Prog.two(g), z, v, zh, vh, hh) -> Gc.Le(1n, List.length(&2, Tu.Act, as)) -> {N.Enters(g, zh) == True{} : Bool} ->
      Gc.Alt(Arrived(g, x, l, c, z, v, cs, as), Gc.And({hh == Nil{} : N.Halfs()}, Later(g, x, l, c, z, v, cs, as)))

# the lane is at z2 and u, at no new call: it is still in the call d, to which it came by n blocks, none when d is c
def Still(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +cs: S.Cells, +z2: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(Nat, n => Hp.Ex(Ss.Call, d => Hp.Ex(S.Cpu, z1 => Hp.Ex(Mm.Buffers, v1 => Hp.Ex(Bl.Words(), m => Hp.Ex(S.Space, s => Hp.Ex(Tu.Acts(), as => Gc.And(Blocks(n, N.Prog.blocks(g), c, d), Gc.And(At(g, x, l, cs, d, z1, v1, m, s, Nil{}),
    Gc.And(Tu.Way(as, N.Prog.two(g), z1, v1, z2, u, Nil{}), Later(g, x, l, d, z1, v1, S.Cells.with(cs, m), as)))))))))))

# LAW. zh, vh, hh: where the lane is by the state, j steps after c, and the forks that it pushed since. One more turn comes to the start of a function: there the lane is at a call, or it is still in one, and has no fork
def Meets.law() -> Type:
  @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+j: Nat -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+last: Bool -> @+hh: N.Halfs() ->
    @+ws: List<&2, U32> -> @+u: Mm.Buffers -> @+z2: S.Cpu -> Here(g, x, l, c, z, v, cs, s) -> Never(x, c) -> N.Since(j, g, z, v, zh, vh, last, hh) ->
      N.Turned(S.Cpu.vars(zh, Gr.U(N.Prog.two(g))), vh, ws, u) -> {N.Turn.half(ws, u) == Nil{} : N.Halfs()} -> S.Vars.cpu(ws, z2) -> {N.Enters(g, z2) == True{} : Bool} ->
        Gc.Alt(Hp.Ex(Nat, n => Hp.Ex(Ss.Call, e => Next(1n+n, g, x, l, c, cs, e, z2, u, hh))), Gc.And({hh == Nil{} : N.Halfs()}, Still(g, x, l, c, cs, z2, u)))
