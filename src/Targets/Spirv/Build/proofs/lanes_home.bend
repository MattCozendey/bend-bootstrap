# lanes: the first lane is back at the checkpoint
# ===============================================
#
# N.Root.back of lanes_now.bend, after Back.go of ../../Machine/group.bend and the end of its turn. The program is alone with the memory m of the checkpoint, and the machine is at the function Back.fn of
# ../../../../Compiler/Runtime/lanes.bend, which loads the words of the call. Three laws make it:
#   Home.law    what the turn leaves (Leaves), and the turns that load the words (Comes), are the state
#   Loads.law   these turns
#   Goes.law    the turn with Back.go leaves this. UNFINISHED: no statement yet. For Back.go itself see ../../Machine/proofs/back_text.bend and back_flat_text.bend

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ../../tuning.bend as Tu
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_ground.bend as E
import ./lanes_boots_act.bend as Boa

# The memory of the checkpoint
# ----------------------------

# its registers, with the end e of the memory that there is now
def Regs(+y: Rt.Layout, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e: Nat, +next: Nt.Wd) -> Gc.Regs:
  Gc.Regs{Rt.Layout.start(y), Rt.Layout.lim(y), from, to, top, full, e, next}

def Space(+y: Rt.Layout, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e: Nat, +next: Nt.Wd, +olds: H.Spots()) -> S.Space:
  S.Space{Rt.Layout.start(y), Rt.Layout.lim(y), Rt.Layout.start(y), Rt.Layout.old(y), Regs(y, from, to, top, full, e, next), S.Lay{Nil{}, olds}}

def Cells(+m: H.Mem(), +s: S.Space) -> S.Cells:
  S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, s}]}

# it was a memory of one lane, whose end was at e0, and it did not get smaller. The memory of the module has e words or more
def Was(+q: Ss.Fix, +y: Rt.Layout, +m: H.Mem(), +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +e0: Nat, +next0: Nt.Wd, +g0: Hp.Eng, +e: Nat, +olds: H.Spots(), +bs: Mm.Buffers) -> Data:
  Gc.And(Ss.Here.tight(q, Ss.Here{m, Regs(y, from, to, top, full, e0, next0), g0, Nil{}, olds}), Gc.And(Gc.Le(e0, e), Gc.And(Hp.Ex(Nat, p => Gc.And({e == Nat.mul(p, N.Page.words()) : Nat}, Gc.And(Gc.Le(Rt.Layout.pages(y), p), Gc.Le(p, N.Pages.most())))),
    Hp.Ex(U32, n => Gc.And({W.Size(bs, 1) == Some{n} : Maybe<&2, U32>}, Gc.Le(e, U32.to_nat(U32.shrn(n, 1n))))))))

# What the turn leaves in the slice
# ---------------------------------

def Zeros(js: List<&2, U32>, +v: Mm.Buffers, +two: Nat) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+j, rest}:
      Gc.And(S.Link.is(v, two, j, 0), Zeros(rest, v, two))

# no work, no place, no offer, no wish, no checkpoint
def Idle.words() -> List<&2, U32>:
  [17, G.At.park(), G.At.echo(), G.At.ready(), 20, 21, 44, 45, G.At.ground(), G.At.hole(), G.At.last()]

# x: where the machine is. e: the new epoch
def Leaves(+n: Lr.Nums, +two: Nat, +e: U32, +m: H.Mem(), +s: S.Space, +x: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Cpu.saved(x, v), Gc.And(S.Control.is(v, 0, 0), N.Scan.none(v, two))), Gc.And(Zeros(Idle.words(), v, two), Gc.And(S.Link.is(v, two, G.At.epoch(), e), Gc.And(N.Class.now(v, two), Gc.And(N.Room.now(m, s, 0n), Gc.And(S.Link.is(v, two, G.At.mode(), G.Mode.off()), N.Room.keeps(m, s, 24n)))))))

# in some turns of the machine alone it comes to the start of the call c, in this memory
def Comes(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +c: Ss.Call, +m: H.Mem(), +s: S.Space, +x: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, w => Hp.Ex(Nat, j => Hp.Ex(Nt.Wd, k => Gc.And(N.Steps(j, two, x, v, z, w), N.Call.at(n, ms, top, 0n, c, k, z, w, Cells(m, s), s))))))

def Prog.marks(g: N.Prog) -> Lw.Marks():
  match g:
    case N.Prog{_, _, _, _, _, ms}:
      ms

def Prog.top(g: N.Prog) -> Nat:
  match g:
    case N.Prog{_, _, _, top, _, _}:
      top

# STATEMENT. The state after the way back. e: the epoch then, which is the new one
def Home.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+c: Ss.Call -> @+m: H.Mem() -> @+from: Nt.Wd -> @+to: Nt.Wd -> @+top: Nat -> @+full: Nat -> @+e0: Nat -> @+next0: Nt.Wd -> @+g0: Hp.Eng -> @+end: Nat -> @+next: Nt.Wd -> @+olds: H.Spots() -> @+e: U32 -> @+x: S.Cpu -> @+v: Mm.Buffers -> @+bs: Mm.Buffers ->
    {N.Prog.layout(g) == Tu.layout() : Rt.Layout} -> {E.Fix.layout(q) == N.Prog.layout(g) : Rt.Layout} -> Boa.Fits(N.Prog.two(g)) -> S.View.of(bs, 0n, N.Prog.two(g), v) -> N.Call.goes(c) -> Was(q, N.Prog.layout(g), m, from, to, top, full, e0, next0, g0, end, olds, bs) -> Se.Cells.told(N.Prog.nums(g), Prog.marks(g), bs, Cells(m, Space(N.Prog.layout(g), from, to, top, full, end, next, olds))) ->
      Leaves(N.Prog.nums(g), N.Prog.two(g), e, m, Space(N.Prog.layout(g), from, to, top, full, end, next, olds), x, v) -> Comes(N.Prog.nums(g), Prog.marks(g), Prog.top(g), N.Prog.two(g), c, m, Space(N.Prog.layout(g), from, to, top, full, end, next, olds), x, v) -> N.Root.back(g, q, e, c, bs)
