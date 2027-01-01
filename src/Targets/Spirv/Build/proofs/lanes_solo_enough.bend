# A free driver, and memory enough: no turn of the first module ends with no memory
# ==================================================================================
#
# Next.law of ./lanes_solo_call.bend says of a turn that it may leave the status 5, and not why. It can not say it: the road behind it (Turns.law of ./lanes_turns.bend) is for a program of which nothing is known about the memory. Enough.law, OPEN, says it: the program stays in its limit, the limit leaves 16
# pages of the most that the driver has, and the driver gave each time what it was asked for, when it had as much. Then the status is not 5, and a question for more memory
# is one that Asks allows.

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/run_memory.bend as Rm
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/state.bend as St
import ../../tuning.bend as Tn
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_live.bend as V
import ./lanes_solo_call.bend as Ca
import ./lanes_x2_reserve.bend as Rv

def Ends(s: Fl.Step) -> Data:
  match s:
    case Fl.Step.next{_}:
      Empty
    case _:
      Unit

# The turn that starts at s ends, and never has more than l words on the way
def Lives(+bs: S.Blocks(), +s: Fl.Step, +l: Nat) -> Data:
  Hp.Ex(Nat, n => Gc.And(Ends(Fl.State.run(n, bs, s)), Gc.Le(Fs.Run.words(n, bs, s), l)))

# THE LIMIT of the program: l words that live, and m0 that one block asks for
def Limited(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +l: Nat, +m0: Nat) -> Data:
  Gc.And(Gc.And({Ss.Fix.q(fx) == Rm.Bounds(l, m0) : Gc.Lim}, Gc.And(Gc.Lim.grants(Tn.layout(), Ss.Fix.q(fx), Ss.Fix.max(fx), Nil{}), Rv.Leaves(Ss.Fix.q(fx), Ss.Fix.max(fx)))), Gc.And(Gc.Le(Fs.Blocks.room(N.Prog.blocks(g)), m0), Lives(N.Prog.blocks(g), s, l)))

# THE DRIVER has most pages for each buffer. The program asks in v for y more of the buffer b, which has p. When p + y are not more than most, there are as many in w, or more
def Gives(+most: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.Alt(S.Control.is(v, 0, 0), Hp.Ex(U32, b => Hp.Ex(U32, y => Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(S.Control.is(v, 3, b), S.Control.is(v, 4, y)), Gc.And(Gc.And(N.Pages.are(v, b, p), N.Pages.are(w, b, q)),
    Gc.Alt(Gc.Lt(most, Nat.add(U32.to_nat(p), U32.to_nat(y))), Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(q))))))))))

# Goes.go of ./lanes_solo_call.bend, and each answer is one of such a driver
def Goes.go(j: Nat, +most: Nat, +waits: Bool, +last: Bool, +g: N.Prog, +vs: B.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  match j:
    case 0n:
      Ca.Goes.go(0n, waits, last, g, vs, v, d, w, hs)
    case 1n+k:
      Gc.Alt(Hp.Ex(B.Vars(), ws => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Gc.And(Ca.Unseen(N.Prog.two(g), vs, v), Gc.And(N.Turned(N.Prog.two(g), vs, v, ws, u), N.Inside(0n, g, ws, u))),
        Gc.And({hs == List.append(&2, N.Half, N.Turn.half(ws, u), gs) : N.Halfs()}, Goes.go(k, most, False{}, last, g, ws, u, d, w, gs)))))),
        Hp.Ex(Mm.Buffers, u => Hp.Ex(Bool, b => Gc.And(Gc.And(Gives(most, v, u), Gc.And(N.Break.puts(v, u, N.Prog.two(g)), Gc.And(N.Break.next(waits, v, u, b), N.Served(0n, v, u)))), Goes.go(k, most, b, last, g, vs, u, d, w, hs)))))

# Stand of ./lanes_solo_call.bend with such a walk
def Stand(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Ca.Calls(g, s, c), Gc.And(Ca.Space(g, fx, m, x), Ca.Places(g, m, x, v))), Gc.And(N.Scan.none(v, N.Prog.two(g)), Hp.Ex(S.Cpu, x0 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Nt.Wd, w => Hp.Ex(Nat, j => Hp.Ex(Bool, la =>
    Gc.And(Gc.And(N.Scan.none(u, N.Prog.two(g)), N.Prog.calls(g, 0n, c, w, x0, u, B.One(m, x), x)), Goes.go(j, Ss.Fix.max(fx), False{}, la, g, S.Cpu.vars(x0, Gr.U(N.Prog.two(g))), u, z, v, hs)))))))))

# THE QUESTION for more memory. The first one is for the pages of a leap: a driver may say no to it, and the program goes on. Else the program asks for so few that what it counts then is not more than the limit needs. A question for more words of the arrays (the buffer 2) may get a no too: then the program makes a tree
def Asks(+w: Mm.Buffers, +l: Nat, +m0: Nat) -> Data:
  Hp.Ex(U32, b => Hp.Ex(U32, y => Gc.And(Gc.And(S.Control.is(w, 3, b), S.Control.is(w, 4, y)), Gc.Alt({U32.is_eq(b, 1) == False{} : Bool}, Hp.Ex(Nat, n => Gc.And(St.Counts(True{}, w, 1, Nu.n16(), n),
    Gc.Alt({U32.to_nat(y) == Rt.Layout.leap(Tn.layout()) : Nat}, Gc.Le(Nat.mul(Nat.add(n, U32.to_nat(y)), Nt.Page.words()), Gc.Need.words(Tn.layout(), l, m0)))))))))

# OPEN. The premises are those of Next.law, with the limit
def Enough.law() -> Type:
  @+g: N.Prog -> @+fx: Ss.Fix -> @+s: Fl.Step -> @+l: Nat -> @+m0: Nat -> @+c: Ss.Call -> @+m: Ca.Words() -> @+x: S.Space -> @+hs: N.Halfs() -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+vs: B.Vars() -> @+i: U32 ->
    @+ws: B.Vars() -> @+y: S.Cpu -> @+w: Mm.Buffers -> @+q: U32 ->
      V.Never(N.Prog.blocks(g), s) -> Ac.Fits(N.Prog.two(g)) -> Ca.Home(g, fx, v) -> Limited(g, fx, s, l, m0) -> S.Placed(z) -> Stand(g, fx, s, c, m, x, hs, z, v) -> S.Control.is(v, 0, 0) -> B.Runs(vs, N.Prog.two(g), z, i) ->
        Ca.Turns(N.Prog.two(g), i, vs, v, ws, y, w, q) -> Gc.And({U32.is_eq(q, 5) == False{} : Bool}, Gc.Alt({U32.is_eq(q, 4) == False{} : Bool}, Asks(w, l, m0)))
