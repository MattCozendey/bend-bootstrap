# The premises of Frame.hop hold together on a real state
# =======================================================
#
# A program whose first block pushes the frame F and calls H. F is a fork: its block pushes G with the value that comes, and calls H. The state is that of the
# machine when H gives 5 to F: one cell in the nursery, which is the frame F on the frame that ends the turn.

import Base
import ../../tuning.bend as Tu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/run_start.bend as Rs
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./inside/sim_spec.bend as In
import ../../proofs/layout.bend as La
import ./lanes_hop_proof.bend as Hf

def F() -> Nt.Fn:
  Nt.Fn.rt{128n}

def G() -> Nt.Fn:
  Nt.Fn.rt{129n}

def H() -> Nt.Fn:
  Nt.Fn.rt{130n}

def Blocks() -> List<&2, Fl.Block>:
  [Fl.Block{Nt.Fn.rt{127n}, Fl.Way.run{}, 1n, Fl.Code.push{F(), Nil{}, Fl.Code.jump{H(), Nil{}}}},
    Fl.Block{F(), Fl.Way.frame{}, 1n, Fl.Code.push{G(), [Fl.Atom.loc{0n}], Fl.Code.jump{H(), Nil{}}}},
    Fl.Block{G(), Fl.Way.frame{}, 2n, Fl.Code.ret{Fl.Atom.loc{0n}}},
    Fl.Block{H(), Fl.Way.run{}, 0n, Fl.Code.ret{Fl.Atom.imm{Fl.Val.nat{5n}}}}]

def X() -> Ss.Fix:
  Ss.Fix{Tu.layout(), Gc.Lim.none{}, 1000n, Blocks(), Nil{}}

# The state
# ---------

def Bottom() -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Rt.Bottom.frame(), False{}}

def Waits() -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, 1024n, False{}}

def Mem() -> List<&2, Nt.Wd>:
  Nt.Mem.put([Nt.Wd.hdr{2n, F()}, Bottom()], Nt.Mem.put([Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}, Nt.Wd.none{}], Nil{}, Rt.Bottom.frame()), 1024n)

def Regs() -> Gc.Regs:
  Hp.Regs.at(Gc.Start.regs(Tu.layout()), 1026n)

def Eng() -> Hp.Eng:
  Hp.Eng{Rt.Layout.pages(Tu.layout()), 1000n, Nil{}}

def Now() -> Ss.Here:
  Ss.Here{Mem(), Regs(), Eng(), [Gc.Spot{1024n, 2n}], Nil{}}

def Call() -> Ss.Call:
  Ss.Give.call(Fl.Val.nat{5n}, [Fl.Frame{F(), Fl.Val.nil{}}])

def Words() -> List<&2, Nt.Wd>:
  [Nt.Wd.nat{5n}, Waits()]

# The premises
# ------------

def first(-A: Data, -B: Data, h: Gc.And(A, B)) -> A:
  (a, _) = h
  a

def layout() -> Gc.Layout.fine(Tu.layout()):
  first(Gc.Layout.fine(Tu.layout()), Gc.Le(Gc.Need.fixed(Tu.layout()), U32.to_nat(1050000)), La.layout())

def fine() -> Ss.Fix.fine(X()):
  (layout(), (({==}, {==}), {==}))

def live() -> Hp.Live(Tu.layout(), Gc.Lim.none{}, 1000n, Regs(), Eng(), [Gc.Spot{1024n, 2n}], Nil{}):
  (({==}, (Inl{({==}, (({==}, ({==}, {==})), ({==}, (({==}, ({==}, ({==}, {==}))), {==}))))}, ({==}, ({==}, ({==}, {==}))))), ((Unit{}, Unit{}), {==}))

def flats() -> Ah.Flats(Mem(), 1000n):
  Rs.start.flats(Tu.layout(), layout(), 1000n, {==})

def tight() -> Ss.Here.tight(X(), Now()):
  ((live(), flats()), {==})

def bottom() -> Gc.Holds.at(Gc.Tree.cell{Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.none{}}, Gc.Tree.nil{}}}}, Mem(), [Gc.Spot{1024n, 2n}], Nil{}, Gc.At.word{Bottom()}):
  ({==}, ({==}, ({==}, ({==}, Inr{Inr{({==}, ({==}, ({==}, (({==}, ({==}, ({==}, ({==}, Unit{}))))))))}}))))

def holds() -> Ss.Here.all(Now(), Ss.Call.trees(Call()), Words()):
  (Inl{({==}, {==})}, (Inl{({==}, ({==}, ({==}, ({==}, Inl{(Inl{({==}, {==})}, (({==}, {==}), (bottom(), Unit{})))}))))}, Unit{}))

# The lemma on this state, with ten calls to go
def hop() -> In.Ends(X(), Nat.add(3n, Gc.Steps(Ss.Fix.max(X()))), 3n, 10n, Ss.Call.step(Ss.Fix.bs(X()), Call()), Ss.Go.run(10n, Ss.Go.jump{F()}, Words(), Ss.Here.state(Now()), Ss.Fix.fs(X()))):
  Hf.hop()(X(), fine(), F(), Fl.Val.nat{5n}, Fl.Val.nil{}, Nil{}, {==}, Now(), tight(), Words(), holds(), Unit{}, Ss.Go.jump{F()}, {==}, {==}, 10n)
