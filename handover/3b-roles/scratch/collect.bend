import Base
import ../src/Compiler/Native/impl.bend as Nt
import ../src/Compiler/Runtime/impl.bend as Rt
import ../src/Compiler/Flow/impl.bend as Fl
import ../src/Compiler/Select/impl.bend as Sl
import ../src/Targets/shared/roles/collect.bend as Co

# a small memory: a nursery of 16 words from 1024 on
def Y() -> Rt.Layout:
  Rt.Layout{1024, 16, 4, 8, 1, 1, 1000, 7n}

def V(n: Nat) -> Nt.Exp:
  Rt.W(Sl.Wd.of(Fl.Val.nat{n}))

def regs() -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{1024n}, Nt.Wd.adr{1036n}, Nt.Wd.adr{1040n}, Nt.Wd.adr{1100n}, Nt.Wd.adr{1040n}, Nt.Wd.adr{1100n}, Nt.Wd.adr{8192n}, Nt.Wd.nil{}]

type Out is Data:
  Out{a: Nt.Wd, b: Nt.Wd}
  Out.bad{}

def Out.of(r: Nt.Res) -> Out:
  match r:
    case Nt.Res.ret{Nt.Wd.nat{a}, Nt.State{m, _, _, _, _}}:
      Out{Nt.Wd.nat{a}, Nt.Mem.get(m, 30n)}
    case _:
      Out.bad{}

def pair(a: Nat, b: Nat, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.cell{Nt.Cell.con{}, [V(a), V(b)], c}

# the state 7, 8 and the word 3, 4 with a dead cell between; then room for 3 words. After it the
# state gives 8 and the word gives 4
def go(fs: List<&2, Nt.Fun>) -> Out:
  Out.of(Nt.Ins.run(400n, pair(7n, 8n, Nt.Ins.set{Nt.Reg.next(), Rt.L(0n), pair(1n, 2n, pair(3n, 4n, Rt.Go(Sl.Rt.collect(1n), [Rt.L(2n), Rt.N(3n), Rt.W(Nt.Wd.hdr{0n, Nt.Fn.rt{200n}})])))}),
    Nil{}, Nt.State{Nil{}, regs(), 1n, 1n, Nil{}}, Con{Rt.Def(200n, 1n, pair(20n, 21n, pair(22n, 23n, Nt.Ins.store{Rt.A(30n), 0n, Nt.Exp.load{Rt.Reg(Nt.Reg.next()), 1n}, Nt.Ins.ret{Nt.Exp.load{Rt.L(0n), 1n}}}))), fs}))

def kept() -> {go(Co.Funs.collect(Rt.Runtime.funs.of(Y()))) == Out{Nt.Wd.nat{4n}, Nt.Wd.nat{8n}} : Out}:
  {==}

# must fail: the collection of the runtime does not keep the state
def bad() -> {go(Rt.Runtime.funs.of(Y())) == Out{Nt.Wd.nat{4n}, Nt.Wd.nat{8n}} : Out}:
  {==}
