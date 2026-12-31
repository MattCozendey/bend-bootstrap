import Base
import ../src/Shared/shared.bend as Sd
import ../src/Shared/bittree.bend as Bt
import ../src/Compiler/Names/impl.bend as Tr
import ../src/Compiler/Native/impl.bend as Nt
import ../src/Compiler/Runtime/impl.bend as Rt
import ../src/Compiler/Runtime/program.bend as Rup
import ../src/Compiler/Flow/impl.bend as Fl
import ../src/Compiler/Select/impl.bend as Sl
import ../src/Compiler/Select/forks.bend as Fk
import ../src/Targets/Spirv/Link/spec.bend as Ls
import ../src/Targets/Spirv/tuning.bend as Tune
import ../src/Targets/shared/roles/names.bend as Nm
import ../src/Targets/shared/roles/codec.bend as Cd
import ../src/Targets/shared/roles/block.bend as Bl
import ../src/Targets/shared/roles/cut.bend as Cu

def Bs() -> Data:
  List<&2, Word(8n)>

# the start function has 127, the frame that writes the result 128, the block functions follow
def B() -> Nat:
  129n

def Ns() -> Nm.Names:
  Nm.Names.of(Nm.Seen{Nm.Keys.all(Nm.Labels.known(), Tr.Trie.empty{}), Tr.Trie.empty{}, Nil{}})

def H() -> Nt.Home:
  Nt.Home.def{Nt.Side.call{}, Nt.Name.lt()}

def Fn(u: Nat) -> Nt.Fn:
  Nt.Home.fn(H(), u)

def u32(x: U32) -> Fl.Atom:
  Fl.Atom.imm{Fl.Val.u32{x}}

def add(a: Fl.Atom, b: Fl.Atom, c: Fl.Code) -> Fl.Code:
  Fl.Code.op{Fl.Op.prim{Nt.Prim.u32_add{}, a, b}, c}

def Loc(i: Nat) -> Fl.Atom:
  Fl.Atom.loc{i}

# 0: f(x) = g(x) + g(x + 10) + x;  1: g(x) = x + 1;  2: F, with x;  3: G, with the first value and x
def blocks() -> List<&2, Fl.Block>:
  [Fl.Block{Fn(0n), Fl.Way.run{}, 1n, Fl.Code.push{Fn(2n), [Loc(0n)], Fl.Code.jump{Fn(1n), [Loc(0n)]}}},
    Fl.Block{Fn(1n), Fl.Way.run{}, 1n, add(Loc(0n), u32(1), Fl.Code.ret{Loc(1n)})},
    Fl.Block{Fn(2n), Fl.Way.frame{}, 2n, add(Loc(1n), u32(10), Fl.Code.push{Fn(3n), [Loc(0n), Loc(1n)], Fl.Code.jump{Fn(1n), [Loc(2n)]}})},
    Fl.Block{Fn(3n), Fl.Way.frame{}, 3n, add(Loc(0n), Loc(1n), add(Loc(3n), Loc(2n), Fl.Code.ret{Loc(4n)}))}]

def Funs.find(fs: List<&2, Nt.Fun>, +f: Nt.Fn) -> Maybe<&2, Nt.Fun>:
  match fs:
    case Nil{}:
      None{}
    case Con{Nt.Fun{+g, n, c}, rest}:
      Bool.pick(Maybe<&2, Nt.Fun>, Nt.Fn.is_eq(f, g), Some{Nt.Fun{g, n, c}}, Funs.find(rest, f))

def Cut.of(x: Maybe<&2, Nt.Fun>, s: Maybe<&2, Cu.Site>, u: Nat, e: Cu.End) -> Maybe<&2, Nt.Fun>:
  match x s:
    case Some{f} Some{Cu.Site{_, g, _}}:
      Cu.Fun.cut(f, Fn(u), g, e)
    case _ _:
      None{}

def Mask.of(s: Maybe<&2, Cu.Site>) -> U32:
  match s:
    case Some{Cu.Site{_, _, m}}:
      m
    case None{}:
      0

def site() -> Maybe<&2, Cu.Site>:
  Cu.Arm.site(Fn(2n), 2n, Fk.Frames.arms(Fk.Frames.at(Fk.Frames.index(blocks(), Bt.BitTree.none{}), Fn(2n)), [0n]))

# v, k: end with the row of v
def Fun.end(+y: Rt.Layout) -> Nt.Fun:
  Rt.Def(128n, 2n, Nt.Ins.let{Rt.Exp.free(y), Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.L(2n), Rt.N(12100n))], Rt.If1(Nt.Test.none{}, Rt.L(3n), Rt.Ret(Nt.Status.memory()),
    Bl.Block.write(B(), Rt.L(2n), Rt.L(0n), 4000n, Rt.If1(Nt.Test.none{}, Rt.L(4n), Rt.Ret(Nt.Status.none()),
      Nt.Ins.store{Rt.A(0n), 0n, Nt.Exp.op{Nt.Op.slot{}, Rt.L(2n), Rt.L(4n)}, Rt.Ret(Nt.Status.ok())})))}})

# p, n: read the row in the n bytes at p, then c, with the value in the local 2
def Fun.run(c: Nt.Ins) -> Nt.Fun:
  Rt.Def(Rt.Rt.run(), 2n, Nt.Ins.call{Bl.Code.read(B()), [Rt.L(0n), Rt.N(0n), Rt.L(1n), Rt.Plus(Rt.Reg(Nt.Reg.hp()), Rt.Op1(Nt.Op.words{}, Rt.L(1n)))],
    Rt.If1(Nt.Test.none{}, Rt.L(2n), Rt.Ret(Nt.Status.none()), c)})

def echo() -> Nt.Ins:
  Rt.Go(128n, [Rt.L(2n), Rt.A(0n)])

# the cell of F with x = 5 under the frame that ends
def frame(c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.cell{Nt.Cell.frame{}, [Rt.W(Nt.Wd.hdr{2n, Nt.Fn.rt{128n}}), Rt.W(Nt.Wd.none{})],
    Nt.Ins.cell{Nt.Cell.frame{}, [Rt.W(Nt.Wd.hdr{3n, Fn(2n)}), Rt.L(3n), Cd.Exp.u32(5)], c}}

# A gives 100, and the row has the value of B
def value() -> Nt.Ins:
  frame(Nt.Ins.jump{Fn(4n), [Cd.Exp.u32(100), Rt.L(4n), Rt.L(2n)]})

# the value of A is not there, and B gives its value to the frame that ends
def work() -> Nt.Ins:
  frame(Nt.Ins.jump{Fn(5n), [Rt.W(Nt.Wd.opq{}), Rt.L(4n), Rt.L(3n)]})

# F as always, after A gave 100
def plain() -> Nt.Ins:
  frame(Nt.Ins.jump{Fn(2n), [Cd.Exp.u32(100), Rt.L(4n)]})

def Runtime.with(fs: List<&2, Nt.Fun>, +r: Nt.Fun) -> List<&2, Nt.Fun>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Nt.Fun{+f, n, c}, rest}:
      Con{Bool.pick(Nt.Fun, Nt.Fn.is_eq(f, Nt.Fn.rt{Rt.Rt.run()}), r, Nt.Fun{f, n, c}), Runtime.with(rest, r)}

def Maybe.list(a: Maybe<&2, Nt.Fun>, b: Maybe<&2, Nt.Fun>) -> List<&2, Nt.Fun>:
  match a b:
    case Some{x} Some{y}:
      [x, y]
    case _ _:
      Nil{}

def cuts(+fs: List<&2, Nt.Fun>) -> List<&2, Nt.Fun>:
  List.append(&2, Nt.Fun, fs, Maybe.list(Cut.of(Funs.find(fs, Fn(2n)), site(), 4n, Cu.End.value{}), Cut.of(Funs.find(fs, Fn(2n)), site(), 5n, Cu.End.frame{})))

def source(c: Nt.Ins) -> Rup.Source:
  Rup.Source{Runtime.with(Rt.Runtime.funs(~Tune.layout()), Fun.run(c)), Con{Rt.Def(Rt.Rt.start(), 2n, Rt.Ret(Nt.Status.none())), Con{Fun.end(Tune.layout()), Bl.Block.funs(B(), Ns())}},
    [Nt.Part{H(), cuts(Sl.Home.funs(~Tune.limits(), blocks()))}]}

def module(c: Nt.Ins) -> Bs():
  Maybe.default(&2, Bs(), Ls.Source.bytes(source(c), 65536), Nil{})

def label.bytes(+x: U32) -> Bs():
  [Sd.Byte.from_u32(x), Sd.Byte.from_u32(U32.shrn(x, 8n)), Sd.Byte.from_u32(U32.shrn(x, 16n)), Sd.Byte.from_u32(U32.shrn(x, 24n))]

# the names of all known labels as 4 bytes each, in the order of the list
def Labels.bytes(ks: List<&2, Nm.Name()>, +ns: Nm.Names) -> Bs():
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      List.append(&2, Word(8n), label.bytes(Nm.Names.label(ns, k)), Labels.bytes(rest, ns))

def pick(n: Nat) -> Bs():
  match n:
    case 0n:
      module(echo())
    case 1n:
      module(value())
    case 2n:
      module(work())
    case 3n:
      module(plain())
    case 4n:
      Labels.bytes(Nm.Labels.known(), Ns())
    case _:
      label.bytes(Mask.of(site()))

# the first byte says which module
def main(i: Bs()) -> Bs():
  match i:
    case Con{b, _}:
      pick(Word.to_nat(8n, b))
    case Nil{}:
      Nil{}
