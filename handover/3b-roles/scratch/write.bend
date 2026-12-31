import Base
import ../src/Shared/shared.bend as Sd
import ../src/Book/impl.bend as Bk
import ../src/Program/impl.bend as Pg
import ../src/Compiler/Names/impl.bend as Tr
import ../src/Compiler/Native/impl.bend as Nt
import ../src/Compiler/Runtime/impl.bend as Rt
import ../src/Compiler/Flow/impl.bend as Fl
import ../src/Compiler/Select/impl.bend as Sl
import ../src/Targets/shared/roles/names.bend as Nm
import ../src/Targets/shared/roles/block.bend as Bl
import ../src/Targets/shared/roles/codec.bend as Cd
import ./body.bend as Bo

def Bs() -> Data:
  List<&2, Word(8n)>

def B() -> Nat:
  127n

def Ns() -> Nm.Names:
  Nm.Names.of(Nm.Seen{Nm.Keys.all(Nm.Labels.known(), Tr.Trie.empty{}), Tr.Trie.empty{}, Nil{}})

def Labels.all(ks: List<&2, Nm.Name()>, +ns: Nm.Names) -> List<&2, Bo.Label>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Con{Bo.Label{Nm.Names.label(ns, k), k}, Labels.all(rest, ns)}

def S0() -> Nt.State:
  Nt.State{Nil{}, [Nt.Wd.adr{200n}], 1n, 1n, Nil{}}

type Out is Data:
  Out.row{x: Maybe<&2, Bo.Item>}
  Out.no{}
  Out.bad{}

def Out.of(r: Nt.Res, +a: Nat) -> Out:
  match r:
    case Nt.Res.ret{Nt.Wd.num{n}, Nt.State{m, _, pages, _, _}}:
      Out.row{Maybe.bind(&2, Bs(), Bo.Item, Nt.Mem.bytes(n, 0n, a, m, pages), bs => Bo.Body.is(Bo.Names{Labels.all(Nm.Labels.known(), Ns()), Nil{}}, Nil{}, bs))}
    case Nt.Res.ret{Nt.Wd.none{}, _}:
      Out.no{}
    case _:
      Out.bad{}

# c binds the value in the local n
def row(c: Nt.Ins -> Nt.Ins, +n: Nat, m: Nat) -> Out:
  Out.of(Nt.Ins.run(100n, c(Bl.Block.write(B(), Rt.A(300n), Rt.L(n), m, Nt.Ins.ret{Rt.L(1n+n)})), Nil{}, S0(), Bl.Block.funs(B(), Ns())), 300n)

# written, read, and written again
def back(c: Nt.Ins -> Nt.Ins, +n: Nat, m: Nat) -> Out:
  Out.of(Nt.Ins.run(200n, c(Bl.Block.write(B(), Rt.A(300n), Rt.L(n), m, Nt.Ins.call{Bl.Code.read(B()), [Rt.A(300n), Rt.N(0n), Rt.L(1n+n), Rt.A(500n)],
    Bl.Block.write(B(), Rt.A(600n), Rt.L(2n+n), 20n, Nt.Ins.ret{Rt.L(3n+n)})})), Nil{}, S0(), Bl.Block.funs(B(), Ns())), 600n)

def V(v: Fl.Val) -> Nt.Exp:
  Rt.W(Sl.Wd.of(v))

def nat(n: Nat) -> Fl.Val:
  Fl.Val.nat{n}

def b9() -> Fl.Val:
  Fl.Val.word{8n, Sd.Byte.from_u32(9)}

def node(c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.cell{Nt.Cell.pair{Bk.Quan.Q1{}}, [V(Fl.Val.u32{4000000007}), V(b9())], Nt.Ins.cell{Nt.Cell.ctor{Pg.Program.name.con(), 2n}, [V(nat(5n)), Rt.L(0n)], c}}

def node.val() -> Fl.Val:
  Fl.Val.ctor{Pg.Program.name.con(), Fl.Val.con{nat(5n), Fl.Val.con{Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.u32{4000000007}, b9()}, Fl.Val.nil{}}}}

def w.node() -> {row(node, 1n, 4n) == Out.row{Some{Bo.Item.val{node.val()}}} : Out}:
  {==}

def w.small() -> {row(node, 1n, 3n) == Out.no{} : Out}:
  {==}

def three(c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.cell{Nt.Cell.con{}, [V(nat(2n)), V(nat(3n))], Nt.Ins.cell{Nt.Cell.con{}, [V(nat(1n)), Rt.L(0n)], c}}

def w.three() -> {row(three, 1n, 6n) == Out.row{Some{Bo.Item.val{Fl.Val.con{nat(1n), Fl.Val.con{nat(2n), Fl.Val.con{nat(3n), Fl.Val.nil{}}}}}}} : Out}:
  {==}

def w.three.small() -> {row(three, 1n, 5n) == Out.no{} : Out}:
  {==}

def one(v: Fl.Val, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.let{V(v), c}

def w.true() -> {row(c => one(Fl.Val.ctor{Nt.Name.bool(True{}), Fl.Val.nil{}}, c), 0n, 0n) == Out.row{Some{Bo.Item.val{Fl.Val.ctor{Nt.Name.bool(True{}), Fl.Val.nil{}}}}} : Out}:
  {==}

def w.lab() -> {row(c => one(Fl.Val.lab{Nt.Name.succ()}, c), 0n, 0n) == Out.row{Some{Bo.Item.val{Fl.Val.lab{Nt.Name.succ()}}}} : Out}:
  {==}

def w.rfl() -> {row(c => one(Fl.Val.rfl{}, c), 0n, 0n) == Out.row{Some{Bo.Item.val{Fl.Val.rfl{}}}} : Out}:
  {==}

def w.opq() -> {row(c => one(Fl.Val.opq{}, c), 0n, 0n) == Out.row{Some{Bo.Item.val{Fl.Val.opq{}}}} : Out}:
  {==}

def w.nil() -> {row(c => one(Fl.Val.nil{}, c), 0n, 0n) == Out.row{Some{Bo.Item.val{Fl.Val.nil{}}}} : Out}:
  {==}

def w.bits3() -> {row(c => one(Fl.Val.word{3n, Sd.Word.from_nat(3n, 5n)}, c), 0n, 0n) == Out.row{Some{Bo.Item.val{Fl.Val.word{3n, Sd.Word.from_nat(3n, 5n)}}}} : Out}:
  {==}

def w.bits32() -> {row(c => one(Fl.Val.word{32n, Sd.Word.from_nat(32n, 77n)}, c), 0n, 0n) == Out.row{Some{Bo.Item.val{Fl.Val.word{32n, Sd.Word.from_nat(32n, 77n)}}}} : Out}:
  {==}

def w.odd() -> {row(c => one(Fl.Val.odd{Nt.Name.succ()}, c), 0n, 0n) == Out.no{} : Out}:
  {==}

def w.fun() -> {row(c => one(Fl.Val.fun{Nt.Fn.rt{3n}, Fl.Val.nil{}}, c), 0n, 0n) == Out.no{} : Out}:
  {==}

def r.node() -> {back(node, 1n, 4n) == Out.row{Some{Bo.Item.val{node.val()}}} : Out}:
  {==}

def r.three() -> {back(three, 1n, 6n) == row(three, 1n, 6n) : Out}:
  {==}

def r.true() -> {back(c => one(Fl.Val.ctor{Nt.Name.bool(True{}), Fl.Val.nil{}}, c), 0n, 0n) == Out.row{Some{Bo.Item.val{Fl.Val.ctor{Nt.Name.bool(True{}), Fl.Val.nil{}}}}} : Out}:
  {==}

def r.lab() -> {back(c => one(Fl.Val.lab{Nt.Name.succ()}, c), 0n, 0n) == Out.row{Some{Bo.Item.val{Fl.Val.lab{Nt.Name.succ()}}}} : Out}:
  {==}

def r.rfl() -> {back(c => one(Fl.Val.rfl{}, c), 0n, 0n) == Out.row{Some{Bo.Item.val{Fl.Val.rfl{}}}} : Out}:
  {==}

def r.opq() -> {back(c => one(Fl.Val.opq{}, c), 0n, 0n) == Out.row{Some{Bo.Item.val{Fl.Val.opq{}}}} : Out}:
  {==}

def r.bits3() -> {back(c => one(Fl.Val.word{3n, Sd.Word.from_nat(3n, 5n)}, c), 0n, 0n) == Out.row{Some{Bo.Item.val{Fl.Val.word{3n, Sd.Word.from_nat(3n, 5n)}}}} : Out}:
  {==}

def r.bits32() -> {back(c => one(Fl.Val.word{32n, Sd.Word.from_nat(32n, 77n)}, c), 0n, 0n) == Out.row{Some{Bo.Item.val{Fl.Val.word{32n, Sd.Word.from_nat(32n, 77n)}}}} : Out}:
  {==}

# a constructor of the child 1 and a number: with the children 8 and 9 it is con(9, 5)
def kids(c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.store{Rt.A(400n), 0n, V(nat(8n)), Nt.Ins.store{Rt.A(401n), 0n, V(nat(9n)), Nt.Ins.store{Rt.A(Bl.Kids.at()), 0n, Rt.A(400n), c}}}

# the row: child 1, nat 5, constructor of 2
def child.row(c: Nt.Ins) -> Nt.Ins:
  Cd.Word.put(Rt.A(300n), Rt.N(0n), Cd.Exp.u32(1), Cd.Exp.u32(17), Cd.Word.put(Rt.A(300n), Rt.N(8n), Cd.Exp.u32(5), Cd.Exp.u32(7),
    Cd.Word.put(Rt.A(300n), Rt.N(16n), Cd.Exp.u32(Nm.Names.label(Ns(), Pg.Program.name.con())), Cd.Exp.u32(518), c)))

def r.child() -> {Out.of(Nt.Ins.run(200n, kids(child.row(Nt.Ins.call{Bl.Code.read(B()), [Rt.A(300n), Rt.N(0n), Rt.N(24n), Rt.A(500n)],
    Bl.Block.write(B(), Rt.A(600n), Rt.L(0n), 20n, Nt.Ins.ret{Rt.L(1n)})})), Nil{}, S0(), Bl.Block.funs(B(), Ns())), 600n) ==
    Out.row{Some{Bo.Item.val{Fl.Val.ctor{Pg.Program.name.con(), Fl.Val.con{nat(9n), Fl.Val.con{nat(5n), Fl.Val.nil{}}}}}}} : Out}:
  {==}

# must fail
def bad() -> {row(node, 1n, 4n) == Out.no{} : Out}:
  {==}
