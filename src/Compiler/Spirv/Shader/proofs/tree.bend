import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../impl.bend as Sh

# The module of a shader as a tree
# ================================
#
# What the decoder gives for the words of the shader: its blocks, written from the end, so that what
# comes after a piece of code is an argument.

# Types
# -----

def Ty.void() -> Sx.Ty:
  Sx.Ty{1, Sx.Shape.void{}}

def Ty.bool() -> Sx.Ty:
  Sx.Ty{2, Sx.Shape.bool{}}

def Ty.word() -> Sx.Ty:
  Sx.Ty{3, Sx.Shape.int{False{}, False{}}}

def Ty.three() -> Sx.Ty:
  Sx.Ty{4, Sx.Shape.group{Sx.Group.vector{3}, [Sx.Member{Ty.word(), None{}}]}}

def Ty.words() -> Sx.Ty:
  Sx.Ty{5, Sx.Shape.group{Sx.Group.runtime{Some{4}}, [Sx.Member{Ty.word(), None{}}]}}

def Ty.buffer() -> Sx.Ty:
  Sx.Ty{6, Sx.Shape.group{Sx.Group.struct{}, [Sx.Member{Ty.words(), Some{0}}]}}

def Ty.to_word() -> Sx.Ty:
  Sx.Ty{9, Sx.Shape.pointer{Sx.Storage.buffer{}, Ty.word()}}

def Ty.to_var() -> Sx.Ty:
  Sx.Ty{10, Sx.Shape.pointer{Sx.Storage.function{}, Ty.word()}}

def Ty.main() -> Sx.Ty:
  Sx.Ty{11, Sx.Shape.function{Ty.void(), Nil{}}}

# Expressions
# -----------
#
# n is the next id.

def Bin.next(is_test: Bool, n: U32) -> U32:
  match is_test:
    case True{}:
      U32.inc(U32.inc(n))
    case False{}:
      U32.inc(n)

def Exp.next(e: Sh.Exp, n: U32) -> U32:
  match e:
    case Sh.Exp.k{_}:
      n
    case Sh.Exp.var{_}:
      U32.inc(n)
    case Sh.Exp.at{_, i}:
      U32.inc(U32.inc(Exp.next(i, n)))
    case Sh.Exp.op{o, x, y}:
      Bin.next(Sh.Bin.is_test(o), Exp.next(y, Exp.next(x, n)))
    case Sh.Exp.ones{x}:
      U32.inc(Exp.next(x, n))
    case Sh.Exp.pick{c, x, y}:
      U32.inc(Exp.next(y, Exp.next(x, U32.inc(Exp.next(c, n)))))
    case Sh.Exp.lane{}:
      U32.inc(U32.inc(n))

def Bin.id(is_test: Bool, n: U32) -> U32:
  match is_test:
    case True{}:
      U32.inc(n)
    case False{}:
      n

# the id of the value
def Exp.id(e: Sh.Exp, ids: Sh.Ids, n: U32) -> U32:
  match e:
    case Sh.Exp.k{x}:
      Sh.Ids.const(ids, x)
    case Sh.Exp.var{_}:
      n
    case Sh.Exp.at{_, i}:
      U32.inc(Exp.next(i, n))
    case Sh.Exp.op{o, x, y}:
      Bin.id(Sh.Bin.is_test(o), Exp.next(y, Exp.next(x, n)))
    case Sh.Exp.ones{x}:
      Exp.next(x, n)
    case Sh.Exp.pick{c, x, y}:
      Exp.next(y, Exp.next(x, U32.inc(Exp.next(c, n))))
    case Sh.Exp.lane{}:
      U32.inc(n)

def Bin.opc(o: Sh.Bin) -> Sx.Opc:
  match o:
    case Sh.Bin.add{}:
      Sx.Opc.IAdd{}
    case Sh.Bin.sub{}:
      Sx.Opc.ISub{}
    case Sh.Bin.mul{}:
      Sx.Opc.IMul{}
    case Sh.Bin.div{}:
      Sx.Opc.UDiv{}
    case Sh.Bin.mod{}:
      Sx.Opc.UMod{}
    case Sh.Bin.and{}:
      Sx.Opc.BitwiseAnd{}
    case Sh.Bin.or{}:
      Sx.Opc.BitwiseOr{}
    case Sh.Bin.xor{}:
      Sx.Opc.BitwiseXor{}
    case Sh.Bin.shl{}:
      Sx.Opc.ShiftLeftLogical{}
    case Sh.Bin.shr{}:
      Sx.Opc.ShiftRightLogical{}
    case Sh.Bin.eq{}:
      Sx.Opc.IEqual{}
    case Sh.Bin.ne{}:
      Sx.Opc.INotEqual{}
    case Sh.Bin.lt{}:
      Sx.Opc.ULessThan{}
    case Sh.Bin.ge{}:
      Sx.Opc.UGreaterThanEqual{}

def Pure(r: U32, t: Sx.Ty, o: Sx.Opc, xs: List<&2, U32>) -> Sx.Ins:
  Sx.Ins.pure{r, t, o, xs, Nil{}}

def Bin.ins(is_test: Bool, o: Sx.Opc, x: U32, y: U32, +ids: Sh.Ids, +n: U32, rest: List<&2, Sx.Ins>) -> List<&2, Sx.Ins>:
  match is_test:
    case True{}:
      Con{Pure(n, Ty.bool(), o, [x, y]), Con{Pure(U32.inc(n), Ty.word(), Sx.Opc.Select{}, [n, Sh.Ids.const(ids, 1), Sh.Ids.const(ids, 0)]), rest}}
    case False{}:
      Con{Pure(n, Ty.word(), o, [x, y]), rest}

# the pointer n to the word i of the buffer b
def Place.ins(b: U32, i: U32, ids: Sh.Ids, n: U32) -> Sx.Ins:
  Sx.Ins.chain{n, Ty.to_word(), U32.add(14, b), [Sh.Ids.const(ids, 0), i]}

# whether x is not 0, as the bool n
def Test.ins(x: U32, ids: Sh.Ids, n: U32) -> Sx.Ins:
  Pure(n, Ty.bool(), Sx.Opc.INotEqual{}, [x, Sh.Ids.const(ids, 0)])

# the instructions for the value, then rest
def Exp.ins(e: Sh.Exp, +ids: Sh.Ids, +n: U32, rest: List<&2, Sx.Ins>) -> List<&2, Sx.Ins>:
  match e:
    case Sh.Exp.k{_}:
      rest
    case Sh.Exp.var{i}:
      Con{Sx.Ins.load{n, Ty.word(), Sh.Ids.var(ids, i), False{}}, rest}
    case Sh.Exp.at{b, +i}:
      +j = Exp.next(i, n)
      Exp.ins(i, ids, n, Con{Place.ins(b, Exp.id(i, ids, n), ids, j), Con{Sx.Ins.load{U32.inc(j), Ty.word(), j, True{}}, rest}})
    case Sh.Exp.op{+o, +x, +y}:
      +j = Exp.next(x, n)
      Exp.ins(x, ids, n, Exp.ins(y, ids, j, Bin.ins(Sh.Bin.is_test(o), Bin.opc(o), Exp.id(x, ids, n), Exp.id(y, ids, j), ids, Exp.next(y, j), rest)))
    case Sh.Exp.ones{+x}:
      Exp.ins(x, ids, n, Con{Pure(Exp.next(x, n), Ty.word(), Sx.Opc.BitCount{}, [Exp.id(x, ids, n)]), rest})
    case Sh.Exp.pick{+c, +x, +y}:
      +t = Exp.next(c, n)
      +j = Exp.next(x, U32.inc(t))
      Exp.ins(c, ids, n, Con{Test.ins(Exp.id(c, ids, n), ids, t), Exp.ins(x, ids, U32.inc(t), Exp.ins(y, ids, j,
        Con{Pure(Exp.next(y, j), Ty.word(), Sx.Opc.Select{}, [t, Exp.id(x, ids, U32.inc(t)), Exp.id(y, ids, j)]), rest}))})
    case Sh.Exp.lane{}:
      Con{Sx.Ins.load{n, Ty.three(), 12, False{}}, Con{Sx.Ins.pure{U32.inc(n), Ty.word(), Sx.Opc.CompositeExtract{}, [n], [0]}, rest}}

# Code
# ----

# the rest of a block
type Tail is Data:
  Tail{code: List<&2, Sx.Ins>, merge: Sx.Merge, end: Sx.Term}

def Tail.code(t: Tail) -> List<&2, Sx.Ins>:
  match t:
    case Tail{code, _, _}:
      code

def Tail.end(t: Tail) -> Sx.Term:
  match t:
    case Tail{_, _, e}:
      e

def Tail.block(b: U32, t: Tail) -> Sx.Block:
  match t:
    case Tail{code, m, e}:
      Sx.Block{b, Nil{}, code, m, e}

def Tail.goto(b: U32) -> Tail:
  Tail{Nil{}, Sx.Merge.none{}, Sx.Term.branch{b}}

def Tail.exp(e: Sh.Exp, ids: Sh.Ids, n: U32, t: Tail) -> Tail:
  match t:
    case Tail{code, m, x}:
      Tail{Exp.ins(e, ids, n, code), m, x}

def Tail.con(i: Sx.Ins, t: Tail) -> Tail:
  match t:
    case Tail{code, m, x}:
      Tail{Con{i, code}, m, x}

def Cases.count(cs: Sh.Code, n: U32) -> U32:
  match cs:
    case Sh.Code.case{_, rest}:
      Cases.count(rest, U32.inc(n))
    case _:
      n

# the cases of a switch: i is the number of the first one, and its label comes after j
def Cases.list(cs: Sh.Code, +i: U32, +j: U32) -> List<&2, Sx.Case>:
  match cs:
    case Sh.Code.case{_, rest}:
      match i:
        case U32{+w}:
          Con{Sx.Case{Sd.Word.pad(32n, 32n, w), U32.inc(j)}, Cases.list(rest, U32.inc(U32{w}), U32.inc(j))}
    case _:
      Nil{}

def Code.next(c: Sh.Code, +n: U32) -> U32:
  match c:
    case Sh.Code.end{}:
      n
    case Sh.Code.set{_, e, d}:
      Code.next(d, Exp.next(e, n))
    case Sh.Code.put{_, i, e, d}:
      Code.next(d, U32.inc(Exp.next(e, Exp.next(i, n))))
    case Sh.Code.if{t, a, b, d}:
      Code.next(d, Code.next(b, Code.next(a, U32.add(Exp.next(t, n), 4))))
    case Sh.Code.switch{e, +cs, d}:
      Code.next(d, Code.next(cs, Cases.count(cs, U32.inc(Exp.next(e, n)))))
    case Sh.Code.case{a, cs}:
      Code.next(cs, Code.next(a, n))

# what the block that runs c has from c on, then t
def Code.body(c: Sh.Code, +ids: Sh.Ids, +n: U32, t: Tail) -> Tail:
  match c:
    case Sh.Code.end{}:
      t
    case Sh.Code.set{v, +e, d}:
      Tail.exp(e, ids, n, Tail.con(Sx.Ins.store{Sh.Ids.var(ids, v), Exp.id(e, ids, n), False{}}, Code.body(d, ids, Exp.next(e, n), t)))
    case Sh.Code.put{b, +i, +e, d}:
      +j = Exp.next(i, n)
      +p = Exp.next(e, j)
      Tail.exp(i, ids, n, Tail.exp(e, ids, j, Tail.con(Place.ins(b, Exp.id(i, ids, n), ids, p), Tail.con(Sx.Ins.store{p, Exp.id(e, ids, j), True{}},
        Code.body(d, ids, U32.inc(p), t)))))
    case Sh.Code.if{+e, _, _, _}:
      +l = Exp.next(e, n)
      Tail{Exp.ins(e, ids, n, [Test.ins(Exp.id(e, ids, n), ids, U32.add(l, 3))]), Sx.Merge.selection{l},
        Sx.Term.cond{U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)}}
    case Sh.Code.switch{+e, cs, _}:
      +l = Exp.next(e, n)
      Tail{Exp.ins(e, ids, n, Nil{}), Sx.Merge.selection{l}, Sx.Term.switch{Exp.id(e, ids, n), l, Cases.list(cs, 0, l)}}
    case Sh.Code.case{_, _}:
      t

# the other blocks of c, then rest. In a chain of cases, m is where they go on, and the label of the
# first one comes after j
def Code.blocks(c: Sh.Code, +ids: Sh.Ids, +n: U32, +m: U32, +j: U32, +t: Tail, rest: List<&2, Sx.Block>) -> List<&2, Sx.Block>:
  match c:
    case Sh.Code.end{}:
      rest
    case Sh.Code.set{_, e, d}:
      Code.blocks(d, ids, Exp.next(e, n), m, j, t, rest)
    case Sh.Code.put{_, i, e, d}:
      Code.blocks(d, ids, U32.inc(Exp.next(e, Exp.next(i, n))), m, j, t, rest)
    case Sh.Code.if{e, +a, +b, +d}:
      +l = Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Code.next(a, na)
      +nd = Code.next(b, nb)
      Con{Tail.block(U32.add(l, 1), Code.body(a, ids, na, Tail.goto(l))), Code.blocks(a, ids, na, m, j, Tail.goto(l),
        Con{Tail.block(U32.add(l, 2), Code.body(b, ids, nb, Tail.goto(l))), Code.blocks(b, ids, nb, m, j, Tail.goto(l),
          Con{Tail.block(l, Code.body(d, ids, nd, t)), Code.blocks(d, ids, nd, m, j, t, rest)})})}
    case Sh.Code.switch{e, +cs, +d}:
      +l = Exp.next(e, n)
      +na = Cases.count(cs, U32.inc(l))
      +nd = Code.next(cs, na)
      Code.blocks(cs, ids, na, l, l, t, Con{Tail.block(l, Code.body(d, ids, nd, t)), Code.blocks(d, ids, nd, m, j, t, rest)})
    case Sh.Code.case{+a, cs}:
      Con{Tail.block(U32.inc(j), Code.body(a, ids, n, Tail.goto(m))), Code.blocks(a, ids, n, m, j, Tail.goto(m),
        Code.blocks(cs, ids, Code.next(a, n), m, U32.inc(j), t, rest))}

# Shaders
# -------

def Vars.make(n: Nat, +id: U32, rest: List<&2, Sx.Ins>) -> List<&2, Sx.Ins>:
  match n:
    case 0n:
      rest
    case 1n+p:
      Con{Sx.Ins.variable{id, Ty.to_var(), None{}}, Vars.make(p, U32.inc(id), rest)}

def Vars.clear(n: Nat, +id: U32, +zero: U32, rest: List<&2, Sx.Ins>) -> List<&2, Sx.Ins>:
  match n:
    case 0n:
      rest
    case 1n+p:
      Con{Sx.Ins.store{id, zero, False{}}, Vars.clear(p, U32.inc(id), zero, rest)}

def Tail.start(+vars: U32, +ids: Sh.Ids, t: Tail) -> Tail:
  match t:
    case Tail{code, m, e}:
      Tail{Vars.make(U32.to_nat(vars), Sh.Ids.var(ids, 0), Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), code)), m, e}

# the block that asks whether there is another turn
def Loop.head(t: Sh.Exp, +ids: Sh.Ids, +h: U32) -> Sx.Block:
  +n = U32.add(h, 4)
  +e = t
  +y = Exp.next(e, n)
  Sx.Block{h, Nil{}, Exp.ins(e, ids, n, [Test.ins(Exp.id(e, ids, n), ids, y)]), Sx.Merge.loop{U32.add(h, 3), U32.add(h, 2)},
    Sx.Term.cond{y, U32.add(h, 1), U32.add(h, 3)}}

def Tail.leave() -> Tail:
  Tail{Nil{}, Sx.Merge.none{}, Sx.Term.leave{}}

# l: the label of the first block
def Shader.blocks(s: Sh.Shader, +ids: Sh.Ids, +l: U32) -> List<&2, Sx.Block>:
  match s:
    case Sh.Shader{vars, +a, +t, +b, +c}:
      +na = U32.inc(l)
      +h = Code.next(a, na)
      +nb = U32.inc(Exp.next(t, U32.add(h, 4)))
      +nc = Code.next(b, nb)
      Con{Tail.block(l, Tail.start(vars, ids, Code.body(a, ids, na, Tail.goto(h)))), Code.blocks(a, ids, na, 0, 0, Tail.goto(h),
        Con{Loop.head(t, ids, h), Con{Tail.block(U32.add(h, 1), Code.body(b, ids, nb, Tail.goto(U32.add(h, 2)))),
          Code.blocks(b, ids, nb, 0, 0, Tail.goto(U32.add(h, 2)), Con{Tail.block(U32.add(h, 2), Tail.goto(h)),
            Con{Tail.block(U32.add(h, 3), Code.body(c, ids, nc, Tail.leave())), Code.blocks(c, ids, nc, 0, 0, Tail.leave(), Nil{})}})}})}

def Shader.ks(s: Sh.Shader) -> List<&2, U32>:
  match s:
    case Sh.Shader{_, a, t, b, c}:
      Sh.Code.ks(c, Sh.Code.ks(b, Sh.Exp.ks(t, Sh.Code.ks(a, [0, 1]))))

def Ids.of(+ks: List<&2, U32>) -> Sh.Ids:
  Sh.Ids{ks, U32.add(Sh.Id.consts(), U32.from_nat(List.length(&2, U32, ks)))}

def Shader.vars(s: Sh.Shader) -> U32:
  match s:
    case Sh.Shader{n, _, _, _, _}:
      n

def Shader.ids(s: Sh.Shader) -> Sh.Ids:
  Ids.of(Shader.ks(s))

# the function main of the shader
def Shader.main(+s: Sh.Shader) -> Sx.Fun:
  +ids = Shader.ids(s)
  Sx.Fun{13, Ty.main(), Nil{}, Shader.blocks(s, ids, Sh.Ids.var(ids, Shader.vars(s)))}

# Modules
# -------

def Consts.of(ks: List<&2, U32>, +id: U32, t: Tr.Tree<Sx.Const>) -> Tr.Tree<Sx.Const>:
  match ks:
    case Nil{}:
      t
    case Con{U32{w}, rest}:
      Consts.of(rest, U32.inc(id), Tr.Tree.set(Sx.Const, t, id, Sx.Const{Ty.word(), Sx.Val.w32{w}}))

def Global.buffer(+b: U32) -> Sx.Global:
  Sx.Global{U32.add(14, b), Sx.Ty{8, Sx.Shape.pointer{Sx.Storage.buffer{}, Ty.buffer()}}, Ty.buffer(), Sx.Storage.buffer{}, None{}, Some{b}, None{}}

# the four buffers and the number of the lane, the last one first
def Globals() -> List<&2, Sx.Global>:
  [Global.buffer(3), Global.buffer(2), Global.buffer(1), Global.buffer(0),
    Sx.Global{12, Sx.Ty{7, Sx.Shape.pointer{Sx.Storage.input{}, Ty.three()}}, Ty.three(), Sx.Storage.input{}, None{}, None{}, Some{28}}]

# words: how many the module has
def Shader.module(words: Nat, +s: Sh.Shader) -> Sx.Module:
  Sx.Module{words, 13, Sx.Three{1, 1, 1}, False{}, Consts.of(Shader.ks(s), Sh.Id.consts(), Tr.Tree.none{}), Globals(), [Shader.main(s)]}
