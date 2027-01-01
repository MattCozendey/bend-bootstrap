import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/dispatch.bend as Ds
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/facts.bend as F
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/shader.bend as S
import ../../Shader/proofs/labels.bend as La
import ../impl.bend as Ma
import ../group.bend as G
import ./checks.bend as Ck
import ./ks.bend as Ks
import ./group_turn.bend as Gt

# The shader of the lane machine is right
# =======================================
#
# What a lane needs of the module to run its shader (S.Shader.ok, and that each block is found at its label): our solver computes it, in parts. The
# constants are written out, else each use of one computes them again. They change with ../group.bend; `ids` says that they are the ones of the shader.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Constants() -> List<&2, U32>:
  [0, 1, 64, 256, 4, 5, 2, 8, 16, 4294967295, 151, 7, 6, 9, 10, 128, 20, 21, 22, 103, 44, 45, 48, 90, 50, 47, 96, 97, 87, 104, 80, 81, 84, 17, 105, 52,
    24, 31, 109, 29, 49, 119, 100, 82, 3, 65535, 2047, 32, 107, 65, 123, 30, 106, 55, 34, 54, 57, 89, 42, 62, 2105344, 4194304, 18, 63, 101, 2104832, 40,
    255, 15, 102, 86, 8192, 1919, 270336, 269824, 28, 524288, 26, 1918, 384, 121, 120, 122, 11, 67, 69, 71, 73, 75, 77, 79, 1920, 66, 19, 68, 70, 23, 72,
    25, 74, 27, 76, 12, 13, 78, 14, 33, 35, 36, 37, 38, 39, 127, 4294967288, 4294967231, 8336, 8208, 656, 3344, 16777215, 2192, 16777216, 98, 99, 56,
    1664, 400, 60, 61, 59, 58, 88, 262144, 2097152, 512, 320, 192, 41, 131071, 2147483648, 2147483647, 2139095040, 8388607, 254, 2143289344, 1000, 132,
    126, 873, 8388608, 1048576, 131072, 65536, 32768, 16384, 4096, 2048, 1024, 367, 1258291200, 1065353216, 150, 158, 91, 92, 93, 94, 95]

def Ids() -> Sh.Ids:
  Sh.Ids{Constants(), 186}

def ids() -> {Tt.Shader.ids(G.Group.shader()) == Ids() : Sh.Ids}:
  {==}

# the variable with the number of groups, which is the last id before the code; the label of the first block; and the last id of the steps that start a dispatch
def Wide() -> U32:
  273

def Label() -> U32:
  274

def Last() -> U32:
  277

# what S.Shader.ok looks at in a lane
def F0() -> F.Fix:
  Ck.Fix0(Ids(), Label(), S.Made.ss(87n, Ck.First()))

def A() -> Sh.Code:
  Ks.A(G.Group.shader())

def Turns() -> Sh.Code:
  Ks.B(G.Group.shader())

def Z() -> Sh.Code:
  Ks.Z(G.Group.shader())

# the label of the loop, the first id of a pass, and the first one of the end
def Loop() -> U32:
  Tt.Code.next(A(), 278)

def Pass() -> U32:
  U32.inc(Tt.Exp.next(Ma.V(Ma.Run()), U32.add(Loop(), 4)))

def End() -> U32:
  Tt.Code.next(Turns(), Pass())

def ok.vars() -> Yes(C.Vars.ok(F0())):
  {==}

def ok.start() -> Yes(C.Code.ok(A(), False{}, F0(), 278)):
  {==}

def ok.loop.head() -> Yes(X.Exp.ok(Ma.V(Ma.Run()), F0(), U32.add(Loop(), 4), Nil{}) && (F.New(Tt.Exp.next(Ma.V(Ma.Run()), U32.add(Loop(), 4)), F.Fix.n0(F0()), [Tt.Exp.id(Ma.V(Ma.Run()), F.Fix.ids(F0()), U32.add(Loop(), 4))]) && E.Const.ok(F0(), 0))):
  {==}

# The pass, in its parts
# ----------------------

def Else(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, _, b, _}:
      b
    case _:
      Ma.End()

def Then(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, a, _, _}:
      a
    case _:
      Ma.End()

def Test(c: Sh.Code) -> Sh.Exp:
  match c:
    case Sh.Code.if{t, _, _, _}:
      t
    case _:
      Ma.K(0)

def Boards() -> Sh.Code:
  Then(Turns())

def Turn() -> Sh.Code:
  Else(Turns())

def Late() -> Sh.Code:
  Else(Boards())

def pass.parts() -> {Turns() == Sh.Code.if{Test(Turns()), Boards(), Turn(), Ma.End()} : Sh.Code}:
  {==}

def boards.parts() -> {Boards() == Sh.Code.if{Test(Boards()), Then(Boards()), Late(), Ma.End()} : Sh.Code}:
  {==}

def late.parts() -> {Late() == Sh.Code.if{Test(Late()), Then(Late()), Else(Late()), Ma.End()} : Sh.Code}:
  {==}

# where the first branch of a test begins that begins at n
def In(t: Sh.Exp, n: U32) -> U32:
  U32.add(Tt.Exp.next(t, n), 4)

def Head(+t: Sh.Exp, +n: U32) -> Data:
  Yes(X.Exp.ok(t, F0(), n, Nil{}) && (F.New(U32.add(Tt.Exp.next(t, n), 3), F.Fix.n0(F0()), [Tt.Exp.id(t, F.Fix.ids(F0()), n)]) && E.Const.ok(F0(), 0)))

def N1() -> U32:
  In(Test(Turns()), Pass())

def N2() -> U32:
  In(Test(Boards()), N1())

def N3() -> U32:
  In(Test(Late()), Tt.Code.next(Then(Boards()), N2()))

def pass.head() -> Head(Test(Turns()), Pass()):
  {==}

def boards.head() -> Head(Test(Boards()), N1()):
  {==}

def late.head() -> Head(Test(Late()), Tt.Code.next(Then(Boards()), N2())):
  {==}

def ok.board() -> Yes(C.Code.ok(Then(Boards()), False{}, F0(), N2())):
  {==}

def ok.decide() -> Yes(C.Code.ok(Then(Late()), False{}, F0(), N3())):
  {==}

def ok.park() -> Yes(C.Code.ok(Else(Late()), False{}, F0(), Tt.Code.next(Then(Late()), N3()))):
  {==}

# A turn, in its parts
# --------------------

def Slice(c: Sh.Code) -> Sh.Code:
  G.Group.slice(c)

def Cases(os: List<&2, Ma.Op>) -> Sh.Code:
  Slice(G.Group.cases(os))

def Select() -> Sh.Exp:
  Ma.And(Ma.V(Ma.Code()), Ma.K(127))

# what comes after the operation
def Late.part() -> Sh.Code:
  Slice(Gt.Group.tail())

def All() -> Sh.Code:
  Ks.Seq(Cases(Ks.Ops1()), Ks.Seq(Cases(Ks.Ops2()), Ks.Seq(Cases(Ks.Ops3()), Cases(Ks.Ops4()))))

def turn.parts() -> {Turn() == Ks.Seq(Slice(Ks.Turn.head()), Sh.Code.switch{Select(), All(), Late.part()}) : Sh.Code}:
  {==}

# where the head of a turn begins, the switch, the parts of its cases, and what comes after them
def T1() -> U32:
  Tt.Code.next(Boards(), N1())

def T2() -> U32:
  Tt.Code.next(Slice(Ks.Turn.head()), T1())

def T3() -> U32:
  Tt.Cases.count(All(), U32.inc(Tt.Exp.next(Select(), T2())))

def T4() -> U32:
  Tt.Code.next(Cases(Ks.Ops1()), T3())

def T5() -> U32:
  Tt.Code.next(Cases(Ks.Ops2()), T4())

def T6() -> U32:
  Tt.Code.next(Cases(Ks.Ops3()), T5())

def T7() -> U32:
  Tt.Code.next(All(), T3())

def ok.head() -> Yes(C.Code.ok(Slice(Ks.Turn.head()), False{}, F0(), T1())):
  {==}

def ok.select() -> Yes(X.Exp.ok(Select(), F0(), T2(), Nil{})):
  {==}

def ok.ops1() -> Yes(C.Code.ok(Cases(Ks.Ops1()), True{}, F0(), T3())):
  {==}

def ok.ops2() -> Yes(C.Code.ok(Cases(Ks.Ops2()), True{}, F0(), T4())):
  {==}

def ok.ops3() -> Yes(C.Code.ok(Cases(Ks.Ops3()), True{}, F0(), T5())):
  {==}

def ok.ops4() -> Yes(C.Code.ok(Cases(Ks.Ops4()), True{}, F0(), T6())):
  {==}

def ok.after() -> Yes(C.Code.ok(Late.part(), False{}, F0(), T7())):
  {==}

# a chain of cases after another one
def ok.chain(c: Sh.Code, +k: Sh.Code, +f: F.Fix, +n: U32, +hc: Yes(C.Code.ok(c, True{}, f, n)), hk: Yes(C.Code.ok(k, True{}, f, Tt.Code.next(c, n)))) -> Yes(C.Code.ok(Ks.Seq(c, k), True{}, f, n)):
  match c:
    case Sh.Code.end{}:
      hk
    case Sh.Code.case{+a, +rest}:
      +na = Tt.Code.next(a, n)
      +c1 = C.Code.ok(a, False{}, f, n)
      +c2 = C.Code.ok(rest, True{}, f, na)
      K.and.i(c1, C.Code.ok(Ks.Seq(rest, k), True{}, f, na), K.and.l(c1, c2, hc), ok.chain(rest, k, f, na, K.and.r(c1, c2, hc), hk))
    case Sh.Code.set{+v, +e, +d}:
      K.ff(Yes(C.Code.ok(Ks.Seq(Sh.Code.set{v, e, d}, k), True{}, f, n)), hc)
    case Sh.Code.put{+b, +i, +e, +d}:
      K.ff(Yes(C.Code.ok(Ks.Seq(Sh.Code.put{b, i, e, d}, k), True{}, f, n)), hc)
    case Sh.Code.if{+t, +a, +b, +d}:
      K.ff(Yes(C.Code.ok(Ks.Seq(Sh.Code.if{t, a, b, d}, k), True{}, f, n)), hc)
    case Sh.Code.switch{+e, +cs, +d}:
      K.ff(Yes(C.Code.ok(Ks.Seq(Sh.Code.switch{e, cs, d}, k), True{}, f, n)), hc)

def ok.all() -> Yes(C.Code.ok(All(), True{}, F0(), T3())):
  ok.chain(Cases(Ks.Ops1()), Ks.Seq(Cases(Ks.Ops2()), Ks.Seq(Cases(Ks.Ops3()), Cases(Ks.Ops4()))), F0(), T3(), ok.ops1(),
    ok.chain(Cases(Ks.Ops2()), Ks.Seq(Cases(Ks.Ops3()), Cases(Ks.Ops4())), F0(), T4(), ok.ops2(), ok.chain(Cases(Ks.Ops3()), Cases(Ks.Ops4()), F0(), T5(), ok.ops3(), ok.ops4())))

def ok.turn() -> Yes(C.Code.ok(Turn(), False{}, F0(), T1())):
  Ck.ok.code.eq(Turn(), Ks.Seq(Slice(Ks.Turn.head()), Sh.Code.switch{Select(), All(), Late.part()}), False{}, F0(), T1(), turn.parts(),
    Ck.ok.seq(Slice(Ks.Turn.head()), Sh.Code.switch{Select(), All(), Late.part()}, F0(), T1(), ok.head(), Ck.ok.sw(Select(), All(), Late.part(), F0(), T2(), ok.select(), ok.all(), ok.after())))

def ok.end() -> Yes(C.Code.ok(Z(), False{}, F0(), End())):
  {==}

def fresh() -> Yes(Ck.Fresh.u(Ck.Shader.labels(G.Group.shader(), Last()), Tr.Tree.none{})):
  {==}

# The parts together
# ------------------

def code.eq(+c: Sh.Code, +d: Sh.Code, +n: U32, e: {c == d : Sh.Code}, h: Yes(C.Code.ok(d, False{}, F0(), n))) -> Yes(C.Code.ok(c, False{}, F0(), n)):
  %Equal.sym(Sh.Code, c, d, e) : Yes(C.Code.ok(_, False{}, F0(), n))
  h

def ok.late() -> Yes(C.Code.ok(Late(), False{}, F0(), Tt.Code.next(Then(Boards()), N2()))):
  code.eq(Late(), Sh.Code.if{Test(Late()), Then(Late()), Else(Late()), Ma.End()}, Tt.Code.next(Then(Boards()), N2()), late.parts(),
    Ck.ok.if(Test(Late()), Then(Late()), Else(Late()), Ma.End(), F0(), Tt.Code.next(Then(Boards()), N2()), late.head(), ok.decide(), ok.park(), {==}))

def ok.boards() -> Yes(C.Code.ok(Boards(), False{}, F0(), N1())):
  code.eq(Boards(), Sh.Code.if{Test(Boards()), Then(Boards()), Late(), Ma.End()}, N1(), boards.parts(), Ck.ok.if(Test(Boards()), Then(Boards()), Late(), Ma.End(), F0(), N1(), boards.head(), ok.board(), ok.late(), {==}))

def ok.pass() -> Yes(C.Code.ok(Turns(), False{}, F0(), Pass())):
  code.eq(Turns(), Sh.Code.if{Test(Turns()), Boards(), Turn(), Ma.End()}, Pass(), pass.parts(), Ck.ok.if(Test(Turns()), Boards(), Turn(), Ma.End(), F0(), Pass(), pass.head(), ok.boards(), ok.turn(), {==}))

def closed() -> Yes(S.Shader.ok(A(), Ma.V(Ma.Run()), Turns(), Z(), F0(), Last())):
  Ck.ok.shader(A(), Ma.V(Ma.Run()), Turns(), Z(), F0(), Last(), ok.vars(), ok.start(), Ck.ok.loop(Ma.V(Ma.Run()), Turns(), F0(), Loop(), ok.loop.head(), ok.pass()), ok.end())

# LEMMA: for each lane f with the ids and the variables of this module
def ok(+f: F.Fix, e: {Ck.Clean(f) == F0() : F.Fix}) -> Yes(S.Shader.ok(A(), Ma.V(Ma.Run()), Turns(), Z(), f, Last())):
  Ck.ok.of(A(), Ma.V(Ma.Run()), Turns(), Z(), f, F0(), Last(), Last(), e, {==}, closed())

# Each block at its label
# -----------------------

def Tail(ls: List<&2, U32>) -> List<&2, U32>:
  match ls:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# the labels after the first block are new, and none is that of the first block of the dispatch
def fresh.rest() -> Yes(Ck.Fresh.u(Tail(Ck.Shader.labels(G.Group.shader(), Last())), Tr.Tree.set(Unit, Tr.Tree.none{}, Label(), Unit{}))):
  {==}

def Rest() -> List<&2, Sx.Block>:
  S.Shader.rest(A(), Ma.V(Ma.Run()), Turns(), Z(), Ids(), Last())

def rest.labels() -> {Ck.Labels(Rest()) == Tail(Ck.Shader.labels(G.Group.shader(), Last())) : List<&2, U32>}:
  Equal.cong(List<&2, U32>, List<&2, U32>, ls => Tail(ls), Ck.Labels(Tt.Shader.blocks(G.Group.shader(), Ids(), Last())), Ck.Shader.labels(G.Group.shader(), Last()), Ck.shader.labels.eq(G.Group.shader(), Ids(), Last()))

def rest.fresh(+ps: List<&2, Sx.Phi>, +code: List<&2, Sx.Ins>, +g: Sx.Merge, +x: Sx.Term) -> Yes(La.Fresh(Rest(), La.With(Sx.Block{Label(), ps, code, g, x}, Tr.Tree.none{}))):
  +t = La.With(Sx.Block{Label(), ps, code, g, x}, Tr.Tree.none{})
  Equal.trans(Bool, La.Fresh(Rest(), t), Ck.Fresh.u(Ck.Labels(Rest()), Ck.Units(t)), True{}, Ck.fresh.eq(Rest(), t),
    (%Equal.sym(List<&2, U32>, Ck.Labels(Rest()), Tail(Ck.Shader.labels(G.Group.shader(), Last())), rest.labels()) : {Ck.Fresh.u(_, Ck.Units(t)) == True{} : Bool};
      %Equal.sym(Tr.Tree<Unit>, Ck.Units(t), Tr.Tree.set(Unit, Tr.Tree.none{}, Label(), Unit{}), Ck.units.with(Sx.Block{Label(), ps, code, g, x}, Tr.Tree.none{})) : {Ck.Fresh.u(Tail(Ck.Shader.labels(G.Group.shader(), Last())), _) == True{} : Bool};
      fresh.rest()))

# LEMMA: a lane whose code has these blocks, after a first one with the label 274, finds each of them
def placed(+f: F.Fix, +ps: List<&2, Sx.Phi>, +code: List<&2, Sx.Ins>, +g: Sx.Merge, +x: Sx.Term, c: {La.Code.blocks(F.Fix.c(f)) == Ds.Blocks.by_label(Con{Sx.Block{Label(), ps, code, g, x}, Rest()}, Tr.Tree.none{}) : La.Blocks()}) -> C.Placed(Rest(), f):
  La.placed.go(Rest(), La.With(Sx.Block{Label(), ps, code, g, x}, Tr.Tree.none{}), f, Ds.Blocks.by_label(Rest(), La.With(Sx.Block{Label(), ps, code, g, x}, Tr.Tree.none{})), {==}, c, rest.fresh(ps, code, g, x))
