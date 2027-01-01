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
import ./wait_ids.bend as Gi

# The shader of the first module of a program with forks is right
# ==============================================================
#
# As ./group_ok.bend: the code around the turns is another one, and the turn is that of the machine.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Constants() -> List<&2, U32>:
  Gi.Constants()

def Ids() -> Sh.Ids:
  Sh.Ids{Gi.Constants(), Gi.Base()}

# the variables and the two that a dispatch adds
def Slots() -> Nat:
  2n+Gi.Vars()

def ids() -> {Tt.Shader.ids(G.Wait.shader()) == Ids() : Sh.Ids}:
  {==}

# the variable with the number of groups, which is the last id before the code; the label of the first block; and the last id of the steps that start a dispatch
def Wide() -> U32:
  U32.add(Gi.Base(), U32.add(Gi.Count(), 2))

def Label() -> U32:
  U32.inc(Wide())

def Last() -> U32:
  U32.add(Wide(), 4)

# what S.Shader.ok looks at in a lane
def F0() -> F.Fix:
  Ck.Fix0(Ids(), Label(), S.Made.ss(Slots(), Ck.First()))

def A() -> Sh.Code:
  Ks.A(G.Wait.shader())

def Turns() -> Sh.Code:
  Ks.B(G.Wait.shader())

def Z() -> Sh.Code:
  Ks.Z(G.Wait.shader())

# the label of the loop, the first id of a pass, and the first one of the end
def Loop() -> U32:
  Tt.Code.next(A(), U32.inc(Last()))

def Pass() -> U32:
  U32.inc(Tt.Exp.next(Ma.V(Ma.Run()), U32.add(Loop(), 4)))

def End() -> U32:
  Tt.Code.next(Turns(), Pass())

def ok.vars() -> Yes(C.Vars.ok(F0())):
  {==}

def ok.start() -> Yes(C.Code.ok(A(), False{}, F0(), U32.inc(Last()))):
  {==}

def ok.loop.head() -> Yes(X.Exp.ok(Ma.V(Ma.Run()), F0(), U32.add(Loop(), 4), Nil{}) && (F.New(Tt.Exp.next(Ma.V(Ma.Run()), U32.add(Loop(), 4)), F.Fix.n0(F0()), [Tt.Exp.id(Ma.V(Ma.Run()), F.Fix.ids(F0()), U32.add(Loop(), 4))]) && E.Const.ok(F0(), 0))):
  {==}

# A turn, in its parts
# --------------------

def Cases(os: List<&2, Ma.Op>) -> Sh.Code:
  Ma.Ops.cases(os)

def Select() -> Sh.Exp:
  Ma.And(Ma.V(Ma.Code()), Ma.K(127))

# what comes after the operation
def Late.part() -> Sh.Code:
  Ma.Tested(Ks.Turn.tail())

def All() -> Sh.Code:
  Ks.Seq(Cases(Ks.Ops1()), Ks.Seq(Cases(Ks.Ops2()), Ks.Seq(Cases(Ks.Ops3()), Cases(Ks.Ops4()))))

def turn.parts() -> {Turns() == Ks.Seq(Ks.Turn.head(), Sh.Code.switch{Select(), All(), Late.part()}) : Sh.Code}:
  {==}

# where the head of a turn begins, the switch, the parts of its cases, and what comes after them
def T1() -> U32:
  Pass()

def T2() -> U32:
  Tt.Code.next(Ks.Turn.head(), T1())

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

def ok.head() -> Yes(C.Code.ok(Ks.Turn.head(), False{}, F0(), T1())):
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

def ok.pass() -> Yes(C.Code.ok(Turns(), False{}, F0(), Pass())):
  Ck.ok.code.eq(Turns(), Ks.Seq(Ks.Turn.head(), Sh.Code.switch{Select(), All(), Late.part()}), False{}, F0(), T1(), turn.parts(),
    Ck.ok.seq(Ks.Turn.head(), Sh.Code.switch{Select(), All(), Late.part()}, F0(), T1(), ok.head(), Ck.ok.sw(Select(), All(), Late.part(), F0(), T2(), ok.select(), ok.all(), ok.after())))

def ok.end() -> Yes(C.Code.ok(Z(), False{}, F0(), End())):
  {==}

def fresh() -> Yes(Ck.Fresh.u(Ck.Shader.labels(G.Wait.shader(), Last()), Tr.Tree.none{})):
  {==}

# The parts together
# ------------------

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
def fresh.rest() -> Yes(Ck.Fresh.u(Tail(Ck.Shader.labels(G.Wait.shader(), Last())), Tr.Tree.set(Unit, Tr.Tree.none{}, Label(), Unit{}))):
  {==}

def Rest() -> List<&2, Sx.Block>:
  S.Shader.rest(A(), Ma.V(Ma.Run()), Turns(), Z(), Ids(), Last())

def rest.labels() -> {Ck.Labels(Rest()) == Tail(Ck.Shader.labels(G.Wait.shader(), Last())) : List<&2, U32>}:
  Equal.cong(List<&2, U32>, List<&2, U32>, ls => Tail(ls), Ck.Labels(Tt.Shader.blocks(G.Wait.shader(), Ids(), Last())), Ck.Shader.labels(G.Wait.shader(), Last()), Ck.shader.labels.eq(G.Wait.shader(), Ids(), Last()))

def rest.fresh(+ps: List<&2, Sx.Phi>, +code: List<&2, Sx.Ins>, +g: Sx.Merge, +x: Sx.Term) -> Yes(La.Fresh(Rest(), La.With(Sx.Block{Label(), ps, code, g, x}, Tr.Tree.none{}))):
  +t = La.With(Sx.Block{Label(), ps, code, g, x}, Tr.Tree.none{})
  Equal.trans(Bool, La.Fresh(Rest(), t), Ck.Fresh.u(Ck.Labels(Rest()), Ck.Units(t)), True{}, Ck.fresh.eq(Rest(), t),
    (%Equal.sym(List<&2, U32>, Ck.Labels(Rest()), Tail(Ck.Shader.labels(G.Wait.shader(), Last())), rest.labels()) : {Ck.Fresh.u(_, Ck.Units(t)) == True{} : Bool};
      %Equal.sym(Tr.Tree<Unit>, Ck.Units(t), Tr.Tree.set(Unit, Tr.Tree.none{}, Label(), Unit{}), Ck.units.with(Sx.Block{Label(), ps, code, g, x}, Tr.Tree.none{})) : {Ck.Fresh.u(Tail(Ck.Shader.labels(G.Wait.shader(), Last())), _) == True{} : Bool};
      fresh.rest()))

# LEMMA: a lane whose code has these blocks, after a first one with the label of a dispatch, finds each of them
def placed(+f: F.Fix, +ps: List<&2, Sx.Phi>, +code: List<&2, Sx.Ins>, +g: Sx.Merge, +x: Sx.Term, c: {La.Code.blocks(F.Fix.c(f)) == Ds.Blocks.by_label(Con{Sx.Block{Label(), ps, code, g, x}, Rest()}, Tr.Tree.none{}) : La.Blocks()}) -> C.Placed(Rest(), f):
  La.placed.go(Rest(), La.With(Sx.Block{Label(), ps, code, g, x}, Tr.Tree.none{}), f, Ds.Blocks.by_label(Rest(), La.With(Sx.Block{Label(), ps, code, g, x}, Tr.Tree.none{})), {==}, c, rest.fresh(ps, code, g, x))
