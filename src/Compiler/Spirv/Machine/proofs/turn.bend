import Base
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/lane.bend as Ln
import ../../../../Spirv/shared/dispatch.bend as Ds
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/steps.bend as Sp
import ../../Shader/proofs/facts.bend as F
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/labels.bend as La
import ../../Shader/proofs/shader.bend as S
import ../../Shader/proofs/whole.bend as W
import ../impl.bend as Ma
import ./checks.bend as Ck
import ./start.bend as St

# A lane that runs the machine alone
# ==================================
#
# The types are those that W.whole asks for, word by word: so the checker does not unfold the machine to compare them.

def Zero() -> U32:
  Sh.Ids.const(Ck.Ids(), 0)

# the lane with the number a before its first step, where the shader sees the number lane
def Start(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers, turns: Nat) -> Ln.Lane:
  W.Start(Ck.Fix(a, lane, more, t), 28n, S.Shader.first(Ck.A(Ma.Machine.shader()), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label()), Ck.Label(), St.Var0(), Zero(), Ck.First(), St.Input(lane, more), turns)

# LAW: Lane.start gives it
def start(+words: Nat, +a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers, +w: Ds.Which, +turns: Nat, h: {Ds.Which.input(w, 28) == Some{St.Number(lane, more)} : Maybe<&2, Sx.Val>}) ->
  {Ds.Lane.start(Ck.Tree(words), Ck.Code(), a, w, turns) == Some{Start(a, lane, more, t, turns)} : Maybe<&2, Ln.Lane>}:
  %Equal.sym(Maybe<&2, Sx.Val>, Ds.Which.input(w, 28), Some{St.Number(lane, more)}, h) :
    {Maybe.bind(&2, Tr.Tree<Sx.Val>, Ln.Lane, Maybe.bind(&2, Sx.Val, Tr.Tree<Sx.Val>, _, v => Some{Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, v)}), vs => Maybe.bind(&2, Sx.Fun, Ln.Lane, Ln.Code.fun(Ck.Code(), 13),
      g => Maybe.map(&2, Ln.Lane, Ln.Lane, l => Ln.Lane.root(l), Ln.Lane.call(g, Nil{}, Ds.Lane.new(a, vs, turns), 0)))) == Some{Start(a, lane, more, t, turns)} : Maybe<&2, Ln.Lane>}
  {==}

def placed(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> C.Placed(S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label()), Ck.Fix(a, lane, more, t)):
  C.placed.next(Ck.Fix(a, lane, more, t), Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))),
    S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label()),
    La.placed.go(Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()), Tr.Tree.none{}, Ck.Fix(a, lane, more, t), La.Code.blocks(Ck.Code()), {==}, {==}, Ck.fresh()))

def globals(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Globals(Ck.Fix(a, lane, more, t), W.Vals(28n, St.Var0(), Ck.First())):
  ((St.consts(a, lane, more, t), St.vars(a, lane, more, t)), (St.bufs(a, lane, more, t), St.input(a, lane, more, t)))

def seen(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> X.Seen(Ck.Fix(a, lane, more, t), S.Zeros(U32.to_nat(Ma.Vars.count())), W.Clear(28n, Ck.First(), St.Input(lane, more))):
  (St.slots(lane, more), St.number(lane, more))

def ready(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> S.Ready(S.Made.ss(28n, Ck.First()), St.Var0(), Ck.Fix(a, lane, more, t), W.Vals(28n, St.Var0(), Ck.First()), S.Made.vt(28n, Ck.First(), St.Input(lane, more))):
  St.ready(a, lane, more, t)

def zero(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Has(Ck.Fix(a, lane, more, t), W.Vals(28n, St.Var0(), Ck.First()), Zero(), Sp.Lit(0)):
  St.zero(a, lane, more, t)

def parts() -> {Ma.Machine.shader() == Sh.Shader{Ma.Vars.count(), Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader())} : Sh.Shader}:
  {==}

# the steps after the variables are made and cleared, when the loop ends in k turns
def Cost(+k: Nat) -> Nat:
  S.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), k)

# LAW: the lane ends, and leaves the buffers that the shader's meaning gives
def lone(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +k: Nat, +m: Mm.Buffers, +s: Me.St, +left: Nat, +bs: Mm.Buffers, h: {S.Shader.run(Ma.Machine.shader(), k, lane, m) == Some{s} : Maybe<&2, Me.St>},
  +mem: E.Mem(a, bs, m), +le: L.Le(Cost(k), left)) ->
  L.Goes(Nat.add(28n, Nat.add(28n, Cost(k))), Ck.Code(), C.St.bs(s), Start(a, lane, more, C.St.bs(s), Nat.add(28n, Nat.add(28n, left))), bs):
  +t = C.St.bs(s)
  W.whole(Ma.Vars.count(), Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), 28n, Ck.Fix(a, lane, more, t), Ck.Label(), St.Var0(), Zero(), Ck.First(), St.Input(lane, more), k, m, s, left, bs, Ck.ok(a, lane, more, t), placed(a, lane, more, t),
    {==}, {==}, globals(a, lane, more, t), seen(a, lane, more, t), ready(a, lane, more, t), zero(a, lane, more, t),
    (%parts() : {S.Shader.run(_, k, lane, m) == Some{s} : Maybe<&2, Me.St>}; h), {==}, mem, le)
