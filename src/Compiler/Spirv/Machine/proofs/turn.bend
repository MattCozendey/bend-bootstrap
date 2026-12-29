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

def fix.def(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {Ck.Fix(a, lane, more, t) == F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t} : F.Fix}:
  {==}

def fix.c.of(+c: Ln.Code, +a: U32, +w: Nat, +cl: Mm.Clock, +ids: Sh.Ids, +l: U32, +ss: List<&2, U32>, +nx: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {F.Fix.c(F.Fix{c, a, w, cl, ids, l, ss, nx, lane, more, t}) == c : Ln.Code}:
  {==}

def fix.ss.of(+c: Ln.Code, +a: U32, +w: Nat, +cl: Mm.Clock, +ids: Sh.Ids, +l: U32, +ss: List<&2, U32>, +nx: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {ss == F.Fix.ss(F.Fix{c, a, w, cl, ids, l, ss, nx, lane, more, t}) : List<&2, U32>}:
  {==}

def fix.nx.of(+c: Ln.Code, +a: U32, +w: Nat, +cl: Mm.Clock, +ids: Sh.Ids, +l: U32, +ss: List<&2, U32>, +nx: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {nx == F.Fix.nx(F.Fix{c, a, w, cl, ids, l, ss, nx, lane, more, t}) : U32}:
  {==}

def fix.a(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.a(Ck.Fix(a, lane, more, t)) == a : U32}:
  {==}

def fix.c(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.c(Ck.Fix(a, lane, more, t)) == Ck.Code() : Ln.Code}:
  Equal.trans(Ln.Code, F.Fix.c(Ck.Fix(a, lane, more, t)), F.Fix.c(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}), Ck.Code(),
    Equal.cong(F.Fix, Ln.Code, f => F.Fix.c(f), Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}, fix.def(a, lane, more, t)),
    fix.c.of(Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t))

def fix.ss(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {S.Made.ss(28n, Ck.First()) == F.Fix.ss(Ck.Fix(a, lane, more, t)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, S.Made.ss(28n, Ck.First()), F.Fix.ss(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}), F.Fix.ss(Ck.Fix(a, lane, more, t)),
    fix.ss.of(Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t),
    Equal.cong(F.Fix, List<&2, U32>, f => F.Fix.ss(f), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}, Ck.Fix(a, lane, more, t),
      Equal.sym(F.Fix, Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}, fix.def(a, lane, more, t))))

def fix.nx(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {S.Made.nx(28n, Ck.First()) == F.Fix.nx(Ck.Fix(a, lane, more, t)) : U32}:
  Equal.trans(U32, S.Made.nx(28n, Ck.First()), F.Fix.nx(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}), F.Fix.nx(Ck.Fix(a, lane, more, t)),
    fix.nx.of(Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t),
    Equal.cong(F.Fix, U32, f => F.Fix.nx(f), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}, Ck.Fix(a, lane, more, t),
      Equal.sym(F.Fix, Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}, fix.def(a, lane, more, t))))

def fix.t(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.t(Ck.Fix(a, lane, more, t)) == t : Mm.Buffers}:
  {==}

def fix.lane(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.lane(Ck.Fix(a, lane, more, t)) == lane : U32}:
  {==}

def yes.of(+b: Bool, h: Ck.Yes(b)) -> W.Yes(b):
  h

def start.eq(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers, +turns: Nat) ->
  {Start(a, lane, more, t, turns) == W.Start(Ck.Fix(a, lane, more, t), 28n, S.Shader.first(Ck.A(Ma.Machine.shader()), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label()), Ck.Label(), St.Var0(), Zero(), Ck.First(), St.Input(lane, more), turns) : Ln.Lane}:
  {==}

def cost.eq(+k: Nat) -> {Cost(k) == S.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), k) : Nat}:
  {==}

# LAW: the lane ends, and leaves the buffers that the shader's meaning gives
def lone(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +k: Nat, +m: Mm.Buffers, +s: Me.St, +left: Nat, +bs: Mm.Buffers, h: {S.Shader.run(Ma.Machine.shader(), k, lane, m) == Some{s} : Maybe<&2, Me.St>},
  +mem: E.Mem(a, bs, m), +le: L.Le(Cost(k), left)) ->
  L.Goes(Nat.add(28n, Nat.add(28n, Cost(k))), Ck.Code(), C.St.bs(s), Start(a, lane, more, C.St.bs(s), Nat.add(28n, Nat.add(28n, left))), bs):
  +t = C.St.bs(s)
  +f = Ck.Fix(a, lane, more, t)
  +sa = Ck.A(Ma.Machine.shader())
  +st = Ck.T(Ma.Machine.shader())
  +sb = Ck.B(Ma.Machine.shader())
  +sc = Ck.Z(Ma.Machine.shader())
  +turns = Nat.add(28n, Nat.add(28n, left))
  %Equal.sym(Nat, Cost(k), S.Shader.cost(sa, st, sb, sc, k), cost.eq(k)) :
    L.Goes(Nat.add(28n, Nat.add(28n, _)), Ck.Code(), t, Start(a, lane, more, t, turns), bs)
  %fix.c(a, lane, more, t) :
    L.Goes(Nat.add(28n, Nat.add(28n, S.Shader.cost(sa, st, sb, sc, k))), _, t, Start(a, lane, more, t, turns), bs)
  %fix.t(a, lane, more, t) :
    L.Goes(Nat.add(28n, Nat.add(28n, S.Shader.cost(sa, st, sb, sc, k))), F.Fix.c(f), _, Start(a, lane, more, t, turns), bs)
  %Equal.sym(Ln.Lane, Start(a, lane, more, t, turns), W.Start(f, 28n, S.Shader.first(sa, F.Fix.ids(f), Ck.Label()), Ck.Label(), St.Var0(), Zero(), Ck.First(), St.Input(lane, more), turns), start.eq(a, lane, more, t, turns)) :
    L.Goes(Nat.add(28n, Nat.add(28n, S.Shader.cost(sa, st, sb, sc, k))), F.Fix.c(f), F.Fix.t(f), _, bs)
  W.whole(Ma.Vars.count(), sa, st, sb, sc, 28n, f, Ck.Label(), St.Var0(), Zero(), Ck.First(), St.Input(lane, more), k, m, s, left, bs,
    yes.of(S.Shader.ok(sa, st, sb, sc, f, Ck.Label()), Ck.ok(a, lane, more, t)), placed(a, lane, more, t),
    fix.ss(a, lane, more, t), fix.nx(a, lane, more, t), globals(a, lane, more, t), seen(a, lane, more, t), ready(a, lane, more, t), zero(a, lane, more, t),
    (%parts() : {S.Shader.run(_, k, F.Fix.lane(f), m) == Some{s} : Maybe<&2, Me.St>};
      (%Equal.sym(U32, F.Fix.lane(f), lane, fix.lane(a, lane, more, t)) : {S.Shader.run(Ma.Machine.shader(), k, _, m) == Some{s} : Maybe<&2, Me.St>}; h)),
    Equal.sym(Mm.Buffers, F.Fix.t(f), t, fix.t(a, lane, more, t)),
    (%Equal.sym(U32, F.Fix.a(f), a, fix.a(a, lane, more, t)) : E.Mem(_, bs, m); mem),
    (%cost.eq(k) : L.Le(_, left); le))
