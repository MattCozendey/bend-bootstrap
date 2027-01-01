import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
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
import ./ks.bend as Ks
import ./checks.bend as Ck
import ./start.bend as St
import ../../../../Shared/proofs/nums.bend as Nu

# A lane that runs the machine alone
# ==================================
#
# The types are those that W.whole asks for, word by word: so the checker does not unfold the machine to compare them.

def Zero() -> U32:
  Sh.Ids.const(Ck.Ids(), 0)

# the lane with the number a before its first step, where the shader sees the number lane
def Start(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers, turns: Nat) -> Ln.Lane:
  W.Start(Ck.Fix(a, lane, more, t), Nu.n28(), S.Shader.first(Ck.A(Ma.Machine.shader()), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label()), Ck.Label(), St.Var0(), Zero(), Ck.First(), St.Input(lane, more), turns)

def parts() -> {Ma.Machine.shader() == Sh.Shader{Ma.Vars.count(), Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader())} : Sh.Shader}:
  {==}

def fix.def(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {Ck.Fix(a, lane, more, t) == F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t} : F.Fix}:
  St.fix.open(a, lane, more, t)

def fix.c.of(+c: Ln.Code, +a: U32, +w: Nat, +cl: Mm.Clock, +ids: Sh.Ids, +l: U32, +ss: List<&2, U32>, +nx: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {F.Fix.c(F.Fix{c, a, w, cl, ids, l, ss, nx, lane, more, t}) == c : Ln.Code}:
  {==}

def fix.ids.of(+c: Ln.Code, +a: U32, +w: Nat, +cl: Mm.Clock, +ids: Sh.Ids, +l: U32, +ss: List<&2, U32>, +nx: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {F.Fix.ids(F.Fix{c, a, w, cl, ids, l, ss, nx, lane, more, t}) == ids : Sh.Ids}:
  {==}

def fix.ss.of(+c: Ln.Code, +a: U32, +w: Nat, +cl: Mm.Clock, +ids: Sh.Ids, +l: U32, +ss: List<&2, U32>, +nx: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {ss == F.Fix.ss(F.Fix{c, a, w, cl, ids, l, ss, nx, lane, more, t}) : List<&2, U32>}:
  {==}

def fix.nx.of(+c: Ln.Code, +a: U32, +w: Nat, +cl: Mm.Clock, +ids: Sh.Ids, +l: U32, +ss: List<&2, U32>, +nx: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {nx == F.Fix.nx(F.Fix{c, a, w, cl, ids, l, ss, nx, lane, more, t}) : U32}:
  {==}

def fix.me.of(+c: Ln.Code, +a: U32, +w: Nat, +cl: Mm.Clock, +ids: Sh.Ids, +l: U32, +ss: List<&2, U32>, +nx: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {Mm.Self{a, w, cl} == F.Fix.me(F.Fix{c, a, w, cl, ids, l, ss, nx, lane, more, t}) : Mm.Self}:
  {==}

def fix.a(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.a(Ck.Fix(a, lane, more, t)) == a : U32}:
  {==}

def fix.c(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.c(Ck.Fix(a, lane, more, t)) == Ck.Code() : Ln.Code}:
  Equal.trans(Ln.Code, F.Fix.c(Ck.Fix(a, lane, more, t)), F.Fix.c(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}), Ck.Code(),
    Equal.cong(F.Fix, Ln.Code, f => F.Fix.c(f), Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}, fix.def(a, lane, more, t)),
    fix.c.of(Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t))

def fix.ids(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.ids(Ck.Fix(a, lane, more, t)) == Ck.Ids() : Sh.Ids}:
  Equal.trans(Sh.Ids, F.Fix.ids(Ck.Fix(a, lane, more, t)), F.Fix.ids(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}), Ck.Ids(),
    Equal.cong(F.Fix, Sh.Ids, f => F.Fix.ids(f), Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}, fix.def(a, lane, more, t)),
    fix.ids.of(Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t))

def fix.ss(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {S.Made.ss(Nu.n28(), Ck.First()) == F.Fix.ss(Ck.Fix(a, lane, more, t)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, S.Made.ss(Nu.n28(), Ck.First()), F.Fix.ss(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}), F.Fix.ss(Ck.Fix(a, lane, more, t)),
    fix.ss.of(Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t),
    Equal.cong(F.Fix, List<&2, U32>, f => F.Fix.ss(f), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}, Ck.Fix(a, lane, more, t),
      Equal.sym(F.Fix, Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}, fix.def(a, lane, more, t))))

def fix.nx(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {S.Made.nx(Nu.n28(), Ck.First()) == F.Fix.nx(Ck.Fix(a, lane, more, t)) : U32}:
  Equal.trans(U32, S.Made.nx(Nu.n28(), Ck.First()), F.Fix.nx(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}), F.Fix.nx(Ck.Fix(a, lane, more, t)),
    fix.nx.of(Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t),
    Equal.cong(F.Fix, U32, f => F.Fix.nx(f), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}, Ck.Fix(a, lane, more, t),
      Equal.sym(F.Fix, Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}, fix.def(a, lane, more, t))))

def fix.me(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {Mm.Self{a, 0n, Mm.Clock.new()} == F.Fix.me(Ck.Fix(a, lane, more, t)) : Mm.Self}:
  Equal.trans(Mm.Self, Mm.Self{a, 0n, Mm.Clock.new()}, F.Fix.me(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}), F.Fix.me(Ck.Fix(a, lane, more, t)),
    fix.me.of(Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t),
    Equal.cong(F.Fix, Mm.Self, f => F.Fix.me(f), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}, Ck.Fix(a, lane, more, t),
      Equal.sym(F.Fix, Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(Nu.n28(), Ck.First()), S.Made.nx(Nu.n28(), Ck.First()), lane, more, t}, fix.def(a, lane, more, t))))

def fix.t(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.t(Ck.Fix(a, lane, more, t)) == t : Mm.Buffers}:
  {==}

def fix.lane(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.lane(Ck.Fix(a, lane, more, t)) == lane : U32}:
  {==}

def start.eq(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers, +turns: Nat) ->
  {Start(a, lane, more, t, turns) == W.Start(Ck.Fix(a, lane, more, t), Nu.n28(), S.Shader.first(Ck.A(Ma.Machine.shader()), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label()), Ck.Label(), St.Var0(), Zero(), Ck.First(), St.Input(lane, more), turns) : Ln.Lane}:
  {==}

def zero.is() -> {Zero() == 18 : U32}:
  {==}

def const0.is(-u: Unit) -> {Sh.Ids.const(Ck.Ids(), 0) == 18 : U32}:
  Equal.trans(U32, Sh.Ids.const(Ck.Ids(), 0), Sh.Ids.const(Ks.Ids0(), 0), 18,
    Equal.cong(Sh.Ids, U32, ids => Sh.Ids.const(ids, 0), Ck.Ids(), Ks.Ids0(), Ck.ids.is()),
    {==})

def zero.eq(-u: Unit) -> {Zero() == Sh.Ids.const(Ck.Ids(), 0) : U32}:
  Equal.trans(U32, Zero(), 18, Sh.Ids.const(Ck.Ids(), 0), zero.is(),
    Equal.sym(U32, Sh.Ids.const(Ck.Ids(), 0), 18, const0.is(Unit{})))

def var0.is() -> {St.Var0() == 92 : U32}:
  {==}

def var0.ids.is(-u: Unit) -> {Sh.Ids.var(Ck.Ids(), 0) == 92 : U32}:
  Equal.trans(U32, Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.var(Ks.Ids0(), 0), 92,
    Equal.cong(Sh.Ids, U32, ids => Sh.Ids.var(ids, 0), Ck.Ids(), Ks.Ids0(), Ck.ids.is()),
    {==})

def var0.eq(-u: Unit) -> {Sh.Ids.var(Ck.Ids(), 0) == St.Var0() : U32}:
  Equal.trans(U32, Sh.Ids.var(Ck.Ids(), 0), 92, St.Var0(), var0.ids.is(Unit{}),
    Equal.sym(U32, St.Var0(), 92, var0.is()))

def Vals0() -> F.Vals():
  S.Made.vals(Nu.n28(), 92, Ck.First(), Tr.Tree.none{})

def st.vals.is() -> {St.Vals() == Vals0() : F.Vals()}:
  {==}

def w.vals.def(n: Nat, +id: U32, +nx: U32) -> {W.Vals(n, id, nx) == S.Made.vals(n, id, nx, Tr.Tree.none{}) : F.Vals()}:
  {==}

def vals0.def() -> {S.Made.vals(Nu.n28(), 92, Ck.First(), Tr.Tree.none{}) == Vals0() : F.Vals()}:
  {==}

def vals.eq(-u: Unit) -> {W.Vals(Nu.n28(), St.Var0(), Ck.First()) == St.Vals() : F.Vals()}:
  Equal.trans(F.Vals(), W.Vals(Nu.n28(), St.Var0(), Ck.First()), S.Made.vals(Nu.n28(), St.Var0(), Ck.First(), Tr.Tree.none{}), St.Vals(),
    w.vals.def(Nu.n28(), St.Var0(), Ck.First()),
    Equal.trans(F.Vals(), S.Made.vals(Nu.n28(), St.Var0(), Ck.First(), Tr.Tree.none{}), S.Made.vals(Nu.n28(), 92, Ck.First(), Tr.Tree.none{}), St.Vals(),
      Equal.cong(U32, F.Vals(), id => S.Made.vals(Nu.n28(), id, Ck.First(), Tr.Tree.none{}), St.Var0(), 92, var0.is()),
      Equal.trans(F.Vals(), S.Made.vals(Nu.n28(), 92, Ck.First(), Tr.Tree.none{}), Vals0(), St.Vals(),
        vals0.def(),
        Equal.sym(F.Vals(), St.Vals(), Vals0(), st.vals.is()))))

def shader.vars.eq(-u: Unit) -> {Tt.Shader.vars(Ma.Machine.shader()) == Ma.Vars.count() : U32}:
  {==}

def shader.label.eq(-u: Unit) -> {Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader())) == Ck.Label() : U32}:
  Equal.trans(U32, Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader())),
    Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Ma.Vars.count()), Ck.Label(),
    Equal.cong(U32, U32, v => Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), v), Tt.Shader.vars(Ma.Machine.shader()), Ma.Vars.count(), shader.vars.eq(Unit{})),
    Equal.trans(U32, Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Ma.Vars.count()),
      Sh.Ids.var(Ck.Ids(), Ma.Vars.count()), Ck.Label(),
      Equal.cong(Sh.Ids, U32, ids => Sh.Ids.var(ids, Ma.Vars.count()), Tt.Shader.ids(Ma.Machine.shader()), Ck.Ids(),
        Equal.sym(Sh.Ids, Ck.Ids(), Tt.Shader.ids(Ma.Machine.shader()), Ck.ids.unfold(Unit{}))),
      Equal.sym(U32, Ck.Label(), Sh.Ids.var(Ck.Ids(), Ma.Vars.count()), Ck.label.unfold(Unit{}))))

def shader.blocks.open(+vars: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +ids: Sh.Ids, +l: U32) ->
  {Tt.Shader.blocks(Sh.Shader{vars, a, t, b, c}, ids, l) ==
    Con{Tt.Tail.block(l, Tt.Tail.start(vars, ids, S.Shader.first(a, ids, l))), S.Shader.rest(a, t, b, c, ids, l)} : List<&2, Sx.Block>}:
  {==}

def shader.blocks.split(-u: Unit) ->
  {Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()) ==
    Con{Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))),
      S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label())} : List<&2, Sx.Block>}:
  Equal.trans(List<&2, Sx.Block>,
    Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()),
    Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader())}, Ck.Ids(), Ck.Label()),
    Con{Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))),
      S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label())},
    Equal.cong(Sh.Shader, List<&2, Sx.Block>, s => Tt.Shader.blocks(s, Ck.Ids(), Ck.Label()),
      Ma.Machine.shader(), Sh.Shader{Ma.Vars.count(), Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader())}, parts()),
    shader.blocks.open(Ma.Vars.count(), Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))

def shader.blocks.canon(-u: Unit) ->
  {Tt.Shader.blocks(Ma.Machine.shader(), Tt.Shader.ids(Ma.Machine.shader()), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader()))) ==
    Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()) : List<&2, Sx.Block>}:
  Equal.trans(List<&2, Sx.Block>,
    Tt.Shader.blocks(Ma.Machine.shader(), Tt.Shader.ids(Ma.Machine.shader()), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader()))),
    Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader()))),
    Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()),
    Equal.cong(Sh.Ids, List<&2, Sx.Block>, ids => Tt.Shader.blocks(Ma.Machine.shader(), ids, Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader()))),
      Tt.Shader.ids(Ma.Machine.shader()), Ck.Ids(),
      Equal.sym(Sh.Ids, Ck.Ids(), Tt.Shader.ids(Ma.Machine.shader()), Ck.ids.unfold(Unit{}))),
    Equal.cong(U32, List<&2, Sx.Block>, l => Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), l),
      Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader())), Ck.Label(),
      shader.label.eq(Unit{})))

def lane.start.tree(+words: Nat, +c: Ln.Code, +a: U32, +w: Ds.Which, +turns: Nat, +v: Sx.Val,
  h: {Ds.Which.input(w, 28) == Some{v} : Maybe<&2, Sx.Val>}) ->
  {Ds.Lane.start(Ck.Tree(words), c, a, w, turns) ==
    Maybe.bind(&2, Sx.Fun, Ln.Lane, Ln.Code.fun(c, 13), g => Maybe.map(&2, Ln.Lane, Ln.Lane, l => Ln.Lane.root(l), Ln.Lane.call(g, Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, v), turns), 0))) : Maybe<&2, Ln.Lane>}:
  %Equal.sym(Maybe<&2, Sx.Val>, Ds.Which.input(w, 28), Some{v}, h) :
    {Maybe.bind(&2, Tr.Tree<Sx.Val>, Ln.Lane, Maybe.bind(&2, Sx.Val, Tr.Tree<Sx.Val>, _, x => Some{Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, x)}),
      vs => Maybe.bind(&2, Sx.Fun, Ln.Lane, Ln.Code.fun(c, 13), g => Maybe.map(&2, Ln.Lane, Ln.Lane, l => Ln.Lane.root(l), Ln.Lane.call(g, Nil{}, Ds.Lane.new(a, vs, turns), 0)))) ==
    Maybe.bind(&2, Sx.Fun, Ln.Lane, Ln.Code.fun(c, 13), g => Maybe.map(&2, Ln.Lane, Ln.Lane, l => Ln.Lane.root(l), Ln.Lane.call(g, Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, v), turns), 0))) : Maybe<&2, Ln.Lane>}
  {==}

def code.fun.of(+s: Sh.Shader, +ks: List<&2, U32>) ->
  {Ln.Code.fun(Ds.Code.of(St.Mod.of(s, ks)), 13) == Some{Tt.Shader.main(s)} : Maybe<&2, Sx.Fun>}:
  {==}

def code.fun.eq(-u: Unit) -> {Ln.Code.fun(Ck.Code(), 13) == Some{Tt.Shader.main(Ma.Machine.shader())} : Maybe<&2, Sx.Fun>}:
  Equal.trans(Maybe<&2, Sx.Fun>, Ln.Code.fun(Ck.Code(), 13), Ln.Code.fun(Ds.Code.of(Ck.Tree(0n)), 13), Some{Tt.Shader.main(Ma.Machine.shader())},
    Equal.cong(Ln.Code, Maybe<&2, Sx.Fun>, c => Ln.Code.fun(c, 13), Ck.Code(), Ds.Code.of(Ck.Tree(0n)), St.code.open(Unit{})),
    Equal.trans(Maybe<&2, Sx.Fun>, Ln.Code.fun(Ds.Code.of(Ck.Tree(0n)), 13),
      Ln.Code.fun(Ds.Code.of(St.Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader()))), 13),
      Some{Tt.Shader.main(Ma.Machine.shader())},
      Equal.cong(Sx.Module, Maybe<&2, Sx.Fun>, m => Ln.Code.fun(Ds.Code.of(m), 13),
        Ck.Tree(0n), St.Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader())), St.tree.open(Unit{})),
      code.fun.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader()))))

def shader.main.open(+s: Sh.Shader) ->
  {Tt.Shader.main(s) == Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(s, Tt.Shader.ids(s), Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(s)))} : Sx.Fun}:
  {==}

def shader.main.eq(-u: Unit) ->
  {Tt.Shader.main(Ma.Machine.shader()) ==
    Sx.Fun{13, Tt.Ty.main(), Nil{},
      Con{Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))),
        S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label())}} : Sx.Fun}:
  Equal.trans(Sx.Fun,
    Tt.Shader.main(Ma.Machine.shader()),
    Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Ma.Machine.shader(), Tt.Shader.ids(Ma.Machine.shader()), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader())))},
    Sx.Fun{13, Tt.Ty.main(), Nil{},
      Con{Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))),
        S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label())}},
    shader.main.open(Ma.Machine.shader()),
    Equal.cong(List<&2, Sx.Block>, Sx.Fun, bs => Sx.Fun{13, Tt.Ty.main(), Nil{}, bs},
      Tt.Shader.blocks(Ma.Machine.shader(), Tt.Shader.ids(Ma.Machine.shader()), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader()))),
      Con{Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))),
        S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label())},
      Equal.trans(List<&2, Sx.Block>,
        Tt.Shader.blocks(Ma.Machine.shader(), Tt.Shader.ids(Ma.Machine.shader()), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader()))),
        Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()),
        Con{Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))),
          S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label())},
        shader.blocks.canon(Unit{}),
        shader.blocks.split(Unit{}))))

def bind.some(-A: Data, -B: Data, -x: A, -m: Maybe<&2, A>, -f: A -> Maybe<&2, B>, e: {m == Some{x} : Maybe<&2, A>}) ->
  {Maybe.bind(&2, A, B, m, f) == f(x) : Maybe<&2, B>}:
  %Equal.sym(Maybe<&2, A>, m, Some{x}, e) : {Maybe.bind(&2, A, B, _, f) == f(x) : Maybe<&2, B>}
  {==}

def call.first(+vars: U32, +ids: Sh.Ids, +l: U32, +first: Tt.Tail, +rest: List<&2, Sx.Block>, +a: U32, +vt: F.Vals(), +turns: Nat) ->
  {Maybe.map(&2, Ln.Lane, Ln.Lane, x => Ln.Lane.root(x),
    Ln.Lane.call(Sx.Fun{13, Tt.Ty.main(), Nil{}, Con{Tt.Tail.block(l, Tt.Tail.start(vars, ids, first)), rest}}, Nil{}, Ds.Lane.new(a, vt, turns), 0)) ==
   Some{Ln.Lane{Mm.Self{a, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{vt, 1073741824}, Nil{}, l,
     Tt.Vars.make(U32.to_nat(vars), Sh.Ids.var(ids, 0), Tt.Vars.clear(U32.to_nat(vars), Sh.Ids.var(ids, 0), Sh.Ids.const(ids, 0), Tt.Tail.code(first))),
     Tt.Tail.end(first), None{}, turns}} : Maybe<&2, Ln.Lane>}:
  match first:
    case Tt.Tail{_, _, _}:
      {==}

def lane.start.match(+me1: Mm.Self, +vt1: F.Vals(), +vt2: F.Vals(), +nx1: U32, +nx2: U32, +l: U32, +n1: Nat, +n2: Nat, +id1: U32, +id2: U32, +z1: U32, +z2: U32, +f1: Tt.Tail, +f2: Tt.Tail, +turns: Nat, +fx: F.Fix,
  eme: {me1 == F.Fix.me(fx) : Mm.Self},
  evt: {vt1 == vt2 : F.Vals()},
  enx: {nx1 == nx2 : U32},
  en: {n1 == n2 : Nat},
  eid: {id1 == id2 : U32},
  ez: {z1 == z2 : U32},
  ef: {f1 == f2 : Tt.Tail}) ->
  {Ln.Lane{me1, Tr.Tree.none{}, Ln.Vars{vt1, nx1}, Nil{}, l, Tt.Vars.make(n1, id1, Tt.Vars.clear(n1, id1, z1, Tt.Tail.code(f1))), Tt.Tail.end(f1), None{}, turns} ==
   W.Start(fx, n2, f2, l, id2, z2, nx2, vt2, turns) : Ln.Lane}:
  %Equal.sym(Mm.Self, me1, F.Fix.me(fx), eme) :
    {Ln.Lane{_, Tr.Tree.none{}, Ln.Vars{vt1, nx1}, Nil{}, l, Tt.Vars.make(n1, id1, Tt.Vars.clear(n1, id1, z1, Tt.Tail.code(f1))), Tt.Tail.end(f1), None{}, turns} ==
     W.Start(fx, n2, f2, l, id2, z2, nx2, vt2, turns) : Ln.Lane}
  %Equal.sym(F.Vals(), vt1, vt2, evt) :
    {Ln.Lane{F.Fix.me(fx), Tr.Tree.none{}, Ln.Vars{_, nx1}, Nil{}, l, Tt.Vars.make(n1, id1, Tt.Vars.clear(n1, id1, z1, Tt.Tail.code(f1))), Tt.Tail.end(f1), None{}, turns} ==
     W.Start(fx, n2, f2, l, id2, z2, nx2, vt2, turns) : Ln.Lane}
  %Equal.sym(U32, nx1, nx2, enx) :
    {Ln.Lane{F.Fix.me(fx), Tr.Tree.none{}, Ln.Vars{vt2, _}, Nil{}, l, Tt.Vars.make(n1, id1, Tt.Vars.clear(n1, id1, z1, Tt.Tail.code(f1))), Tt.Tail.end(f1), None{}, turns} ==
     W.Start(fx, n2, f2, l, id2, z2, nx2, vt2, turns) : Ln.Lane}
  %Equal.sym(Nat, n1, n2, en) :
    {Ln.Lane{F.Fix.me(fx), Tr.Tree.none{}, Ln.Vars{vt2, nx2}, Nil{}, l, Tt.Vars.make(_, id1, Tt.Vars.clear(_, id1, z1, Tt.Tail.code(f1))), Tt.Tail.end(f1), None{}, turns} ==
     W.Start(fx, n2, f2, l, id2, z2, nx2, vt2, turns) : Ln.Lane}
  %Equal.sym(U32, id1, id2, eid) :
    {Ln.Lane{F.Fix.me(fx), Tr.Tree.none{}, Ln.Vars{vt2, nx2}, Nil{}, l, Tt.Vars.make(n2, _, Tt.Vars.clear(n2, _, z1, Tt.Tail.code(f1))), Tt.Tail.end(f1), None{}, turns} ==
     W.Start(fx, n2, f2, l, id2, z2, nx2, vt2, turns) : Ln.Lane}
  %Equal.sym(U32, z1, z2, ez) :
    {Ln.Lane{F.Fix.me(fx), Tr.Tree.none{}, Ln.Vars{vt2, nx2}, Nil{}, l, Tt.Vars.make(n2, id2, Tt.Vars.clear(n2, id2, _, Tt.Tail.code(f1))), Tt.Tail.end(f1), None{}, turns} ==
     W.Start(fx, n2, f2, l, id2, z2, nx2, vt2, turns) : Ln.Lane}
  %Equal.sym(Tt.Tail, f1, f2, ef) :
    {Ln.Lane{F.Fix.me(fx), Tr.Tree.none{}, Ln.Vars{vt2, nx2}, Nil{}, l, Tt.Vars.make(n2, id2, Tt.Vars.clear(n2, id2, z2, Tt.Tail.code(_))), Tt.Tail.end(_), None{}, turns} ==
     W.Start(fx, n2, f2, l, id2, z2, nx2, vt2, turns) : Ln.Lane}
  {==}

def input.eq(+lane: U32, +more: List<&2, Sx.Val>) -> {Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)) == St.Input(lane, more) : F.Vals()}:
  {==}

def first.eq() -> {1073741824 == Ck.First() : U32}:
  {==}

def vars.count.eq() -> {U32.to_nat(Ma.Vars.count()) == Nu.n28() : Nat}:
  {==}

def start.lane.eq(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers, +turns: Nat) ->
  {Ln.Lane{Mm.Self{a, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), 1073741824}, Nil{}, Ck.Label(),
     Tt.Vars.make(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), 0),
       Tt.Vars.clear(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0),
         Tt.Tail.code(S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())))),
     Tt.Tail.end(S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())), None{}, turns} ==
   Start(a, lane, more, t, turns) : Ln.Lane}:
  Equal.trans(Ln.Lane,
    Ln.Lane{Mm.Self{a, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), 1073741824}, Nil{}, Ck.Label(),
      Tt.Vars.make(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), 0),
        Tt.Vars.clear(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0),
          Tt.Tail.code(S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())))),
      Tt.Tail.end(S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())), None{}, turns},
    W.Start(Ck.Fix(a, lane, more, t), Nu.n28(), S.Shader.first(Ck.A(Ma.Machine.shader()), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label()), Ck.Label(), St.Var0(), Zero(), Ck.First(), St.Input(lane, more), turns),
    Start(a, lane, more, t, turns),
    lane.start.match(Mm.Self{a, 0n, Mm.Clock.new()}, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), St.Input(lane, more),
      1073741824, Ck.First(), Ck.Label(), U32.to_nat(Ma.Vars.count()), Nu.n28(), Sh.Ids.var(Ck.Ids(), 0), St.Var0(), Sh.Ids.const(Ck.Ids(), 0), Zero(),
      S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()),
      S.Shader.first(Ck.A(Ma.Machine.shader()), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label()),
      turns, Ck.Fix(a, lane, more, t),
      fix.me(a, lane, more, t), input.eq(lane, more), first.eq(), vars.count.eq(), var0.eq(Unit{}),
      Equal.sym(U32, Zero(), Sh.Ids.const(Ck.Ids(), 0), zero.eq(Unit{})),
      Equal.cong(Sh.Ids, Tt.Tail, ids => S.Shader.first(Ck.A(Ma.Machine.shader()), ids, Ck.Label()),
        Ck.Ids(), F.Fix.ids(Ck.Fix(a, lane, more, t)),
        Equal.sym(Sh.Ids, F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Ids(), fix.ids(a, lane, more, t)))),
    Equal.sym(Ln.Lane, Start(a, lane, more, t, turns),
      W.Start(Ck.Fix(a, lane, more, t), Nu.n28(), S.Shader.first(Ck.A(Ma.Machine.shader()), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label()), Ck.Label(), St.Var0(), Zero(), Ck.First(), St.Input(lane, more), turns),
      start.eq(a, lane, more, t, turns)))

def start.call(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers, +turns: Nat) ->
  {Maybe.bind(&2, Sx.Fun, Ln.Lane, Ln.Code.fun(Ck.Code(), 13), g => Maybe.map(&2, Ln.Lane, Ln.Lane, l => Ln.Lane.root(l), Ln.Lane.call(g, Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0))) ==
   Some{Start(a, lane, more, t, turns)} : Maybe<&2, Ln.Lane>}:
  Equal.trans(Maybe<&2, Ln.Lane>,
    Maybe.bind(&2, Sx.Fun, Ln.Lane, Ln.Code.fun(Ck.Code(), 13), g => Maybe.map(&2, Ln.Lane, Ln.Lane, l => Ln.Lane.root(l), Ln.Lane.call(g, Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0))),
    Maybe.map(&2, Ln.Lane, Ln.Lane, l => Ln.Lane.root(l), Ln.Lane.call(Tt.Shader.main(Ma.Machine.shader()), Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0)),
    Some{Start(a, lane, more, t, turns)},
    bind.some(Sx.Fun, Ln.Lane, Tt.Shader.main(Ma.Machine.shader()), Ln.Code.fun(Ck.Code(), 13),
      g => Maybe.map(&2, Ln.Lane, Ln.Lane, l => Ln.Lane.root(l), Ln.Lane.call(g, Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0)),
      code.fun.eq(Unit{})),
    Equal.trans(Maybe<&2, Ln.Lane>,
      Maybe.map(&2, Ln.Lane, Ln.Lane, l => Ln.Lane.root(l), Ln.Lane.call(Tt.Shader.main(Ma.Machine.shader()), Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0)),
      Maybe.map(&2, Ln.Lane, Ln.Lane, l => Ln.Lane.root(l),
        Ln.Lane.call(Sx.Fun{13, Tt.Ty.main(), Nil{},
          Con{Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))),
            S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label())}},
          Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0)),
      Some{Start(a, lane, more, t, turns)},
      Equal.cong(Sx.Fun, Maybe<&2, Ln.Lane>,
        g => Maybe.map(&2, Ln.Lane, Ln.Lane, l => Ln.Lane.root(l), Ln.Lane.call(g, Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0)),
        Tt.Shader.main(Ma.Machine.shader()),
        Sx.Fun{13, Tt.Ty.main(), Nil{},
          Con{Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))),
            S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label())}},
        shader.main.eq(Unit{})),
      Equal.trans(Maybe<&2, Ln.Lane>,
        Maybe.map(&2, Ln.Lane, Ln.Lane, l => Ln.Lane.root(l),
          Ln.Lane.call(Sx.Fun{13, Tt.Ty.main(), Nil{},
            Con{Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))),
              S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label())}},
            Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0)),
        Some{Ln.Lane{Mm.Self{a, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), 1073741824}, Nil{}, Ck.Label(),
          Tt.Vars.make(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), 0),
            Tt.Vars.clear(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0),
              Tt.Tail.code(S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())))),
          Tt.Tail.end(S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())), None{}, turns}},
        Some{Start(a, lane, more, t, turns)},
        call.first(Ma.Vars.count(), Ck.Ids(), Ck.Label(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()),
          S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label()),
          a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns),
        Equal.cong(Ln.Lane, Maybe<&2, Ln.Lane>, l => Some{l},
          Ln.Lane{Mm.Self{a, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), 1073741824}, Nil{}, Ck.Label(),
            Tt.Vars.make(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), 0),
              Tt.Vars.clear(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0),
                Tt.Tail.code(S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())))),
            Tt.Tail.end(S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())), None{}, turns},
          Start(a, lane, more, t, turns),
          start.lane.eq(a, lane, more, t, turns)))))

# LAW: Lane.start gives it
def start(+words: Nat, +a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers, +w: Ds.Which, +turns: Nat, h: {Ds.Which.input(w, 28) == Some{St.Number(lane, more)} : Maybe<&2, Sx.Val>}) ->
  {Ds.Lane.start(Ck.Tree(words), Ck.Code(), a, w, turns) == Some{Start(a, lane, more, t, turns)} : Maybe<&2, Ln.Lane>}:
  Equal.trans(Maybe<&2, Ln.Lane>,
    Ds.Lane.start(Ck.Tree(words), Ck.Code(), a, w, turns),
    Maybe.bind(&2, Sx.Fun, Ln.Lane, Ln.Code.fun(Ck.Code(), 13), g => Maybe.map(&2, Ln.Lane, Ln.Lane, l => Ln.Lane.root(l), Ln.Lane.call(g, Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0))),
    Some{Start(a, lane, more, t, turns)},
    lane.start.tree(words, Ck.Code(), a, w, turns, St.Number(lane, more), h),
    start.call(a, lane, more, t, turns))

def code.blocks.of(+s: Sh.Shader, +ks: List<&2, U32>) ->
  {La.Code.blocks(Ds.Code.of(St.Mod.of(s, ks))) == Ds.Blocks.by_label(Tt.Shader.blocks(s, Tt.Shader.ids(s), Sh.Ids.var(Tt.Shader.ids(s), Tt.Shader.vars(s))), Tr.Tree.none{}) : La.Blocks()}:
  {==}

def code.blocks.eq(-u: Unit) ->
  {La.Code.blocks(Ck.Code()) == Ds.Blocks.by_label(Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()), Tr.Tree.none{}) : La.Blocks()}:
  Equal.trans(La.Blocks(), La.Code.blocks(Ck.Code()), La.Code.blocks(Ds.Code.of(Ck.Tree(0n))),
    Ds.Blocks.by_label(Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()), Tr.Tree.none{}),
    Equal.cong(Ln.Code, La.Blocks(), c => La.Code.blocks(c), Ck.Code(), Ds.Code.of(Ck.Tree(0n)), St.code.open(Unit{})),
    Equal.trans(La.Blocks(), La.Code.blocks(Ds.Code.of(Ck.Tree(0n))),
      La.Code.blocks(Ds.Code.of(St.Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader())))),
      Ds.Blocks.by_label(Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()), Tr.Tree.none{}),
      Equal.cong(Sx.Module, La.Blocks(), m => La.Code.blocks(Ds.Code.of(m)),
        Ck.Tree(0n), St.Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader())), St.tree.open(Unit{})),
      Equal.trans(La.Blocks(),
        La.Code.blocks(Ds.Code.of(St.Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader())))),
        Ds.Blocks.by_label(Tt.Shader.blocks(Ma.Machine.shader(), Tt.Shader.ids(Ma.Machine.shader()), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader()))), Tr.Tree.none{}),
        Ds.Blocks.by_label(Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()), Tr.Tree.none{}),
        code.blocks.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader())),
        Equal.cong(List<&2, Sx.Block>, La.Blocks(), bs => Ds.Blocks.by_label(bs, Tr.Tree.none{}),
          Tt.Shader.blocks(Ma.Machine.shader(), Tt.Shader.ids(Ma.Machine.shader()), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader()))),
          Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()),
          shader.blocks.canon(Unit{})))))

def placed.eq(+bs1: List<&2, Sx.Block>, +bs2: List<&2, Sx.Block>, +f: F.Fix, e: {bs1 == bs2 : List<&2, Sx.Block>}, h: C.Placed(bs1, f)) -> C.Placed(bs2, f):
  %e : C.Placed(_, f)
  h

def placed.rest.ids(+sa: Sh.Code, +st: Sh.Exp, +sb: Sh.Code, +sc: Sh.Code, +i1: Sh.Ids, +i2: Sh.Ids, +l: U32, +f: F.Fix,
  e: {i1 == i2 : Sh.Ids}, h: C.Placed(S.Shader.rest(sa, st, sb, sc, i1, l), f)) -> C.Placed(S.Shader.rest(sa, st, sb, sc, i2, l), f):
  %e : C.Placed(S.Shader.rest(sa, st, sb, sc, _, l), f)
  h

def placed(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> C.Placed(S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label()), Ck.Fix(a, lane, more, t)):
  placed.rest.ids(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()),
    Ck.Ids(), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label(), Ck.Fix(a, lane, more, t),
    Equal.sym(Sh.Ids, F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Ids(), fix.ids(a, lane, more, t)),
    C.placed.next(Ck.Fix(a, lane, more, t), Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))),
      S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label()),
      placed.eq(Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()),
        Con{Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))),
          S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label())},
        Ck.Fix(a, lane, more, t), shader.blocks.split(Unit{}),
        La.placed.go(Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()), Tr.Tree.none{}, Ck.Fix(a, lane, more, t), La.Code.blocks(Ck.Code()),
          code.blocks.eq(Unit{}),
          Equal.cong(Ln.Code, La.Blocks(), c => La.Code.blocks(c), F.Fix.c(Ck.Fix(a, lane, more, t)), Ck.Code(), fix.c(a, lane, more, t)),
          Ck.fresh()))))

def globals.of(+f: F.Fix, +v1: F.Vals(), +v2: F.Vals(), +ids: Sh.Ids, +ss: List<&2, U32>,
  ev: {v1 == v2 : F.Vals()},
  ei: {F.Fix.ids(f) == ids : Sh.Ids},
  es: {ss == F.Fix.ss(f) : List<&2, U32>},
  hc: F.Consts(F.Ids.ks(ids), Sh.Id.consts(), f, v2),
  hv: F.Vars(ss, 0, f, v2),
  hb: F.Bufs(4n, 0, f, v2),
  hi: F.Input(f, v2)) -> F.Globals(f, v1):
  %Equal.sym(F.Vals(), v1, v2, ev) : F.Globals(f, _)
  (((%Equal.sym(Sh.Ids, F.Fix.ids(f), ids, ei) : F.Consts(F.Ids.ks(_), Sh.Id.consts(), f, v2); hc),
    (%es : F.Vars(_, 0, f, v2); hv)),
   (hb, hi))

def globals(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Globals(Ck.Fix(a, lane, more, t), W.Vals(Nu.n28(), St.Var0(), Ck.First())):
  globals.of(Ck.Fix(a, lane, more, t), W.Vals(Nu.n28(), St.Var0(), Ck.First()), St.Vals(), Ck.Ids(), S.Made.ss(Nu.n28(), Ck.First()),
    vals.eq(Unit{}), fix.ids(a, lane, more, t), fix.ss(a, lane, more, t),
    St.consts(a, lane, more, t), St.vars(a, lane, more, t), St.bufs(a, lane, more, t), St.input(a, lane, more, t))

def seen(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> X.Seen(Ck.Fix(a, lane, more, t), S.Zeros(U32.to_nat(Ma.Vars.count())), W.Clear(Nu.n28(), Ck.First(), St.Input(lane, more))):
  (St.slots(lane, more), St.number(lane, more))

def made.eq(+lane: U32, +more: List<&2, Sx.Val>) -> {S.Made.vt(Nu.n28(), Ck.First(), St.Input(lane, more)) == St.Made(lane, more) : F.Vals()}:
  {==}

def ready.eq(+ss: List<&2, U32>, +id: U32, +f: F.Fix, +v1: F.Vals(), +v2: F.Vals(), +vt1: F.Vals(), +vt2: F.Vals(),
  ev: {v1 == v2 : F.Vals()}, evt: {vt1 == vt2 : F.Vals()}, h: S.Ready(ss, id, f, v2, vt2)) -> S.Ready(ss, id, f, v1, vt1):
  %Equal.sym(F.Vals(), v1, v2, ev) : S.Ready(ss, id, f, _, vt1)
  %Equal.sym(F.Vals(), vt1, vt2, evt) : S.Ready(ss, id, f, v2, _)
  h

def ready(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> S.Ready(S.Made.ss(Nu.n28(), Ck.First()), St.Var0(), Ck.Fix(a, lane, more, t), W.Vals(Nu.n28(), St.Var0(), Ck.First()), S.Made.vt(Nu.n28(), Ck.First(), St.Input(lane, more))):
  ready.eq(S.Made.ss(Nu.n28(), Ck.First()), St.Var0(), Ck.Fix(a, lane, more, t),
    W.Vals(Nu.n28(), St.Var0(), Ck.First()), St.Vals(),
    S.Made.vt(Nu.n28(), Ck.First(), St.Input(lane, more)), St.Made(lane, more),
    vals.eq(Unit{}), made.eq(lane, more), St.ready(a, lane, more, t))

def has.eq(+f: F.Fix, +v1: F.Vals(), +v2: F.Vals(), +x1: U32, +x2: U32, +w: Sx.Val,
  ev: {v1 == v2 : F.Vals()}, ex: {x1 == x2 : U32}, h: F.Has(f, v2, x2, w)) -> F.Has(f, v1, x1, w):
  %Equal.sym(F.Vals(), v1, v2, ev) : F.Has(f, _, x1, w)
  %Equal.sym(U32, x1, x2, ex) : F.Has(f, v2, _, w)
  h

def zero(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Has(Ck.Fix(a, lane, more, t), W.Vals(Nu.n28(), St.Var0(), Ck.First()), Zero(), Sp.Lit(0)):
  has.eq(Ck.Fix(a, lane, more, t), W.Vals(Nu.n28(), St.Var0(), Ck.First()), St.Vals(), Zero(), Sh.Ids.const(Ck.Ids(), 0), Sp.Lit(0),
    vals.eq(Unit{}), zero.eq(Unit{}), St.zero(a, lane, more, t))

# the steps after the variables are made and cleared, when the loop ends in k turns
def Cost(+k: Nat) -> Nat:
  S.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), k)

def yes.of(+b: Bool, h: Ck.Yes(b)) -> W.Yes(b):
  h

def cost.eq(+k: Nat) -> {Cost(k) == S.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), k) : Nat}:
  {==}

# LAW: the lane ends, and leaves the buffers that the shader's meaning gives
def lone(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +k: Nat, +m: Mm.Buffers, +s: Me.St, +left: Nat, +bs: Mm.Buffers, h: {S.Shader.run(Ma.Machine.shader(), k, lane, m) == Some{s} : Maybe<&2, Me.St>},
  +mem: E.Mem(a, bs, m), +le: L.Le(Cost(k), left)) ->
  L.Goes(Nat.add(Nu.n28(), Nat.add(Nu.n28(), Cost(k))), Ck.Code(), C.St.bs(s), Start(a, lane, more, C.St.bs(s), Nat.add(Nu.n28(), Nat.add(Nu.n28(), left))), bs):
  +t = C.St.bs(s)
  +f = Ck.Fix(a, lane, more, t)
  +sa = Ck.A(Ma.Machine.shader())
  +st = Ck.T(Ma.Machine.shader())
  +sb = Ck.B(Ma.Machine.shader())
  +sc = Ck.Z(Ma.Machine.shader())
  +turns = Nat.add(Nu.n28(), Nat.add(Nu.n28(), left))
  %Equal.sym(Nat, Cost(k), S.Shader.cost(sa, st, sb, sc, k), cost.eq(k)) :
    L.Goes(Nat.add(Nu.n28(), Nat.add(Nu.n28(), _)), Ck.Code(), t, Start(a, lane, more, t, turns), bs)
  %fix.c(a, lane, more, t) :
    L.Goes(Nat.add(Nu.n28(), Nat.add(Nu.n28(), S.Shader.cost(sa, st, sb, sc, k))), _, t, Start(a, lane, more, t, turns), bs)
  %fix.t(a, lane, more, t) :
    L.Goes(Nat.add(Nu.n28(), Nat.add(Nu.n28(), S.Shader.cost(sa, st, sb, sc, k))), F.Fix.c(f), _, Start(a, lane, more, t, turns), bs)
  %Equal.sym(Ln.Lane, Start(a, lane, more, t, turns), W.Start(f, Nu.n28(), S.Shader.first(sa, F.Fix.ids(f), Ck.Label()), Ck.Label(), St.Var0(), Zero(), Ck.First(), St.Input(lane, more), turns), start.eq(a, lane, more, t, turns)) :
    L.Goes(Nat.add(Nu.n28(), Nat.add(Nu.n28(), S.Shader.cost(sa, st, sb, sc, k))), F.Fix.c(f), F.Fix.t(f), _, bs)
  W.whole(Ma.Vars.count(), sa, st, sb, sc, Nu.n28(), f, Ck.Label(), St.Var0(), Zero(), Ck.First(), St.Input(lane, more), k, m, s, left, bs,
    yes.of(S.Shader.ok(sa, st, sb, sc, f, Ck.Label()), Ck.ok(a, lane, more, t)), placed(a, lane, more, t),
    fix.ss(a, lane, more, t), fix.nx(a, lane, more, t), globals(a, lane, more, t), seen(a, lane, more, t), ready(a, lane, more, t), zero(a, lane, more, t),
    (%parts() : {S.Shader.run(_, k, F.Fix.lane(f), m) == Some{s} : Maybe<&2, Me.St>};
      (%Equal.sym(U32, F.Fix.lane(f), lane, fix.lane(a, lane, more, t)) : {S.Shader.run(Ma.Machine.shader(), k, _, m) == Some{s} : Maybe<&2, Me.St>}; h)),
    Equal.sym(Mm.Buffers, F.Fix.t(f), t, fix.t(a, lane, more, t)),
    (%Equal.sym(U32, F.Fix.a(f), a, fix.a(a, lane, more, t)) : E.Mem(_, bs, m); mem),
    (%cost.eq(k) : L.Le(_, left); le))
