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
import ./ks.bend as Ks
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

def parts() -> {Ma.Machine.shader() == Sh.Shader{Ma.Vars.count(), Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader())} : Sh.Shader}:
  {==}

def fix.def(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  {Ck.Fix(a, lane, more, t) == F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t} : F.Fix}:
  St.fix.open(a, lane, more, t)

def fix.c(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.c(Ck.Fix(a, lane, more, t)) == Ck.Code() : Ln.Code}:
  Equal.trans(Ln.Code, F.Fix.c(Ck.Fix(a, lane, more, t)), F.Fix.c(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}), Ck.Code(),
    Equal.cong(F.Fix, Ln.Code, f => F.Fix.c(f), Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}, fix.def(a, lane, more, t)),
    {==})

def fix.ids(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.ids(Ck.Fix(a, lane, more, t)) == Ck.Ids() : Sh.Ids}:
  Equal.trans(Sh.Ids, F.Fix.ids(Ck.Fix(a, lane, more, t)), F.Fix.ids(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}), Ck.Ids(),
    Equal.cong(F.Fix, Sh.Ids, f => F.Fix.ids(f), Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}, fix.def(a, lane, more, t)),
    {==})

def fix.ss(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {S.Made.ss(28n, Ck.First()) == F.Fix.ss(Ck.Fix(a, lane, more, t)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, S.Made.ss(28n, Ck.First()), F.Fix.ss(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}), F.Fix.ss(Ck.Fix(a, lane, more, t)),
    {==},
    Equal.cong(F.Fix, List<&2, U32>, f => F.Fix.ss(f), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}, Ck.Fix(a, lane, more, t),
      Equal.sym(F.Fix, Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}, fix.def(a, lane, more, t))))

def fix.t(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.t(Ck.Fix(a, lane, more, t)) == t : Mm.Buffers}:
  {==}

def start.eq(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers, +turns: Nat) ->
  {Start(a, lane, more, t, turns) == W.Start(Ck.Fix(a, lane, more, t), 28n, S.Shader.first(Ck.A(Ma.Machine.shader()), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label()), Ck.Label(), St.Var0(), Zero(), Ck.First(), St.Input(lane, more), turns) : Ln.Lane}:
  {==}

def zero.eq(-u: Unit) -> {Zero() == Sh.Ids.const(Ck.Ids(), 0) : U32}:
  Equal.trans(U32, Zero(), 18, Sh.Ids.const(Ck.Ids(), 0), {==},
    Equal.sym(U32, Sh.Ids.const(Ck.Ids(), 0), 18, Equal.trans(U32, Sh.Ids.const(Ck.Ids(), 0), Sh.Ids.const(Ks.Ids0(), 0), 18, Equal.cong(Sh.Ids, U32, ids => Sh.Ids.const(ids, 0), Ck.Ids(), Ks.Ids0(), Ck.ids.is()), {==})))

def var0.is() -> {St.Var0() == 92 : U32}:
  {==}

def Vals0() -> F.Vals():
  S.Made.vals(28n, 92, Ck.First(), Tr.Tree.none{})

def vals.eq(-u: Unit) -> {W.Vals(28n, St.Var0(), Ck.First()) == St.Vals() : F.Vals()}:
  Equal.trans(F.Vals(), W.Vals(28n, St.Var0(), Ck.First()), S.Made.vals(28n, St.Var0(), Ck.First(), Tr.Tree.none{}), St.Vals(),
    {==},
    Equal.trans(F.Vals(), S.Made.vals(28n, St.Var0(), Ck.First(), Tr.Tree.none{}), S.Made.vals(28n, 92, Ck.First(), Tr.Tree.none{}), St.Vals(),
      Equal.cong(U32, F.Vals(), id => S.Made.vals(28n, id, Ck.First(), Tr.Tree.none{}), St.Var0(), 92, var0.is()),
      Equal.trans(F.Vals(), S.Made.vals(28n, 92, Ck.First(), Tr.Tree.none{}), Vals0(), St.Vals(),
        {==},
        Equal.sym(F.Vals(), St.Vals(), Vals0(), {==}))))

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
    {==})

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
      Equal.trans(U32, Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader())), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Ma.Vars.count()), Ck.Label(), Equal.cong(U32, U32, v => Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), v), Tt.Shader.vars(Ma.Machine.shader()), Ma.Vars.count(), {==}), Equal.trans(U32, Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), Ma.Vars.count()), Ck.Label(), Equal.cong(Sh.Ids, U32, ids2 => Sh.Ids.var(ids2, Ma.Vars.count()), Tt.Shader.ids(Ma.Machine.shader()), Ck.Ids(), Equal.sym(Sh.Ids, Ck.Ids(), Tt.Shader.ids(Ma.Machine.shader()), Ck.ids.unfold(Unit{}))), Equal.sym(U32, Ck.Label(), Sh.Ids.var(Ck.Ids(), Ma.Vars.count()), Ck.label.unfold(Unit{}))))))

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

# LAW: Lane.start gives it
def start(+words: Nat, +a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers, +w: Ds.Which, +turns: Nat, h: {Ds.Which.input(w, 28) == Some{St.Number(lane, more)} : Maybe<&2, Sx.Val>}) ->
  {Ds.Lane.start(Ck.Tree(words), Ck.Code(), a, w, turns) == Some{Start(a, lane, more, t, turns)} : Maybe<&2, Ln.Lane>}:
  Equal.trans(Maybe<&2, Ln.Lane>,
    Ds.Lane.start(Ck.Tree(words), Ck.Code(), a, w, turns),
    Maybe.bind(&2, Sx.Fun, Ln.Lane, Ln.Code.fun(Ck.Code(), 13), g => Maybe.map(&2, Ln.Lane, Ln.Lane, l => Ln.Lane.root(l), Ln.Lane.call(g, Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0))),
    Some{Start(a, lane, more, t, turns)},
    (%Equal.sym(Maybe<&2, Sx.Val>, Ds.Which.input(w, 28), Some{St.Number(lane, more)}, h) : {Maybe.bind(&2, Tr.Tree<Sx.Val>, Ln.Lane, Maybe.bind(&2, Sx.Val, Tr.Tree<Sx.Val>, _, x => Some{Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, x)}), vs => Maybe.bind(&2, Sx.Fun, Ln.Lane, Ln.Code.fun(Ck.Code(), 13), g2 => Maybe.map(&2, Ln.Lane, Ln.Lane, l2 => Ln.Lane.root(l2), Ln.Lane.call(g2, Nil{}, Ds.Lane.new(a, vs, turns), 0)))) == Maybe.bind(&2, Sx.Fun, Ln.Lane, Ln.Code.fun(Ck.Code(), 13), g2 => Maybe.map(&2, Ln.Lane, Ln.Lane, l2 => Ln.Lane.root(l2), Ln.Lane.call(g2, Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0))) : Maybe<&2, Ln.Lane>}; {==}),
    Equal.trans(Maybe<&2, Ln.Lane>, Maybe.bind(&2, Sx.Fun, Ln.Lane, Ln.Code.fun(Ck.Code(), 13), g3 => Maybe.map(&2, Ln.Lane, Ln.Lane, l3 => Ln.Lane.root(l3), Ln.Lane.call(g3, Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0))), Maybe.map(&2, Ln.Lane, Ln.Lane, l3 => Ln.Lane.root(l3), Ln.Lane.call(Tt.Shader.main(Ma.Machine.shader()), Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0)), Some{Start(a, lane, more, t, turns)}, (%Equal.sym(Maybe<&2, Sx.Fun>, Ln.Code.fun(Ck.Code(), 13), Some{Tt.Shader.main(Ma.Machine.shader())}, Equal.trans(Maybe<&2, Sx.Fun>, Ln.Code.fun(Ck.Code(), 13), Ln.Code.fun(Ds.Code.of(Ck.Tree(0n)), 13), Some{Tt.Shader.main(Ma.Machine.shader())}, Equal.cong(Ln.Code, Maybe<&2, Sx.Fun>, c => Ln.Code.fun(c, 13), Ck.Code(), Ds.Code.of(Ck.Tree(0n)), St.code.open(Unit{})), Equal.trans(Maybe<&2, Sx.Fun>, Ln.Code.fun(Ds.Code.of(Ck.Tree(0n)), 13), Ln.Code.fun(Ds.Code.of(St.Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader()))), 13), Some{Tt.Shader.main(Ma.Machine.shader())}, Equal.cong(Sx.Module, Maybe<&2, Sx.Fun>, m => Ln.Code.fun(Ds.Code.of(m), 13), Ck.Tree(0n), St.Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader())), St.tree.open(Unit{})), {==}))) : {Maybe.bind(&2, Sx.Fun, Ln.Lane, _, g3 => Maybe.map(&2, Ln.Lane, Ln.Lane, l3 => Ln.Lane.root(l3), Ln.Lane.call(g3, Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0))) == Maybe.map(&2, Ln.Lane, Ln.Lane, l3 => Ln.Lane.root(l3), Ln.Lane.call(Tt.Shader.main(Ma.Machine.shader()), Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0)) : Maybe<&2, Ln.Lane>}; {==}), Equal.trans(Maybe<&2, Ln.Lane>, Maybe.map(&2, Ln.Lane, Ln.Lane, l3 => Ln.Lane.root(l3), Ln.Lane.call(Tt.Shader.main(Ma.Machine.shader()), Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0)), Maybe.map(&2, Ln.Lane, Ln.Lane, l3 => Ln.Lane.root(l3), Ln.Lane.call(Sx.Fun{13, Tt.Ty.main(), Nil{}, Con{Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))), S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label())}}, Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0)), Some{Start(a, lane, more, t, turns)}, Equal.cong(Sx.Fun, Maybe<&2, Ln.Lane>, g3 => Maybe.map(&2, Ln.Lane, Ln.Lane, l3 => Ln.Lane.root(l3), Ln.Lane.call(g3, Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0)), Tt.Shader.main(Ma.Machine.shader()), Sx.Fun{13, Tt.Ty.main(), Nil{}, Con{Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))), S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label())}}, Equal.trans(Sx.Fun, Tt.Shader.main(Ma.Machine.shader()), Sx.Fun{13, Tt.Ty.main(), Nil{}, Tt.Shader.blocks(Ma.Machine.shader(), Tt.Shader.ids(Ma.Machine.shader()), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader())))}, Sx.Fun{13, Tt.Ty.main(), Nil{}, Con{Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))), S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label())}}, {==}, Equal.cong(List<&2, Sx.Block>, Sx.Fun, bs => Sx.Fun{13, Tt.Ty.main(), Nil{}, bs}, Tt.Shader.blocks(Ma.Machine.shader(), Tt.Shader.ids(Ma.Machine.shader()), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader()))), Con{Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))), S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label())}, Equal.trans(List<&2, Sx.Block>, Tt.Shader.blocks(Ma.Machine.shader(), Tt.Shader.ids(Ma.Machine.shader()), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader()))), Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()), Con{Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))), S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label())}, shader.blocks.canon(Unit{}), shader.blocks.split(Unit{}))))), Equal.trans(Maybe<&2, Ln.Lane>, Maybe.map(&2, Ln.Lane, Ln.Lane, l3 => Ln.Lane.root(l3), Ln.Lane.call(Sx.Fun{13, Tt.Ty.main(), Nil{}, Con{Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))), S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label())}}, Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0)), Some{Ln.Lane{Mm.Self{a, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), 1073741824}, Nil{}, Ck.Label(), Tt.Vars.make(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Tt.Tail.code(S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())))), Tt.Tail.end(S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())), None{}, turns}}, Some{Start(a, lane, more, t, turns)}, {\{Tt.Tail: _ => _ => _ => {==}; \{}} : @+first2: Tt.Tail -> {Maybe.map(&2, Ln.Lane, Ln.Lane, x2 => Ln.Lane.root(x2), Ln.Lane.call(Sx.Fun{13, Tt.Ty.main(), Nil{}, Con{Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), first2)), S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label())}}, Nil{}, Ds.Lane.new(a, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), turns), 0)) == Some{Ln.Lane{Mm.Self{a, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), 1073741824}, Nil{}, Ck.Label(), Tt.Vars.make(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Tt.Tail.code(first2))), Tt.Tail.end(first2), None{}, turns}} : Maybe<&2, Ln.Lane>}}(S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())), Equal.cong(Ln.Lane, Maybe<&2, Ln.Lane>, l3 => Some{l3}, Ln.Lane{Mm.Self{a, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), 1073741824}, Nil{}, Ck.Label(), Tt.Vars.make(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Tt.Tail.code(S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())))), Tt.Tail.end(S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())), None{}, turns}, Start(a, lane, more, t, turns), Equal.trans(Ln.Lane, Ln.Lane{Mm.Self{a, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), 1073741824}, Nil{}, Ck.Label(), Tt.Vars.make(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Tt.Tail.code(S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())))), Tt.Tail.end(S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label())), None{}, turns}, W.Start(Ck.Fix(a, lane, more, t), 28n, S.Shader.first(Ck.A(Ma.Machine.shader()), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label()), Ck.Label(), St.Var0(), Zero(), Ck.First(), St.Input(lane, more), turns), Start(a, lane, more, t, turns), lane.start.match(Mm.Self{a, 0n, Mm.Clock.new()}, Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, St.Number(lane, more)), St.Input(lane, more), 1073741824, Ck.First(), Ck.Label(), U32.to_nat(Ma.Vars.count()), 28n, Sh.Ids.var(Ck.Ids(), 0), St.Var0(), Sh.Ids.const(Ck.Ids(), 0), Zero(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()), S.Shader.first(Ck.A(Ma.Machine.shader()), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label()), turns, Ck.Fix(a, lane, more, t), Equal.trans(Mm.Self, Mm.Self{a, 0n, Mm.Clock.new()}, F.Fix.me(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}), F.Fix.me(Ck.Fix(a, lane, more, t)), {==}, Equal.cong(F.Fix, Mm.Self, f => F.Fix.me(f), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}, Ck.Fix(a, lane, more, t), Equal.sym(F.Fix, Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}, fix.def(a, lane, more, t)))), {==}, {==}, {==}, Equal.trans(U32, Sh.Ids.var(Ck.Ids(), 0), 92, St.Var0(), Equal.trans(U32, Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.var(Ks.Ids0(), 0), 92, Equal.cong(Sh.Ids, U32, ids2 => Sh.Ids.var(ids2, 0), Ck.Ids(), Ks.Ids0(), Ck.ids.is()), {==}), Equal.sym(U32, St.Var0(), 92, var0.is())), Equal.sym(U32, Zero(), Sh.Ids.const(Ck.Ids(), 0), zero.eq(Unit{})), Equal.cong(Sh.Ids, Tt.Tail, ids => S.Shader.first(Ck.A(Ma.Machine.shader()), ids, Ck.Label()), Ck.Ids(), F.Fix.ids(Ck.Fix(a, lane, more, t)), Equal.sym(Sh.Ids, F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Ids(), fix.ids(a, lane, more, t)))), Equal.sym(Ln.Lane, Start(a, lane, more, t, turns), W.Start(Ck.Fix(a, lane, more, t), 28n, S.Shader.first(Ck.A(Ma.Machine.shader()), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label()), Ck.Label(), St.Var0(), Zero(), Ck.First(), St.Input(lane, more), turns), start.eq(a, lane, more, t, turns))))))))

def placed(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> C.Placed(S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label()), Ck.Fix(a, lane, more, t)):
  %Equal.sym(Sh.Ids, F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Ids(), fix.ids(a, lane, more, t)) : C.Placed(S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), _, Ck.Label()), Ck.Fix(a, lane, more, t))
  C.placed.next(Ck.Fix(a, lane, more, t), Tt.Tail.block(Ck.Label(), Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))), S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label()), (%shader.blocks.split(Unit{}) : C.Placed(_, Ck.Fix(a, lane, more, t)); La.placed.go(Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()), Tr.Tree.none{}, Ck.Fix(a, lane, more, t), La.Code.blocks(Ck.Code()), Equal.trans(La.Blocks(), La.Code.blocks(Ck.Code()), La.Code.blocks(Ds.Code.of(Ck.Tree(0n))), Ds.Blocks.by_label(Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()), Tr.Tree.none{}), Equal.cong(Ln.Code, La.Blocks(), c2 => La.Code.blocks(c2), Ck.Code(), Ds.Code.of(Ck.Tree(0n)), St.code.open(Unit{})), Equal.trans(La.Blocks(), La.Code.blocks(Ds.Code.of(Ck.Tree(0n))), La.Code.blocks(Ds.Code.of(St.Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader())))), Ds.Blocks.by_label(Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()), Tr.Tree.none{}), Equal.cong(Sx.Module, La.Blocks(), m => La.Code.blocks(Ds.Code.of(m)), Ck.Tree(0n), St.Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader())), St.tree.open(Unit{})), Equal.trans(La.Blocks(), La.Code.blocks(Ds.Code.of(St.Mod.of(Ma.Machine.shader(), Tt.Shader.ks(Ma.Machine.shader())))), Ds.Blocks.by_label(Tt.Shader.blocks(Ma.Machine.shader(), Tt.Shader.ids(Ma.Machine.shader()), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader()))), Tr.Tree.none{}), Ds.Blocks.by_label(Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()), Tr.Tree.none{}), {==}, Equal.cong(List<&2, Sx.Block>, La.Blocks(), bs => Ds.Blocks.by_label(bs, Tr.Tree.none{}), Tt.Shader.blocks(Ma.Machine.shader(), Tt.Shader.ids(Ma.Machine.shader()), Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Tt.Shader.vars(Ma.Machine.shader()))), Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()), shader.blocks.canon(Unit{}))))), Equal.cong(Ln.Code, La.Blocks(), c => La.Code.blocks(c), F.Fix.c(Ck.Fix(a, lane, more, t)), Ck.Code(), fix.c(a, lane, more, t)), Ck.fresh())))

# the steps after the variables are made and cleared, when the loop ends in k turns
def Cost(+k: Nat) -> Nat:
  S.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), k)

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
    Ck.ok(a, lane, more, t), placed(a, lane, more, t),
    fix.ss(a, lane, more, t), Equal.trans(U32, S.Made.nx(28n, Ck.First()), F.Fix.nx(F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}), F.Fix.nx(Ck.Fix(a, lane, more, t)), {==}, Equal.cong(F.Fix, U32, f2 => F.Fix.nx(f2), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}, Ck.Fix(a, lane, more, t), Equal.sym(F.Fix, Ck.Fix(a, lane, more, t), F.Fix{Ck.Code(), a, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), S.Made.ss(28n, Ck.First()), S.Made.nx(28n, Ck.First()), lane, more, t}, fix.def(a, lane, more, t)))), (%Equal.sym(F.Vals(), W.Vals(28n, St.Var0(), Ck.First()), St.Vals(), vals.eq(Unit{})) : F.Globals(Ck.Fix(a, lane, more, t), _); (((%Equal.sym(Sh.Ids, F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Ids(), fix.ids(a, lane, more, t)) : F.Consts(F.Ids.ks(_), Sh.Id.consts(), Ck.Fix(a, lane, more, t), St.Vals()); St.consts(a, lane, more, t)), (%fix.ss(a, lane, more, t) : F.Vars(_, 0, Ck.Fix(a, lane, more, t), St.Vals()); St.vars(a, lane, more, t))), (St.bufs(a, lane, more, t), St.input(a, lane, more, t)))), (St.slots(lane, more), St.number(lane, more)), (%Equal.sym(F.Vals(), W.Vals(28n, St.Var0(), Ck.First()), St.Vals(), vals.eq(Unit{})) : S.Ready(S.Made.ss(28n, Ck.First()), St.Var0(), Ck.Fix(a, lane, more, t), _, S.Made.vt(28n, Ck.First(), St.Input(lane, more))); %Equal.sym(F.Vals(), S.Made.vt(28n, Ck.First(), St.Input(lane, more)), St.Made(lane, more), {==}) : S.Ready(S.Made.ss(28n, Ck.First()), St.Var0(), Ck.Fix(a, lane, more, t), St.Vals(), _); St.ready(a, lane, more, t)), (%Equal.sym(F.Vals(), W.Vals(28n, St.Var0(), Ck.First()), St.Vals(), vals.eq(Unit{})) : F.Has(Ck.Fix(a, lane, more, t), _, Zero(), Sp.Lit(0)); %Equal.sym(U32, Zero(), Sh.Ids.const(Ck.Ids(), 0), zero.eq(Unit{})) : F.Has(Ck.Fix(a, lane, more, t), St.Vals(), _, Sp.Lit(0)); St.zero(a, lane, more, t)),
    (%parts() : {S.Shader.run(_, k, F.Fix.lane(f), m) == Some{s} : Maybe<&2, Me.St>};
      (%Equal.sym(U32, F.Fix.lane(f), lane, {==}) : {S.Shader.run(Ma.Machine.shader(), k, _, m) == Some{s} : Maybe<&2, Me.St>}; h)),
    Equal.sym(Mm.Buffers, F.Fix.t(f), t, fix.t(a, lane, more, t)),
    (%Equal.sym(U32, F.Fix.a(f), a, {==}) : E.Mem(_, bs, m); mem),
    (%cost.eq(k) : L.Le(_, left); le))
