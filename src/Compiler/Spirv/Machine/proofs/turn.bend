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
import ../../../../Shared/proofs/kit.bend as Ki

# A lane that runs the machine alone
# ==================================
#
# The types are those that W.whole asks for, word by word: so the checker does not unfold the machine to compare them.


def map.call(a: U32, lane: U32, more: List<&2, Sx.Val>, turns: Nat) -> Maybe<&2,  Ln.Lane>:
  Maybe.map(&2, Ln.Lane, Ln.Lane, l3 => Ln.Lane.root(l3), Ln.Lane.call(Tt.Shader.main(Ma.Machine.shader()), Nil{}, Ds.Lane.new(a, St.set.none(lane, more), turns), 0))
def make.count() -> List<&2, Sx.Ins>:
  Tt.Vars.make(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), 0), Tt.Vars.clear(U32.to_nat(Ma.Vars.count()), Sh.Ids.var(Ck.Ids(), 0), Sh.Ids.const(Ck.Ids(), 0), Tt.Tail.code(Ck.first.A())))

def rest.A() -> List<&2, Sx.Block>:
  S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), Ck.Ids(), Ck.Label())

def blocks.shader() -> List<&2, Sx.Block>:
  Tt.Shader.blocks(Ma.Machine.shader(), Tt.ids.shader(), Sh.Ids.var(Tt.ids.shader(), Tt.vars.shader()))

def Zero() -> U32:
  Sh.Ids.const(Ck.Ids(), 0)

# the lane with the number a before its first step, where the shader sees the number lane
def Start(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers, turns: Nat) -> Ln.Lane:
  W.Start(Ck.Fix(a, lane, more, t), 28n, S.Shader.first(Ck.A(Ma.Machine.shader()), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label()), Ck.Label(), St.Var0(), Zero(), Ck.First(), St.Input(lane, more), turns)

def parts() -> {Ma.Machine.shader() == Sh.Shader{Ma.Vars.count(), Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader())} : Sh.Shader}:
  {==}

def fix.ids(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.ids(Ck.Fix(a, lane, more, t)) == Ck.Ids() : Sh.Ids}:
  Equal.trans(Sh.Ids, F.Fix.ids(Ck.Fix(a, lane, more, t)), F.Fix.ids(Ck.Fix.Code(a, lane, more, t)), Ck.Ids(),
    (%St.fix.open(a, lane, more, t) : {F.Fix.ids(Ck.Fix(a, lane, more, t)) == F.Fix.ids(_) : Sh.Ids}; {==}),
    {==})

def fix.t(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> {F.Fix.t(Ck.Fix(a, lane, more, t)) == t : Mm.Buffers}:
  {==}

def start.eq(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers, +turns: Nat) ->
  {Start(a, lane, more, t, turns) == W.Start(Ck.Fix(a, lane, more, t), 28n, S.Shader.first(Ck.A(Ma.Machine.shader()), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label()), Ck.Label(), St.Var0(), Zero(), Ck.First(), St.Input(lane, more), turns) : Ln.Lane}:
  {==}

def zero.eq(-u: Unit) -> {Zero() == Sh.Ids.const(Ck.Ids(), 0) : U32}:
  -t1 = Sh.Ids.const(Ck.Ids(), 0)
  %Equal.sym(U32, t1, 18, Equal.trans(U32, t1, Sh.Ids.const(Ks.Ids0(), 0), 18, (%Ck.ids.is() : {t1 == Sh.Ids.const(_, 0) : U32}; {==}), {==})) : {Zero() == _ : U32}
  {==}

def var0.is() -> {St.Var0() == 92 : U32}:
  {==}

def Vals0() -> F.Vals():
  S.Made.vals(28n, 92, Ck.First(), Tr.Tree.none{})

def vals.eq(-u: Unit) -> {W.Vals(28n, St.Var0(), Ck.First()) == St.Vals() : F.Vals()}:
  %Equal.trans(F.Vals(), S.Made.vals(28n, 92, Ck.First(), Tr.Tree.none{}), Vals0(), St.Vals(),
        {==},
        Equal.sym(F.Vals(), St.Vals(), Vals0(), {==})) : {W.Vals(28n, St.Var0(), Ck.First()) == _ : F.Vals()}
  %var0.is() : {W.Vals(28n, St.Var0(), Ck.First()) == S.Made.vals(28n, _, Ck.First(), Tr.Tree.none{}) : F.Vals()}
  {==}

def shader.blocks.split(-u: Unit) ->
  {Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()) ==
    Con{Tt.Tail.block(Ck.Label(), Ck.start.count()),
      rest.A()} : List<&2, Sx.Block>}:
  -t1 = Ma.Machine.shader()
  -t2 = Tt.Shader.blocks(t1, Ck.Ids(), Ck.Label())
  Equal.trans(List<&2, Sx.Block>,
    t2,
    Tt.Shader.blocks(Sh.Shader{Ma.Vars.count(), Ck.A(t1), Ck.T(t1), Ck.B(t1), Ck.Z(t1)}, Ck.Ids(), Ck.Label()),
    Con{Tt.Tail.block(Ck.Label(), Ck.start.count()),
      rest.A()},
    (%parts() : {t2 == Tt.Shader.blocks(_, Ck.Ids(), Ck.Label()) : List<&2, Sx.Block>}; {==}),
    {==})

def shader.blocks.canon(-u: Unit) ->
  {blocks.shader() ==
    Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), Ck.Label()) : List<&2, Sx.Block>}:
  -t2 = Ma.Vars.count()
  -t1 = Tt.ids.shader()
  %Equal.trans(U32, Sh.Ids.var(t1, Tt.vars.shader()), Sh.Ids.var(t1, t2), Ck.Label(), Equal.cong(U32, U32, v => Sh.Ids.var(t1, v), Tt.vars.shader(), t2, {==}), (%Equal.sym(U32, Ck.Label(), Sh.Ids.var(Ck.Ids(), t2), Ck.label.unfold(Unit{})) : {Sh.Ids.var(t1, t2) == _ : U32}; Equal.cong(Sh.Ids, U32, ids2 => Sh.Ids.var(ids2, t2), t1, Ck.Ids(), Equal.sym(Sh.Ids, Ck.Ids(), t1, Ck.ids.unfold(Unit{}))))) : {blocks.shader() == Tt.Shader.blocks(Ma.Machine.shader(), Ck.Ids(), _) : List<&2, Sx.Block>}
  Equal.cong(Sh.Ids, List<&2, Sx.Block>, ids => Tt.Shader.blocks(Ma.Machine.shader(), ids, Sh.Ids.var(t1, Tt.vars.shader())),
      t1, Ck.Ids(),
      Equal.sym(Sh.Ids, Ck.Ids(), t1, Ck.ids.unfold(Unit{})))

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
  -t4 = Tt.Tail.code(f1)
  -t3 = Tt.Tail.end(f1)
  -t2 = Tt.Vars.make(n1, id1, Tt.Vars.clear(n1, id1, z1, t4))
  -t1 = W.Start(fx, n2, f2, l, id2, z2, nx2, vt2, turns)
  %Equal.sym(Mm.Self, me1, F.Fix.me(fx), eme) :
    {Ln.Lane{_, Tr.Tree.none{}, Ln.Vars{vt1, nx1}, Nil{}, l, t2, t3, None{}, turns} ==
     t1 : Ln.Lane}
  %Equal.sym(F.Vals(), vt1, vt2, evt) :
    {Ln.Lane{F.Fix.me(fx), Tr.Tree.none{}, Ln.Vars{_, nx1}, Nil{}, l, t2, t3, None{}, turns} ==
     t1 : Ln.Lane}
  %Equal.sym(U32, nx1, nx2, enx) :
    {Ln.Lane{F.Fix.me(fx), Tr.Tree.none{}, Ln.Vars{vt2, _}, Nil{}, l, t2, t3, None{}, turns} ==
     t1 : Ln.Lane}
  %Equal.sym(Nat, n1, n2, en) :
    {Ln.Lane{F.Fix.me(fx), Tr.Tree.none{}, Ln.Vars{vt2, nx2}, Nil{}, l, Tt.Vars.make(_, id1, Tt.Vars.clear(_, id1, z1, t4)), t3, None{}, turns} ==
     t1 : Ln.Lane}
  %Equal.sym(U32, id1, id2, eid) :
    {Ln.Lane{F.Fix.me(fx), Tr.Tree.none{}, Ln.Vars{vt2, nx2}, Nil{}, l, Tt.Vars.make(n2, _, Tt.Vars.clear(n2, _, z1, t4)), t3, None{}, turns} ==
     t1 : Ln.Lane}
  %Equal.sym(U32, z1, z2, ez) :
    {Ln.Lane{F.Fix.me(fx), Tr.Tree.none{}, Ln.Vars{vt2, nx2}, Nil{}, l, Tt.Vars.make(n2, id2, Tt.Vars.clear(n2, id2, _, t4)), t3, None{}, turns} ==
     t1 : Ln.Lane}
  %Equal.sym(Tt.Tail, f1, f2, ef) :
    {Ln.Lane{F.Fix.me(fx), Tr.Tree.none{}, Ln.Vars{vt2, nx2}, Nil{}, l, Tt.Vars.make(n2, id2, Tt.Vars.clear(n2, id2, z2, Tt.Tail.code(_))), Tt.Tail.end(_), None{}, turns} ==
     t1 : Ln.Lane}
  {==}

# LAW: Lane.start gives it
def start(+words: Nat, +a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers, +w: Ds.Which, +turns: Nat, h: {Ds.Which.input(w, 28) == Some{St.Number(lane, more)} : Maybe<&2, Sx.Val>}) ->
  {Ds.Lane.start(Ck.Tree(words), Ck.Code(), a, w, turns) == Some{Start(a, lane, more, t, turns)} : Maybe<&2, Ln.Lane>}:
  -t17 = Ln.Code.fun(Ds.Code.of(Ck.Tree(0n)), 13)
  +t16 = Ma.Vars.count()
  +t15 = St.set.none(lane, more)
  +t14 = Sh.Ids.const(Ck.Ids(), 0)
  -t13 = Tt.Tail.end(Ck.first.A())
  -t11 = Start(a, lane, more, t, turns)
  -t10: Sx.Fun = Sx.Fun{13, Tt.Ty.main(), Nil{}, Con{Tt.Tail.block(Ck.Label(), Ck.start.count()), rest.A()}}
  -t9: Sx.Fun = Sx.Fun{13, Tt.Ty.main(), Nil{}, blocks.shader()}
  -t8 = map.call(a, lane, more, turns)
  +t7 = Ma.Machine.shader()
  +t6 = Sh.Ids.var(Ck.Ids(), 0)
  -t5: Ln.Vars = Ln.Vars{t15, 1073741824}
  -t4 = Ln.Code.fun(Ck.Code(), 13)
  +t3: Mm.Self = Mm.Self{a, 0n, Mm.Clock.new()}
  +t2 = Ck.Fix(a, lane, more, t)
  +t12 = S.Shader.first(Ck.A(t7), F.Fix.ids(t2), Ck.Label())
  -t1 = Ds.Lane.new(a, t15, turns)
  %Equal.trans(Maybe<&2, Ln.Lane>, Maybe.bind(&2, Sx.Fun, Ln.Lane, t4, g3 => Maybe.map(&2, Ln.Lane, Ln.Lane, l3 => Ln.Lane.root(l3), Ln.Lane.call(g3, Nil{}, t1, 0))), t8, Some{t11}, (%Equal.sym(Maybe<&2, Sx.Fun>, t4, Some{Tt.Shader.main(t7)}, (%Equal.trans(Maybe<&2, Sx.Fun>, t17, Ln.Code.fun(Ds.Code.of(St.of.shader()), 13), Some{Tt.Shader.main(t7)}, (%St.tree.open(Unit{}) : {t17 == Ln.Code.fun(Ds.Code.of(_), 13) : Maybe<&2, Sx.Fun>}; {==}), {==}) : {t4 == _ : Maybe<&2, Sx.Fun>}; %St.code.open(Unit{}) : {t4 == Ln.Code.fun(_, 13) : Maybe<&2, Sx.Fun>}; {==})) : {Maybe.bind(&2, Sx.Fun, Ln.Lane, _, g3 => Maybe.map(&2, Ln.Lane, Ln.Lane, l3 => Ln.Lane.root(l3), Ln.Lane.call(g3, Nil{}, t1, 0))) == t8 : Maybe<&2, Ln.Lane>}; {==}), (%Equal.trans(Maybe<&2, Ln.Lane>, Maybe.map(&2, Ln.Lane, Ln.Lane, l3 => Ln.Lane.root(l3), Ln.Lane.call(t10, Nil{}, t1, 0)), Some{Ln.Lane{t3, Tr.Tree.none{}, t5, Nil{}, Ck.Label(), make.count(), t13, None{}, turns}}, Some{t11}, {\{Tt.Tail: _ => _ => _ => {==}; \{}} : @+first2: Tt.Tail -> {Maybe.map(&2, Ln.Lane, Ln.Lane, x2 => Ln.Lane.root(x2), Ln.Lane.call(Sx.Fun{13, Tt.Ty.main(), Nil{}, Con{Tt.Tail.block(Ck.Label(), Tt.Tail.start(t16, Ck.Ids(), first2)), rest.A()}}, Nil{}, t1, 0)) == Some{Ln.Lane{t3, Tr.Tree.none{}, t5, Nil{}, Ck.Label(), Tt.Vars.make(U32.to_nat(t16), t6, Tt.Vars.clear(U32.to_nat(t16), t6, t14, Tt.Tail.code(first2))), Tt.Tail.end(first2), None{}, turns}} : Maybe<&2, Ln.Lane>}}(Ck.first.A()), (%Equal.sym(Ln.Lane, t11, W.Start(t2, 28n, t12, Ck.Label(), St.Var0(), Zero(), Ck.First(), St.Input(lane, more), turns), start.eq(a, lane, more, t, turns)) : {Some{Ln.Lane{t3, Tr.Tree.none{}, t5, Nil{}, Ck.Label(), make.count(), t13, None{}, turns}} == Some{_} : Maybe<&2, Ln.Lane>}; %lane.start.match(t3, t15, St.Input(lane, more), 1073741824, Ck.First(), Ck.Label(), U32.to_nat(t16), 28n, t6, St.Var0(), t14, Zero(), Ck.first.A(), t12, turns, t2, (%Equal.sym(F.Fix, t2, Ck.Fix.Code(a, lane, more, t), St.fix.open(a, lane, more, t)) : {t3 == F.Fix.me(_) : Mm.Self}; {==}), {==}, {==}, {==}, (%Equal.sym(U32, St.Var0(), 92, var0.is()) : {t6 == _ : U32}; Equal.trans(U32, t6, Sh.Ids.var(Ks.Ids0(), 0), 92, (%Ck.ids.is() : {t6 == Sh.Ids.var(_, 0) : U32}; {==}), {==})), Equal.sym(U32, Zero(), t14, zero.eq(Unit{})), Equal.cong(Sh.Ids, Tt.Tail, ids => S.Shader.first(Ck.A(t7), ids, Ck.Label()), Ck.Ids(), F.Fix.ids(t2), Equal.sym(Sh.Ids, F.Fix.ids(t2), Ck.Ids(), fix.ids(a, lane, more, t)))) : {Some{Ln.Lane{t3, Tr.Tree.none{}, t5, Nil{}, Ck.Label(), make.count(), t13, None{}, turns}} == Some{_} : Maybe<&2, Ln.Lane>}; {==})) : {t8 == _ : Maybe<&2, Ln.Lane>}; %Equal.trans(Sx.Fun, Tt.Shader.main(t7), t9, t10, {==}, (%shader.blocks.split(Unit{}) : {t9 == Sx.Fun{13, Tt.Ty.main(), Nil{}, _} : Sx.Fun}; %shader.blocks.canon(Unit{}) : {t9 == Sx.Fun{13, Tt.Ty.main(), Nil{}, _} : Sx.Fun}; {==})) : {t8 == Maybe.map(&2, Ln.Lane, Ln.Lane, l3 => Ln.Lane.root(l3), Ln.Lane.call(_, Nil{}, t1, 0)) : Maybe<&2, Ln.Lane>}; {==})) : {Ds.Lane.start(Ck.Tree(words), Ck.Code(), a, w, turns) == _ : Maybe<&2, Ln.Lane>}
  (%Equal.sym(Maybe<&2, Sx.Val>, Ds.Which.input(w, 28), Some{St.Number(lane, more)}, h) : {Maybe.bind(&2, Tr.Tree<Sx.Val>, Ln.Lane, Maybe.bind(&2, Sx.Val, Tr.Tree<Sx.Val>, _, x => Some{Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, x)}), vs => Maybe.bind(&2, Sx.Fun, Ln.Lane, t4, g2 => Maybe.map(&2, Ln.Lane, Ln.Lane, l2 => Ln.Lane.root(l2), Ln.Lane.call(g2, Nil{}, Ds.Lane.new(a, vs, turns), 0)))) == Maybe.bind(&2, Sx.Fun, Ln.Lane, t4, g2 => Maybe.map(&2, Ln.Lane, Ln.Lane, l2 => Ln.Lane.root(l2), Ln.Lane.call(g2, Nil{}, t1, 0))) : Maybe<&2, Ln.Lane>}; {==})

def placed(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> C.Placed(S.Shader.rest(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), F.Fix.ids(Ck.Fix(a, lane, more, t)), Ck.Label()), Ck.Fix(a, lane, more, t)):
  -t4 = Ds.Blocks.by_label(blocks.shader(), Tr.Tree.none{})
  +t3 = La.Code.blocks(Ck.Code())
  +t2 = Ma.Machine.shader()
  +t5 = Tt.Shader.blocks(t2, Ck.Ids(), Ck.Label())
  +t1 = Ck.Fix(a, lane, more, t)
  %Equal.sym(Sh.Ids, F.Fix.ids(t1), Ck.Ids(), fix.ids(a, lane, more, t)) : C.Placed(S.Shader.rest(Ck.A(t2), Ck.T(t2), Ck.B(t2), Ck.Z(t2), _, Ck.Label()), t1)
  C.placed.next(t1, Tt.Tail.block(Ck.Label(), Ck.start.count()), rest.A(), (%shader.blocks.split(Unit{}) : C.Placed(_, t1); La.placed.go(t5, Tr.Tree.none{}, t1, t3, (%Equal.trans(La.Blocks(), La.Code.blocks(Ds.Code.of(St.of.shader())), t4, Ds.Blocks.by_label(t5, Tr.Tree.none{}), {==}, (%shader.blocks.canon(Unit{}) : {t4 == Ds.Blocks.by_label(_, Tr.Tree.none{}) : La.Blocks()}; {==})) : {t3 == _ : La.Blocks()}; %St.tree.open(Unit{}) : {t3 == La.Code.blocks(Ds.Code.of(_)) : La.Blocks()}; %St.code.open(Unit{}) : {t3 == La.Code.blocks(_) : La.Blocks()}; {==}), (%St.fix.c(a, lane, more, t) : {La.Code.blocks(F.Fix.c(t1)) == La.Code.blocks(_) : La.Blocks()}; {==}), {==})))

# the steps after the variables are made and cleared, when the loop ends in k turns
def Cost(+k: Nat) -> Nat:
  S.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), k)

def add.pred(j: Nat, g: U32) -> Nat:
  Nat.add(Nat.add(28n, Nat.add(28n, Cost(j))), Nat.mul(Ki.pred(U32.to_nat(g)), 71n))


def cost.eq(+k: Nat) -> {Cost(k) == S.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), k) : Nat}:
  {==}
