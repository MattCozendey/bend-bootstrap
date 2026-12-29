# Drive: the table of a template
# ==============================
#
# What the names of a template stand for (D.Ents.eval) when the block gets more values, or
# when a value becomes known; and when the table gets one more name.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_spec.bend as V
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./tab_names.bend as N
import ./tab_view.bend as Tv
import ../../../Shared/proofs/tree_nat.bend as Ti
import ../../../Shared/proofs/kit.bend as Wk

# What a block gets
# -----------------

# what a block gets: a value that it does not know (hole), and the values us
def Gets(hole: Bool, us: Fl.Val) -> Fl.Val:
  match hole:
    case True{}:
      Fl.Val.con{Fl.Val.nil{}, us}
    case False{}:
      us

def Stand(hole: Bool, ys: Cd.Val) -> D.Rho():
  match hole:
    case True{}:
      Con{None{}, D.Rho.of(ys)}
    case False{}:
      D.Rho.of(ys)

# the table t is right for a block that gets the values us, which are ys in K, and its
# names stand for p
# the same of the list es of the m names, of which right says whether they are right
def TabIs.of(-es: List<&2, Dr.Ent>, -right: Bool, -m: Nat, -n: Nat, -hole: Bool, -kd: List<&2, Cd.Def>, -us: Fl.Val, -ys: Cd.Val, -p: D.Rho()) -> Data:
  R.P2(R.P4({p == D.Ents.eval(kd, es, Stand(hole, ys)) : D.Rho()}, {m == D.Rho.length(p) : Nat}, {n == Fl.Val.length(Gets(hole, us)) : Nat}, {n == D.Rho.length(Stand(hole, ys)) : Nat}),
    R.P3(R.True(right), R.True(Bool.or(Bool.not(hole), D.Ents.hole(es))), R.True(D.Ents.fit(es, Gets(hole, us)))))

def TabIs(t: Dr.Tab, -hole: Bool, -kd: List<&2, Cd.Def>, -us: Fl.Val, -ys: Cd.Val, -p: D.Rho()) -> Data:
  match t:
    case Dr.Tab{+es, +m, +n}:
      TabIs.of(D.Ix.list(es, m), D.Ents.are_right(es, m, n), m, n, hole, kd, us, ys, p)

def of.snoc(ys: Cd.Val, +v: Cd.Val) -> {D.Rho.of(Cd.Val.snoc(ys, v)) == D.Rho.snoc(D.Rho.of(ys), Some{v}) : D.Rho()}:
  match ys:
    case Cd.Val.con{+a, +b}:
      Equal.cong(D.Rho(), D.Rho(), q => Con{Some{a}, q}, D.Rho.of(Cd.Val.snoc(b, v)), D.Rho.snoc(D.Rho.of(b), Some{v}), of.snoc(b, v))
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}

def stand.snoc(hole: Bool, +ys: Cd.Val, +v: Cd.Val) -> {Stand(hole, Cd.Val.snoc(ys, v)) == D.Rho.snoc(Stand(hole, ys), Some{v}) : D.Rho()}:
  match hole:
    case True{}:
      Equal.cong(D.Rho(), D.Rho(), q => Con{None{}, q}, D.Rho.of(Cd.Val.snoc(ys, v)), D.Rho.snoc(D.Rho.of(ys), Some{v}), of.snoc(ys, v))
    case False{}:
      of.snoc(ys, v)

def gets.snoc(hole: Bool, -us: Fl.Val, -u: Fl.Val) -> {Gets(hole, Fl.Val.snoc(us, u)) == Fl.Val.snoc(Gets(hole, us), u) : Fl.Val}:
  match hole:
    case True{}:
      {==}
    case False{}:
      {==}

def at.last(env: Fl.Val, -u: Fl.Val) -> {Fl.Val.at(Fl.Val.snoc(env, u), Fl.Val.length(env)) == Some{u} : Maybe<&2, Fl.Val>}:
  match env:
    case Fl.Val.con{_, b}:
      at.last(b, u)
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

# What the names stand for
# ------------------------

def eval.length(es: List<&2, Dr.Ent>, +kd: List<&2, Cd.Def>, +gs: D.Rho()) -> {D.Rho.length(D.Ents.eval(kd, es, gs)) == List.length(&2, Dr.Ent, es) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      Equal.trans(Nat, D.Rho.length(D.Rho.snoc(D.Ents.eval(kd, rest, gs), D.Ent.eval(kd, e, gs, D.Ents.eval(kd, rest, gs)))), 1n+D.Rho.length(D.Ents.eval(kd, rest, gs)), 1n+List.length(&2, Dr.Ent, rest),
        N.rho.snoc.length(D.Ents.eval(kd, rest, gs), D.Ent.eval(kd, e, gs, D.Ents.eval(kd, rest, gs))),
        Equal.cong(Nat, Nat, n => 1n+n, D.Rho.length(D.Ents.eval(kd, rest, gs)), List.length(&2, Dr.Ent, rest), eval.length(rest, kd, gs)))

def zero.succ(-G: Type, -n: Nat, h: {0n == 1n+n : Nat}) -> G:
  K.ft(G, Equal.cong(Nat, Bool, i => Nat.is_eq(0n, i), 0n, 1n+n, h))

def succ.zero(-G: Type, -n: Nat, h: {1n+n == 0n : Nat}) -> G:
  zero.succ(G, n, Equal.sym(Nat, 1n+n, 0n, h))

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def succ.inj(-m: Nat, -n: Nat, h: {1n+m == 1n+n : Nat}) -> {m == n : Nat}:
  Equal.cong(Nat, Nat, i => pred(i), 1n+m, 1n+n, h)

# one name more on each side
def less.snoc2(p: D.Rho(), q: D.Rho(), a: Maybe<&2, Cd.Val>, -b: Maybe<&2, Cd.Val>, l: L.Less(p, q), e: {D.Rho.length(p) == D.Rho.length(q) : Nat}, f: @y: Cd.Val -> R.Is(a, y) -> R.Is(b, y)) ->
  L.Less(D.Rho.snoc(p, a), D.Rho.snoc(q, b)):
  match p q a:
    case Nil{} Nil{} None{}:
      Unit{}
    case Nil{} Nil{} Some{+v}:
      (f(v, {==}), Unit{})
    case Nil{} Con{c, s} a0:
      zero.succ(L.Less([a0], D.Rho.snoc(Con{c, s}, b)), D.Rho.length(s), e)
    case Con{None{}, r} Con{_, s} a0:
      less.snoc2(r, s, a0, b, l, succ.inj(D.Rho.length(r), D.Rho.length(s), e), f)
    case Con{Some{_}, r} Con{_, s} a0:
      (i, m) = l
      (i, less.snoc2(r, s, a0, b, m, succ.inj(D.Rho.length(r), D.Rho.length(s), e), f))
    case Con{c, r} Nil{} a0:
      succ.zero(L.Less(D.Rho.snoc(Con{c, r}, a0), [b]), D.Rho.length(r), e)

def ent.less(e: Dr.Ent, +kd: List<&2, Cd.Def>, +gs: D.Rho(), +hs: D.Rho(), +p: D.Rho(), +q: D.Rho(), +g: L.Less(gs, hs), +l: L.Less(p, q), -v: Cd.Val, h: R.Is(D.Ent.eval(kd, e, gs, p), v)) -> R.Is(D.Ent.eval(kd, e, hs, q), v):
  match e:
    case Dr.Ent{None{}, nd, _, _}:
      L.node(kd, p, q, l, nd, v, h)
    case Dr.Ent{Some{Fl.Atom.loc{j}}, Dr.Node.any{}, _, _}:
      L.less.at(gs, hs, j, v, g, h)
    case Dr.Ent{Some{Fl.Atom.imm{_}}, _, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.ctor{_, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.tup{_, _, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.row{_}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.norm{_}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.view{_, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.two{_, _, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.fun{_, _, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.pap{_, _, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.exp{_, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.part{_, _, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.rest{_, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.tail{_, _, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.open{_}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.prim{_, _, _}, _, _}:
      h
    case Dr.Ent{Some{Fl.Atom.loc{_}}, Dr.Node.pick{_, _, _, _, _}, _, _}:
      h

# a block that knows more of what it gets knows more of its names
def eval.less(es: List<&2, Dr.Ent>, +kd: List<&2, Cd.Def>, +gs: D.Rho(), +hs: D.Rho(), +g: L.Less(gs, hs)) -> L.Less(D.Ents.eval(kd, es, gs), D.Ents.eval(kd, es, hs)):
  match es:
    case Nil{}:
      Unit{}
    case Con{+e, +rest}:
      less.snoc2(D.Ents.eval(kd, rest, gs), D.Ents.eval(kd, rest, hs), D.Ent.eval(kd, e, gs, D.Ents.eval(kd, rest, gs)), D.Ent.eval(kd, e, hs, D.Ents.eval(kd, rest, hs)), eval.less(rest, kd, gs, hs, g),
        Equal.trans(Nat, D.Rho.length(D.Ents.eval(kd, rest, gs)), List.length(&2, Dr.Ent, rest), D.Rho.length(D.Ents.eval(kd, rest, hs)), eval.length(rest, kd, gs),
          Equal.sym(Nat, D.Rho.length(D.Ents.eval(kd, rest, hs)), List.length(&2, Dr.Ent, rest), eval.length(rest, kd, hs))),
        y => i => ent.less(e, kd, gs, hs, D.Ents.eval(kd, rest, gs), D.Ents.eval(kd, rest, hs), g, eval.less(rest, kd, gs, hs, g), y, i))

# Sorts
# -----

def has.grow(so: Dr.Sort, m: Maybe<&2, Fl.Val>, -m2: Maybe<&2, Fl.Val>, f: @-y: Fl.Val -> {m == Some{y} : Maybe<&2, Fl.Val>} -> {m2 == Some{y} : Maybe<&2, Fl.Val>}, h: R.True(D.Sort.has(so, m))) -> R.True(D.Sort.has(so, m2)):
  match so m:
    case Dr.Sort.any{} _:
      {==}
    case Dr.Sort.free{} _:
      {==}
    case Dr.Sort.data{} Some{y}:
      %Equal.sym(Maybe<&2, Fl.Val>, m2, Some{y}, f(y, {==})) : R.True(D.Sort.has(Dr.Sort.data{}, _))
      h
    case Dr.Sort.num{t} Some{y}:
      %Equal.sym(Maybe<&2, Fl.Val>, m2, Some{y}, f(y, {==})) : R.True(D.Sort.has(Dr.Sort.num{t}, _))
      h
    case Dr.Sort.data{} None{}:
      K.ff(R.True(D.Sort.has(Dr.Sort.data{}, m2)), h)
    case Dr.Sort.num{t} None{}:
      K.ff(R.True(D.Sort.has(Dr.Sort.num{t}, m2)), h)

def fits.grow(e: Dr.Ent, +env: Fl.Val, +env2: Fl.Val, +m: K.More(env, env2), h: R.True(D.Ent.fits(e, env))) -> R.True(D.Ent.fits(e, env2)):
  match e:
    case Dr.Ent{Some{Fl.Atom.loc{+j}}, _, so, _}:
      has.grow(so, Fl.Val.at(env, j), Fl.Val.at(env2, j), y => i => K.at.grow(env, env2, j, y, m, i), h)
    case Dr.Ent{Some{Fl.Atom.imm{_}}, _, _, _}:
      {==}
    case Dr.Ent{None{}, _, _, _}:
      {==}

# the sorts of the values stay when there are more values
def fit.grow(es: List<&2, Dr.Ent>, +env: Fl.Val, +env2: Fl.Val, +m: K.More(env, env2), +h: R.True(D.Ents.fit(es, env))) -> R.True(D.Ents.fit(es, env2)):
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      K.and.i(D.Ent.fits(e, env2), D.Ents.fit(rest, env2), fits.grow(e, env, env2, m, K.and.l(D.Ent.fits(e, env), D.Ents.fit(rest, env), h)),
        fit.grow(rest, env, env2, m, K.and.r(D.Ent.fits(e, env), D.Ents.fit(rest, env), h)))

def number.val(z: Nt.Number) -> {Fl.Val.number(Fl.Number.val(z)) == Some{z} : Maybe<&2, Nt.Number>}:
  match z:
    case Nt.Number.nat{_}:
      {==}
    case Nt.Number.u32{_}:
      {==}
    case Nt.Number.word{_, _}:
      {==}

# a value at an atom has the sort that the state knows
def has.of(so: Dr.Sort, -a: Fl.Atom, -x: R.Cx, -i: Nat, -env: Fl.Val, +v: Cd.Val, +E: D.Env, +u: Fl.Val, h: R.Sorted(so, Some{a}, x, i, env, v), e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, d: R.Is(D.Val.den(E, u), v)) ->
  R.True(D.Sort.has(so, Some{u})):
  match so:
    case Dr.Sort.any{}:
      {==}
    case Dr.Sort.free{}:
      {==}
    case Dr.Sort.data{}:
      Equal.trans(Bool, Fl.Val.is_data(u), Cd.Val.is_data(v), True{}, V.val.data(E, u, v, d), h)
    case Dr.Sort.num{+t}:
      (+z, (_, (k, (s, _)))) = h
      %K.some.inj(Fl.Val, Fl.Number.val(z), u, Equal.trans(Maybe<&2, Fl.Val>, Some{Fl.Number.val(z)}, Fl.Atom.val(env, a), Some{u}, Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{Fl.Number.val(z)}, s), e))
        : R.True(Fl.Val.is_num(t, _))
      %Equal.sym(Maybe<&2, Nt.Number>, Fl.Val.number(Fl.Number.val(z)), Some{z}, number.val(z)) : R.True(Nt.Number.has(_, t))
      k

# The sort of a name that is not built
# ------------------------------------

def nat.same(n: Nat) -> R.True(Nat.is_eq(n, n)):
  match n:
    case 0n:
      {==}
    case 1n+m:
      nat.same(m)

def nat.eq(a: Nat, b: Nat, h: R.True(Nat.is_eq(a, b))) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+n:
      K.ff({0n == 1n+n : Nat}, h)
    case 1n+n 0n:
      K.ff({1n+n == 0n : Nat}, h)
    case 1n+(+n) 1n+(+m):
      Equal.cong(Nat, Nat, i => 1n+i, n, m, nat.eq(n, m, h))

def sort.same(so: Dr.Sort) -> R.True(Dr.Sort.is_eq(so, so)):
  match so:
    case Dr.Sort.any{}:
      {==}
    case Dr.Sort.free{}:
      {==}
    case Dr.Sort.data{}:
      {==}
    case Dr.Sort.num{Nt.Num.nat{}}:
      {==}
    case Dr.Sort.num{Nt.Num.u32{}}:
      {==}
    case Dr.Sort.num{Nt.Num.word{n}}:
      nat.same(n)

def ctor.sort(-k: List<&2, Word(8n)>, -as: List<&2, Dr.Sym>, so: Dr.Sort, -t: Dr.Tab) -> {Dr.Node.sort(Dr.Node.ctor{k, as}, so, t) == Dr.Ctor.sort(Nt.Special.of(k), as, t) : Dr.Sort}:
  match so:
    case Dr.Sort.any{}:
      {==}
    case Dr.Sort.free{}:
      {==}
    case Dr.Sort.data{}:
      {==}
    case Dr.Sort.num{_}:
      {==}

# the sort that a node gives stays the same
def sort.again(nd: Dr.Node, so: Dr.Sort, +t: Dr.Tab) -> R.True(Dr.Sort.is_eq(Dr.Node.sort(nd, so, t), Dr.Node.sort(nd, Dr.Node.sort(nd, so, t), t))):
  match nd so:
    case Dr.Node.ctor{+k, +as} +so0:
      %Equal.sym(Dr.Sort, Dr.Node.sort(Dr.Node.ctor{k, as}, so0, t), Dr.Ctor.sort(Nt.Special.of(k), as, t), ctor.sort(k, as, so0, t)) : R.True(Dr.Sort.is_eq(_, Dr.Node.sort(Dr.Node.ctor{k, as}, _, t)))
      %Equal.sym(Dr.Sort, Dr.Node.sort(Dr.Node.ctor{k, as}, Dr.Ctor.sort(Nt.Special.of(k), as, t), t), Dr.Ctor.sort(Nt.Special.of(k), as, t), ctor.sort(k, as, Dr.Ctor.sort(Nt.Special.of(k), as, t), t))
        : R.True(Dr.Sort.is_eq(Dr.Ctor.sort(Nt.Special.of(k), as, t), _))
      sort.same(Dr.Ctor.sort(Nt.Special.of(k), as, t))
    case Dr.Node.any{} Dr.Sort.any{}:
      {==}
    case Dr.Node.any{} Dr.Sort.free{}:
      {==}
    case Dr.Node.any{} Dr.Sort.data{}:
      {==}
    case Dr.Node.any{} Dr.Sort.num{_}:
      {==}
    case Dr.Node.tup{_, _, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.tup{_, _, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.tup{_, _, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.tup{_, _, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.row{_} Dr.Sort.any{}:
      {==}
    case Dr.Node.row{_} Dr.Sort.free{}:
      {==}
    case Dr.Node.row{_} Dr.Sort.data{}:
      {==}
    case Dr.Node.row{_} Dr.Sort.num{_}:
      {==}
    case Dr.Node.norm{_} Dr.Sort.any{}:
      {==}
    case Dr.Node.norm{_} Dr.Sort.free{}:
      {==}
    case Dr.Node.norm{_} Dr.Sort.data{}:
      {==}
    case Dr.Node.norm{_} Dr.Sort.num{_}:
      {==}
    case Dr.Node.view{_, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.view{_, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.view{_, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.view{_, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.two{_, _, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.two{_, _, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.two{_, _, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.two{_, _, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.fun{_, _, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.fun{_, _, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.fun{_, _, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.fun{_, _, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.pap{_, _, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.pap{_, _, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.pap{_, _, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.pap{_, _, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.exp{_, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.exp{_, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.exp{_, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.exp{_, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.part{_, _, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.part{_, _, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.part{_, _, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.part{_, _, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.rest{_, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.rest{_, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.rest{_, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.rest{_, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.tail{_, _, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.tail{_, _, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.tail{_, _, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.tail{_, _, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.open{_} Dr.Sort.any{}:
      {==}
    case Dr.Node.open{_} Dr.Sort.free{}:
      {==}
    case Dr.Node.open{_} Dr.Sort.data{}:
      {==}
    case Dr.Node.open{_} Dr.Sort.num{_}:
      {==}
    case Dr.Node.prim{_, _, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.prim{_, _, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.prim{_, _, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.prim{_, _, _} Dr.Sort.num{_}:
      {==}
    case Dr.Node.pick{_, _, _, _, _} Dr.Sort.any{}:
      {==}
    case Dr.Node.pick{_, _, _, _, _} Dr.Sort.free{}:
      {==}
    case Dr.Node.pick{_, _, _, _, _} Dr.Sort.data{}:
      {==}
    case Dr.Node.pick{_, _, _, _, _} Dr.Sort.num{_}:
      {==}

# One more name
# -------------

def rev.go(xs: List<&2, Fl.Atom>, +ys: List<&2, Fl.Atom>, +zs: List<&2, Fl.Atom>) -> {List.reverse.go(&2, Fl.Atom, xs, List.append(&2, Fl.Atom, ys, zs)) == List.append(&2, Fl.Atom, List.reverse.go(&2, Fl.Atom, xs, ys), zs) : List<&2, Fl.Atom>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, rest}:
      rev.go(rest, Con{a, ys}, zs)

# the atoms in the order of the values
def rev.con(+a: Fl.Atom, +as: List<&2, Fl.Atom>) -> {List.reverse(&2, Fl.Atom, Con{a, as}) == List.append(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), [a]) : List<&2, Fl.Atom>}:
  rev.go(as, Nil{}, [a])

# a value at an atom, and the values at more atoms
def are.con(-a: Fl.Atom, -bs: List<&2, Fl.Atom>, -E: D.Env, -env: Fl.Val, -u: Fl.Val, -us: Fl.Val, -y: Cd.Val, -ys: Cd.Val, e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, d: R.Is(D.Val.den(E, u), y), g: R.Atoms.are(E, env, bs, us, ys)) ->
  R.Atoms.are(E, env, Con{a, bs}, Fl.Val.con{u, us}, Cd.Val.con{y, ys}):
  (e2, d2) = g
  ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, e) : {Fl.Atom.vals.con(_, Fl.Atom.vals(env, bs)) == Some{Fl.Val.con{u, us}} : Maybe<&2, Fl.Val>};
      (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, bs), Some{us}, e2) : {Fl.Atom.vals.con(Some{u}, _) == Some{Fl.Val.con{u, us}} : Maybe<&2, Fl.Val>}; {==})),
    (%Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, u), Some{y}, d) : R.Is(Cd.Atom.vals.con(_, D.Val.den(E, us)), Cd.Val.con{y, ys});
      (%Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, us), Some{ys}, d2) : R.Is(Cd.Atom.vals.con(Some{y}, _), Cd.Val.con{y, ys}); {==})))

# a list of values of Flow, taken apart
def cons.use(m: Maybe<&2, Fl.Val>, n: Maybe<&2, Fl.Val>, -G: Fl.Val -> Type, -v: Fl.Val, h: {Fl.Atom.vals.con(m, n) == Some{v} : Maybe<&2, Fl.Val>},
  f: @+y: Fl.Val -> @+z: Fl.Val -> {m == Some{y} : Maybe<&2, Fl.Val>} -> {n == Some{z} : Maybe<&2, Fl.Val>} -> G(Fl.Val.con{y, z})) -> G(v):
  match m n:
    case Some{+y} Some{+z}:
      %K.some.inj(Fl.Val, Fl.Val.con{y, z}, v, h) : G(_)
      f(y, z, {==}, {==})
    case Some{_} None{}:
      K.none.some(Fl.Val, G(v), v, h)
    case None{} _:
      K.none.some(Fl.Val, G(v), v, h)

def atoms.one(-a: Fl.Atom, -E: D.Env, -env: Fl.Val, -us: Fl.Val, -ys: Cd.Val, -u: Fl.Val, -v: Cd.Val, h: {Fl.Val.nil{} == us : Fl.Val}, d: R.Is(D.Val.den(E, us), ys), e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, f: R.Is(D.Val.den(E, u), v)) ->
  R.Atoms.are(E, env, [a], Fl.Val.snoc(us, u), Cd.Val.snoc(ys, v)):
  +h2 = h
  %K.some.inj(Cd.Val, Cd.Val.nil{}, ys, (%Equal.sym(Fl.Val, Fl.Val.nil{}, us, h2) : R.Is(D.Val.den(E, _), ys); d)) : R.Atoms.are(E, env, [a], Fl.Val.snoc(us, u), Cd.Val.snoc(_, v))
  %h2 : R.Atoms.are(E, env, [a], Fl.Val.snoc(_, u), Cd.Val.con{v, Cd.Val.nil{}})
  are.con(a, Nil{}, E, env, u, Fl.Val.nil{}, v, Cd.Val.nil{}, e, f, ({==}, {==}))

# one more value at the end of a list
def atoms.snoc(bs: List<&2, Fl.Atom>, +a: Fl.Atom, +E: D.Env, +env: Fl.Val, +us: Fl.Val, +ys: Cd.Val, +u: Fl.Val, +v: Cd.Val, h: {Fl.Atom.vals(env, bs) == Some{us} : Maybe<&2, Fl.Val>}, d: R.Is(D.Val.den(E, us), ys),
  +e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, +f: R.Is(D.Val.den(E, u), v)) -> R.Atoms.are(E, env, List.append(&2, Fl.Atom, bs, [a]), Fl.Val.snoc(us, u), Cd.Val.snoc(ys, v)):
  match bs:
    case Nil{}:
      atoms.one(a, E, env, us, ys, u, v, K.some.inj(Fl.Val, Fl.Val.nil{}, us, h), d, e, f)
    case Con{+b, +rest}:
      {cons.use(Fl.Atom.val(env, b), Fl.Atom.vals(env, rest), us0 => R.Is(D.Val.den(E, us0), ys) -> R.Atoms.are(E, env, Con{b, List.append(&2, Fl.Atom, rest, [a])}, Fl.Val.snoc(us0, u), Cd.Val.snoc(ys, v)), us, h,
        u1 => us1 => i => j => d2 => N.cons.use(D.Val.den(E, u1), D.Val.den(E, us1), ys0 => R.Atoms.are(E, env, Con{b, List.append(&2, Fl.Atom, rest, [a])}, Fl.Val.con{u1, Fl.Val.snoc(us1, u)}, Cd.Val.snoc(ys0, v)), ys, d2,
          y1 => ys1 => k => l => are.con(b, List.append(&2, Fl.Atom, rest, [a]), E, env, u1, Fl.Val.snoc(us1, u), y1, Cd.Val.snoc(ys1, v), i, k, atoms.snoc(rest, a, E, env, us1, ys1, u, v, j, l, e, f))))
        : R.Is(D.Val.den(E, us), ys) -> R.Atoms.are(E, env, Con{b, List.append(&2, Fl.Atom, rest, [a])}, Fl.Val.snoc(us, u), Cd.Val.snoc(ys, v))}(d)

def terms.snoc(ys: Cd.Val, +v: Cd.Val, +h: R.True(Ks.Val.are_terms(ys)), +t: R.True(Ks.Val.is_term(v))) -> R.True(Ks.Val.are_terms(Cd.Val.snoc(ys, v))):
  match ys:
    case Cd.Val.nil{}:
      K.and.i(Ks.Val.is_term(v), True{}, t, {==})
    case Cd.Val.con{+a, +b}:
      K.and.i(Ks.Val.is_term(a), Ks.Val.are_terms(Cd.Val.snoc(b, v)), K.and.l(Ks.Val.is_term(a), Ks.Val.are_terms(b), h), terms.snoc(b, v, K.and.r(Ks.Val.is_term(a), Ks.Val.are_terms(b), h), t))
    case Cd.Val.lab{_}:
      K.ff(R.True(Ks.Val.are_terms(Cd.Val.con{v, Cd.Val.nil{}})), h)
    case Cd.Val.rfl{}:
      K.ff(R.True(Ks.Val.are_terms(Cd.Val.con{v, Cd.Val.nil{}})), h)
    case Cd.Val.opq{}:
      K.ff(R.True(Ks.Val.are_terms(Cd.Val.con{v, Cd.Val.nil{}})), h)
    case Cd.Val.tup{_, _, _}:
      K.ff(R.True(Ks.Val.are_terms(Cd.Val.con{v, Cd.Val.nil{}})), h)
    case Cd.Val.fun{_, _, _}:
      K.ff(R.True(Ks.Val.are_terms(Cd.Val.con{v, Cd.Val.nil{}})), h)
    case Cd.Val.exp{_, _}:
      K.ff(R.True(Ks.Val.are_terms(Cd.Val.con{v, Cd.Val.nil{}})), h)
    case Cd.Val.pap{_, _, _}:
      K.ff(R.True(Ks.Val.are_terms(Cd.Val.con{v, Cd.Val.nil{}})), h)

# the hole stays the first name
def hole.none(hole: Bool, -nd: Dr.Node, -so: Dr.Sort, -up: Maybe<&2, Nat>, es: List<&2, Dr.Ent>, h: R.True(Bool.or(Bool.not(hole), D.Ents.hole(es)))) -> R.True(Bool.or(Bool.not(hole), D.Ents.hole(Con{Dr.Ent{None{}, nd, so, up}, es}))):
  match hole es:
    case False{} _:
      {==}
    case True{} Nil{}:
      K.ff(R.True(D.Ents.hole([Dr.Ent{None{}, nd, so, up}])), h)
    case True{} Con{_, _}:
      h

def hole.loc(hole: Bool, n: Nat, so: Dr.Sort, -up: Maybe<&2, Nat>, es: List<&2, Dr.Ent>, h: R.True(Bool.or(Bool.not(hole), D.Ents.hole(es)))) ->
  R.True(Bool.or(Bool.not(hole), D.Ents.hole(Con{Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, so, up}, es}))):
  match hole n so es:
    case False{} _ _ _:
      {==}
    case True{} n0 so0 Nil{}:
      K.ff(R.True(D.Ents.hole([Dr.Ent{Some{Fl.Atom.loc{n0}}, Dr.Node.any{}, so0, up}])), h)
    case True{} 1n+_ _ Con{_, _}:
      h
    case True{} 0n Dr.Sort.any{} Con{_, _}:
      h
    case True{} 0n Dr.Sort.free{} Con{_, _}:
      h
    case True{} 0n Dr.Sort.data{} Con{_, _}:
      h
    case True{} 0n Dr.Sort.num{_} Con{_, _}:
      h

# how many names there are, and what they stand for
def tab.length(-es: Tr.Tree<Maybe<&2, Dr.Ent>>, -m: Nat, -n: Nat, -hole: Bool, -kd: List<&2, Cd.Def>, -us: Fl.Val, -ys: Cd.Val, -p: D.Rho(), h: TabIs(Dr.Tab{es, m, n}, hole, kd, us, ys, p)) -> {m == D.Rho.length(p) : Nat}:
  ((_, (e, _)), _) = h
  e

def tab.eval(-es: Tr.Tree<Maybe<&2, Dr.Ent>>, -m: Nat, -n: Nat, -hole: Bool, -kd: List<&2, Cd.Def>, -us: Fl.Val, -ys: Cd.Val, -p: D.Rho(), h: TabIs(Dr.Tab{es, m, n}, hole, kd, us, ys, p)) -> {p == D.Ents.eval(kd, D.Ix.list(es, m), Stand(hole, ys)) : D.Rho()}:
  ((e, _), _) = h
  e

# a name that is not built: its node makes y of the names before it. es: the list of the trie ix, and right whether it is right
def none.list(+es: List<&2, Dr.Ent>, +ix: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +n: Nat, +hole: Bool, +kd: List<&2, Cd.Def>, -us: Fl.Val, +ys: Cd.Val, +p: D.Rho(), +nd: Dr.Node, +so: Dr.Sort, +y: Cd.Val, h: TabIs.of(es, D.Ents.are_right(ix, m, n), m, n, hole, kd, us, ys, p), g: R.Is(D.Node.den(kd, p, nd), y)) ->
  TabIs.of(Con{Dr.Ent{None{}, nd, Dr.Node.sort(nd, so, Dr.Tab{ix, m, n}), None{}}, es}, Bool.and(Dr.Sort.is_eq(Dr.Node.sort(nd, so, Dr.Tab{ix, m, n}), Dr.Node.sort(nd, Dr.Node.sort(nd, so, Dr.Tab{ix, m, n}), Dr.Tab{ix, m, n})), D.Ents.are_right(ix, m, n)), 1n+m, n, hole, kd, us, ys, D.Rho.snoc(p, Some{y})):
  ((e1, (e2, (e3, e4))), (a, (b, c))) = h
  (((%e1 : {D.Rho.snoc(p, Some{y}) == D.Rho.snoc(_, D.Node.den(kd, _, nd)) : D.Rho()};
        (%Equal.sym(Maybe<&2, Cd.Val>, D.Node.den(kd, p, nd), Some{y}, g) : {D.Rho.snoc(p, Some{y}) == D.Rho.snoc(p, _) : D.Rho()}; {==})),
      (Equal.trans(Nat, 1n+m, 1n+D.Rho.length(p), D.Rho.length(D.Rho.snoc(p, Some{y})), Equal.cong(Nat, Nat, i => 1n+i, m, D.Rho.length(p), e2),
          Equal.sym(Nat, D.Rho.length(D.Rho.snoc(p, Some{y})), 1n+D.Rho.length(p), N.rho.snoc.length(p, Some{y}))),
        (e3, e4))),
    (K.and.i(Dr.Sort.is_eq(Dr.Node.sort(nd, so, Dr.Tab{ix, m, n}), Dr.Node.sort(nd, Dr.Node.sort(nd, so, Dr.Tab{ix, m, n}), Dr.Tab{ix, m, n})), D.Ents.are_right(ix, m, n), sort.again(nd, so, Dr.Tab{ix, m, n}), a),
      (hole.none(hole, nd, Dr.Node.sort(nd, so, Dr.Tab{ix, m, n}), None{}, es, b), c)))

def tab.none(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +n: Nat, +hole: Bool, +kd: List<&2, Cd.Def>, -us: Fl.Val, +ys: Cd.Val, +p: D.Rho(), +nd: Dr.Node, +so: Dr.Sort, +y: Cd.Val, h: TabIs(Dr.Tab{es, m, n}, hole, kd, us, ys, p), g: R.Is(D.Node.den(kd, p, nd), y)) ->
  TabIs(Dr.Tab.add(Dr.Tab{es, m, n}, Dr.Ent{None{}, nd, Dr.Node.sort(nd, so, Dr.Tab{es, m, n}), None{}}), hole, kd, us, ys, D.Rho.snoc(p, Some{y})):
  +e = {Dr.Ent{None{}, nd, Dr.Node.sort(nd, so, Dr.Tab{es, m, n}), None{}} : Dr.Ent}
  +so2 = Dr.Node.sort(nd, so, Dr.Tab{es, m, n})
  %Equal.sym(List<&2, Dr.Ent>, D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, m, e), 1n+m), Con{e, D.Ix.list(es, m)}, Tv.list.push(es, m, e)) : TabIs.of(_, D.Ents.are_right(Tn.Tree.nat.add(~Dr.Ent, es, m, e), 1n+m, n), 1n+m, n, hole, kd, us, ys, D.Rho.snoc(p, Some{y}))
  %Equal.sym(Maybe<&2, Dr.Ent>, Tn.Tree.nat.get(~Dr.Ent, Tn.Tree.nat.add(~Dr.Ent, es, m, e), m), Some{e}, Ti.get.same(~Dr.Ent, es, m, e)) :
    TabIs.of(Con{e, D.Ix.list(es, m)}, D.Ent.right(_, Tn.Tree.nat.add(~Dr.Ent, es, m, e), m, n, j => D.Ents.are_right(Tn.Tree.nat.add(~Dr.Ent, es, m, e), m, j)), 1n+m, n, hole, kd, us, ys, D.Rho.snoc(p, Some{y}))
  %Tv.sort.same(nd, so2, es, Tn.Tree.nat.add(~Dr.Ent, es, m, e), m, n, n, Equal.sym(List<&2, Dr.Ent>, D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, m, e), m), D.Ix.list(es, m), Tv.list.other(es, m, e, m, Wk.le.refl(m)))) :
    TabIs.of(Con{e, D.Ix.list(es, m)}, Bool.and(Dr.Sort.is_eq(so2, _), D.Ents.are_right(Tn.Tree.nat.add(~Dr.Ent, es, m, e), m, n)), 1n+m, n, hole, kd, us, ys, D.Rho.snoc(p, Some{y}))
  %Equal.sym(Bool, D.Ents.are_right(Tn.Tree.nat.add(~Dr.Ent, es, m, e), m, n), D.Ents.are_right(es, m, n), Tv.right.agree(Tn.Tree.nat.add(~Dr.Ent, es, m, e), es, m, n, Tv.agree.set(es, m, e, m, Wk.le.refl(m)))) :
    TabIs.of(Con{e, D.Ix.list(es, m)}, Bool.and(Dr.Sort.is_eq(so2, Dr.Node.sort(nd, so2, Dr.Tab{es, m, n})), _), 1n+m, n, hole, kd, us, ys, D.Rho.snoc(p, Some{y}))
  none.list(D.Ix.list(es, m), es, m, n, hole, kd, us, ys, p, nd, so, y, h, g)

# what the names stand for once the block gets the value v too
def Next(es: List<&2, Dr.Ent>, hole: Bool, kd: List<&2, Cd.Def>, ys: Cd.Val, +v: Cd.Val) -> D.Rho():
  D.Rho.snoc(D.Ents.eval(kd, es, Stand(hole, Cd.Val.snoc(ys, v))), Some{v})

def next.length(+es: List<&2, Dr.Ent>, +hole: Bool, +kd: List<&2, Cd.Def>, +ys: Cd.Val, +v: Cd.Val, +m: Nat, -p: D.Rho(), e1: {p == D.Ents.eval(kd, es, Stand(hole, ys)) : D.Rho()}, e2: {m == D.Rho.length(p) : Nat}) ->
  {m == D.Rho.length(D.Ents.eval(kd, es, Stand(hole, Cd.Val.snoc(ys, v)))) : Nat}:
  Equal.trans(Nat, m, List.length(&2, Dr.Ent, es), D.Rho.length(D.Ents.eval(kd, es, Stand(hole, Cd.Val.snoc(ys, v)))),
    Equal.trans(Nat, m, D.Rho.length(D.Ents.eval(kd, es, Stand(hole, ys))), List.length(&2, Dr.Ent, es), (%e1 : {m == D.Rho.length(_) : Nat}; e2), eval.length(es, kd, Stand(hole, ys))),
    Equal.sym(Nat, D.Rho.length(D.Ents.eval(kd, es, Stand(hole, Cd.Val.snoc(ys, v)))), List.length(&2, Dr.Ent, es), eval.length(es, kd, Stand(hole, Cd.Val.snoc(ys, v)))))

def stand.last(+hole: Bool, +ys: Cd.Val, +v: Cd.Val, -n: Nat, e: {n == D.Rho.length(Stand(hole, ys)) : Nat}) -> {D.Rho.at(Stand(hole, Cd.Val.snoc(ys, v)), n) == Some{v} : Maybe<&2, Cd.Val>}:
  %Equal.sym(Nat, n, D.Rho.length(Stand(hole, ys)), e) : {D.Rho.at(Stand(hole, Cd.Val.snoc(ys, v)), _) == Some{v} : Maybe<&2, Cd.Val>}
  %Equal.sym(D.Rho(), Stand(hole, Cd.Val.snoc(ys, v)), D.Rho.snoc(Stand(hole, ys), Some{v}), stand.snoc(hole, ys, v)) : {D.Rho.at(_, D.Rho.length(Stand(hole, ys))) == Some{v} : Maybe<&2, Cd.Val>}
  N.rho.last(Stand(hole, ys), Some{v})

# a name for the next value u, which is v in K
def loc.list(+es: List<&2, Dr.Ent>, +ix: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +n: Nat, +hole: Bool, +kd: List<&2, Cd.Def>, +us: Fl.Val, +ys: Cd.Val, +p: D.Rho(), +so: Dr.Sort, +u: Fl.Val, +v: Cd.Val, h: TabIs.of(es, D.Ents.are_right(ix, m, n), m, n, hole, kd, us, ys, p), k: R.True(D.Sort.has(so, Some{u}))) ->
  TabIs.of(Con{Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, so, None{}}, es}, Bool.and(Nat.is_eq(1n+n, 1n+n), D.Ents.are_right(ix, m, n)), 1n+m, 1n+n, hole, kd, Fl.Val.snoc(us, u), Cd.Val.snoc(ys, v), Next(es, hole, kd, ys, v)):
  ((e1, (e2, (+e3, e5))), (a, (b, c))) = h
  +e4 = {e5 : {n == D.Rho.length(Stand(hole, ys)) : Nat}}
  (((%Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(Stand(hole, Cd.Val.snoc(ys, v)), n), Some{v}, stand.last(hole, ys, v, n, e4))
          : {Next(es, hole, kd, ys, v) == D.Rho.snoc(D.Ents.eval(kd, es, Stand(hole, Cd.Val.snoc(ys, v))), _) : D.Rho()}; {==}),
      (Equal.trans(Nat, 1n+m, 1n+D.Rho.length(D.Ents.eval(kd, es, Stand(hole, Cd.Val.snoc(ys, v)))), D.Rho.length(Next(es, hole, kd, ys, v)),
          Equal.cong(Nat, Nat, i => 1n+i, m, D.Rho.length(D.Ents.eval(kd, es, Stand(hole, Cd.Val.snoc(ys, v)))), next.length(es, hole, kd, ys, v, m, p, e1, e2)),
          Equal.sym(Nat, D.Rho.length(Next(es, hole, kd, ys, v)), 1n+D.Rho.length(D.Ents.eval(kd, es, Stand(hole, Cd.Val.snoc(ys, v)))), N.rho.snoc.length(D.Ents.eval(kd, es, Stand(hole, Cd.Val.snoc(ys, v))), Some{v}))),
        ((%Equal.sym(Fl.Val, Gets(hole, Fl.Val.snoc(us, u)), Fl.Val.snoc(Gets(hole, us), u), gets.snoc(hole, us, u)) : {1n+n == Fl.Val.length(_) : Nat};
            Equal.trans(Nat, 1n+n, 1n+Fl.Val.length(Gets(hole, us)), Fl.Val.length(Fl.Val.snoc(Gets(hole, us), u)), Equal.cong(Nat, Nat, i => 1n+i, n, Fl.Val.length(Gets(hole, us)), e3),
              Equal.sym(Nat, Fl.Val.length(Fl.Val.snoc(Gets(hole, us), u)), 1n+Fl.Val.length(Gets(hole, us)), K.snoc.length(Gets(hole, us), u)))),
          (%Equal.sym(D.Rho(), Stand(hole, Cd.Val.snoc(ys, v)), D.Rho.snoc(Stand(hole, ys), Some{v}), stand.snoc(hole, ys, v)) : {1n+n == D.Rho.length(_) : Nat};
            Equal.trans(Nat, 1n+n, 1n+D.Rho.length(Stand(hole, ys)), D.Rho.length(D.Rho.snoc(Stand(hole, ys), Some{v})), Equal.cong(Nat, Nat, i => 1n+i, n, D.Rho.length(Stand(hole, ys)), e4),
              Equal.sym(Nat, D.Rho.length(D.Rho.snoc(Stand(hole, ys), Some{v})), 1n+D.Rho.length(Stand(hole, ys)), N.rho.snoc.length(Stand(hole, ys), Some{v}))))))),
    (K.and.i(Nat.is_eq(n, n), D.Ents.are_right(ix, m, n), nat.same(n), a),
      (hole.loc(hole, n, so, None{}, es, b),
        (%Equal.sym(Fl.Val, Gets(hole, Fl.Val.snoc(us, u)), Fl.Val.snoc(Gets(hole, us), u), gets.snoc(hole, us, u)) : R.True(Bool.and(D.Sort.has(so, Fl.Val.at(_, n)), D.Ents.fit(es, _)));
          K.and.i(D.Sort.has(so, Fl.Val.at(Fl.Val.snoc(Gets(hole, us), u), n)), D.Ents.fit(es, Fl.Val.snoc(Gets(hole, us), u)),
            (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(Fl.Val.snoc(Gets(hole, us), u), n), Some{u}, (%Equal.sym(Nat, n, Fl.Val.length(Gets(hole, us)), e3) : {Fl.Val.at(Fl.Val.snoc(Gets(hole, us), u), _) == Some{u} : Maybe<&2, Fl.Val>}; at.last(Gets(hole, us), u)))
                : R.True(D.Sort.has(so, _)); k),
            fit.grow(es, Gets(hole, us), Fl.Val.snoc(Gets(hole, us), u), K.snoc.more(Gets(hole, us), u), c))))))

def tab.loc(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, +m: Nat, +n: Nat, +hole: Bool, +kd: List<&2, Cd.Def>, +us: Fl.Val, +ys: Cd.Val, +p: D.Rho(), +so: Dr.Sort, +u: Fl.Val, +v: Cd.Val, h: TabIs(Dr.Tab{es, m, n}, hole, kd, us, ys, p), k: R.True(D.Sort.has(so, Some{u}))) ->
  TabIs(Dr.Tab.new(Dr.Tab{es, m, n}, Dr.Node.any{}, so, None{}), hole, kd, Fl.Val.snoc(us, u), Cd.Val.snoc(ys, v), Next(D.Ix.list(es, m), hole, kd, ys, v)):
  +e = {Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, so, None{}} : Dr.Ent}
  %Equal.sym(List<&2, Dr.Ent>, D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, m, e), 1n+m), Con{e, D.Ix.list(es, m)}, Tv.list.push(es, m, e)) : TabIs.of(_, D.Ents.are_right(Tn.Tree.nat.add(~Dr.Ent, es, m, e), 1n+m, 1n+n), 1n+m, 1n+n, hole, kd, Fl.Val.snoc(us, u), Cd.Val.snoc(ys, v), Next(D.Ix.list(es, m), hole, kd, ys, v))
  %Equal.sym(Maybe<&2, Dr.Ent>, Tn.Tree.nat.get(~Dr.Ent, Tn.Tree.nat.add(~Dr.Ent, es, m, e), m), Some{e}, Ti.get.same(~Dr.Ent, es, m, e)) :
    TabIs.of(Con{e, D.Ix.list(es, m)}, D.Ent.right(_, Tn.Tree.nat.add(~Dr.Ent, es, m, e), m, 1n+n, j => D.Ents.are_right(Tn.Tree.nat.add(~Dr.Ent, es, m, e), m, j)), 1n+m, 1n+n, hole, kd, Fl.Val.snoc(us, u), Cd.Val.snoc(ys, v), Next(D.Ix.list(es, m), hole, kd, ys, v))
  %Equal.sym(Bool, D.Ents.are_right(Tn.Tree.nat.add(~Dr.Ent, es, m, e), m, n), D.Ents.are_right(es, m, n), Tv.right.agree(Tn.Tree.nat.add(~Dr.Ent, es, m, e), es, m, n, Tv.agree.set(es, m, e, m, Wk.le.refl(m)))) :
    TabIs.of(Con{e, D.Ix.list(es, m)}, Bool.and(Nat.is_eq(1n+n, 1n+n), _), 1n+m, 1n+n, hole, kd, Fl.Val.snoc(us, u), Cd.Val.snoc(ys, v), Next(D.Ix.list(es, m), hole, kd, ys, v))
  loc.list(D.Ix.list(es, m), es, m, n, hole, kd, us, ys, p, so, u, v, h, k)

# and what they stood for before
def tab.loc.less(+es: List<&2, Dr.Ent>, +hole: Bool, +kd: List<&2, Cd.Def>, +ys: Cd.Val, +v: Cd.Val, -p: D.Rho(), e1: {p == D.Ents.eval(kd, es, Stand(hole, ys)) : D.Rho()}) -> L.Less(p, Next(es, hole, kd, ys, v)):
  %Equal.sym(D.Rho(), p, D.Ents.eval(kd, es, Stand(hole, ys)), e1) : L.Less(_, Next(es, hole, kd, ys, v))
  L.less.trans(D.Ents.eval(kd, es, Stand(hole, ys)), D.Ents.eval(kd, es, Stand(hole, Cd.Val.snoc(ys, v))), Next(es, hole, kd, ys, v),
    eval.less(es, kd, Stand(hole, ys), Stand(hole, Cd.Val.snoc(ys, v)), (%Equal.sym(D.Rho(), Stand(hole, Cd.Val.snoc(ys, v)), D.Rho.snoc(Stand(hole, ys), Some{v}), stand.snoc(hole, ys, v)) : L.Less(Stand(hole, ys), _); N.less.snoc(Stand(hole, ys), Some{v}))),
    N.less.snoc(D.Ents.eval(kd, es, Stand(hole, Cd.Val.snoc(ys, v))), Some{v}))
