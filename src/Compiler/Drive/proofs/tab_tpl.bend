# Drive: the table of a template
# ==============================
#
# What the names of a template stand for (D.Ents.eval) when the block gets more values, or
# when a value becomes known; and when the table gets one more name.

import Base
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
import ./tab_ix.bend as Ti
import ../../../Shared/proofs/kit.bend as Wk
import ./terms.bend as Te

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
  Wk.P2(Wk.P4({p == D.Ents.eval(kd, es, Stand(hole, ys)) : D.Rho()}, {m == D.Rho.length(p) : Nat}, {n == Fl.Val.length(Gets(hole, us)) : Nat}, {n == D.Rho.length(Stand(hole, ys)) : Nat}), Wk.P3(Wk.Yes(right), Wk.Yes(Bool.or(Bool.not(hole), D.Ents.hole(es))), Wk.Yes(D.Ents.fit(es, Gets(hole, us)))))

def TabIs(t: Dr.Tab, -hole: Bool, -kd: List<&2, Cd.Def>, -us: Fl.Val, -ys: Cd.Val, -p: D.Rho()) -> Data:
  match t:
    case Dr.Tab{+es, +m, +n}:
      TabIs.of(D.Ix.list(es, m), D.Ents.are_right(es, m, n), m, n, hole, kd, us, ys, p)

def of.snoc(ys: Cd.Val, +v: Cd.Val) -> {D.Rho.of(Cd.Val.snoc(ys, v)) == D.Rho.snoc(D.Rho.of(ys), Some{v}) : D.Rho()}:
  match ys:
    case Cd.Val.con{+a, +b}:
      %of.snoc(b, v) : {Con{Some{a}, D.Rho.of(Cd.Val.snoc(b, v))} == Con{Some{a}, _} : D.Rho()}
      {==}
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
      %of.snoc(ys, v) : {Con{None{}, D.Rho.of(Cd.Val.snoc(ys, v))} == Con{None{}, _} : D.Rho()}
      {==}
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
      +t1 = D.Ents.eval(kd, rest, gs)
      %eval.length(rest, kd, gs) : {D.Rho.length(D.Rho.snoc(t1, D.Ent.eval(kd, e, gs, t1))) == 1n+_ : Nat}
      N.rho.snoc.length(t1, D.Ent.eval(kd, e, gs, t1))

# one name more on each side
def less.snoc2(p: D.Rho(), q: D.Rho(), a: Maybe<&2, Cd.Val>, -b: Maybe<&2, Cd.Val>, l: L.Less(p, q), e: {D.Rho.length(p) == D.Rho.length(q) : Nat}, f: @y: Cd.Val -> R.Is(a, y) -> R.Is(b, y)) ->
  L.Less(D.Rho.snoc(p, a), D.Rho.snoc(q, b)):
  match p q a:
    case Nil{} Nil{} None{}:
      Unit{}
    case Nil{} Nil{} Some{+v}:
      (f(v, {==}), Unit{})
    case Nil{} Con{_, s} a0:
      Wk.zero.succ(L.Less([a0], D.Rho.snoc(q, b)), D.Rho.length(s), e)
    case Con{None{}, r} Con{_, s} a0:
      less.snoc2(r, s, a0, b, l, Wk.succ.inj(D.Rho.length(r), D.Rho.length(s), e), f)
    case Con{Some{_}, r} Con{_, s} a0:
      (i, m) = l
      (i, less.snoc2(r, s, a0, b, m, Wk.succ.inj(D.Rho.length(r), D.Rho.length(s), e), f))
    case Con{_, r} Nil{} a0:
      Wk.zero.succ(L.Less(D.Rho.snoc(p, a0), [b]), D.Rho.length(r), Equal.sym(Nat, 1n+D.Rho.length(r), 0n, e))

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
      +t2 = D.Ents.eval(kd, rest, hs)
      +t1 = D.Ents.eval(kd, rest, gs)
      less.snoc2(t1, t2, D.Ent.eval(kd, e, gs, t1), D.Ent.eval(kd, e, hs, t2), eval.less(rest, kd, gs, hs, g),
        (%Equal.sym(Nat, D.Rho.length(t2), List.length(&2, Dr.Ent, rest), eval.length(rest, kd, hs)) : {D.Rho.length(t1) == _ : Nat}; eval.length(rest, kd, gs)),
        y => i => ent.less(e, kd, gs, hs, t1, t2, g, eval.less(rest, kd, gs, hs, g), y, i))

# Sorts
# -----

def has.grow(so: Dr.Sort, m: Maybe<&2, Fl.Val>, -m2: Maybe<&2, Fl.Val>, f: @-y: Fl.Val -> {m == Some{y} : Maybe<&2, Fl.Val>} -> {m2 == Some{y} : Maybe<&2, Fl.Val>}, h: Wk.Yes(D.Sort.has(so, m))) -> Wk.Yes(D.Sort.has(so, m2)):
  match so m:
    case Dr.Sort.any{} _:
      {==}
    case Dr.Sort.free{} _:
      {==}
    case Dr.Sort.data{} Some{y}:
      %Equal.sym(Maybe<&2, Fl.Val>, m2, m, f(y, {==})) : Wk.Yes(D.Sort.has(so, _))
      h
    case Dr.Sort.num{_} Some{y}:
      %Equal.sym(Maybe<&2, Fl.Val>, m2, m, f(y, {==})) : Wk.Yes(D.Sort.has(so, _))
      h
    case Dr.Sort.data{} None{}:
      Wk.ff(Wk.Yes(D.Sort.has(so, m2)), h)
    case Dr.Sort.num{_} None{}:
      Wk.ff(Wk.Yes(D.Sort.has(so, m2)), h)

# the sorts of the values stay when there are more values
def fit.grow(es: List<&2, Dr.Ent>, +env: Fl.Val, +env2: Fl.Val, +m: K.More(env, env2), +h: Wk.Yes(D.Ents.fit(es, env))) -> Wk.Yes(D.Ents.fit(es, env2)):
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      Wk.and.i(D.Ent.fits(e, env2), D.Ents.fit(rest, env2), {\{Dr.Ent: \{Some: \{Fl.Atom.loc: +j => _ => so => _ => h2 => has.grow(so, Fl.Val.at(env, j), Fl.Val.at(env2, j), y => i => K.at.grow(env, env2, j, y, m, i), h2); \{Fl.Atom.imm: _ => _ => _ => _ => h2 => {==}; \{}}}; \{None: _ => _ => _ => h2 => {==}; \{}}}; \{}} : @e2: Dr.Ent -> @h2: Wk.Yes(D.Ent.fits(e2, env)) -> Wk.Yes(D.Ent.fits(e2, env2))}(e, Wk.and.l(D.Ent.fits(e, env), D.Ents.fit(rest, env), h)), fit.grow(rest, env, env2, m, Wk.and.r(D.Ent.fits(e, env), D.Ents.fit(rest, env), h)))

# a value at an atom has the sort that the state knows
def has.of(so: Dr.Sort, -a: Fl.Atom, -x: R.Cx, -i: Nat, -env: Fl.Val, +v: Cd.Val, +E: D.Env, +u: Fl.Val, h: R.Sorted(so, Some{a}, x, i, env, v), e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, d: R.Is(D.Val.den(E, u), v)) ->
  Wk.Yes(D.Sort.has(so, Some{u})):
  match so:
    case Dr.Sort.any{}:
      {==}
    case Dr.Sort.free{}:
      {==}
    case Dr.Sort.data{}:
      %h : {Fl.Val.is_data(u) == _ : Bool}
      V.val.data(E, u, v, d)
    case Dr.Sort.num{+t}:
      (+z, (_, (k, (s, _)))) = h
      %Wk.some.inj(Fl.Val, Fl.Number.val(z), u, (%s : {_ == Some{u} : Maybe<&2, Fl.Val>}; e))
        : Wk.Yes(Fl.Val.is_num(t, _))
      %Equal.sym(Maybe<&2, Nt.Number>, Fl.Val.number(Fl.Number.val(z)), Some{z}, {\{Nt.Number.nat: _ => {==}; \{Nt.Number.u32: _ => {==}; \{Nt.Number.word: _ => _ => {==}; \{}}}} : @z2: Nt.Number -> {Fl.Val.number(Fl.Number.val(z2)) == Some{z2} : Maybe<&2, Nt.Number>}}(z)) : Wk.Yes(Nt.Number.has(_, t))
      k

# The sort of a name that is not built
# ------------------------------------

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
def sort.again(nd: Dr.Node, so: Dr.Sort, +t: Dr.Tab) -> Wk.Yes(Dr.Sort.is_eq(Dr.Node.sort(nd, so, t), Dr.Node.sort(nd, Dr.Node.sort(nd, so, t), t))):
  match nd so:
    case Dr.Node.ctor{+k, +as} +so0:
      +t1 = Dr.Ctor.sort(Nt.Special.of(k), as, t)
      %Equal.sym(Dr.Sort, Dr.Node.sort(nd, so0, t), t1, ctor.sort(k, as, so0, t)) : Wk.Yes(Dr.Sort.is_eq(_, Dr.Node.sort(nd, _, t)))
      %Equal.sym(Dr.Sort, Dr.Node.sort(nd, t1, t), t1, ctor.sort(k, as, t1, t))
        : Wk.Yes(Dr.Sort.is_eq(t1, _))
      {\{Dr.Sort.any: {==}; \{Dr.Sort.free: {==}; \{Dr.Sort.data: {==}; \{Dr.Sort.num: \{Nt.Num.nat: {==}; \{Nt.Num.u32: {==}; \{Nt.Num.word: n => Wk.eq.refl(n); \{}}}}; \{}}}}} : @so2: Dr.Sort -> Wk.Yes(Dr.Sort.is_eq(so2, so2))}(t1)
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

def rev.go(xs: List<&2, Fl.Atom>, +ys: List<&2, Fl.Atom>, +zs: List<&2, Fl.Atom>) -> {List.reverse.go(&2, Fl.Atom, xs, Te.append.of4(ys, zs)) == List.append(&2, Fl.Atom, List.reverse.go(&2, Fl.Atom, xs, ys), zs) : List<&2, Fl.Atom>}:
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
      %Wk.some.inj(Fl.Val, Fl.Val.con{y, z}, v, h) : G(_)
      f(y, z, {==}, {==})
    case Some{_} None{}:
      Wk.none.some(Fl.Val, G(v), v, h)
    case None{} _:
      Wk.none.some(Fl.Val, G(v), v, h)

# one more value at the end of a list
def atoms.snoc(bs: List<&2, Fl.Atom>, +a: Fl.Atom, +E: D.Env, +env: Fl.Val, +us: Fl.Val, +ys: Cd.Val, +u: Fl.Val, +v: Cd.Val, h: {Fl.Atom.vals(env, bs) == Some{us} : Maybe<&2, Fl.Val>}, d: R.Is(D.Val.den(E, us), ys),
  +e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, +f: R.Is(D.Val.den(E, u), v)) -> R.Atoms.are(E, env, List.append(&2, Fl.Atom, bs, [a]), Fl.Val.snoc(us, u), Cd.Val.snoc(ys, v)):
  match bs:
    case Nil{}:
      +h2 = Wk.some.inj(Fl.Val, Fl.Val.nil{}, us, h)
      %Wk.some.inj(Cd.Val, Cd.Val.nil{}, ys, (%Equal.sym(Fl.Val, Fl.Val.nil{}, us, h2) : R.Is(D.Val.den(E, _), ys); d)) : R.Atoms.are(E, env, [a], Fl.Val.snoc(us, u), Cd.Val.snoc(_, v))
      %h2 : R.Atoms.are(E, env, [a], Fl.Val.snoc(_, u), Cd.Val.con{v, Cd.Val.nil{}})
      are.con(a, Nil{}, E, env, u, Fl.Val.nil{}, v, Cd.Val.nil{}, e, f, ({==}, {==}))
    case Con{+b, +rest}:
      -t1 = List.append(&2, Fl.Atom, rest, [a])
      {cons.use(Fl.Atom.val(env, b), Fl.Atom.vals(env, rest), us0 => R.Is(D.Val.den(E, us0), ys) -> R.Atoms.are(E, env, Con{b, t1}, Fl.Val.snoc(us0, u), Cd.Val.snoc(ys, v)), us, h,
        u1 => us1 => i => j => d2 => N.cons.use(D.Val.den(E, u1), D.Val.den(E, us1), ys0 => R.Atoms.are(E, env, Con{b, t1}, Fl.Val.con{u1, Fl.Val.snoc(us1, u)}, Cd.Val.snoc(ys0, v)), ys, d2,
          y1 => ys1 => k => l => are.con(b, t1, E, env, u1, Fl.Val.snoc(us1, u), y1, Cd.Val.snoc(ys1, v), i, k, atoms.snoc(rest, a, E, env, us1, ys1, u, v, j, l, e, f))))
        : R.Is(D.Val.den(E, us), ys) -> R.Atoms.are(E, env, Con{b, t1}, Fl.Val.snoc(us, u), Cd.Val.snoc(ys, v))}(d)

def terms.snoc(ys: Cd.Val, +v: Cd.Val, +h: Wk.Yes(Ks.Val.are_terms(ys)), +t: Wk.Yes(Ks.Val.is_term(v))) -> Wk.Yes(Ks.Val.are_terms(Cd.Val.snoc(ys, v))):
  match ys:
    case Cd.Val.nil{}:
      Wk.and.i(Ks.Val.is_term(v), True{}, t, {==})
    case Cd.Val.con{+a, +b}:
      Wk.and.i(Ks.Val.is_term(a), Ks.Val.are_terms(Cd.Val.snoc(b, v)), Wk.and.l(Ks.Val.is_term(a), Ks.Val.are_terms(b), h), terms.snoc(b, v, Wk.and.r(Ks.Val.is_term(a), Ks.Val.are_terms(b), h), t))
    case Cd.Val.lab{_}:
      Wk.ff(Wk.Yes(Ks.Val.are_terms(Cd.Val.con{v, Cd.Val.nil{}})), h)
    case Cd.Val.rfl{}:
      Wk.ff(Wk.Yes(Ks.Val.are_terms(Cd.Val.con{v, Cd.Val.nil{}})), h)
    case Cd.Val.opq{}:
      Wk.ff(Wk.Yes(Ks.Val.are_terms(Cd.Val.con{v, Cd.Val.nil{}})), h)
    case Cd.Val.tup{_, _, _}:
      Wk.ff(Wk.Yes(Ks.Val.are_terms(Cd.Val.con{v, Cd.Val.nil{}})), h)
    case Cd.Val.fun{_, _, _}:
      Wk.ff(Wk.Yes(Ks.Val.are_terms(Cd.Val.con{v, Cd.Val.nil{}})), h)
    case Cd.Val.exp{_, _}:
      Wk.ff(Wk.Yes(Ks.Val.are_terms(Cd.Val.con{v, Cd.Val.nil{}})), h)
    case Cd.Val.pap{_, _, _}:
      Wk.ff(Wk.Yes(Ks.Val.are_terms(Cd.Val.con{v, Cd.Val.nil{}})), h)

def hole.loc(hole: Bool, n: Nat, so: Dr.Sort, -up: Maybe<&2, Nat>, es: List<&2, Dr.Ent>, h: Wk.Yes(Bool.or(Bool.not(hole), D.Ents.hole(es)))) ->
  Wk.Yes(Bool.or(Bool.not(hole), D.Ents.hole(Con{Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, so, up}, es}))):
  match hole n so es:
    case False{} _ _ _:
      {==}
    case True{} n0 so0 Nil{}:
      Wk.ff(Wk.Yes(D.Ents.hole([Dr.Ent{Some{Fl.Atom.loc{n0}}, Dr.Node.any{}, so0, up}])), h)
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
def tab.length(-es: Dr.Ix, -m: Nat, -n: Nat, -hole: Bool, -kd: List<&2, Cd.Def>, -us: Fl.Val, -ys: Cd.Val, -p: D.Rho(), h: TabIs(Dr.Tab{es, m, n}, hole, kd, us, ys, p)) -> {m == D.Rho.length(p) : Nat}:
  ((_, (e, _)), _) = h
  e

def tab.eval(-es: Dr.Ix, -m: Nat, -n: Nat, -hole: Bool, -kd: List<&2, Cd.Def>, -us: Fl.Val, -ys: Cd.Val, -p: D.Rho(), h: TabIs(Dr.Tab{es, m, n}, hole, kd, us, ys, p)) -> {p == D.Ents.eval(kd, D.Ix.list(es, m), Stand(hole, ys)) : D.Rho()}:
  ((e, _), _) = h
  e

def next.length(+es: List<&2, Dr.Ent>, +hole: Bool, +kd: List<&2, Cd.Def>, +ys: Cd.Val, +v: Cd.Val, +m: Nat, -p: D.Rho(), e1: {p == D.Ents.eval(kd, es, Stand(hole, ys)) : D.Rho()}, e2: {m == D.Rho.length(p) : Nat}) ->
  {m == D.Rho.length(D.Ents.eval(kd, es, Stand(hole, Cd.Val.snoc(ys, v)))) : Nat}:
  %Equal.sym(Nat, D.Rho.length(D.Ents.eval(kd, es, Stand(hole, Cd.Val.snoc(ys, v)))), List.length(&2, Dr.Ent, es), eval.length(es, kd, Stand(hole, Cd.Val.snoc(ys, v)))) : {m == _ : Nat}
  %eval.length(es, kd, Stand(hole, ys)) : {m == _ : Nat}
  (%e1 : {m == D.Rho.length(_) : Nat}; e2)
