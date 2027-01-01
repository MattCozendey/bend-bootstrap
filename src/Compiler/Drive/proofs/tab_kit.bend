# Drive: the tools of the proofs about tables
# ===========================================

import Base
import ../../../Shared/proofs/kit.bend as Kt
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../../Flow/proofs/vals.bend as Vs
import ../../Flow/proofs/view.bend as Fv
import ./rel.bend as R

# Pairs
# -----

def fst(-A: Data, -B: Data, p: R.P2(A, B)) -> A:
  (x, _) = p
  x

def snd(-A: Data, -B: Data, p: R.P2(A, B)) -> B:
  (_, y) = p
  y

# Booleans
# --------

def is_t(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def is_f(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def ff(-G: Type, e: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, (%Equal.sym(Bool, False{}, True{}, e) : is_t(_); Unit{} : Empty))

def ft(-G: Type, e: {True{} == False{} : Bool}) -> G:
  Empty.absurd(G, (%Equal.sym(Bool, True{}, False{}, e) : is_f(_); Unit{} : Empty))

def and.l(a: Bool, -b: Bool, h: R.True(Bool.and(a, b))) -> R.True(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and.r(a: Bool, -b: Bool, h: R.True(Bool.and(a, b))) -> R.True(b):
  match a:
    case True{}:
      h
    case False{}:
      ff(R.True(b), h)

def and.i(a: Bool, -b: Bool, h: R.True(a), g: R.True(b)) -> R.True(Bool.and(a, b)):
  match a:
    case True{}:
      g
    case False{}:
      h

# Maybe
# -----

def is_some(-A: Data, m: Maybe<&2, A>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def or_else(-A: Data, m: Maybe<&2, A>, d: A) -> A:
  match m:
    case Some{x}:
      x
    case None{}:
      d

def none.some(-A: Data, -G: Type, -x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> G:
  ff(G, Equal.cong(Maybe<&2, A>, Bool, m => is_some(A, m), None{}, Some{x}, h))

def some.inj(-A: Data, -x: A, -y: A, h: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2, A>, A, m => or_else(A, m, x), Some{x}, Some{y}, h)

# nothing is no value
def no(-G: Type, -v: Cd.Val, h: R.Is(None{}, v)) -> G:
  none.some(Cd.Val, G, v, h)

# a function of a value that gives nothing for nothing keeps what it gives when the
# value stays
def lift(-F: Maybe<&2, Cd.Val> -> Maybe<&2, Cd.Val>, m: Maybe<&2, Cd.Val>, -m2: Maybe<&2, Cd.Val>, -v: Cd.Val, e: {F(None{}) == None{} : Maybe<&2, Cd.Val>},
  f: @y: Cd.Val -> R.Is(m, y) -> R.Is(m2, y), h: R.Is(F(m), v)) -> R.Is(F(m2), v):
  match m:
    case Some{+y}:
      %Equal.sym(Maybe<&2, Cd.Val>, m2, Some{y}, f(y, {==})) : R.Is(F(_), v)
      h
    case None{}:
      no(R.Is(F(m2), v), v, (%e : R.Is(_, v); h))

# the same for two values
def lift2(-F: Maybe<&2, Cd.Val> -> Maybe<&2, Cd.Val> -> Maybe<&2, Cd.Val>, m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -m2: Maybe<&2, Cd.Val>, -n2: Maybe<&2, Cd.Val>, -v: Cd.Val,
  e1: @-y: Maybe<&2, Cd.Val> -> {F(None{}, y) == None{} : Maybe<&2, Cd.Val>}, e2: @-y: Cd.Val -> {F(Some{y}, None{}) == None{} : Maybe<&2, Cd.Val>},
  f: @y: Cd.Val -> R.Is(m, y) -> R.Is(m2, y), g: @y: Cd.Val -> R.Is(n, y) -> R.Is(n2, y), h: R.Is(F(m, n), v)) -> R.Is(F(m2, n2), v):
  match m n:
    case Some{+y} Some{+z}:
      %Equal.sym(Maybe<&2, Cd.Val>, m2, Some{y}, f(y, {==})) : R.Is(F(_, n2), v)
      %Equal.sym(Maybe<&2, Cd.Val>, n2, Some{z}, g(z, {==})) : R.Is(F(Some{y}, _), v)
      h
    case Some{y} None{}:
      no(R.Is(F(m2, n2), v), v, (%e2(y) : R.Is(_, v); h))
    case None{} _:
      no(R.Is(F(m2, n2), v), v, (%e1(n) : R.Is(_, v); h))

# Numbers
# -------

def lt.zero(-G: Type, i: Nat, h: R.True(Nat.is_lt(i, 0n))) -> G:
  match i:
    case 0n:
      ff(G, h)
    case 1n+_:
      ff(G, h)

# the place of the name i among 1 + l names, seen from the last one: it is the last
# one, or one of the others
def Spot(last: Bool, -l: Nat, -i: Nat) -> Data:
  match last:
    case True{}:
      R.P2({i == l : Nat}, {Nat.sub(l, i) == 0n : Nat})
    case False{}:
      R.P2({Nat.sub(l, i) == 1n+Nat.sub(l, 1n+i) : Nat}, R.True(Nat.is_lt(i, l)))

def spot.up(-l: Nat, -i: Nat, p: Sigma<&2, &2, Bool, b => Spot(b, l, i)>) -> Sigma<&2, &2, Bool, c => Spot(c, 1n+l, 1n+i)>:
  match p:
    case (True{}, (a, q)):
      (True{}, (Equal.cong(Nat, Nat, n => 1n+n, i, l, a), q))
    case (False{}, h):
      (False{}, h)

def spot(l: Nat, i: Nat, h: R.True(Nat.is_lt(i, 1n+l))) -> Sigma<&2, &2, Bool, b => Spot(b, l, i)>:
  match l i:
    case 0n 0n:
      (True{}, ({==}, {==}))
    case 0n 1n+j:
      lt.zero(Sigma<&2, &2, Bool, b => Spot(b, 0n, 1n+j)>, j, h)
    case 1n+(+k) 0n:
      (False{}, (Equal.cong(Nat, Nat, n => 1n+n, k, Nat.sub(k, 0n), Equal.sym(Nat, Nat.sub(k, 0n), k, Kt.sub.zero(k))), {==}))
    case 1n+(+k) 1n+(+j):
      spot.up(k, j, spot(k, j, h))

# Values of Flow
# --------------

# the environment env2 has the values of env, and perhaps more
def More(env: Fl.Val, env2: Fl.Val) -> Data:
  match env:
    case Fl.Val.con{a, b}:
      match env2:
        case Fl.Val.con{a2, b2}:
          R.P2({a2 == a : Fl.Val}, More(b, b2))
        case _:
          Empty
    case _:
      Unit

def more.refl(env: Fl.Val) -> More(env, env):
  Fv.val.con.ind(~Unit, ~(_ => u => More(u, u)), ~(_ => Unit), ~(+_ => Unit{}), ~(+_ => +_ => +_ => ih => ({==}, ih)), ~(+_ => {==}), Unit{}, env)

def more.append.con(+u: Unit, +a: Fl.Val, +b: Fl.Val, ih: @-w: Fl.Val -> More(b, Fl.Val.append(b, w)), -w: Fl.Val) -> More(Fl.Val.con{a, b}, Fl.Val.append(Fl.Val.con{a, b}, w)):
  ({==}, ih(w))

def more.append(env: Fl.Val, -vs: Fl.Val) -> More(env, Fl.Val.append(env, vs)):
  Fv.val.con.rec(~Unit, ~Type,
    ~(_ => u => @-w: Fl.Val -> More(u, Fl.Val.append(u, w))),
    ~(_ => _ => @-w: Fl.Val -> Unit),
    ~(_ => _ => R => R),
    ~(+_ => +_ => _ => Unit{}),
    ~more.append.con,
    ~(+_ => {==}), Unit{}, env)(vs)

# a value stays at its level
def at.grow.nat(j0: Nat, +a: Fl.Val, -b: Fl.Val, +a2: Fl.Val, b2: Fl.Val, -y: Fl.Val, m0: R.P2({a2 == a : Fl.Val}, More(b, b2)), h0: {Fl.Val.at(Fl.Val.con{a, b}, j0) == Some{y} : Maybe<&2, Fl.Val>},
  ih: @env2: Fl.Val -> @j: Nat -> @-y: Fl.Val -> More(b, env2) -> {Fl.Val.at(b, j) == Some{y} : Maybe<&2, Fl.Val>} -> {Fl.Val.at(env2, j) == Some{y} : Maybe<&2, Fl.Val>}) ->
  {Fl.Val.at(Fl.Val.con{a2, b2}, j0) == Some{y} : Maybe<&2, Fl.Val>}:
  match j0:
    case 0n:
      (e, _) = m0
      (%Equal.sym(Fl.Val, a2, a, e) : {Some{_} == Some{y} : Maybe<&2, Fl.Val>}; h0)
    case 1n+k:
      (_, n) = m0
      ih(b2, k, y, n, h0)

def at.grow.con(+u: Unit, +a: Fl.Val, +b: Fl.Val,
  ih: @env2: Fl.Val -> @j: Nat -> @-y: Fl.Val -> More(b, env2) -> {Fl.Val.at(b, j) == Some{y} : Maybe<&2, Fl.Val>} -> {Fl.Val.at(env2, j) == Some{y} : Maybe<&2, Fl.Val>},
  env2: Fl.Val, j: Nat, -y: Fl.Val, m: More(Fl.Val.con{a, b}, env2), h: {Fl.Val.at(Fl.Val.con{a, b}, j) == Some{y} : Maybe<&2, Fl.Val>}) ->
  {Fl.Val.at(env2, j) == Some{y} : Maybe<&2, Fl.Val>}:
  Fv.val.at.f(12n, Data, env2, u => More(Fl.Val.con{a, b}, u), _ => Empty,
    u => R => R -> @j0: Nat -> {Fl.Val.at(Fl.Val.con{a, b}, j0) == Some{y} : Maybe<&2, Fl.Val>} -> {Fl.Val.at(u, j0) == Some{y} : Maybe<&2, Fl.Val>},
    u => m0 => j0 => _ => Empty.absurd({Fl.Val.at(u, j0) == Some{y} : Maybe<&2, Fl.Val>}, m0),
    {==}, +a2 => +b2 => m0 => j0 => h0 => at.grow.nat(j0, a, b, a2, b2, y, m0, h0, ih))(m, j, h)

def at.grow.other(+u: Unit, +x: Fl.Val, e: Fl.Val, j: Nat, -y: Fl.Val, m: Unit, h: {None{} == Some{y} : Maybe<&2, Fl.Val>}) -> {Fl.Val.at(e, j) == Some{y} : Maybe<&2, Fl.Val>}:
  none.some(Fl.Val, {Fl.Val.at(e, j) == Some{y} : Maybe<&2, Fl.Val>}, y, h)

def at.grow(env: Fl.Val, env2: Fl.Val, j: Nat, -y: Fl.Val, m: More(env, env2), h: {Fl.Val.at(env, j) == Some{y} : Maybe<&2, Fl.Val>}) -> {Fl.Val.at(env2, j) == Some{y} : Maybe<&2, Fl.Val>}:
  Fv.val.con.rec(~Unit, ~Type,
    ~(_ => u => @e2: Fl.Val -> @j0: Nat -> @-y0: Fl.Val -> More(u, e2) -> {Fl.Val.at(u, j0) == Some{y0} : Maybe<&2, Fl.Val>} -> {Fl.Val.at(e2, j0) == Some{y0} : Maybe<&2, Fl.Val>}),
    ~(_ => _ => @e2: Fl.Val -> @j0: Nat -> @-y0: Fl.Val -> Unit -> {None{} == Some{y0} : Maybe<&2, Fl.Val>} -> {Fl.Val.at(e2, j0) == Some{y0} : Maybe<&2, Fl.Val>}),
    ~(_ => _ => R => R),
    ~at.grow.other,
    ~at.grow.con,
    ~(+_ => {==}), Unit{}, env)(env2, j, y, m, h)

def atom.grow(a: Fl.Atom, env: Fl.Val, env2: Fl.Val, -y: Fl.Val, m: More(env, env2), h: {Fl.Atom.val(env, a) == Some{y} : Maybe<&2, Fl.Val>}) -> {Fl.Atom.val(env2, a) == Some{y} : Maybe<&2, Fl.Val>}:
  match a:
    case Fl.Atom.loc{j}:
      at.grow(env, env2, j, y, m, h)
    case Fl.Atom.imm{_}:
      h

def snoc.length(env: Fl.Val, u: Fl.Val) -> {Fl.Val.length(Fl.Val.snoc(env, u)) == 1n+Fl.Val.length(env) : Nat}:
  Vs.length.snoc(env, u)

def snoc.append(env: Fl.Val, +u: Fl.Val) -> {Fl.Val.append(env, Fl.Val.con{u, Fl.Val.nil{}}) == Fl.Val.snoc(env, u) : Fl.Val}:
  Vs.append.one(env, u)

def snoc.more(+env: Fl.Val, +u: Fl.Val) -> More(env, Fl.Val.snoc(env, u)):
  %snoc.append(env, u) : More(env, _)
  more.append(env, Fl.Val.con{u, Fl.Val.nil{}})
