# Drive: a jump gives only values that K held
# ===========================================
#
# The words of the values at some atoms. When the atoms as are among the atoms bs
# (Dr.Atoms.within), each one once, their values have at most as many words.

import Base
import ../../../Shared/proofs/kit.bend as Kt
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_names.bend as N
import ./tab_nat.bend as W
import ./tab_tpl.bend as P

# the words of the value at the atom a, with one for its place
def one(a: Fl.Atom, +E: D.Env, +env: Fl.Val) -> Nat:
  1n+D.Maybe.words(D.Vals.den(Fl.Atom.val(env, a), E), False{})

def size(as: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val) -> Nat:
  match as:
    case Nil{}:
      0n
    case Con{a, rest}:
      Nat.add(one(a, E, env), size(rest, E, env))

def size.append(xs: List<&2, Fl.Atom>, +ys: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val) -> {size(List.append(&2, Fl.Atom, xs, ys), E, env) == Nat.add(size(xs, E, env), size(ys, E, env)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.trans(Nat, Nat.add(one(a, E, env), size(List.append(&2, Fl.Atom, rest, ys), E, env)), Nat.add(one(a, E, env), Nat.add(size(rest, E, env), size(ys, E, env))), Nat.add(Nat.add(one(a, E, env), size(rest, E, env)), size(ys, E, env)),
        Equal.cong(Nat, Nat, i => Nat.add(one(a, E, env), i), size(List.append(&2, Fl.Atom, rest, ys), E, env), Nat.add(size(rest, E, env), size(ys, E, env)), size.append(rest, ys, E, env)),
        Equal.sym(Nat, Nat.add(Nat.add(one(a, E, env), size(rest, E, env)), size(ys, E, env)), Nat.add(one(a, E, env), Nat.add(size(rest, E, env), size(ys, E, env))), Kt.add.assoc(one(a, E, env), size(rest, E, env), size(ys, E, env))))

# the order does not matter
def size.rev(as: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val) -> {size(List.reverse(&2, Fl.Atom, as), E, env) == size(as, E, env) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      %Equal.sym(List<&2, Fl.Atom>, List.reverse(&2, Fl.Atom, Con{a, rest}), List.append(&2, Fl.Atom, List.reverse(&2, Fl.Atom, rest), [a]), P.rev.con(a, rest)) : {size(_, E, env) == size(Con{a, rest}, E, env) : Nat}
      %Equal.sym(Nat, size(List.append(&2, Fl.Atom, List.reverse(&2, Fl.Atom, rest), [a]), E, env), Nat.add(size(List.reverse(&2, Fl.Atom, rest), E, env), size([a], E, env)), size.append(List.reverse(&2, Fl.Atom, rest), [a], E, env)) : {_ == size(Con{a, rest}, E, env) : Nat}
      %Equal.sym(Nat, size(List.reverse(&2, Fl.Atom, rest), E, env), size(rest, E, env), size.rev(rest, E, env)) : {Nat.add(_, size([a], E, env)) == size(Con{a, rest}, E, env) : Nat}
      %Equal.sym(Nat, Nat.add(one(a, E, env), 0n), one(a, E, env), Kt.add.zero(one(a, E, env))) : {Nat.add(size(rest, E, env), _) == Nat.add(one(a, E, env), size(rest, E, env)) : Nat}
      Kt.add.comm(size(rest, E, env), one(a, E, env))

# they are the words of a cell with these values
def size.are(as: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, -us: Fl.Val, +ys: Cd.Val, h: {Fl.Atom.vals(env, as) == Some{us} : Maybe<&2, Fl.Val>}, d: R.Is(D.Val.den(E, us), ys)) -> {D.Held.size(ys) == size(as, E, env) : Nat}:
  match as:
    case Nil{}:
      %K.some.inj(Cd.Val, Cd.Val.nil{}, ys, (%Equal.sym(Fl.Val, Fl.Val.nil{}, us, K.some.inj(Fl.Val, Fl.Val.nil{}, us, h)) : R.Is(D.Val.den(E, _), ys); d)) : {D.Held.size(_) == 0n : Nat}
      {==}
    case Con{+a, +rest}:
      {P.cons.use(Fl.Atom.val(env, a), Fl.Atom.vals(env, rest), us0 => R.Is(D.Val.den(E, us0), ys) -> {D.Held.size(ys) == size(Con{a, rest}, E, env) : Nat}, us, h,
        u => us1 => i => j => d2 => N.cons.use(D.Val.den(E, u), D.Val.den(E, us1), z => {D.Held.size(z) == size(Con{a, rest}, E, env) : Nat}, ys, d2,
          y => ys1 => k => l => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, i) : {1n+Nat.add(W.own(y), D.Held.size(ys1)) == 1n+Nat.add(D.Maybe.words(D.Vals.den(_, E), False{}), size(rest, E, env)) : Nat};
            (%Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, u), Some{y}, k) : {1n+Nat.add(W.own(y), D.Held.size(ys1)) == 1n+Nat.add(D.Maybe.words(_, False{}), size(rest, E, env)) : Nat};
              Equal.cong(Nat, Nat, n => 1n+Nat.add(W.own(y), n), D.Held.size(ys1), size(rest, E, env), size.are(rest, E, env, us1, ys1, j, l)))))) : R.Is(D.Val.den(E, us), ys) -> {D.Held.size(ys) == size(Con{a, rest}, E, env) : Nat}}(d)

# Among
# -----

def loc.eq(a: Fl.Atom, b: Fl.Atom, h: R.True(Dr.Loc.is_eq(a, b))) -> {a == b : Fl.Atom}:
  match a b:
    case Fl.Atom.loc{+i} Fl.Atom.loc{+j}:
      Equal.cong(Nat, Fl.Atom, n => Fl.Atom.loc{n}, i, j, P.nat.eq(i, j, h))
    case Fl.Atom.loc{i} Fl.Atom.imm{v}:
      K.ff({Fl.Atom.loc{i} == Fl.Atom.imm{v} : Fl.Atom}, h)
    case Fl.Atom.imm{v} Fl.Atom.loc{i}:
      K.ff({Fl.Atom.imm{v} == Fl.Atom.loc{i} : Fl.Atom}, h)
    case Fl.Atom.imm{v} Fl.Atom.imm{u}:
      K.ff({Fl.Atom.imm{v} == Fl.Atom.imm{u} : Fl.Atom}, h)

# cs is bs without the atom a
def Less(-a: Fl.Atom, -bs: List<&2, Fl.Atom>, -cs: List<&2, Fl.Atom>, -E: D.Env, -env: Fl.Val) -> Data:
  {size(bs, E, env) == Nat.add(one(a, E, env), size(cs, E, env)) : Nat}

def map.cons(m: Maybe<&2, List<&2, Fl.Atom>>, +b: Fl.Atom, -G: List<&2, Fl.Atom> -> Data, -cs: List<&2, Fl.Atom>, h: {Maybe.map(&2, List<&2, Fl.Atom>, List<&2, Fl.Atom>, ds => Con{b, ds}, m) == Some{cs} : Maybe<&2, List<&2, Fl.Atom>>},
  f: @+ds: List<&2, Fl.Atom> -> {m == Some{ds} : Maybe<&2, List<&2, Fl.Atom>>} -> G(Con{b, ds})) -> G(cs):
  match m:
    case Some{+ds}:
      %K.some.inj(List<&2, Fl.Atom>, Con{b, ds}, cs, h) : G(_)
      f(ds, {==})
    case None{}:
      K.none.some(List<&2, Fl.Atom>, G(cs), cs, h)

def less.if(hit: Bool, +a: Fl.Atom, +b: Fl.Atom, +bs: List<&2, Fl.Atom>, m: Maybe<&2, List<&2, Fl.Atom>>, +cs: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, h: {Dr.Atoms.less.if(hit, b, bs, u => m) == Some{cs} : Maybe<&2, List<&2, Fl.Atom>>},
  e: R.True(hit) -> {a == b : Fl.Atom}, f: @+ds: List<&2, Fl.Atom> -> {m == Some{ds} : Maybe<&2, List<&2, Fl.Atom>>} -> Less(a, bs, ds, E, env)) -> Less(a, Con{b, bs}, cs, E, env):
  match hit:
    case True{}:
      %K.some.inj(List<&2, Fl.Atom>, bs, cs, h) : Less(a, Con{b, bs}, _, E, env)
      %e({==}) : Less(a, Con{_, bs}, bs, E, env)
      {==}
    case False{}:
      map.cons(m, b, z => Less(a, Con{b, bs}, z, E, env), cs, h, ds => i => (%Equal.sym(Nat, size(bs, E, env), Nat.add(one(a, E, env), size(ds, E, env)), f(ds, i)) : {Nat.add(one(b, E, env), _) == Nat.add(one(a, E, env), Nat.add(one(b, E, env), size(ds, E, env))) : Nat};
        W.add.swap(one(b, E, env), one(a, E, env), size(ds, E, env))))

def less.size(bs: List<&2, Fl.Atom>, +a: Fl.Atom, +cs: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, h: {Dr.Atoms.less(bs, a) == Some{cs} : Maybe<&2, List<&2, Fl.Atom>>}) -> Less(a, bs, cs, E, env):
  match bs:
    case Nil{}:
      K.none.some(List<&2, Fl.Atom>, Less(a, Nil{}, cs, E, env), cs, h)
    case Con{+b, +rest}:
      less.if(Dr.Loc.is_eq(a, b), a, b, rest, Dr.Atoms.less(rest, a), cs, E, env, h, i => loc.eq(a, b, i), ds => i => less.size(rest, a, ds, E, env, i))

def within.if(m: Maybe<&2, List<&2, Fl.Atom>>, -next: List<&2, Fl.Atom> -> Bool, -G: Data, h: R.True(Dr.Atoms.within.if(m, next)), f: @+cs: List<&2, Fl.Atom> -> {m == Some{cs} : Maybe<&2, List<&2, Fl.Atom>>} -> R.True(next(cs)) -> G) -> G:
  match m:
    case Some{+cs}:
      f(cs, {==}, h)
    case None{}:
      K.ff(G, h)

def within.size(as: List<&2, Fl.Atom>, +bs: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, h: R.True(Dr.Atoms.within(as, bs))) -> W.Le(size(as, E, env), size(bs, E, env)):
  match as:
    case Nil{}:
      W.le.zero(size(bs, E, env))
    case Con{+a, +rest}:
      within.if(Dr.Atoms.less(bs, a), cs => Dr.Atoms.within(rest, cs), W.Le(size(Con{a, rest}, E, env), size(bs, E, env)), h,
        cs => i => j => (%Equal.sym(Nat, size(bs, E, env), Nat.add(one(a, E, env), size(cs, E, env)), less.size(bs, a, cs, E, env, i)) : W.Le(size(Con{a, rest}, E, env), _);
          W.le.add(one(a, E, env), one(a, E, env), size(rest, E, env), size(cs, E, env), W.le.refl(one(a, E, env)), within.size(rest, cs, E, env, j))))

# The first ones
# --------------

def take.zero(ys: List<&2, Fl.Atom>) -> {List.take(&2, Fl.Atom, ys, 0n) == Nil{} : List<&2, Fl.Atom>}:
  match ys:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def take.append(xs: List<&2, Fl.Atom>, +ys: List<&2, Fl.Atom>) -> {List.take(&2, Fl.Atom, List.append(&2, Fl.Atom, xs, ys), List.length(&2, Fl.Atom, xs)) == xs : List<&2, Fl.Atom>}:
  match xs:
    case Nil{}:
      take.zero(ys)
    case Con{+a, +rest}:
      Equal.cong(List<&2, Fl.Atom>, List<&2, Fl.Atom>, i => Con{a, i}, List.take(&2, Fl.Atom, List.append(&2, Fl.Atom, rest, ys), List.length(&2, Fl.Atom, rest)), rest, take.append(rest, ys))

def rev.append(xs: List<&2, Fl.Atom>, +ys: List<&2, Fl.Atom>, +zs: List<&2, Fl.Atom>) -> {List.reverse.go(&2, Fl.Atom, List.append(&2, Fl.Atom, xs, ys), zs) == List.reverse.go(&2, Fl.Atom, ys, List.reverse.go(&2, Fl.Atom, xs, zs)) : List<&2, Fl.Atom>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, rest}:
      rev.append(rest, ys, Con{a, zs})

def rev.length(xs: List<&2, Fl.Atom>, +zs: List<&2, Fl.Atom>) -> {List.length(&2, Fl.Atom, List.reverse.go(&2, Fl.Atom, xs, zs)) == Nat.add(List.length(&2, Fl.Atom, xs), List.length(&2, Fl.Atom, zs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.trans(Nat, List.length(&2, Fl.Atom, List.reverse.go(&2, Fl.Atom, rest, Con{a, zs})), Nat.add(List.length(&2, Fl.Atom, rest), 1n+List.length(&2, Fl.Atom, zs)), 1n+Nat.add(List.length(&2, Fl.Atom, rest), List.length(&2, Fl.Atom, zs)),
        rev.length(rest, Con{a, zs}), Kt.add.succ(List.length(&2, Fl.Atom, rest), List.length(&2, Fl.Atom, zs)))

# a list whose last atoms are as, in the order of the values: as many of them as as has
# atoms are those of as
def first.size(+bs: List<&2, Fl.Atom>, +as: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val) -> {size(List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, List.append(&2, Fl.Atom, bs, as)), List.length(&2, Fl.Atom, as)), E, env) == size(as, E, env) : Nat}:
  +rs = List.reverse(&2, Fl.Atom, bs)
  %Equal.sym(List<&2, Fl.Atom>, List.reverse(&2, Fl.Atom, List.append(&2, Fl.Atom, bs, as)), List.append(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), rs),
      Equal.trans(List<&2, Fl.Atom>, List.reverse(&2, Fl.Atom, List.append(&2, Fl.Atom, bs, as)), List.reverse.go(&2, Fl.Atom, as, rs), List.append(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), rs), rev.append(bs, as, Nil{}), P.rev.go(as, Nil{}, rs)))
    : {size(List.take(&2, Fl.Atom, _, List.length(&2, Fl.Atom, as)), E, env) == size(as, E, env) : Nat}
  %Equal.trans(Nat, List.length(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as)), Nat.add(List.length(&2, Fl.Atom, as), 0n), List.length(&2, Fl.Atom, as), rev.length(as, Nil{}), Kt.add.zero(List.length(&2, Fl.Atom, as)))
    : {size(List.take(&2, Fl.Atom, List.append(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), rs), _), E, env) == size(as, E, env) : Nat}
  %Equal.sym(List<&2, Fl.Atom>, List.take(&2, Fl.Atom, List.append(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), rs), List.length(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as))), List.reverse(&2, Fl.Atom, as), take.append(List.reverse(&2, Fl.Atom, as), rs))
    : {size(_, E, env) == size(as, E, env) : Nat}
  size.rev(as, E, env)
