# Drive: a jump gives only values that K held
# ===========================================
#
# The words of the values at some atoms. When the atoms as are among the atoms bs
# (Dr.Atoms.within), each one once, their values have at most as many words.

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_kit.bend as K
import ./tab_names.bend as N
import ./tab_nat.bend as W
import ./tab_tpl.bend as P
import ../../../Shared/proofs/split.bend as By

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
        Equal.sym(Nat, Nat.add(Nat.add(one(a, E, env), size(rest, E, env)), size(ys, E, env)), Nat.add(one(a, E, env), Nat.add(size(rest, E, env), size(ys, E, env))), W.add.assoc(one(a, E, env), size(rest, E, env), size(ys, E, env))))

# the order does not matter
def size.rev(as: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val) -> {size(List.reverse(&2, Fl.Atom, as), E, env) == size(as, E, env) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      %Equal.sym(List<&2, Fl.Atom>, List.reverse(&2, Fl.Atom, as), List.append(&2, Fl.Atom, List.reverse(&2, Fl.Atom, rest), [a]), P.rev.con(a, rest)) : {size(_, E, env) == size(as, E, env) : Nat}
      %Equal.sym(Nat, size(List.append(&2, Fl.Atom, List.reverse(&2, Fl.Atom, rest), [a]), E, env), Nat.add(size(List.reverse(&2, Fl.Atom, rest), E, env), size([a], E, env)), size.append(List.reverse(&2, Fl.Atom, rest), [a], E, env)) : {_ == size(as, E, env) : Nat}
      %Equal.sym(Nat, size(List.reverse(&2, Fl.Atom, rest), E, env), size(rest, E, env), size.rev(rest, E, env)) : {Nat.add(_, size([a], E, env)) == size(as, E, env) : Nat}
      %Equal.sym(Nat, Nat.add(one(a, E, env), 0n), one(a, E, env), W.add.zero(one(a, E, env))) : {Nat.add(size(rest, E, env), _) == Nat.add(one(a, E, env), size(rest, E, env)) : Nat}
      W.add.comm(size(rest, E, env), one(a, E, env))

# they are the words of a cell with these values
def size.are(as: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, -us: Fl.Val, +ys: Cd.Val, h: {Fl.Atom.vals(env, as) == Some{us} : Maybe<&2, Fl.Val>}, d: R.Is(D.Val.den(E, us), ys)) -> {D.Held.size(ys) == size(as, E, env) : Nat}:
  match as:
    case Nil{}:
      %K.some.inj(Cd.Val, Cd.Val.nil{}, ys, (%Equal.sym(Fl.Val, Fl.Val.nil{}, us, K.some.inj(Fl.Val, Fl.Val.nil{}, us, h)) : R.Is(D.Val.den(E, _), ys); d)) : {D.Held.size(_) == 0n : Nat}
      {==}
    case Con{+a, +rest}:
      {P.cons.use(Fl.Atom.val(env, a), Fl.Atom.vals(env, rest), us0 => R.Is(D.Val.den(E, us0), ys) -> {D.Held.size(ys) == size(as, E, env) : Nat}, us, h,
        u => us1 => i => j => d2 => N.cons.use(D.Val.den(E, u), D.Val.den(E, us1), z => {D.Held.size(z) == size(as, E, env) : Nat}, ys, d2,
          y => ys1 => k => l => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, i) : {1n+Nat.add(W.own(y), D.Held.size(ys1)) == 1n+Nat.add(D.Maybe.words(D.Vals.den(_, E), False{}), size(rest, E, env)) : Nat};
            (%Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, u), Some{y}, k) : {1n+Nat.add(W.own(y), D.Held.size(ys1)) == 1n+Nat.add(D.Maybe.words(_, False{}), size(rest, E, env)) : Nat};
              Equal.cong(Nat, Nat, n => 1n+Nat.add(W.own(y), n), D.Held.size(ys1), size(rest, E, env), size.are(rest, E, env, us1, ys1, j, l)))))) : R.Is(D.Val.den(E, us), ys) -> {D.Held.size(ys) == size(as, E, env) : Nat}}(d)

# Among
# -----

def loc.eq(a: Fl.Atom, b: Fl.Atom, h: R.True(Dr.Loc.is_eq(a, b))) -> {a == b : Fl.Atom}:
  match a b:
    case Fl.Atom.loc{+i} Fl.Atom.loc{+j}:
      Equal.cong(Nat, Fl.Atom, n => Fl.Atom.loc{n}, i, j, P.nat.eq(i, j, h))
    case Fl.Atom.loc{_} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{_} Fl.Atom.loc{_}:
      K.ff({a == b : Fl.Atom}, h)
    case Fl.Atom.imm{_} Fl.Atom.imm{_}:
      K.ff({a == b : Fl.Atom}, h)

# cs is bs without the atom a
def Less(-a: Fl.Atom, -bs: List<&2, Fl.Atom>, -cs: List<&2, Fl.Atom>, -E: D.Env, -env: Fl.Val) -> Data:
  {size(bs, E, env) == Nat.add(one(a, E, env), size(cs, E, env)) : Nat}

def less.size(bs: List<&2, Fl.Atom>, +a: Fl.Atom, +cs: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, h: {Dr.Atoms.less(bs, a) == Some{cs} : Maybe<&2, List<&2, Fl.Atom>>}) -> Less(a, bs, cs, E, env):
  match bs:
    case Nil{}:
      K.none.some(List<&2, Fl.Atom>, Less(a, bs, cs, E, env), cs, h)
    case Con{+b, +rest}:
      By.bool(Dr.Loc.is_eq(a, b), hit => @h3: {Dr.Atoms.less.if(hit, b, rest, u => Dr.Atoms.less(rest, a)) == Some{cs} : Maybe<&2, List<&2, Fl.Atom>>} -> @e: (R.True(hit) -> {a == b : Fl.Atom}) -> Less(a, Con{b, rest}, cs, E, env), h3 => e => (%K.some.inj(List<&2, Fl.Atom>, rest, cs, h3) : Less(a, Con{b, rest}, _, E, env); %e({==}) : Less(a, Con{_, rest}, rest, E, env); {==}), h3 => e => By.maybe(List<&2, Fl.Atom>, Dr.Atoms.less(rest, a), m2 => @h2: {Maybe.map(&2, List<&2, Fl.Atom>, List<&2, Fl.Atom>, ds2 => Con{b, ds2}, m2) == Some{cs} : Maybe<&2, List<&2, Fl.Atom>>} -> @f2: (@+ds2: List<&2, Fl.Atom> -> {m2 == Some{ds2} : Maybe<&2, List<&2, Fl.Atom>>} -> Less(a, Con{b, rest}, Con{b, ds2}, E, env)) -> Less(a, Con{b, rest}, cs, E, env), h2 => f2 => K.none.some(List<&2, Fl.Atom>, Less(a, Con{b, rest}, cs, E, env), cs, h2), +ds2 => h2 => f2 => (%K.some.inj(List<&2, Fl.Atom>, Con{b, ds2}, cs, h2) : Less(a, Con{b, rest}, _, E, env); f2(ds2, {==})))(h3)(ds3 => i2 => (%Equal.sym(Nat, size(rest, E, env), Nat.add(one(a, E, env), size(ds3, E, env)), less.size(rest, a, ds3, E, env, i2)) : {Nat.add(one(b, E, env), _) == Nat.add(one(a, E, env), Nat.add(one(b, E, env), size(ds3, E, env))) : Nat}; W.add.swap(one(b, E, env), one(a, E, env), size(ds3, E, env)))))(h)(i => loc.eq(a, b, i))

def within.size(+as: List<&2, Fl.Atom>, +bs: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, h: R.True(Dr.Atoms.within(as, bs))) -> W.Le(size(as, E, env), size(bs, E, env)):
  match as:
    case Nil{}:
      W.le.zero(size(bs, E, env))
    case Con{+a, +rest}:
      By.maybe(List<&2, Fl.Atom>, Dr.Atoms.less(bs, a), m => @h2: R.True(Dr.Atoms.within.if(m, cs => Dr.Atoms.within(rest, cs))) -> @f: (@+cs2: List<&2, Fl.Atom> -> {m == Some{cs2} : Maybe<&2, List<&2, Fl.Atom>>} -> R.True(Dr.Atoms.within(rest, cs2)) -> W.Le(size(as, E, env), size(bs, E, env))) -> W.Le(size(as, E, env), size(bs, E, env)), h2 => f => K.ff(W.Le(size(as, E, env), size(bs, E, env)), h2), +cs2 => h2 => f => f(cs2, {==}, h2))(h)(cs => i => j => (%Equal.sym(Nat, size(bs, E, env), Nat.add(one(a, E, env), size(cs, E, env)), less.size(bs, a, cs, E, env, i)) : W.Le(size(as, E, env), _); W.le.add(one(a, E, env), one(a, E, env), size(rest, E, env), size(cs, E, env), W.le.refl(one(a, E, env)), within.size(rest, cs, E, env, j))))

def take.append(xs: List<&2, Fl.Atom>, +ys: List<&2, Fl.Atom>) -> {List.take(&2, Fl.Atom, List.append(&2, Fl.Atom, xs, ys), List.length(&2, Fl.Atom, xs)) == xs : List<&2, Fl.Atom>}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case Con{_, _}:
          {==}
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
        rev.length(rest, Con{a, zs}), W.add.succ(List.length(&2, Fl.Atom, rest), List.length(&2, Fl.Atom, zs)))

# a list whose last atoms are as, in the order of the values: as many of them as as has
# atoms are those of as
def first.size(+bs: List<&2, Fl.Atom>, +as: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val) -> {size(List.take(&2, Fl.Atom, List.reverse(&2, Fl.Atom, List.append(&2, Fl.Atom, bs, as)), List.length(&2, Fl.Atom, as)), E, env) == size(as, E, env) : Nat}:
  +rs = List.reverse(&2, Fl.Atom, bs)
  %Equal.sym(List<&2, Fl.Atom>, List.reverse(&2, Fl.Atom, List.append(&2, Fl.Atom, bs, as)), List.append(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), rs),
      Equal.trans(List<&2, Fl.Atom>, List.reverse(&2, Fl.Atom, List.append(&2, Fl.Atom, bs, as)), List.reverse.go(&2, Fl.Atom, as, rs), List.append(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), rs), rev.append(bs, as, Nil{}), P.rev.go(as, Nil{}, rs)))
    : {size(List.take(&2, Fl.Atom, _, List.length(&2, Fl.Atom, as)), E, env) == size(as, E, env) : Nat}
  %Equal.trans(Nat, List.length(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as)), Nat.add(List.length(&2, Fl.Atom, as), 0n), List.length(&2, Fl.Atom, as), rev.length(as, Nil{}), W.add.zero(List.length(&2, Fl.Atom, as)))
    : {size(List.take(&2, Fl.Atom, List.append(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), rs), _), E, env) == size(as, E, env) : Nat}
  %Equal.sym(List<&2, Fl.Atom>, List.take(&2, Fl.Atom, List.append(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as), rs), List.length(&2, Fl.Atom, List.reverse(&2, Fl.Atom, as))), List.reverse(&2, Fl.Atom, as), take.append(List.reverse(&2, Fl.Atom, as), rs))
    : {size(_, E, env) == size(as, E, env) : Nat}
  size.rev(as, E, env)
