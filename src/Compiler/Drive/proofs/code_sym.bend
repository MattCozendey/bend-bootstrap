# Drive, codes: the symbols of an environment
# ===========================================
#
# The environment e of symbols stands for the list xs of values of K. Then the symbol
# of an atom stands for the value of the atom.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Code/proofs/view.bend as Cv
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../../Flat/impl.bend as Fa
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./code_kit.bend as Ki

# Values
# ------

# the value x, which is y
def is.use(-y: Cd.Val, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(Some{y}, x), g: G(y)) -> G(x):
  %Ki.some.inj(Cd.Val, y, x, h) : G(_)
  g

# nothing is no value
def no.use(-G: Type, -x: Cd.Val, h: R.Is(None{}, x)) -> G:
  Ki.none.some(Cd.Val, G, x, h)

def con.use(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(Cd.Atom.vals.con(m, n), x),
  f: @+y: Cd.Val -> @+z: Cd.Val -> @+a: R.Is(m, y) -> @+b: R.Is(n, z) -> G(Cd.Val.con{y, z})) -> G(x):
  match m n:
    case Some{+y} Some{+z}:
      is.use(Cd.Val.con{y, z}, G, x, h, f(y, z, {==}, {==}))
    case Some{_} None{}:
      no.use(G(x), x, h)
    case None{} _:
      no.use(G(x), x, h)

def con.mk(-m: Maybe<&2, Cd.Val>, -n: Maybe<&2, Cd.Val>, -y: Cd.Val, -z: Cd.Val, a: R.Is(m, y), b: R.Is(n, z)) -> R.Is(Cd.Atom.vals.con(m, n), Cd.Val.con{y, z}):
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{y}, a) : R.Is(Cd.Atom.vals.con(_, n), Cd.Val.con{y, z})
  %Equal.sym(Maybe<&2, Cd.Val>, n, Some{z}, b) : R.Is(Cd.Atom.vals.con(Some{y}, _), Cd.Val.con{y, z})
  {==}

# m is y, and x too
def is.one(-m: Maybe<&2, Cd.Val>, -y: Cd.Val, -x: Cd.Val, a: R.Is(m, y), h: {Some{y} == Some{x} : Maybe<&2, Cd.Val>}) -> R.Is(m, x):
  Equal.trans(Maybe<&2, Cd.Val>, m, Some{y}, Some{x}, a, h)

# Atoms
# -----

def syms.at(e: List<&2, Dr.Sym>, i: Nat, +kd: List<&2, Cd.Def>, +r: D.Rho(), +xs: Cd.Val, +v: Cd.Val, he: R.Is(D.Syms.den(kd, r, e), xs), h: R.Is(Cd.Val.at(xs, i), v)) ->
  R.Is(D.Sym.den(kd, r, Dr.Syms.at(e, i)), v):
  match e i:
    case Nil{} +j:
      is.use(Cd.Val.nil{}, z => @g: R.Is(Cd.Val.at(z, j), v) -> R.Is(D.Sym.den(kd, r, Dr.Syms.at(Nil{}, j)), v), xs, he, g => no.use(R.Is(D.Sym.den(kd, r, Dr.Syms.at(Nil{}, j)), v), v, g))(h)
    case Con{+s, +rest} 0n:
      con.use(D.Sym.den(kd, r, s), D.Syms.den(kd, r, rest), z => @g: R.Is(Cd.Val.at(z, 0n), v) -> R.Is(D.Sym.den(kd, r, s), v), xs, he,
        y => ys => a => b => g => is.one(D.Sym.den(kd, r, s), y, v, a, g))(h)
    case Con{+s, +rest} 1n+(+p):
      con.use(D.Sym.den(kd, r, s), D.Syms.den(kd, r, rest), z => @g: R.Is(Cd.Val.at(z, 1n+p), v) -> R.Is(D.Sym.den(kd, r, Dr.Syms.at(rest, p)), v), xs, he,
        y => ys => a => b => g => syms.at(rest, p, kd, r, ys, v, b, g))(h)

def atom.sym(a: Cd.Atom, +e: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +xs: Cd.Val, +v: Cd.Val, he: R.Is(D.Syms.den(kd, r, e), xs), h: R.Is(Cd.Atom.val(kd, xs, a), v)) ->
  R.Is(D.Sym.den(kd, r, Dr.Atom.sym(e, a)), v):
  match a:
    case Cd.Atom.loc{i}:
      syms.at(e, i, kd, r, xs, v, he, h)
    case Cd.Atom.lab{_}:
      h
    case Cd.Atom.rfl{}:
      h
    case Cd.Atom.opq{}:
      h
    case Cd.Atom.nil{}:
      h
    case Cd.Atom.glo{_}:
      h
    case Cd.Atom.bad{}:
      h

def atom.syms(as: List<&2, Cd.Atom>, +e: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +xs: Cd.Val, +vs: Cd.Val, +he: R.Is(D.Syms.den(kd, r, e), xs), h: R.Is(Cd.Atom.vals(kd, xs, as), vs)) ->
  R.Is(D.Syms.den(kd, r, Dr.Atom.syms(e, as)), vs):
  match as:
    case Nil{}:
      h
    case Con{+a, +rest}:
      con.use(Cd.Atom.val(kd, xs, a), Cd.Atom.vals(kd, xs, rest), z => R.Is(D.Syms.den(kd, r, Dr.Atom.syms(e, Con{a, rest})), z), vs, h,
        y => ys => p => q => con.mk(D.Sym.den(kd, r, Dr.Atom.sym(e, a)), D.Syms.den(kd, r, Dr.Atom.syms(e, rest)), y, ys, atom.sym(a, e, kd, r, xs, y, he, p), atom.syms(rest, e, kd, r, xs, ys, he, q)))

# More symbols
# ------------

def syms.snoc(e: List<&2, Dr.Sym>, +s: Dr.Sym, +kd: List<&2, Cd.Def>, +r: D.Rho(), +xs: Cd.Val, +v: Cd.Val, he: R.Is(D.Syms.den(kd, r, e), xs), +h: R.Is(D.Sym.den(kd, r, s), v)) ->
  R.Is(D.Syms.den(kd, r, Dr.Syms.snoc(e, s)), Cd.Val.snoc(xs, v)):
  match e:
    case Nil{}:
      is.use(Cd.Val.nil{}, z => R.Is(D.Syms.den(kd, r, [s]), Cd.Val.snoc(z, v)), xs, he, con.mk(D.Sym.den(kd, r, s), Some{Cd.Val.nil{}}, v, Cd.Val.nil{}, h, {==}))
    case Con{+y, +rest}:
      con.use(D.Sym.den(kd, r, y), D.Syms.den(kd, r, rest), z => R.Is(D.Syms.den(kd, r, Dr.Syms.snoc(Con{y, rest}, s)), Cd.Val.snoc(z, v)), xs, he,
        u => us => a => b => con.mk(D.Sym.den(kd, r, y), D.Syms.den(kd, r, Dr.Syms.snoc(rest, s)), u, Cd.Val.snoc(us, v), a, syms.snoc(rest, s, kd, r, us, v, b, h)))

def syms.append(e: List<&2, Dr.Sym>, +ss: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +xs: Cd.Val, +ys: Cd.Val, he: R.Is(D.Syms.den(kd, r, e), xs), +h: R.Is(D.Syms.den(kd, r, ss), ys)) ->
  R.Is(D.Syms.den(kd, r, Dr.Syms.append(e, ss)), Cd.Val.append(xs, ys)):
  match e:
    case Nil{}:
      is.use(Cd.Val.nil{}, z => R.Is(D.Syms.den(kd, r, ss), Cd.Val.append(z, ys)), xs, he, h)
    case Con{+y, +rest}:
      con.use(D.Sym.den(kd, r, y), D.Syms.den(kd, r, rest), z => R.Is(D.Syms.den(kd, r, Dr.Syms.append(Con{y, rest}, ss)), Cd.Val.append(z, ys)), xs, he,
        u => us => a => b => con.mk(D.Sym.den(kd, r, y), D.Syms.den(kd, r, Dr.Syms.append(rest, ss)), u, Cd.Val.append(us, ys), a, syms.append(rest, ss, kd, r, us, ys, b, h)))

# a list of so many values
def one(a: Cd.Val) -> Cd.Val:
  Cd.Val.con{a, Cd.Val.nil{}}

def two(a: Cd.Val, b: Cd.Val) -> Cd.Val:
  Cd.Val.con{a, one(b)}

def three(a: Cd.Val, b: Cd.Val, c: Cd.Val) -> Cd.Val:
  Cd.Val.con{a, two(b, c)}

def append.two.con(+u: Unit, +y: Cd.Val, +rest: Cd.Val,
  ih: @+a: Cd.Val -> @+b: Cd.Val -> {Cd.Val.append(rest, two(a, b)) == Cd.Val.snoc(Cd.Val.snoc(rest, a), b) : Cd.Val}, +a: Cd.Val, +b: Cd.Val) ->
  {Cd.Val.append(Cd.Val.con{y, rest}, two(a, b)) == Cd.Val.snoc(Cd.Val.snoc(Cd.Val.con{y, rest}, a), b) : Cd.Val}:
  Equal.cong(Cd.Val, Cd.Val, z => Cd.Val.con{y, z}, Cd.Val.append(rest, two(a, b)), Cd.Val.snoc(Cd.Val.snoc(rest, a), b), ih(a, b))

def append.two(xs: Cd.Val, +a: Cd.Val, +b: Cd.Val) -> {Cd.Val.append(xs, two(a, b)) == Cd.Val.snoc(Cd.Val.snoc(xs, a), b) : Cd.Val}:
  Cv.val.con.rec(~Unit, ~Type,
    ~(_ => xs => @+a: Cd.Val -> @+b: Cd.Val -> {Cd.Val.append(xs, two(a, b)) == Cd.Val.snoc(Cd.Val.snoc(xs, a), b) : Cd.Val}),
    ~(_ => _ => @+a: Cd.Val -> @+b: Cd.Val -> {two(a, b) == two(a, b) : Cd.Val}),
    ~(_ => _ => result => result),
    ~(+_ => +_ => +a => +b => {==}),
    ~append.two.con,
    ~(+_ => {==}), Unit{}, xs)(a, b)


def append.three.con(+u: Unit, +y: Cd.Val, +rest: Cd.Val,
  ih: @+a: Cd.Val -> @+b: Cd.Val -> @+c: Cd.Val -> {Cd.Val.append(rest, three(a, b, c)) == Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(rest, a), b), c) : Cd.Val}, +a: Cd.Val, +b: Cd.Val, +c: Cd.Val) ->
  {Cd.Val.append(Cd.Val.con{y, rest}, three(a, b, c)) == Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(Cd.Val.con{y, rest}, a), b), c) : Cd.Val}:
  Equal.cong(Cd.Val, Cd.Val, z => Cd.Val.con{y, z}, Cd.Val.append(rest, three(a, b, c)), Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(rest, a), b), c), ih(a, b, c))

def append.three(xs: Cd.Val, +a: Cd.Val, +b: Cd.Val, +c: Cd.Val) -> {Cd.Val.append(xs, three(a, b, c)) == Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(xs, a), b), c) : Cd.Val}:
  Cv.val.con.rec(~Unit, ~Type,
    ~(_ => xs => @+a: Cd.Val -> @+b: Cd.Val -> @+c: Cd.Val -> {Cd.Val.append(xs, three(a, b, c)) == Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(xs, a), b), c) : Cd.Val}),
    ~(_ => _ => @+a: Cd.Val -> @+b: Cd.Val -> @+c: Cd.Val -> {three(a, b, c) == three(a, b, c) : Cd.Val}),
    ~(_ => _ => result => result),
    ~(+_ => +_ => +a => +b => +c => {==}),
    ~append.three.con,
    ~(+_ => {==}), Unit{}, xs)(a, b, c)


def syms.one(+a: Dr.Sym, +kd: List<&2, Cd.Def>, +r: D.Rho(), +u: Cd.Val, h: R.Is(D.Sym.den(kd, r, a), u)) -> R.Is(D.Syms.den(kd, r, [a]), one(u)):
  con.mk(D.Sym.den(kd, r, a), Some{Cd.Val.nil{}}, u, Cd.Val.nil{}, h, {==})

def syms.two(+a: Dr.Sym, +b: Dr.Sym, +kd: List<&2, Cd.Def>, +r: D.Rho(), +u: Cd.Val, +v: Cd.Val, h: R.Is(D.Sym.den(kd, r, a), u), g: R.Is(D.Sym.den(kd, r, b), v)) -> R.Is(D.Syms.den(kd, r, [a, b]), two(u, v)):
  con.mk(D.Sym.den(kd, r, a), D.Syms.den(kd, r, [b]), u, one(v), h, syms.one(b, kd, r, v, g))

# e, with the symbols of two values more
def syms.more2(+e: List<&2, Dr.Sym>, +a: Dr.Sym, +b: Dr.Sym, +kd: List<&2, Cd.Def>, +r: D.Rho(), +xs: Cd.Val, +u: Cd.Val, +v: Cd.Val, he: R.Is(D.Syms.den(kd, r, e), xs),
  h: R.Is(D.Sym.den(kd, r, a), u), g: R.Is(D.Sym.den(kd, r, b), v)) -> R.Is(D.Syms.den(kd, r, Dr.Syms.append(e, [a, b])), Cd.Val.snoc(Cd.Val.snoc(xs, u), v)):
  %append.two(xs, u, v) : R.Is(D.Syms.den(kd, r, Dr.Syms.append(e, [a, b])), _)
  syms.append(e, [a, b], kd, r, xs, two(u, v), he, syms.two(a, b, kd, r, u, v, h, g))

def syms.more3(+e: List<&2, Dr.Sym>, +a: Dr.Sym, +b: Dr.Sym, +c: Dr.Sym, +kd: List<&2, Cd.Def>, +r: D.Rho(), +xs: Cd.Val, +u: Cd.Val, +v: Cd.Val, +w: Cd.Val, he: R.Is(D.Syms.den(kd, r, e), xs),
  h: R.Is(D.Sym.den(kd, r, a), u), g: R.Is(D.Sym.den(kd, r, b), v), k: R.Is(D.Sym.den(kd, r, c), w)) ->
  R.Is(D.Syms.den(kd, r, Dr.Syms.append(e, [a, b, c])), Cd.Val.snoc(Cd.Val.snoc(Cd.Val.snoc(xs, u), v), w)):
  %append.three(xs, u, v, w) : R.Is(D.Syms.den(kd, r, Dr.Syms.append(e, [a, b, c])), _)
  syms.append(e, [a, b, c], kd, r, xs, three(u, v, w), he, con.mk(D.Sym.den(kd, r, a), D.Syms.den(kd, r, [b, c]), u, two(v, w), h, syms.two(b, c, kd, r, v, w, g, k)))
