# Drive: numbers, seen from K
# ===========================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_spec.bend as S
import ./val_kit.bend as K

def S.val.number(E, z):
  match z:
    case Nt.Number.nat{_}:
      {==}
    case Nt.Number.u32{_}:
      {==}
    case Nt.Number.word{_, _}:
      {==}

def S.val.is_number(v, z, h):
  match v:
    case Fl.Val.nat{+n}:
      %K.some.inj(Nt.Number, Nt.Number.nat{n}, z, h) : {Fl.Val.nat{n} == Fl.Number.val(_) : Fl.Val}
      {==}
    case Fl.Val.u32{+x}:
      %K.some.inj(Nt.Number, Nt.Number.u32{x}, z, h) : {Fl.Val.u32{x} == Fl.Number.val(_) : Fl.Val}
      {==}
    case Fl.Val.word{+n, +w}:
      %K.some.inj(Nt.Number, Nt.Number.word{n, w}, z, h) : {Fl.Val.word{n, w} == Fl.Number.val(_) : Fl.Val}
      {==}
    case Fl.Val.lab{+k}:
      K.none.some(Nt.Number, {Fl.Val.lab{k} == Fl.Number.val(z) : Fl.Val}, z, h)
    case Fl.Val.rfl{}:
      K.none.some(Nt.Number, {Fl.Val.rfl{} == Fl.Number.val(z) : Fl.Val}, z, h)
    case Fl.Val.opq{}:
      K.none.some(Nt.Number, {Fl.Val.opq{} == Fl.Number.val(z) : Fl.Val}, z, h)
    case Fl.Val.tup{+q, +a, +b}:
      K.none.some(Nt.Number, {Fl.Val.tup{q, a, b} == Fl.Number.val(z) : Fl.Val}, z, h)
    case Fl.Val.ctor{+k, +vs}:
      K.none.some(Nt.Number, {Fl.Val.ctor{k, vs} == Fl.Number.val(z) : Fl.Val}, z, h)
    case Fl.Val.odd{+k}:
      K.none.some(Nt.Number, {Fl.Val.odd{k} == Fl.Number.val(z) : Fl.Val}, z, h)
    case Fl.Val.fun{+f, +vs}:
      K.none.some(Nt.Number, {Fl.Val.fun{f, vs} == Fl.Number.val(z) : Fl.Val}, z, h)
    case Fl.Val.exp{+f, +vs}:
      K.none.some(Nt.Number, {Fl.Val.exp{f, vs} == Fl.Number.val(z) : Fl.Val}, z, h)
    case Fl.Val.nil{}:
      K.none.some(Nt.Number, {Fl.Val.nil{} == Fl.Number.val(z) : Fl.Val}, z, h)
    case Fl.Val.con{+a, +b}:
      K.none.some(Nt.Number, {Fl.Val.con{a, b} == Fl.Number.val(z) : Fl.Val}, z, h)

# Numbers are Data
# ----------------

def nat.data(n: Nat) -> R.True(Cd.Val.is_data(D.K.nat(n))):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      K.and.i(Cd.Val.is_data(D.K.nat(p)), True{}, nat.data(p), {==})

def word.data(n: Nat, w: Word(n)) -> R.True(Cd.Val.is_data(D.K.word(n, w))):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{b, +t}:
      K.and.i(Cd.Val.is_data(D.K.word(p, t)), True{}, word.data(p, t), {==})

def S.num.data(z):
  match z:
    case Nt.Number.nat{n}:
      nat.data(n)
    case Nt.Number.u32{U32{+w}}:
      K.and.i(Cd.Val.is_data(D.K.word(32n, w)), True{}, word.data(32n, w), {==})
    case Nt.Number.word{+n, w}:
      word.data(n, w)

# A value of K is at most one number
# ----------------------------------

# the Bool that a constructor of K is
def Back.bit(v: Cd.Val) -> Maybe<&2, Bool>:
  match v:
    case Cd.Val.tup{_, Cd.Val.lab{+h}, _}:
      Pg.Program.unbit(h)
    case _:
      None{}

def Back.none(s: Nt.Special) -> Maybe<&2, Nt.Number>:
  match s:
    case Nt.Special.zero{}:
      Some{Nt.Number.nat{0n}}
    case Nt.Special.wnil{}:
      Some{Nt.Number.word{0n, WNil{}}}
    case _:
      None{}

def Back.u32(n: Nat, w: Word(n)) -> Maybe<&2, Nt.Number>:
  match n:
    case 32n:
      Some{Nt.Number.u32{U32{w}}}
    case _:
      None{}

# the constructor s with one field, which is the number x
def Back.one(s: Nt.Special, x: Maybe<&2, Nt.Number>) -> Maybe<&2, Nt.Number>:
  match s x:
    case Nt.Special.succ{} Some{Nt.Number.nat{n}}:
      Some{Nt.Number.nat{1n+n}}
    case Nt.Special.u32{} Some{Nt.Number.word{n, w}}:
      Back.u32(n, w)
    case _ _:
      None{}

def Back.two(s: Nt.Special, b: Maybe<&2, Bool>, x: Maybe<&2, Nt.Number>) -> Maybe<&2, Nt.Number>:
  match s b x:
    case Nt.Special.wcon{} Some{c} Some{Nt.Number.word{n, w}}:
      Some{Nt.Number.word{1n+n, WCon{c, w}}}
    case _ _ _:
      None{}

# the number that v is
def Val.back(v: Cd.Val) -> Maybe<&2, Nt.Number>:
  match v:
    case Cd.Val.tup{_, Cd.Val.lab{+k}, Cd.Val.lab{_}}:
      Back.none(Nt.Special.of(k))
    case Cd.Val.tup{_, Cd.Val.lab{+k}, Cd.Val.tup{_, x, Cd.Val.lab{_}}}:
      Back.one(Nt.Special.of(k), Val.back(x))
    case Cd.Val.tup{_, Cd.Val.lab{+k}, Cd.Val.tup{_, c, Cd.Val.tup{_, x, _}}}:
      Back.two(Nt.Special.of(k), Back.bit(c), Val.back(x))
    case _:
      None{}

def nat.back(n: Nat) -> {Val.back(D.K.nat(n)) == Some{Nt.Number.nat{n}} : Maybe<&2, Nt.Number>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Maybe<&2, Nt.Number>, Val.back(D.K.nat(p)), Some{Nt.Number.nat{p}}, nat.back(p)) : {Back.one(Nt.Special.succ{}, _) == Some{Nt.Number.nat{1n+p}} : Maybe<&2, Nt.Number>}
      {==}

def bool.back(b: Bool) -> {Back.bit(D.K.bool(b)) == Some{b} : Maybe<&2, Bool>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def word.back(n: Nat, w: Word(n)) -> {Val.back(D.K.word(n, w)) == Some{Nt.Number.word{n, w}} : Maybe<&2, Nt.Number>}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      %Equal.sym(Maybe<&2, Nt.Number>, Val.back(D.K.word(p, t)), Some{Nt.Number.word{p, t}}, word.back(p, t)) :
        {Back.two(Nt.Special.wcon{}, Back.bit(D.K.bool(b)), _) == Some{Nt.Number.word{1n+p, WCon{b, t}}} : Maybe<&2, Nt.Number>}
      %Equal.sym(Maybe<&2, Bool>, Back.bit(D.K.bool(b)), Some{b}, bool.back(b)) :
        {Back.two(Nt.Special.wcon{}, _, Some{Nt.Number.word{p, t}}) == Some{Nt.Number.word{1n+p, WCon{b, t}}} : Maybe<&2, Nt.Number>}
      {==}

def num.back(z: Nt.Number) -> {Val.back(D.K.num(z)) == Some{z} : Maybe<&2, Nt.Number>}:
  match z:
    case Nt.Number.nat{n}:
      nat.back(n)
    case Nt.Number.u32{U32{+w}}:
      %Equal.sym(Maybe<&2, Nt.Number>, Val.back(D.K.word(32n, w)), Some{Nt.Number.word{32n, w}}, word.back(32n, w)) :
        {Back.one(Nt.Special.u32{}, _) == Some{Nt.Number.u32{U32{w}}} : Maybe<&2, Nt.Number>}
      {==}
    case Nt.Number.word{n, w}:
      word.back(n, w)

def S.num.one(y, z, h):
  K.some.inj(Nt.Number, y, z,
    Equal.trans(Maybe<&2, Nt.Number>, Some{y}, Val.back(D.K.num(y)), Some{z}, Equal.sym(Maybe<&2, Nt.Number>, Val.back(D.K.num(y)), Some{y}, num.back(y)),
      Equal.trans(Maybe<&2, Nt.Number>, Val.back(D.K.num(y)), Val.back(D.K.num(z)), Some{z},
        Equal.cong(Cd.Val, Maybe<&2, Nt.Number>, v => Val.back(v), D.K.num(y), D.K.num(z), h), num.back(z))))

# Kinds
# -----

# the number x is of the kind t
def Of(-x: Nt.Number, -t: Nt.Num) -> Data:
  R.True(Nt.Num.is_eq(Nt.Num.of(x), t))

def eq.nat(a: Nat, b: Nat, h: R.True(Nat.is_eq(a, b))) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      K.ff({0n == 1n+q : Nat}, h)
    case 1n+(+p) 0n:
      K.ff({1n+p == 0n : Nat}, h)
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, n => 1n+n, p, q, eq.nat(p, q, h))

def nat.same(a: Nat) -> R.True(Nat.is_eq(a, a)):
  match a:
    case 0n:
      {==}
    case 1n+p:
      nat.same(p)

def num.same(t: Nt.Num) -> R.True(Nt.Num.is_eq(t, t)):
  match t:
    case Nt.Num.nat{}:
      {==}
    case Nt.Num.u32{}:
      {==}
    case Nt.Num.word{n}:
      nat.same(n)

# a number of a kind is made as the kind says
def nat.use(x: Nt.Number, h: Of(x, Nt.Num.nat{}), -G: Nt.Number -> Type, f: @+n: Nat -> G(Nt.Number.nat{n})) -> G(x):
  match x:
    case Nt.Number.nat{+n}:
      f(n)
    case Nt.Number.u32{+a}:
      K.ff(G(Nt.Number.u32{a}), h)
    case Nt.Number.word{+n, +w}:
      K.ff(G(Nt.Number.word{n, w}), h)

def u32.use(x: Nt.Number, h: Of(x, Nt.Num.u32{}), -G: Nt.Number -> Type, f: @+w: Word(32n) -> G(Nt.Number.u32{U32{w}})) -> G(x):
  match x:
    case Nt.Number.nat{+n}:
      K.ff(G(Nt.Number.nat{n}), h)
    case Nt.Number.u32{U32{+w}}:
      f(w)
    case Nt.Number.word{+n, +w}:
      K.ff(G(Nt.Number.word{n, w}), h)

def word.move(-m: Nat, -n: Nat, e: {m == n : Nat}, -G: Nt.Number -> Type, f: @+w: Word(m) -> G(Nt.Number.word{m, w})) -> @+w: Word(n) -> G(Nt.Number.word{n, w}):
  %e : @+w: Word(_) -> G(Nt.Number.word{_, w})
  f

def word.use(+m: Nat, x: Nt.Number, h: Of(x, Nt.Num.word{m}), -G: Nt.Number -> Type, f: @+w: Word(m) -> G(Nt.Number.word{m, w})) -> G(x):
  match x:
    case Nt.Number.nat{+n}:
      K.ff(G(Nt.Number.nat{n}), h)
    case Nt.Number.u32{+a}:
      K.ff(G(Nt.Number.u32{a}), h)
    case Nt.Number.word{+n, +w}:
      word.move(m, n, Equal.sym(Nat, n, m, eq.nat(n, m, h)), G, f)(w)
