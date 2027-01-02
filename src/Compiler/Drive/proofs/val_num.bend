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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te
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
      %K1.some.inj(Nt.Number, Nt.Number.nat{n}, z, h) : {v == Fl.Number.val(_) : Fl.Val}
      {==}
    case Fl.Val.u32{+x}:
      %K1.some.inj(Nt.Number, Nt.Number.u32{x}, z, h) : {v == Fl.Number.val(_) : Fl.Val}
      {==}
    case Fl.Val.word{+n, +w}:
      %K1.some.inj(Nt.Number, Nt.Number.word{n, w}, z, h) : {v == Fl.Number.val(_) : Fl.Val}
      {==}
    case Fl.Val.lab{+k}:
      K1.none.some(Nt.Number, {v == Fl.Number.val(z) : Fl.Val}, z, h)
    case Fl.Val.rfl{}:
      K1.none.some(Nt.Number, {v == Fl.Number.val(z) : Fl.Val}, z, h)
    case Fl.Val.opq{}:
      K1.none.some(Nt.Number, {v == Fl.Number.val(z) : Fl.Val}, z, h)
    case Fl.Val.tup{+q, +a, +b}:
      K1.none.some(Nt.Number, {v == Fl.Number.val(z) : Fl.Val}, z, h)
    case Fl.Val.ctor{+k, +vs}:
      K1.none.some(Nt.Number, {v == Fl.Number.val(z) : Fl.Val}, z, h)
    case Fl.Val.odd{+k}:
      K1.none.some(Nt.Number, {v == Fl.Number.val(z) : Fl.Val}, z, h)
    case Fl.Val.fun{+f, +vs}:
      K1.none.some(Nt.Number, {v == Fl.Number.val(z) : Fl.Val}, z, h)
    case Fl.Val.exp{+f, +vs}:
      K1.none.some(Nt.Number, {v == Fl.Number.val(z) : Fl.Val}, z, h)
    case Fl.Val.nil{}:
      K1.none.some(Nt.Number, {v == Fl.Number.val(z) : Fl.Val}, z, h)
    case Fl.Val.con{+a, +b}:
      K1.none.some(Nt.Number, {v == Fl.Number.val(z) : Fl.Val}, z, h)

# Numbers are Data
# ----------------

def nat.data(n: Nat) -> K1.Yes(Cd.Val.is_data(D.K.nat(n))):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      K1.and.i(Cd.Val.is_data(D.K.nat(p)), True{}, nat.data(p), {==})

def word.data(n: Nat, w: Word(n)) -> K1.Yes(Cd.Val.is_data(D.K.word(n, w))):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{_, +t}:
      K1.and.i(Cd.Val.is_data(D.K.word(p, t)), True{}, word.data(p, t), {==})

def S.num.data(z):
  match z:
    case Nt.Number.nat{n}:
      nat.data(n)
    case Nt.Number.u32{U32{+w}}:
      K1.and.i(Cd.Val.is_data(D.K.word(32n, w)), True{}, word.data(32n, w), {==})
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

# the constructor s with one field, which is the number x
def Back.one(s: Nt.Special, x: Maybe<&2, Nt.Number>) -> Maybe<&2, Nt.Number>:
  match s x:
    case Nt.Special.succ{} Some{Nt.Number.nat{n}}:
      Some{Nt.Number.nat{1n+n}}
    case Nt.Special.u32{} Some{Nt.Number.word{n, w}}:
      match n:
        case 32n:
          Some{Nt.Number.u32{U32{w}}}
        case _:
          None{}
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

def word.back(n: Nat, w: Word(n)) -> {Val.back(D.K.word(n, w)) == Some{Nt.Number.word{n, w}} : Maybe<&2, Nt.Number>}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      %Equal.sym(Maybe<&2, Nt.Number>, Val.back(D.K.word(p, t)), Some{Nt.Number.word{p, t}}, word.back(p, t)) :
        {Back.two(Nt.Special.wcon{}, Back.bit(D.K.bool(b)), _) == Some{Nt.Number.word{1n+p, w}} : Maybe<&2, Nt.Number>}
      %Equal.sym(Maybe<&2, Bool>, Back.bit(D.K.bool(b)), Some{b}, By.bool(b, b2 => {Back.bit(D.K.bool(b2)) == Some{b2} : Maybe<&2, Bool>}, {==}, {==})) :
        {Back.two(Nt.Special.wcon{}, _, Some{Nt.Number.word{p, t}}) == Some{Nt.Number.word{1n+p, w}} : Maybe<&2, Nt.Number>}
      {==}

def num.back(z: Nt.Number) -> {Val.back(D.K.num(z)) == Some{z} : Maybe<&2, Nt.Number>}:
  match z:
    case Nt.Number.nat{n}:
      nat.back(n)
    case Nt.Number.u32{U32{+w}}:
      %Equal.sym(Maybe<&2, Nt.Number>, Val.back(D.K.word(32n, w)), Some{Nt.Number.word{32n, w}}, word.back(32n, w)) :
        {Back.one(Nt.Special.u32{}, _) == Some{z} : Maybe<&2, Nt.Number>}
      {==}
    case Nt.Number.word{n, w}:
      word.back(n, w)

def S.num.one(y, z, h):
  K1.some.inj(Nt.Number, y, z, (%num.back(y) : {_ == Some{z} : Maybe<&2, Nt.Number>}; %num.back(z) : {Val.back(D.K.num(y)) == _ : Maybe<&2, Nt.Number>}; %h : {Val.back(D.K.num(y)) == Val.back(_) : Maybe<&2, Nt.Number>}; {==}))

# Kinds
# -----

# the number x is of the kind t
def Of(-x: Nt.Number, -t: Nt.Num) -> Data:
  K1.Yes(Nt.Num.is_eq(Nt.Num.of(x), t))

# a number of a kind is made as the kind says
def nat.use(x: Nt.Number, h: Of(x, Nt.Num.nat{}), -G: Nt.Number -> Type, f: @+n: Nat -> G(Nt.Number.nat{n})) -> G(x):
  match x:
    case Nt.Number.nat{+n}:
      f(n)
    case Nt.Number.u32{_}:
      K1.ff(G(x), h)
    case Nt.Number.word{_, _}:
      K1.ff(G(x), h)

def u32.use(x: Nt.Number, h: Of(x, Nt.Num.u32{}), -G: Nt.Number -> Type, f: @+w: Word(32n) -> G(Nt.Number.u32{U32{w}})) -> G(x):
  match x:
    case Nt.Number.nat{_}:
      K1.ff(G(x), h)
    case Nt.Number.u32{U32{+w}}:
      f(w)
    case Nt.Number.word{_, _}:
      K1.ff(G(x), h)

def word.use(+m: Nat, x: Nt.Number, h: Of(x, Nt.Num.word{m}), -G: Nt.Number -> Type, f: @+w: Word(m) -> G(Nt.Number.word{m, w})) -> G(x):
  match x:
    case Nt.Number.nat{_}:
      K1.ff(G(x), h)
    case Nt.Number.u32{_}:
      K1.ff(G(x), h)
    case Nt.Number.word{+n, +w}:
      {(%Equal.sym(Nat, n, m, K1.eq.nat(n, m, h)) : @+w2: Word(_) -> G(Nt.Number.word{_, w2}); f) : @+w3: Word(n) -> G(Nt.Number.word{n, w3})}(w)

def num.eq(t: Nt.Num, u: Nt.Num, h: K1.Yes(Nt.Num.is_eq(t, u))) -> {t == u : Nt.Num}:
  match t u:
    case Nt.Num.nat{} Nt.Num.nat{}:
      {==}
    case Nt.Num.nat{} Nt.Num.u32{}:
      K1.ff({t == u : Nt.Num}, h)
    case Nt.Num.nat{} Nt.Num.word{_}:
      K1.ff({t == u : Nt.Num}, h)
    case Nt.Num.u32{} Nt.Num.nat{}:
      K1.ff({t == u : Nt.Num}, h)
    case Nt.Num.u32{} Nt.Num.u32{}:
      {==}
    case Nt.Num.u32{} Nt.Num.word{_}:
      K1.ff({t == u : Nt.Num}, h)
    case Nt.Num.word{_} Nt.Num.nat{}:
      K1.ff({t == u : Nt.Num}, h)
    case Nt.Num.word{_} Nt.Num.u32{}:
      K1.ff({t == u : Nt.Num}, h)
    case Nt.Num.word{+n} Nt.Num.word{+m}:
      Equal.cong(Nat, Nt.Num, i => Nt.Num.word{i}, n, m, K1.eq.nat(n, m, h))

# Operations
# ----------

def number.if(ok: Bool, z: Nt.Number, h: K1.Yes(ok)) -> {Nt.Number.if(ok, z) == Some{z} : Maybe<&2, Nt.Number>}:
  match ok:
    case True{}:
      {==}
    case False{}:
      K1.ff({None{} == Some{z} : Maybe<&2, Nt.Number>}, h)

# Flow's operations
# -----------------

def num.number(z: Nt.Number) -> {Fl.Val.number(Fl.Number.val(z)) == Some{z} : Maybe<&2, Nt.Number>}:
  match z:
    case Nt.Number.nat{_}:
      {==}
    case Nt.Number.u32{_}:
      {==}
    case Nt.Number.word{_, _}:
      {==}

# whether the value of a number is one of the kind t
def num.is_num(+t: Nt.Num, z: Nt.Number) -> {Fl.Val.is_num(t, Fl.Number.val(z)) == Nt.Num.is_eq(Nt.Num.of(z), t) : Bool}:
  match z:
    case Nt.Number.nat{_}:
      {==}
    case Nt.Number.u32{_}:
      {==}
    case Nt.Number.word{_, _}:
      {==}

# a value that is a number of the kind t is the value of one
def is_num.val(+t: Nt.Num, +v: Fl.Val, h: K1.Yes(Fl.Val.is_num(t, v))) -> Sigma<&2, &2, Nt.Number, z => K1.P2({v == Fl.Number.val(z) : Fl.Val}, Of(z, t))>:
  By.maybe(Nt.Number, Fl.Val.number(v), m => @h2: K1.Yes(Nt.Number.has(m, t)) -> @f: (@+z2: Nt.Number -> @+e: {m == Some{z2} : Maybe<&2, Nt.Number>} -> {v == Fl.Number.val(z2) : Fl.Val}) -> Sigma<&2, &2, Nt.Number, z2 => K1.P2({v == Fl.Number.val(z2) : Fl.Val}, Of(z2, t))>, h2 => f => K1.ff(Sigma<&2, &2, Nt.Number, z2 => K1.P2({v == Fl.Number.val(z2) : Fl.Val}, Of(z2, t))>, h2), +z2 => h2 => f => (z2, f(z2, {==}), h2))(h)(z => e => S.val.is_number(v, z, e))

def or.num(z: Nt.Number) -> {Fl.Number.or(Fl.Val.number(Fl.Number.val(z))) == z : Nt.Number}:
  match z:
    case Nt.Number.nat{_}:
      {==}
    case Nt.Number.u32{_}:
      {==}
    case Nt.Number.word{_, _}:
      {==}

# the same, once the numbers give z
def prim.gives(+p: Nt.Prim, +a: Nt.Number, +b: Nt.Number, -z: Nt.Number, h: {Nt.Prim.run(p, a, b) == Some{z} : Maybe<&2, Nt.Number>}) ->
  {Fl.Prim.run(p, Fl.Number.val(a), Fl.Number.val(b)) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}:
  -t1 = Fl.Number.or(Fl.Val.number(Fl.Number.val(b)))
  %h : {Fl.Prim.run(p, Fl.Number.val(a), Fl.Number.val(b)) == Maybe.map(&2, Nt.Number, Fl.Val, x => Fl.Number.val(x), _) : Maybe<&2, Fl.Val>}
  {\{Nt.Number.nat: n => Equal.cong(Nt.Number, Maybe<&2, Fl.Val>, y => Maybe.map(&2, Nt.Number, Fl.Val, z2 => Fl.Number.val(z2), Nt.Prim.run(p, Nt.Number.nat{n}, y)), t1, b, or.num(b)); \{Nt.Number.u32: x2 => Equal.cong(Nt.Number, Maybe<&2, Fl.Val>, y => Maybe.map(&2, Nt.Number, Fl.Val, z2 => Fl.Number.val(z2), Nt.Prim.run(p, Nt.Number.u32{x2}, y)), t1, b, or.num(b)); \{Nt.Number.word: n => w => Equal.cong(Nt.Number, Maybe<&2, Fl.Val>, y => Maybe.map(&2, Nt.Number, Fl.Val, z2 => Fl.Number.val(z2), Nt.Prim.run(p, Nt.Number.word{n, w}, y)), t1, b, or.num(b)); \{}}}} : @a2: Nt.Number -> {Fl.Prim.run(p, Fl.Number.val(a2), Fl.Number.val(b)) == Maybe.map(&2, Nt.Number, Fl.Val, z3 => Fl.Number.val(z3), Nt.Prim.run(p, a2, b)) : Maybe<&2, Fl.Val>}}(a)

# Flow's test of the values of two numbers is the one of the numbers
def rel.run(+r: Nt.Rel, a: Nt.Number, +b: Nt.Number) -> {Fl.Rel.run(r, Fl.Number.val(a), Fl.Number.val(b)) == Nt.Rel.run(r, a, b) : Maybe<&2, Bool>}:
  match a:
    case Nt.Number.nat{+n}:
      Equal.cong(Nt.Number, Maybe<&2, Bool>, y => Nt.Rel.run(r, a, y), Fl.Number.or(Fl.Val.number(Fl.Number.val(b))), b, or.num(b))
    case Nt.Number.u32{+x}:
      Equal.cong(Nt.Number, Maybe<&2, Bool>, y => Nt.Rel.run(r, a, y), Fl.Number.or(Fl.Val.number(Fl.Number.val(b))), b, or.num(b))
    case Nt.Number.word{+n, +w}:
      Equal.cong(Nt.Number, Maybe<&2, Bool>, y => Nt.Rel.run(r, a, y), Fl.Number.or(Fl.Val.number(Fl.Number.val(b))), b, or.num(b))

# The constructor that a number is
# --------------------------------
#
# What Tab.field and Tab.bits say of a number (Dr): the label, and the operations that
# give the fields. 0n and the empty Word have no field.

def nat.zero() -> R.View(D.K.num(Nt.Number.nat{0n}), Nt.Name.zero(), 0n, Cd.Val.nil{}):
  (Te.lab.unit(), {==}, {==})

def word.empty() -> R.View(D.K.num(Nt.Number.word{0n, WNil{}}), Pg.Program.name.wnil(), 0n, Cd.Val.nil{}):
  (Te.lab.unit(), {==}, {==})

# z is the constructor k, whose one field p gives
def Field(-p: Nt.Prim, -k: List<&2, Word(8n)>, -z: Nt.Number) -> Data:
  Sigma<&2, &2, Nt.Number, y => K1.P3({Nt.Prim.run(p, z, z) == Some{y} : Maybe<&2, Nt.Number>}, Of(y, Nt.Prim.num(p)), R.View(D.K.num(z), k, 1n, D.K.one(D.K.num(y))))>

# z is the constructor WCon of its first bit and of the other n bits
def Bits(-n: Nat, -z: Nt.Number) -> Data:
  Sigma<&2, &2, Bool, c => Sigma<&2, &2, Nt.Number, y => K1.P4({Nt.Rel.run(Nt.Rel.bit{}, z, z) == Some{c} : Maybe<&2, Bool>}, {Nt.Prim.run(Nt.Prim.word_tail{n}, z, z) == Some{y} : Maybe<&2, Nt.Number>}, Of(y, Nt.Num.word{n}), R.View(D.K.num(z), Pg.Program.name.wcon(), 2n, Cd.Val.con{D.K.bool(c), D.K.one(D.K.num(y))}))>>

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
