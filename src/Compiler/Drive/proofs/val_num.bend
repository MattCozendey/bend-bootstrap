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

def num.eq(t: Nt.Num, u: Nt.Num, h: R.True(Nt.Num.is_eq(t, u))) -> {t == u : Nt.Num}:
  match t u:
    case Nt.Num.nat{} Nt.Num.nat{}:
      {==}
    case Nt.Num.nat{} Nt.Num.u32{}:
      K.ff({Nt.Num.nat{} == Nt.Num.u32{} : Nt.Num}, h)
    case Nt.Num.nat{} Nt.Num.word{+m}:
      K.ff({Nt.Num.nat{} == Nt.Num.word{m} : Nt.Num}, h)
    case Nt.Num.u32{} Nt.Num.nat{}:
      K.ff({Nt.Num.u32{} == Nt.Num.nat{} : Nt.Num}, h)
    case Nt.Num.u32{} Nt.Num.u32{}:
      {==}
    case Nt.Num.u32{} Nt.Num.word{+m}:
      K.ff({Nt.Num.u32{} == Nt.Num.word{m} : Nt.Num}, h)
    case Nt.Num.word{+n} Nt.Num.nat{}:
      K.ff({Nt.Num.word{n} == Nt.Num.nat{} : Nt.Num}, h)
    case Nt.Num.word{+n} Nt.Num.u32{}:
      K.ff({Nt.Num.word{n} == Nt.Num.u32{} : Nt.Num}, h)
    case Nt.Num.word{+n} Nt.Num.word{+m}:
      Equal.cong(Nat, Nt.Num, i => Nt.Num.word{i}, n, m, eq.nat(n, m, h))

# Operations
# ----------

# the kinds of the numbers that p takes; the order is the one of Face's Arith
def Prim.takes(p: Nt.Prim) -> List<&2, Nt.Num>:
  match p:
    case Nt.Prim.nat_add{}:
      [Nt.Num.nat{}, Nt.Num.nat{}]
    case Nt.Prim.nat_sub{}:
      [Nt.Num.nat{}, Nt.Num.nat{}]
    case Nt.Prim.nat_div{}:
      [Nt.Num.nat{}, Nt.Num.nat{}]
    case Nt.Prim.nat_mod{}:
      [Nt.Num.nat{}, Nt.Num.nat{}]
    case Nt.Prim.nat_mul{}:
      [Nt.Num.nat{}, Nt.Num.nat{}]
    case Nt.Prim.nat_double{}:
      [Nt.Num.nat{}]
    case Nt.Prim.nat_pred{}:
      [Nt.Num.nat{}]
    case Nt.Prim.u32_add{}:
      [Nt.Num.u32{}, Nt.Num.u32{}]
    case Nt.Prim.u32_sub{}:
      [Nt.Num.u32{}, Nt.Num.u32{}]
    case Nt.Prim.u32_mul{}:
      [Nt.Num.u32{}, Nt.Num.u32{}]
    case Nt.Prim.u32_div{}:
      [Nt.Num.u32{}, Nt.Num.u32{}]
    case Nt.Prim.u32_mod{}:
      [Nt.Num.u32{}, Nt.Num.u32{}]
    case Nt.Prim.u32_and{}:
      [Nt.Num.u32{}, Nt.Num.u32{}]
    case Nt.Prim.u32_or{}:
      [Nt.Num.u32{}, Nt.Num.u32{}]
    case Nt.Prim.u32_xor{}:
      [Nt.Num.u32{}, Nt.Num.u32{}]
    case Nt.Prim.u32_not{}:
      [Nt.Num.u32{}]
    case Nt.Prim.u32_inc{}:
      [Nt.Num.u32{}]
    case Nt.Prim.u32_shl{}:
      [Nt.Num.u32{}]
    case Nt.Prim.u32_shr{}:
      [Nt.Num.u32{}]
    case Nt.Prim.u32_shln{}:
      [Nt.Num.u32{}, Nt.Num.nat{}]
    case Nt.Prim.u32_shrn{}:
      [Nt.Num.u32{}, Nt.Num.nat{}]
    case Nt.Prim.u32_to_nat{}:
      [Nt.Num.u32{}]
    case Nt.Prim.u32_from_nat{}:
      [Nt.Num.nat{}]
    case Nt.Prim.u32_byte{}:
      [Nt.Num.u32{}]
    case Nt.Prim.byte_u32{}:
      [Nt.Num.word{8n}]
    case Nt.Prim.word_nat{n}:
      [Nt.Num.word{n}]
    case Nt.Prim.u32_word{}:
      [Nt.Num.u32{}]
    case Nt.Prim.word_tail{n}:
      [Nt.Num.word{1n+n}]

# x, and y when there are two, are of the kinds ts
def Takes(ts: List<&2, Nt.Num>, -x: Nt.Number, -y: Nt.Number) -> Data:
  match ts:
    case Con{t, Nil{}}:
      Of(x, t)
    case Con{t, Con{u, Nil{}}}:
      R.P2(Of(x, t), Of(y, u))
    case _:
      Empty

# x is not 0, when p gives the Nat before it: a test says so
def Has(p: Nt.Prim, -x: Nt.Number) -> Data:
  match p:
    case Nt.Prim.nat_pred{}:
      {Nt.Rel.run(Nt.Rel.eq{}, x, Nt.Number.nat{0n}) == Some{False{}} : Maybe<&2, Bool>}
    case _:
      Unit

# p gives a number z of its kind
def Gives(-p: Nt.Prim, -x: Nt.Number, -y: Nt.Number) -> Data:
  Sigma<&2, &2, Nt.Number, z => R.P2({Nt.Prim.run(p, x, y) == Some{z} : Maybe<&2, Nt.Number>}, Of(z, Nt.Prim.num(p)))>

def number.if(ok: Bool, z: Nt.Number, h: R.True(ok)) -> {Nt.Number.if(ok, z) == Some{z} : Maybe<&2, Nt.Number>}:
  match ok:
    case True{}:
      {==}
    case False{}:
      K.ff({None{} == Some{z} : Maybe<&2, Nt.Number>}, h)

def pred.some(n: Nat, +y: Nt.Number, h: Has(Nt.Prim.nat_pred{}, Nt.Number.nat{n})) -> Gives(Nt.Prim.nat_pred{}, Nt.Number.nat{n}, y):
  match n:
    case 0n:
      K.ft(Gives(Nt.Prim.nat_pred{}, Nt.Number.nat{0n}, y), K.some.inj(Bool, True{}, False{}, h))
    case 1n+n0:
      (Nt.Number.nat{n0}, {==}, {==})

def tail.some(+n: Nat, w: Word(1n+n), +y: Nt.Number) -> Gives(Nt.Prim.word_tail{n}, Nt.Number.word{1n+n, w}, y):
  match w:
    case WCon{b, +t}:
      (Nt.Number.word{n, t}, number.if(Nat.is_eq(n, n), Nt.Number.word{n, t}, nat.same(n)), nat.same(n))

def nats.some(-p: Nt.Prim, x: Nt.Number, y: Nt.Number, h: Takes([Nt.Num.nat{}, Nt.Num.nat{}], x, y), f: @+a: Nat -> @+b: Nat -> Gives(p, Nt.Number.nat{a}, Nt.Number.nat{b})) -> Gives(p, x, y):
  (hx, hy) = h
  nat.use(x, hx, x2 => Gives(p, x2, y), +a => nat.use(y, hy, y2 => Gives(p, Nt.Number.nat{a}, y2), +b => f(a, b)))

def u32s.some(-p: Nt.Prim, x: Nt.Number, y: Nt.Number, h: Takes([Nt.Num.u32{}, Nt.Num.u32{}], x, y),
  f: @+a: Word(32n) -> @+b: Word(32n) -> Gives(p, Nt.Number.u32{U32{a}}, Nt.Number.u32{U32{b}})) -> Gives(p, x, y):
  (hx, hy) = h
  u32.use(x, hx, x2 => Gives(p, x2, y), +a => u32.use(y, hy, y2 => Gives(p, Nt.Number.u32{U32{a}}, y2), +b => f(a, b)))

def shift.some(-p: Nt.Prim, x: Nt.Number, y: Nt.Number, h: Takes([Nt.Num.u32{}, Nt.Num.nat{}], x, y),
  f: @+a: Word(32n) -> @+b: Nat -> Gives(p, Nt.Number.u32{U32{a}}, Nt.Number.nat{b})) -> Gives(p, x, y):
  (hx, hy) = h
  u32.use(x, hx, x2 => Gives(p, x2, y), +a => nat.use(y, hy, y2 => Gives(p, Nt.Number.u32{U32{a}}, y2), +b => f(a, b)))

# an operation gives a number of its kind for numbers of the kinds that it takes
def prim.some(p: Nt.Prim, +x: Nt.Number, +y: Nt.Number, h: Takes(Prim.takes(p), x, y), g: Has(p, x)) -> Gives(p, x, y):
  match p:
    case Nt.Prim.nat_add{}:
      nats.some(Nt.Prim.nat_add{}, x, y, h, a => b => (Nt.Number.nat{Nat.add(a, b)}, {==}, {==}))
    case Nt.Prim.nat_sub{}:
      nats.some(Nt.Prim.nat_sub{}, x, y, h, a => b => (Nt.Number.nat{Nat.sub(a, b)}, {==}, {==}))
    case Nt.Prim.nat_div{}:
      nats.some(Nt.Prim.nat_div{}, x, y, h, a => b => (Nt.Number.nat{Nat.div(a, b)}, {==}, {==}))
    case Nt.Prim.nat_mod{}:
      nats.some(Nt.Prim.nat_mod{}, x, y, h, a => b => (Nt.Number.nat{Nat.mod(a, b)}, {==}, {==}))
    case Nt.Prim.nat_mul{}:
      nats.some(Nt.Prim.nat_mul{}, x, y, h, a => +b => (Nt.Number.nat{Nat.mul(a, b)}, {==}, {==}))
    case Nt.Prim.nat_double{}:
      nat.use(x, h, x2 => Gives(Nt.Prim.nat_double{}, x2, y), a => (Nt.Number.nat{Nat.double(a)}, {==}, {==}))
    case Nt.Prim.nat_pred{}:
      nat.use(x, h, x2 => @a: Has(Nt.Prim.nat_pred{}, x2) -> Gives(Nt.Prim.nat_pred{}, x2, y), a => g2 => pred.some(a, y, g2))(g)
    case Nt.Prim.u32_add{}:
      u32s.some(Nt.Prim.u32_add{}, x, y, h, a => b => (Nt.Number.u32{U32.add(U32{a}, U32{b})}, {==}, {==}))
    case Nt.Prim.u32_sub{}:
      u32s.some(Nt.Prim.u32_sub{}, x, y, h, a => b => (Nt.Number.u32{U32.sub(U32{a}, U32{b})}, {==}, {==}))
    case Nt.Prim.u32_mul{}:
      u32s.some(Nt.Prim.u32_mul{}, x, y, h, a => b => (Nt.Number.u32{U32.mul(U32{a}, U32{b})}, {==}, {==}))
    case Nt.Prim.u32_div{}:
      u32s.some(Nt.Prim.u32_div{}, x, y, h, a => b => (Nt.Number.u32{U32.div(U32{a}, U32{b})}, {==}, {==}))
    case Nt.Prim.u32_mod{}:
      u32s.some(Nt.Prim.u32_mod{}, x, y, h, a => b => (Nt.Number.u32{U32.mod(U32{a}, U32{b})}, {==}, {==}))
    case Nt.Prim.u32_and{}:
      u32s.some(Nt.Prim.u32_and{}, x, y, h, a => b => (Nt.Number.u32{U32.and(U32{a}, U32{b})}, {==}, {==}))
    case Nt.Prim.u32_or{}:
      u32s.some(Nt.Prim.u32_or{}, x, y, h, a => b => (Nt.Number.u32{U32.or(U32{a}, U32{b})}, {==}, {==}))
    case Nt.Prim.u32_xor{}:
      u32s.some(Nt.Prim.u32_xor{}, x, y, h, a => b => (Nt.Number.u32{U32.xor(U32{a}, U32{b})}, {==}, {==}))
    case Nt.Prim.u32_not{}:
      u32.use(x, h, x2 => Gives(Nt.Prim.u32_not{}, x2, y), a => (Nt.Number.u32{U32.not(U32{a})}, {==}, {==}))
    case Nt.Prim.u32_inc{}:
      u32.use(x, h, x2 => Gives(Nt.Prim.u32_inc{}, x2, y), a => (Nt.Number.u32{U32.inc(U32{a})}, {==}, {==}))
    case Nt.Prim.u32_shl{}:
      u32.use(x, h, x2 => Gives(Nt.Prim.u32_shl{}, x2, y), a => (Nt.Number.u32{U32.shl(U32{a})}, {==}, {==}))
    case Nt.Prim.u32_shr{}:
      u32.use(x, h, x2 => Gives(Nt.Prim.u32_shr{}, x2, y), a => (Nt.Number.u32{U32.shr(U32{a})}, {==}, {==}))
    case Nt.Prim.u32_shln{}:
      shift.some(Nt.Prim.u32_shln{}, x, y, h, a => b => (Nt.Number.u32{U32.shln(U32{a}, b)}, {==}, {==}))
    case Nt.Prim.u32_shrn{}:
      shift.some(Nt.Prim.u32_shrn{}, x, y, h, a => b => (Nt.Number.u32{U32.shrn(U32{a}, b)}, {==}, {==}))
    case Nt.Prim.u32_to_nat{}:
      u32.use(x, h, x2 => Gives(Nt.Prim.u32_to_nat{}, x2, y), a => (Nt.Number.nat{U32.to_nat(U32{a})}, {==}, {==}))
    case Nt.Prim.u32_from_nat{}:
      nat.use(x, h, x2 => Gives(Nt.Prim.u32_from_nat{}, x2, y), a => (Nt.Number.u32{U32.from_nat(a)}, {==}, {==}))
    case Nt.Prim.u32_byte{}:
      u32.use(x, h, x2 => Gives(Nt.Prim.u32_byte{}, x2, y), a => (Nt.Number.word{8n, Sd.Byte.from_u32(U32{a})}, {==}, {==}))
    case Nt.Prim.byte_u32{}:
      word.use(8n, x, h, x2 => Gives(Nt.Prim.byte_u32{}, x2, y), a => (Nt.Number.u32{Sd.Byte.to_u32(a)}, {==}, {==}))
    case Nt.Prim.word_nat{+n}:
      word.use(n, x, h, x2 => Gives(Nt.Prim.word_nat{n}, x2, y), +a => (Nt.Number.nat{Word.to_nat(n, a)}, number.if(Nat.is_eq(n, n), Nt.Number.nat{Word.to_nat(n, a)}, nat.same(n)), {==}))
    case Nt.Prim.u32_word{}:
      u32.use(x, h, x2 => Gives(Nt.Prim.u32_word{}, x2, y), a => (Nt.Number.word{32n, a}, {==}, {==}))
    case Nt.Prim.word_tail{+n}:
      word.use(1n+n, x, h, x2 => Gives(Nt.Prim.word_tail{n}, x2, y), +a => tail.some(n, a, y))

# Tests
# -----

# the test r of x and y says yes or no
def Says(-r: Nt.Rel, -x: Nt.Number, -y: Nt.Number) -> Data:
  Sigma<&2, &2, Bool, c => {Nt.Rel.run(r, x, y) == Some{c} : Maybe<&2, Bool>}>

def rel.nats(r: Nt.Rel, +a: Nat, +b: Nat, h: R.True(Nt.Rel.is_two(r))) -> Says(r, Nt.Number.nat{a}, Nt.Number.nat{b}):
  match r:
    case Nt.Rel.eq{}:
      (Nat.is_eq(a, b), {==})
    case Nt.Rel.lt{}:
      (Nat.is_lt(a, b), {==})
    case Nt.Rel.bit{}:
      K.ff(Says(Nt.Rel.bit{}, Nt.Number.nat{a}, Nt.Number.nat{b}), h)

def rel.u32s(r: Nt.Rel, +a: U32, +b: U32, h: R.True(Nt.Rel.is_two(r))) -> Says(r, Nt.Number.u32{a}, Nt.Number.u32{b}):
  match r:
    case Nt.Rel.eq{}:
      (U32.is_eq(a, b), {==})
    case Nt.Rel.lt{}:
      (U32.is_lt(a, b), {==})
    case Nt.Rel.bit{}:
      K.ff(Says(Nt.Rel.bit{}, Nt.Number.u32{a}, Nt.Number.u32{b}), h)

def rel.words(r: Nt.Rel, +n: Nat, +w: Word(n), +m: Nat, +v: Word(m), h: R.True(Nt.Rel.is_two(r)), e: R.True(Nat.is_eq(n, m))) -> Says(r, Nt.Number.word{n, w}, Nt.Number.word{m, v}):
  match r:
    case Nt.Rel.eq{}:
      (Nat.is_eq(Word.to_nat(n, w), Word.to_nat(m, v)),
        (%Equal.sym(Bool, Nat.is_eq(n, m), True{}, e) : {Nt.Rel.word(_, Nt.Rel.eq{}, Word.to_nat(n, w), Word.to_nat(m, v)) == Some{Nat.is_eq(Word.to_nat(n, w), Word.to_nat(m, v))} : Maybe<&2, Bool>}; {==}))
    case Nt.Rel.lt{}:
      (Nat.is_lt(Word.to_nat(n, w), Word.to_nat(m, v)),
        (%Equal.sym(Bool, Nat.is_eq(n, m), True{}, e) : {Nt.Rel.word(_, Nt.Rel.lt{}, Word.to_nat(n, w), Word.to_nat(m, v)) == Some{Nat.is_lt(Word.to_nat(n, w), Word.to_nat(m, v))} : Maybe<&2, Bool>}; {==}))
    case Nt.Rel.bit{}:
      K.ff(Says(Nt.Rel.bit{}, Nt.Number.word{n, w}, Nt.Number.word{m, v}), h)

# a test of two numbers takes two of one kind
def rel.some(+r: Nt.Rel, t: Nt.Num, x: Nt.Number, y: Nt.Number, hx: Of(x, t), hy: Of(y, t), h: R.True(Nt.Rel.is_two(r))) -> Says(r, x, y):
  match t:
    case Nt.Num.nat{}:
      nat.use(x, hx, x2 => Says(r, x2, y), +a => nat.use(y, hy, y2 => Says(r, Nt.Number.nat{a}, y2), +b => rel.nats(r, a, b, h)))
    case Nt.Num.u32{}:
      u32.use(x, hx, x2 => Says(r, x2, y), +a => u32.use(y, hy, y2 => Says(r, Nt.Number.u32{U32{a}}, y2), +b => rel.u32s(r, U32{a}, U32{b}, h)))
    case Nt.Num.word{+n}:
      word.use(n, x, hx, x2 => Says(r, x2, y), +w => word.use(n, y, hy, y2 => Says(r, Nt.Number.word{n, w}, y2), +v => rel.words(r, n, w, n, v, h, nat.same(n))))

def bit.of(-n: Nat, -b: Bool, -t: Word(n), y: Nt.Number) -> {Nt.Rel.run(Nt.Rel.bit{}, Nt.Number.word{1n+n, WCon{b, t}}, y) == Some{b} : Maybe<&2, Bool>}:
  match y:
    case Nt.Number.nat{_}:
      {==}
    case Nt.Number.u32{_}:
      {==}
    case Nt.Number.word{_, _}:
      {==}

def bit.con(-n: Nat, w: Word(1n+n), y: Nt.Number) -> Says(Nt.Rel.bit{}, Nt.Number.word{1n+n, w}, y):
  match w:
    case WCon{+b, t}:
      (b, bit.of(n, b, t, y))

# the first bit of a Word that has one
def bit.some(+n: Nat, x: Nt.Number, +y: Nt.Number, hx: Of(x, Nt.Num.word{1n+n})) -> Says(Nt.Rel.bit{}, x, y):
  word.use(1n+n, x, hx, x2 => Says(Nt.Rel.bit{}, x2, y), w => bit.con(n, w, y))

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

def has.num(-v: Fl.Val, m: Maybe<&2, Nt.Number>, +t: Nt.Num, h: R.True(Nt.Number.has(m, t)), f: @+z: Nt.Number -> @+e: {m == Some{z} : Maybe<&2, Nt.Number>} -> {v == Fl.Number.val(z) : Fl.Val}) ->
  Sigma<&2, &2, Nt.Number, z => R.P2({v == Fl.Number.val(z) : Fl.Val}, Of(z, t))>:
  match m:
    case Some{+z}:
      (z, f(z, {==}), h)
    case None{}:
      K.ff(Sigma<&2, &2, Nt.Number, z => R.P2({v == Fl.Number.val(z) : Fl.Val}, Of(z, t))>, h)

# a value that is a number of the kind t is the value of one
def is_num.val(+t: Nt.Num, +v: Fl.Val, h: R.True(Fl.Val.is_num(t, v))) -> Sigma<&2, &2, Nt.Number, z => R.P2({v == Fl.Number.val(z) : Fl.Val}, Of(z, t))>:
  has.num(v, Fl.Val.number(v), t, h, z => e => S.val.is_number(v, z, e))

def or.num(z: Nt.Number) -> {Fl.Number.or(Fl.Val.number(Fl.Number.val(z))) == z : Nt.Number}:
  match z:
    case Nt.Number.nat{_}:
      {==}
    case Nt.Number.u32{_}:
      {==}
    case Nt.Number.word{_, _}:
      {==}

# Flow's operation on the values of two numbers is the one on the numbers
def prim.run(+p: Nt.Prim, a: Nt.Number, +b: Nt.Number) ->
  {Fl.Prim.run(p, Fl.Number.val(a), Fl.Number.val(b)) == Maybe.map(&2, Nt.Number, Fl.Val, z => Fl.Number.val(z), Nt.Prim.run(p, a, b)) : Maybe<&2, Fl.Val>}:
  match a:
    case Nt.Number.nat{+n}:
      Equal.cong(Nt.Number, Maybe<&2, Fl.Val>, y => Maybe.map(&2, Nt.Number, Fl.Val, z => Fl.Number.val(z), Nt.Prim.run(p, Nt.Number.nat{n}, y)), Fl.Number.or(Fl.Val.number(Fl.Number.val(b))), b, or.num(b))
    case Nt.Number.u32{+x}:
      Equal.cong(Nt.Number, Maybe<&2, Fl.Val>, y => Maybe.map(&2, Nt.Number, Fl.Val, z => Fl.Number.val(z), Nt.Prim.run(p, Nt.Number.u32{x}, y)), Fl.Number.or(Fl.Val.number(Fl.Number.val(b))), b, or.num(b))
    case Nt.Number.word{+n, +w}:
      Equal.cong(Nt.Number, Maybe<&2, Fl.Val>, y => Maybe.map(&2, Nt.Number, Fl.Val, z => Fl.Number.val(z), Nt.Prim.run(p, Nt.Number.word{n, w}, y)), Fl.Number.or(Fl.Val.number(Fl.Number.val(b))), b, or.num(b))

# the same, once the numbers give z
def prim.gives(+p: Nt.Prim, +a: Nt.Number, +b: Nt.Number, -z: Nt.Number, h: {Nt.Prim.run(p, a, b) == Some{z} : Maybe<&2, Nt.Number>}) ->
  {Fl.Prim.run(p, Fl.Number.val(a), Fl.Number.val(b)) == Some{Fl.Number.val(z)} : Maybe<&2, Fl.Val>}:
  Equal.trans(Maybe<&2, Fl.Val>, Fl.Prim.run(p, Fl.Number.val(a), Fl.Number.val(b)), Maybe.map(&2, Nt.Number, Fl.Val, x => Fl.Number.val(x), Nt.Prim.run(p, a, b)), Some{Fl.Number.val(z)}, prim.run(p, a, b),
    Equal.cong(Maybe<&2, Nt.Number>, Maybe<&2, Fl.Val>, m => Maybe.map(&2, Nt.Number, Fl.Val, x => Fl.Number.val(x), m), Nt.Prim.run(p, a, b), Some{z}, h))

# Flow's test of the values of two numbers is the one of the numbers
def rel.run(+r: Nt.Rel, a: Nt.Number, +b: Nt.Number) -> {Fl.Rel.run(r, Fl.Number.val(a), Fl.Number.val(b)) == Nt.Rel.run(r, a, b) : Maybe<&2, Bool>}:
  match a:
    case Nt.Number.nat{+n}:
      Equal.cong(Nt.Number, Maybe<&2, Bool>, y => Nt.Rel.run(r, Nt.Number.nat{n}, y), Fl.Number.or(Fl.Val.number(Fl.Number.val(b))), b, or.num(b))
    case Nt.Number.u32{+x}:
      Equal.cong(Nt.Number, Maybe<&2, Bool>, y => Nt.Rel.run(r, Nt.Number.u32{x}, y), Fl.Number.or(Fl.Val.number(Fl.Number.val(b))), b, or.num(b))
    case Nt.Number.word{+n, +w}:
      Equal.cong(Nt.Number, Maybe<&2, Bool>, y => Nt.Rel.run(r, Nt.Number.word{n, w}, y), Fl.Number.or(Fl.Val.number(Fl.Number.val(b))), b, or.num(b))

# The constructor that a number is
# --------------------------------
#
# What Tab.field and Tab.bits say of a number (Dr): the label, and the operations that
# give the fields. 0n and the empty Word have no field.

def nat.zero() -> R.View(D.K.num(Nt.Number.nat{0n}), Nt.Name.zero(), 0n, Cd.Val.nil{}):
  (Cd.Val.lab{Pg.Program.name.unit()}, {==}, {==})

def word.empty() -> R.View(D.K.num(Nt.Number.word{0n, WNil{}}), Pg.Program.name.wnil(), 0n, Cd.Val.nil{}):
  (Cd.Val.lab{Pg.Program.name.unit()}, {==}, {==})

# z is the constructor k, whose one field p gives
def Field(-p: Nt.Prim, -k: List<&2, Word(8n)>, -z: Nt.Number) -> Data:
  Sigma<&2, &2, Nt.Number, y => R.P3({Nt.Prim.run(p, z, z) == Some{y} : Maybe<&2, Nt.Number>}, Of(y, Nt.Prim.num(p)), R.View(D.K.num(z), k, 1n, D.K.one(D.K.num(y))))>

def nat.field(+n: Nat) -> Field(Nt.Prim.nat_pred{}, Nt.Name.succ(), Nt.Number.nat{1n+n}):
  (Nt.Number.nat{n}, {==}, {==}, Cd.Val.tup{Bk.Quan.Q1{}, D.K.nat(n), Cd.Val.lab{Pg.Program.name.unit()}}, {==}, {==})

def u32.field(+w: Word(32n)) -> Field(Nt.Prim.u32_word{}, Nt.Name.u32(), Nt.Number.u32{U32{w}}):
  (Nt.Number.word{32n, w}, {==}, {==}, Cd.Val.tup{Bk.Quan.Q1{}, D.K.word(32n, w), Cd.Val.lab{Pg.Program.name.unit()}}, {==}, {==})

# z is the constructor WCon of its first bit and of the other n bits
def Bits(-n: Nat, -z: Nt.Number) -> Data:
  Sigma<&2, &2, Bool, c => Sigma<&2, &2, Nt.Number, y => R.P4({Nt.Rel.run(Nt.Rel.bit{}, z, z) == Some{c} : Maybe<&2, Bool>},
    {Nt.Prim.run(Nt.Prim.word_tail{n}, z, z) == Some{y} : Maybe<&2, Nt.Number>}, Of(y, Nt.Num.word{n}),
    R.View(D.K.num(z), Pg.Program.name.wcon(), 2n, Cd.Val.con{D.K.bool(c), D.K.one(D.K.num(y))}))>>

def word.bits(+n: Nat, +b: Bool, +w: Word(n)) -> Bits(n, Nt.Number.word{1n+n, WCon{b, w}}):
  (b, Nt.Number.word{n, w}, bit.of(n, b, w, Nt.Number.word{1n+n, WCon{b, w}}), number.if(Nat.is_eq(n, n), Nt.Number.word{n, w}, nat.same(n)), nat.same(n),
    Cd.Val.tup{Bk.Quan.Q1{}, D.K.bool(b), Cd.Val.tup{Bk.Quan.Q1{}, D.K.word(n, w), Cd.Val.lab{Pg.Program.name.unit()}}}, {==}, {==})

# Which one, the kind and a test with 0n say.

def nat.is_zero(z: Nt.Number, h: Of(z, Nt.Num.nat{}), g: {Nt.Rel.run(Nt.Rel.eq{}, z, Nt.Number.nat{0n}) == Some{True{}} : Maybe<&2, Bool>}) -> {z == Nt.Number.nat{0n} : Nt.Number}:
  nat.use(z, h, z2 => @g: {Nt.Rel.run(Nt.Rel.eq{}, z2, Nt.Number.nat{0n}) == Some{True{}} : Maybe<&2, Bool>} -> {z2 == Nt.Number.nat{0n} : Nt.Number},
    +n => g2 => Equal.cong(Nat, Nt.Number, m => Nt.Number.nat{m}, n, 0n, eq.nat(n, 0n, K.some.inj(Bool, Nat.is_eq(n, 0n), True{}, g2))))(g)

def pos.of(n: Nat, g: Has(Nt.Prim.nat_pred{}, Nt.Number.nat{n}), -G: Nt.Number -> Type, f: @+m: Nat -> G(Nt.Number.nat{1n+m})) -> G(Nt.Number.nat{n}):
  match n:
    case 0n:
      K.ft(G(Nt.Number.nat{0n}), K.some.inj(Bool, True{}, False{}, g))
    case 1n+(+m):
      f(m)

# a Nat that a test found not to be 0
def pos.use(z: Nt.Number, h: Of(z, Nt.Num.nat{}), g: Has(Nt.Prim.nat_pred{}, z), -G: Nt.Number -> Type, f: @+m: Nat -> G(Nt.Number.nat{1n+m})) -> G(z):
  nat.use(z, h, z2 => @g: Has(Nt.Prim.nat_pred{}, z2) -> G(z2), n => g2 => pos.of(n, g2, G, f))(g)

# the constructors of the numbers of a kind
def nat.view(z: Nt.Number, h: Of(z, Nt.Num.nat{}), g: Has(Nt.Prim.nat_pred{}, z)) -> Field(Nt.Prim.nat_pred{}, Nt.Name.succ(), z):
  pos.use(z, h, g, z2 => Field(Nt.Prim.nat_pred{}, Nt.Name.succ(), z2), m => nat.field(m))

def u32.view(z: Nt.Number, h: Of(z, Nt.Num.u32{})) -> Field(Nt.Prim.u32_word{}, Nt.Name.u32(), z):
  u32.use(z, h, z2 => Field(Nt.Prim.u32_word{}, Nt.Name.u32(), z2), w => u32.field(w))

def word.view.of(+n: Nat, w: Word(1n+n)) -> Bits(n, Nt.Number.word{1n+n, w}):
  match w:
    case WCon{b, t}:
      word.bits(n, b, t)

def word.view(+n: Nat, z: Nt.Number, h: Of(z, Nt.Num.word{1n+n})) -> Bits(n, z):
  word.use(1n+n, z, h, z2 => Bits(n, z2), w => word.view.of(n, w))

def word.is_empty.of(w: Word(0n)) -> {Nt.Number.word{0n, w} == Nt.Number.word{0n, WNil{}} : Nt.Number}:
  match w:
    case WNil{}:
      {==}

def word.is_empty(z: Nt.Number, h: Of(z, Nt.Num.word{0n})) -> {z == Nt.Number.word{0n, WNil{}} : Nt.Number}:
  word.use(0n, z, h, z2 => {z2 == Nt.Number.word{0n, WNil{}} : Nt.Number}, w => word.is_empty.of(w))
