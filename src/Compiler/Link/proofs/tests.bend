# Link: the codes of tests, fields and operations fit
# ===================================================
#
# Each def of Emit that puts some code before ps takes the operands on the stack to a
# word or a test (Ad.Adds). t: the local for a word that is used twice.

import Base
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/fixed.bend as Fx
import ./nums.bend as Nu
import ./adds.bend as Ad
import ./words.bend as Wo

def Is() -> Data:
  Ad.Is()

def Vs() -> Data:
  Ad.Vs()

def Key() -> Data:
  List<&2, Word(8n)>

# what each lemma needs: the local t is there, and the labels have small numbers
def Ok(t: U32, c: Ad.Cx) -> Data:
  K.P2(Ad.Has(t, c), Nu.Small(Ad.Cx.n(c)))

def L(t: U32, c: Ad.Cx) -> Bool:
  Ad.Lim.has(Ad.Cx.l(c), t)

# t is used once; twice; three times; four times
def t1(+t: U32, +c: Ad.Cx, -b: Bool, h: Ok(t, c)) -> {Bool.and(L(t, c), b) == b : Bool}:
  (e, _) = h
  Ad.and(L(t, c), b, b, e, {==})

def t2(+t: U32, +c: Ad.Cx, -b: Bool, +h: Ok(t, c)) -> {Bool.and(L(t, c), Bool.and(L(t, c), b)) == b : Bool}:
  Equal.trans(Bool, Bool.and(L(t, c), Bool.and(L(t, c), b)), Bool.and(L(t, c), b), b, t1(t, c, Bool.and(L(t, c), b), h), t1(t, c, b, h))

def t3(+t: U32, +c: Ad.Cx, -b: Bool, +h: Ok(t, c)) -> {Bool.and(L(t, c), Bool.and(L(t, c), Bool.and(L(t, c), b))) == b : Bool}:
  Equal.trans(Bool, Bool.and(L(t, c), Bool.and(L(t, c), Bool.and(L(t, c), b))), Bool.and(L(t, c), Bool.and(L(t, c), b)), b, t1(t, c, Bool.and(L(t, c), Bool.and(L(t, c), b)), h), t2(t, c, b, h))

def t4(+t: U32, +c: Ad.Cx, -b: Bool, +h: Ok(t, c)) -> {Bool.and(L(t, c), Bool.and(L(t, c), Bool.and(L(t, c), Bool.and(L(t, c), b)))) == b : Bool}:
  Equal.trans(Bool, Bool.and(L(t, c), Bool.and(L(t, c), Bool.and(L(t, c), Bool.and(L(t, c), b)))), Bool.and(L(t, c), Bool.and(L(t, c), b)), b, t2(t, c, Bool.and(L(t, c), Bool.and(L(t, c), b)), h), t2(t, c, b, h))

# the label k is used once
def l1(-t: U32, +k: Key(), +c: Ad.Cx, -b: Bool, h: Ok(t, c)) -> {Bool.and(Fx.small(Nu.Lab(Ad.Cx.n(c), k)), b) == b : Bool}:
  (_, e) = h
  Ad.and(Fx.small(Nu.Lab(Ad.Cx.n(c), k)), b, b, Nu.small(Ad.Cx.n(c), k, e), {==})

# Tests of kinds
# --------------

def kind(-kind: U32, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Ok(t, c)) -> Ad.Adds(Em.Is.kind(kind, ps), ps, Con{True{}, us}, Con{False{}, us}, c):
  ({==}, ({==}, ({==}, (0n, {==}))))
def kinds(-kind: U32, -n: U32, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Ok(t, c)) -> Ad.Adds(Em.Is.kinds(kind, n, ps), ps, Con{True{}, us}, Con{False{}, us}, c):
  ({==}, ({==}, ({==}, (0n, {==}))))
def label(+k: Key(), -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Ok(t, c)) -> Ad.Adds(Em.Is.label(k, ps), ps, Con{True{}, us}, Con{False{}, us}, c):
  ({==}, ({==}, (l1(t, k, c, Ad.Fits(ps, c), h), (0n, {==}))))
def odd(-ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Ok(t, c)) -> Ad.Adds(Em.Is.odd(ps), ps, Con{True{}, us}, Con{False{}, us}, c):
  ({==}, ({==}, ({==}, (0n, {==}))))
def set(-i: U32, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Ok(t, c)) -> Ad.Adds(Em.Is.set(i, ps), ps, Con{True{}, us}, Con{False{}, us}, c):
  ({==}, ({==}, ({==}, (0n, {==}))))
def never(-ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Ok(t, c)) -> Ad.Adds(Em.Is.never(ps), ps, Con{True{}, us}, Con{False{}, us}, c):
  ({==}, ({==}, ({==}, (0n, {==}))))
def packed(-ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Ok(t, c)) -> Ad.Adds(Em.Is.packed(ps), ps, Con{True{}, us}, Con{False{}, us}, c):
  ({==}, ({==}, ({==}, (0n, {==}))))
# whether it is the word w
def word(w: Nt.Wd, -ps: Is(), -us: Vs(), +c: Ad.Cx, h: {Nt.Wd.is_const(w) == True{} : Bool}) -> Ad.Adds(Em.Is.word(w, ps), ps, Con{True{}, us}, Con{False{}, us}, c):
  Ad.then(Em.Is.word(w, ps), Em.Put.eq(ps), ps, Con{True{}, us}, Con{True{}, Con{True{}, us}}, Con{False{}, us}, c, Wo.put(w, Em.Put.eq(ps), Con{True{}, us}, c, h), ({==}, ({==}, ({==}, (0n, {==})))))

# how many fields
def count.if(few: Bool, -n: Nat, -ps: Is(), -us: Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Is.count.if(few, n, ps), ps, Con{True{}, us}, Con{False{}, us}, c):
  match few:
    case True{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))

def count(n: Nat, -ps: Is(), -us: Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Is.count(n, ps), ps, Con{True{}, us}, Con{False{}, us}, c):
  match n:
    case 0n:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case 1n++p:
      count.if(Nat.is_lt(p, 15n), 1n+p, ps, us, c)

# Special constructors
# --------------------

def ctor(s: Nt.Special, +k: Key(), -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Ok(t, c)) -> Ad.Adds(Em.Is.ctor(s, k, t, ps), ps, Con{True{}, us}, Con{False{}, us}, c):
  match s:
    case Nt.Special.zero{}:
      ({==}, (t2(t, c, Ad.Seen(ps, c), h), (l1(t, k, c, Ad.Fits(ps, c), h), (0n, {==}))))
    case Nt.Special.succ{}:
      ({==}, (t2(t, c, Ad.Seen(ps, c), h), (l1(t, k, c, Ad.Fits(ps, c), h), (0n, {==}))))
    case Nt.Special.wnil{}:
      ({==}, (t2(t, c, Ad.Seen(ps, c), h), (l1(t, k, c, Ad.Fits(ps, c), h), (0n, {==}))))
    case Nt.Special.wcon{}:
      ({==}, (t2(t, c, Ad.Seen(ps, c), h), (l1(t, k, c, Ad.Fits(ps, c), h), (0n, {==}))))
    case Nt.Special.u32{}:
      ({==}, (t2(t, c, Ad.Seen(ps, c), h), (l1(t, k, c, Ad.Fits(ps, c), h), (0n, {==}))))
    case Nt.Special.none{}:
      label(k, ps, us, t, c, h)
def fields.if(same: Bool, +n: Nat, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Ok(t, c)) -> Ad.Adds(Em.Is.fields.if(same, n, t, ps), ps, Con{True{}, us}, Con{False{}, us}, c):
  match same:
    case True{}:
      Ad.then(Em.Is.fields.if(True{}, n, t, ps), Em.Is.count(n, Em.Put.either(ps)), ps, Con{True{}, us}, Con{True{}, Con{False{}, us}}, Con{False{}, us}, c, ({==}, (t2(t, c, Ad.Seen(Em.Is.count(n, Em.Put.either(ps)), c), h), ({==}, (0n, {==})))), Ad.then(Em.Is.count(n, Em.Put.either(ps)), Em.Put.either(ps), ps, Con{True{}, Con{False{}, us}}, Con{False{}, Con{False{}, us}}, Con{False{}, us}, c, count(n, Em.Put.either(ps), Con{False{}, us}, c), ({==}, ({==}, ({==}, (0n, {==}))))))
    case False{}:
      Ad.then(Em.Is.fields.if(False{}, n, t, ps), Em.Is.count(n, Em.Put.both(ps)), ps, Con{True{}, us}, Con{True{}, Con{False{}, us}}, Con{False{}, us}, c, ({==}, (t2(t, c, Ad.Seen(Em.Is.count(n, Em.Put.both(ps)), c), h), ({==}, (0n, {==})))), Ad.then(Em.Is.count(n, Em.Put.both(ps)), Em.Put.both(ps), ps, Con{True{}, Con{False{}, us}}, Con{False{}, Con{False{}, us}}, Con{False{}, us}, c, count(n, Em.Put.both(ps), Con{False{}, us}, c), ({==}, ({==}, ({==}, (0n, {==}))))))
def fields(s: Nt.Special, +n: Nat, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Ok(t, c)) -> Ad.Adds(Em.Is.fields(s, n, t, ps), ps, Con{True{}, us}, Con{False{}, us}, c):
  match s:
    case Nt.Special.none{}:
      count(n, ps, us, c)
    case Nt.Special.zero{}:
      fields.if(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), n), n, ps, us, t, c, h)
    case Nt.Special.succ{}:
      fields.if(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), n), n, ps, us, t, c, h)
    case Nt.Special.wnil{}:
      fields.if(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), n), n, ps, us, t, c, h)
    case Nt.Special.wcon{}:
      fields.if(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), n), n, ps, us, t, c, h)
    case Nt.Special.u32{}:
      fields.if(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), n), n, ps, us, t, c, h)
# a cell of the constructor k with n fields
def cell.if(few: Bool, -n: Nat, -k: Key(), -ps: Is(), -us: Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Is.cell.if(few, n, k, ps), ps, Con{True{}, us}, Con{False{}, us}, c):
  match few:
    case True{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case False{}:
      ({==}, ({==}, ({==}, (0n, {==}))))

def cell(n: Nat, -k: Key(), -ps: Is(), -us: Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Is.cell(n, k, ps), ps, Con{True{}, us}, Con{False{}, us}, c):
  match n:
    case 0n:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case 1n++p:
      cell.if(Nat.is_lt(p, 15n), 1n+p, k, ps, us, c)

def exact.if(same: Bool, s: Nt.Special, +k: Key(), +n: Nat, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Ok(t, c)) -> Ad.Adds(Em.Is.exact.if(same, s, k, n, t, ps), ps, Con{True{}, us}, Con{False{}, us}, c):
  match same:
    case True{}:
      Ad.then(Em.Is.exact.if(True{}, s, k, n, t, ps), Em.Put.get(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(n, k, Em.Put.either(Em.Put.both(ps)))))), ps, Con{True{}, us}, Con{False{}, us}, Con{False{}, us}, c, ctor(s, k, Em.Put.get(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(n, k, Em.Put.either(Em.Put.both(ps)))))), us, t, c, h), Ad.then(Em.Put.get(t, Em.Is.packed(Em.Put.get(t, Em.Is.cell(n, k, Em.Put.either(Em.Put.both(ps)))))), Em.Is.cell(n, k, Em.Put.either(Em.Put.both(ps))), ps, Con{False{}, us}, Con{True{}, Con{False{}, Con{False{}, us}}}, Con{False{}, us}, c, ({==}, (t2(t, c, Ad.Seen(Em.Is.cell(n, k, Em.Put.either(Em.Put.both(ps))), c), h), ({==}, (0n, {==})))), Ad.then(Em.Is.cell(n, k, Em.Put.either(Em.Put.both(ps))), Em.Put.either(Em.Put.both(ps)), ps, Con{True{}, Con{False{}, Con{False{}, us}}}, Con{False{}, Con{False{}, Con{False{}, us}}}, Con{False{}, us}, c, cell(n, k, Em.Put.either(Em.Put.both(ps)), Con{False{}, Con{False{}, us}}, c), ({==}, ({==}, ({==}, (0n, {==})))))))
    case False{}:
      cell(n, k, ps, us, c)
def exact(s: Nt.Special, +k: Key(), +n: Nat, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Ok(t, c)) -> Ad.Adds(Em.Is.exact(s, k, n, t, ps), ps, Con{True{}, us}, Con{False{}, us}, c):
  match s:
    case Nt.Special.none{}:
      cell(n, k, ps, us, c)
    case Nt.Special.zero{}:
      exact.if(Nat.is_eq(Em.Special.count(Nt.Special.zero{}), n), Nt.Special.zero{}, k, n, ps, us, t, c, h)
    case Nt.Special.succ{}:
      exact.if(Nat.is_eq(Em.Special.count(Nt.Special.succ{}), n), Nt.Special.succ{}, k, n, ps, us, t, c, h)
    case Nt.Special.wnil{}:
      exact.if(Nat.is_eq(Em.Special.count(Nt.Special.wnil{}), n), Nt.Special.wnil{}, k, n, ps, us, t, c, h)
    case Nt.Special.wcon{}:
      exact.if(Nat.is_eq(Em.Special.count(Nt.Special.wcon{}), n), Nt.Special.wcon{}, k, n, ps, us, t, c, h)
    case Nt.Special.u32{}:
      exact.if(Nat.is_eq(Em.Special.count(Nt.Special.u32{}), n), Nt.Special.u32{}, k, n, ps, us, t, c, h)
# the field i of a number or a Word
def special(s: Nt.Special, i: Nat, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Ok(t, c)) -> Ad.Adds(Em.Special.field(s, i, t, ps), ps, us, Con{True{}, us}, c):
  match s i:
    case Nt.Special.succ{} _:
      ({==}, (t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Special.wcon{} 0n:
      ({==}, (t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Special.wcon{} 1n+_:
      ({==}, (t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Special.zero{} _:
      ({==}, (t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Special.wnil{} _:
      ({==}, (t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Special.u32{} _:
      ({==}, (t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Special.none{} _:
      ({==}, (t1(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
def loads(-i: Nat, -ps: Is(), -us: Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Put.load(i, ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  ({==}, ({==}, ({==}, (0n, {==}))))

# the field i of a constructor with a cell or without one
def field.of(+s: Nt.Special, +i: Nat, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Ok(t, c)) ->
  Ad.Adds(Em.Put.tee(t, Em.Is.packed(Em.Put.if(Em.Special.field(s, i, t, Nil{}), Em.Put.get(t, Em.Put.load(i, Nil{})), ps))), ps, Con{True{}, us}, Con{True{}, us}, c):
  +a = Em.Special.field(s, i, t, Nil{})
  +b = Em.Put.get(t, Em.Put.load(i, Nil{}))
  Ad.then(Em.Put.tee(t, Em.Is.packed(Em.Put.if(a, b, ps))), Em.Put.if(a, b, ps), ps, Con{True{}, us}, Con{False{}, us}, Con{True{}, us}, c, ({==}, (t1(t, c, Ad.Seen(Em.Put.if(a, b, ps), c), h), ({==}, (0n, {==})))),
    Ad.if(a, b, ps, us, c, 0n, 0n, Ad.whole.of(a, c, special(s, i, Nil{}, Nil{}, t, c, h)), Ad.whole.of(b, c, ({==}, (t1(t, c, True{}, h), ({==}, (0n, {==})))))))

def field(s: Nt.Special, +i: Nat, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Ok(t, c)) -> Ad.Adds(Em.Field.put(s, i, t, ps), ps, Con{True{}, us}, Con{True{}, us}, c):
  match s:
    case Nt.Special.none{}:
      loads(i, ps, us, c)
    case Nt.Special.zero{}:
      field.of(Nt.Special.zero{}, i, ps, us, t, c, h)
    case Nt.Special.succ{}:
      field.of(Nt.Special.succ{}, i, ps, us, t, c, h)
    case Nt.Special.wnil{}:
      field.of(Nt.Special.wnil{}, i, ps, us, t, c, h)
    case Nt.Special.wcon{}:
      field.of(Nt.Special.wcon{}, i, ps, us, t, c, h)
    case Nt.Special.u32{}:
      field.of(Nt.Special.u32{}, i, ps, us, t, c, h)
# Tests
# -----

# the width of what Test.mid leaves
def Test.wide(o: Nt.Test) -> Bool:
  match o:
    case Nt.Test.bits{}:
      False{}
    case _:
      True{}

# the operands after the code of the second word, when there is one
def Two(two: Bool, v: Bool, us: Vs()) -> Vs():
  match two:
    case True{}:
      Con{True{}, Con{v, us}}
    case False{}:
      Con{v, us}

def test.mid(o: Nt.Test, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Ok(t, c)) -> Ad.Adds(Em.Test.mid(o, t, ps), ps, Con{True{}, us}, Con{Test.wide(o), us}, c):
  match o:
    case Nt.Test.eq{}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.lt{}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.is_ctor{}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.ctor{_}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.count{_, _}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.exact{_, _}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.is_pair{}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.pair{_}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.live{}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.fun{}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.exp{}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.is_lab{}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.lab{_}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.same{}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.rfl{}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.nil{}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.con{}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.none{}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.small{}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.bits{}:
      ({==}, (t2(t, c, Ad.Seen(ps, c), h), ({==}, (0n, {==}))))
    case Nt.Test.num{_}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.rel{_}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.ptr{}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.data{}:
      Ad.none(ps, Con{True{}, us}, c)
    case Nt.Test.fwd{}:
      Ad.none(ps, Con{True{}, us}, c)

def rel(r: Nt.Rel, -ps: Is(), -us: Vs(), -c: Ad.Cx) -> Ad.Adds(Em.Rel.fin(r, ps), ps, Two(Nt.Rel.is_two(r), True{}, us), Con{False{}, us}, c):
  match r:
    case Nt.Rel.eq{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Rel.lt{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Rel.bit{}:
      ({==}, ({==}, ({==}, (0n, {==}))))

def test.fin(o: Nt.Test, -ps: Is(), -us: Vs(), +t: U32, +c: Ad.Cx, +h: Ok(t, c)) -> Ad.Adds(Em.Test.fin(o, t, ps), ps, Two(Em.Test.is_two(o), Test.wide(o), us), Con{False{}, us}, c):
  match o:
    case Nt.Test.eq{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.lt{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.is_ctor{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.ctor{+k}:
      ctor(Nt.Special.of(k), k, ps, us, t, c, h)
    case Nt.Test.count{+k, +n}:
      fields(Nt.Special.of(k), n, ps, us, t, c, h)
    case Nt.Test.exact{+k, +n}:
      exact(Nt.Special.of(k), k, n, ps, us, t, c, h)
    case Nt.Test.is_pair{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.pair{+q}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.live{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.fun{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.exp{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.is_lab{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.lab{+k}:
      word(Nt.Wd.lab{k}, ps, us, c, {==})
    case Nt.Test.same{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.rfl{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.nil{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.con{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.none{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.small{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.bits{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.num{+t}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.rel{+r}:
      rel(r, ps, us, c)
    case Nt.Test.ptr{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.data{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
    case Nt.Test.fwd{}:
      ({==}, ({==}, ({==}, (0n, {==}))))
