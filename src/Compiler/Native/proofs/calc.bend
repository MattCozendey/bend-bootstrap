# Native: what an operation takes and gives
# =========================================
#
# An operation that gives a word had operands of its shapes (Op.first, Op.second). So a fact about an
# operation is one about what it gives for them (Op.value): the other words need no proof.

import Base
import ../impl.bend as Nt
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/f32.bend as F32
import ../../../Shared/proofs/split.bend as By

# w when there is a v, else none
def If(-A: Data, v: Maybe<&2, A>, w: Nt.Wd) -> Maybe<&2, Nt.Wd>:
  match v:
    case Some{_}:
      Some{w}
    case None{}:
      v

def as.is(+t: Nt.Arg, +w: Nt.Wd, +v: Nt.Arg.Of(t), +h: {Nt.Wd.as(t, w) == Some{v} : Maybe<&2, Nt.Arg.Of(t)>}) -> {Nt.Arg.wd(t, v, w) == w : Nt.Wd}:
  K.some.inj(Nt.Wd, Nt.Arg.wd(t, v, w), w, %h : {Maybe.map(&2, Nt.Arg.Of(t), Nt.Wd, x => Nt.Arg.wd(t, x, w), _) == If(Nt.Arg.Of(t), _, w) : Maybe<&2, Nt.Wd>}; {\{Nt.Arg.none: _ => {==}; \{Nt.Arg.any: _ => {==}; \{Nt.Arg.nat: \{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}}; \{Nt.Arg.u32: \{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}}; \{Nt.Arg.word: \{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}}; \{Nt.Arg.number: \{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}}; \{Nt.Arg.adr: \{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}}; \{Nt.Arg.num: \{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}}; \{Nt.Arg.lab: \{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}}; \{Nt.Arg.ptr: \{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}}; \{Nt.Arg.arr: \{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}}; \{}}}}}}}}}}}} : @t2: Nt.Arg -> @w2: Nt.Wd -> {Maybe.map(&2, Nt.Arg.Of(t2), Nt.Wd, v3 => Nt.Arg.wd(t2, v3, w2), Nt.Wd.as(t2, w2)) == If(Nt.Arg.Of(t2), Nt.Wd.as(t2, w2), w2) : Maybe<&2, Nt.Wd>}}(t, w))

def bind.at(-A: Data, -B: Data, m: Maybe<&2, A>, -f: A -> Maybe<&2, B>, +b: B, -P: Type, h: {Maybe.bind(&2, A, B, m, f) == Some{b} : Maybe<&2, B>}, k: @+a: A -> @+e: {m == Some{a} : Maybe<&2, A>} -> @+g: {f(a) == Some{b} : Maybe<&2, B>} -> P) -> P:
  match m:
    case Some{+a}:
      k(a)({==})(h)
    case None{}:
      K.none.some(B, P, b, h)

# FACT: P holds for the words x and y for which o gives w, when it does for its operands
def calc(+o: Nt.Op, +x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd, -P: Nt.Wd -> Nt.Wd -> Type, h: {Nt.Op.calc(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>},
  k: @+a: Nt.Arg.Of(Nt.Op.first(o)) -> @+b: Nt.Arg.Of(Nt.Op.second(o)) -> @+e: {Nt.Op.value(o, a, b) == Some{w} : Maybe<&2, Nt.Wd>} -> P(Nt.Arg.wd(Nt.Op.first(o), a, x), Nt.Arg.wd(Nt.Op.second(o), b, y))) -> P(x, y):
  bind.at(Nt.Arg.Of(Nt.Op.first(o)), Nt.Wd, Nt.Wd.as(Nt.Op.first(o), x), a => Maybe.bind(&2, Nt.Arg.Of(Nt.Op.second(o)), Nt.Wd, Nt.Wd.as(Nt.Op.second(o), y), b => Nt.Op.value(o, a, b)), w, P(x, y), h, +a => +ea => +ha =>
    bind.at(Nt.Arg.Of(Nt.Op.second(o)), Nt.Wd, Nt.Wd.as(Nt.Op.second(o), y), b => Nt.Op.value(o, a, b), w, P(x, y), ha, +b => +eb => +e =>
      %as.is(Nt.Op.first(o), x, a, ea) : P(_, y)
      %as.is(Nt.Op.second(o), y, b, eb) : P(Nt.Arg.wd(Nt.Op.first(o), a, x), _)
      k(a)(b)(e)))

# Numbers
# -------

# the same of the numbers that p takes
def prim(+p: Nt.Prim, +x: Nt.Number, +y: Nt.Number, +z: Nt.Number, -P: Type, h: {Nt.Prim.run(p, x, y) == Some{z} : Maybe<&2, Nt.Number>},
  k: @+a: Nt.Arg.Of(Nt.Prim.first(p)) -> @+b: Nt.Arg.Of(Nt.Prim.second(p)) -> @+ea: {Nt.Number.as(Nt.Prim.first(p), x) == Some{a} : Maybe<&2, Nt.Arg.Of(Nt.Prim.first(p))>} -> @+eb: {Nt.Number.as(Nt.Prim.second(p), y) == Some{b} : Maybe<&2, Nt.Arg.Of(Nt.Prim.second(p))>} -> @+e: {Nt.Prim.value(p, a, b) == Some{z} : Maybe<&2, Nt.Number>} -> P) -> P:
  bind.at(Nt.Arg.Of(Nt.Prim.first(p)), Nt.Number, Nt.Number.as(Nt.Prim.first(p), x), a => Maybe.bind(&2, Nt.Arg.Of(Nt.Prim.second(p)), Nt.Number, Nt.Number.as(Nt.Prim.second(p), y), b => Nt.Prim.value(p, a, b)), z, P, h, +a => +ea => +ha =>
    bind.at(Nt.Arg.Of(Nt.Prim.second(p)), Nt.Number, Nt.Number.as(Nt.Prim.second(p), y), b => Nt.Prim.value(p, a, b), z, P, ha, +b => +eb => +e => k(a)(b)(ea)(eb)(e)))

def run(+p: Nt.Prim, +x: Nt.Number, +y: Nt.Number, -P: Maybe<&2, Nt.Number> -> Type, n: P(None{}), k: @+a: Nt.Arg.Of(Nt.Prim.first(p)) -> @+b: Nt.Arg.Of(Nt.Prim.second(p)) -> P(Nt.Prim.value(p, a, b))) -> P(Nt.Prim.run(p, x, y)):
  {\{Some: +a2 => By.maybe(Nt.Arg.Of(Nt.Prim.second(p)), Nt.Number.as(Nt.Prim.second(p), y), m2 => P(Maybe.bind(&2, Nt.Arg.Of(Nt.Prim.second(p)), Nt.Number, m2, b3 => Nt.Prim.value(p, a2, b3))), n, +b2 => k(a2)(b2)); \{None: n; \{}}} : @m3: Maybe<&2, Nt.Arg.Of(Nt.Prim.first(p))> -> P(Maybe.bind(&2, Nt.Arg.Of(Nt.Prim.first(p)), Nt.Number, m3, a3 => Maybe.bind(&2, Nt.Arg.Of(Nt.Prim.second(p)), Nt.Number, Nt.Number.as(Nt.Prim.second(p), y), b4 => Nt.Prim.value(p, a3, b4))))}(Nt.Number.as(Nt.Prim.first(p), x))

# an operation on floats, from the bits of its numbers
def flo(+o: F32.Flo, +x: Nt.Number, -y: Nt.Number) -> {Nt.Prim.run(Nt.Prim.f32{o}, x, y) == Nt.Flo.number(F32.Flo.is_two(o), o, Nt.Number.float(x), Nt.Number.float(y)) : Maybe<&2, Nt.Number>}:
  By.bool(F32.Flo.is_two(o), two => {Maybe.bind(&2, Nt.Arg.Of(Bool.pick(Nt.Arg, two, Nt.Arg.number{}, Nt.Arg.none{})), Nt.Number, Nt.Number.as(Bool.pick(Nt.Arg, two, Nt.Arg.number{}, Nt.Arg.none{}), y), b => Nt.Flo.value(two, o, x, b)) == Nt.Flo.number(two, o, Nt.Number.float(x), Nt.Number.float(y)) : Maybe<&2, Nt.Number>}, {==}, By.maybe(Word(32n), Nt.Number.float(x), x2 => {Nt.Flo.number(False{}, o, x2, None{}) == Nt.Flo.number(False{}, o, x2, Nt.Number.float(y)) : Maybe<&2, Nt.Number>}, {==}, _ => {==}))

def as.number(+t: Nt.Arg, +w: Nt.Wd, +x: Nt.Number, h: {Nt.Wd.number(w) == Some{x} : Maybe<&2, Nt.Number>}) -> {Nt.Wd.as(t, w) == Nt.Number.as(t, x) : Maybe<&2, Nt.Arg.Of(t)>}:
  %as.is(Nt.Arg.number{}, w, x, h) : {Nt.Wd.as(t, _) == Nt.Number.as(t, x) : Maybe<&2, Nt.Arg.Of(t)>}
  {\{Nt.Arg.none: _ => {==}; \{Nt.Arg.any: _ => {==}; \{Nt.Arg.nat: \{Nt.Number.nat: _ => {==}; \{Nt.Number.u32: \{U32: _ => {==}; \{}}; \{Nt.Number.word: _ => _ => {==}; \{}}}}; \{Nt.Arg.u32: \{Nt.Number.nat: _ => {==}; \{Nt.Number.u32: \{U32: _ => {==}; \{}}; \{Nt.Number.word: _ => _ => {==}; \{}}}}; \{Nt.Arg.word: \{Nt.Number.nat: _ => {==}; \{Nt.Number.u32: \{U32: _ => {==}; \{}}; \{Nt.Number.word: _ => _ => {==}; \{}}}}; \{Nt.Arg.number: \{Nt.Number.nat: _ => {==}; \{Nt.Number.u32: \{U32: _ => {==}; \{}}; \{Nt.Number.word: _ => _ => {==}; \{}}}}; \{Nt.Arg.adr: \{Nt.Number.nat: _ => {==}; \{Nt.Number.u32: \{U32: _ => {==}; \{}}; \{Nt.Number.word: _ => _ => {==}; \{}}}}; \{Nt.Arg.num: \{Nt.Number.nat: _ => {==}; \{Nt.Number.u32: \{U32: _ => {==}; \{}}; \{Nt.Number.word: _ => _ => {==}; \{}}}}; \{Nt.Arg.lab: \{Nt.Number.nat: _ => {==}; \{Nt.Number.u32: \{U32: _ => {==}; \{}}; \{Nt.Number.word: _ => _ => {==}; \{}}}}; \{Nt.Arg.ptr: \{Nt.Number.nat: _ => {==}; \{Nt.Number.u32: \{U32: _ => {==}; \{}}; \{Nt.Number.word: _ => _ => {==}; \{}}}}; \{Nt.Arg.arr: \{Nt.Number.nat: _ => {==}; \{Nt.Number.u32: \{U32: _ => {==}; \{}}; \{Nt.Number.word: _ => _ => {==}; \{}}}}; \{}}}}}}}}}}}} : @t2: Nt.Arg -> @x2: Nt.Number -> {Nt.Wd.as(t2, Nt.Number.raw(x2)) == Nt.Number.as(t2, x2) : Maybe<&2, Nt.Arg.Of(t2)>}}(t, x)

# the second number y is the number z of a word, when there is one
def Second(two: Bool, +y: Nt.Number, +z: Maybe<&2, Nt.Number>) -> Data:
  match two:
    case True{}:
      {z == Some{y} : Maybe<&2, Nt.Number>}
    case False{}:
      Unit

# c is a, when a is b and b is c
def to(-A: Data, +a: Maybe<&2, A>, +b: Maybe<&2, A>, +c: Maybe<&2, A>, e: {a == b : Maybe<&2, A>}, f: {b == c : Maybe<&2, A>}) -> {c == a : Maybe<&2, A>}:
  Equal.sym(Maybe<&2, A>, a, c, Equal.trans(Maybe<&2, A>, a, b, c, e, f))

# FACT: an operation on words gives the word of what it gives on their numbers
def prim.calc(+p: Nt.Prim, +w: Nt.Wd, +v: Nt.Wd, +x: Nt.Number, +y: Nt.Number, +z: Nt.Number, hx: {Nt.Wd.number(w) == Some{x} : Maybe<&2, Nt.Number>}, hy: Second(Nt.Prim.is_two(p), y, Nt.Wd.number(v)), h: {Nt.Prim.run(p, x, y) == Some{z} : Maybe<&2, Nt.Number>}) ->
  {Nt.Op.calc(Nt.Op.prim{p}, w, v) == Some{Nt.Number.wd(z)} : Maybe<&2, Nt.Wd>}:
  prim(p, x, y, z, {Nt.Op.calc(Nt.Op.prim{p}, w, v) == Some{Nt.Number.wd(z)} : Maybe<&2, Nt.Wd>}, h, +a => +b => +ea => +eb => +e =>
    %to(Nt.Arg.Of(Nt.Prim.first(p)), Nt.Wd.as(Nt.Prim.first(p), w), Nt.Number.as(Nt.Prim.first(p), x), Some{a}, as.number(Nt.Prim.first(p), w, x, hx), ea) : {Maybe.bind(&2, Nt.Arg.Of(Nt.Prim.first(p)), Nt.Wd, _, c => Maybe.bind(&2, Nt.Arg.Of(Nt.Prim.second(p)), Nt.Wd, Nt.Wd.as(Nt.Prim.second(p), v), d => Nt.Op.value(Nt.Op.prim{p}, c, d))) == Some{Nt.Number.wd(z)} : Maybe<&2, Nt.Wd>}
    %to(Nt.Arg.Of(Nt.Prim.second(p)), Nt.Wd.as(Nt.Prim.second(p), v), Nt.Number.as(Nt.Prim.second(p), y), Some{b}, {\{Nt.Arg.none: _ => {==}; \{Nt.Arg.any: h0 => as.number(Nt.Arg.any{}, v, y, h0); \{Nt.Arg.nat: h0 => as.number(Nt.Arg.nat{}, v, y, h0); \{Nt.Arg.u32: h0 => as.number(Nt.Arg.u32{}, v, y, h0); \{Nt.Arg.word: h0 => as.number(Nt.Arg.word{}, v, y, h0); \{Nt.Arg.number: h0 => as.number(Nt.Arg.number{}, v, y, h0); \{Nt.Arg.adr: h0 => as.number(Nt.Arg.adr{}, v, y, h0); \{Nt.Arg.num: h0 => as.number(Nt.Arg.num{}, v, y, h0); \{Nt.Arg.lab: h0 => as.number(Nt.Arg.lab{}, v, y, h0); \{Nt.Arg.ptr: h0 => as.number(Nt.Arg.ptr{}, v, y, h0); \{Nt.Arg.arr: h0 => as.number(Nt.Arg.arr{}, v, y, h0); \{}}}}}}}}}}}} : @t2: Nt.Arg -> @h2: Second(Nt.Arg.is_word(t2), y, Nt.Wd.number(v)) -> {Nt.Wd.as(t2, v) == Nt.Number.as(t2, y) : Maybe<&2, Nt.Arg.Of(t2)>}}(Nt.Prim.second(p), hy), eb) : {Maybe.bind(&2, Nt.Arg.Of(Nt.Prim.second(p)), Nt.Wd, _, d => Nt.Op.value(Nt.Op.prim{p}, a, d)) == Some{Nt.Number.wd(z)} : Maybe<&2, Nt.Wd>}
    %Equal.sym(Maybe<&2, Nt.Number>, Nt.Prim.value(p, a, b), Some{z}, e) : {Nt.Number.some(_) == Some{Nt.Number.wd(z)} : Maybe<&2, Nt.Wd>}
    {==})

# FACT: an operation with one operand does not read a second one
def alone(+o: Nt.Op, +x: Nt.Wd, -y1: Nt.Wd, -y2: Nt.Wd, h: {Nt.Op.is_two(o) == False{} : Bool}) -> {Nt.Op.run(o, x, y1) == Nt.Op.run(o, x, y2) : Maybe<&2, Nt.Wd>}:
  %{\{Nt.Arg.none: _ => {==}; \{Nt.Arg.any: h0 => K.ft({Nt.Wd.as(Nt.Arg.any{}, y1) == Nt.Wd.as(Nt.Arg.any{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.any{})>}, h0); \{Nt.Arg.nat: h0 => K.ft({Nt.Wd.as(Nt.Arg.nat{}, y1) == Nt.Wd.as(Nt.Arg.nat{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.nat{})>}, h0); \{Nt.Arg.u32: h0 => K.ft({Nt.Wd.as(Nt.Arg.u32{}, y1) == Nt.Wd.as(Nt.Arg.u32{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.u32{})>}, h0); \{Nt.Arg.word: h0 => K.ft({Nt.Wd.as(Nt.Arg.word{}, y1) == Nt.Wd.as(Nt.Arg.word{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.word{})>}, h0); \{Nt.Arg.number: h0 => K.ft({Nt.Wd.as(Nt.Arg.number{}, y1) == Nt.Wd.as(Nt.Arg.number{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.number{})>}, h0); \{Nt.Arg.adr: h0 => K.ft({Nt.Wd.as(Nt.Arg.adr{}, y1) == Nt.Wd.as(Nt.Arg.adr{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.adr{})>}, h0); \{Nt.Arg.num: h0 => K.ft({Nt.Wd.as(Nt.Arg.num{}, y1) == Nt.Wd.as(Nt.Arg.num{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.num{})>}, h0); \{Nt.Arg.lab: h0 => K.ft({Nt.Wd.as(Nt.Arg.lab{}, y1) == Nt.Wd.as(Nt.Arg.lab{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.lab{})>}, h0); \{Nt.Arg.ptr: h0 => K.ft({Nt.Wd.as(Nt.Arg.ptr{}, y1) == Nt.Wd.as(Nt.Arg.ptr{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.ptr{})>}, h0); \{Nt.Arg.arr: h0 => K.ft({Nt.Wd.as(Nt.Arg.arr{}, y1) == Nt.Wd.as(Nt.Arg.arr{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.arr{})>}, h0); \{}}}}}}}}}}}} : @t2: Nt.Arg -> @h2: {Nt.Arg.is_word(t2) == False{} : Bool} -> {Nt.Wd.as(t2, y1) == Nt.Wd.as(t2, y2) : Maybe<&2, Nt.Arg.Of(t2)>}}(Nt.Op.second(o), h) : {Nt.Op.run(o, x, y1) == Maybe.bind(&2, Nt.Wd, Nt.Wd, Maybe.bind(&2, Nt.Arg.Of(Nt.Op.first(o)), Nt.Wd, Nt.Wd.as(Nt.Op.first(o), x), a => Maybe.bind(&2, Nt.Arg.Of(Nt.Op.second(o)), Nt.Wd, _, b => Nt.Op.value(o, a, b))), w => Nt.Wd.fit(w)) : Maybe<&2, Nt.Wd>}
  {==}
