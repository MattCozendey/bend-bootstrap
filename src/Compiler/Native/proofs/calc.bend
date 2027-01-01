# Native: what an operation takes and gives
# =========================================
#
# An operation that gives a word had operands of its shapes (Op.first, Op.second). So a fact about an
# operation is one about what it gives for them (Op.value): the other words need no proof.

import Base
import ../impl.bend as Nt
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/f32.bend as F32

# w when there is a v, else none
def If(-A: Data, v: Maybe<&2, A>, w: Nt.Wd) -> Maybe<&2, Nt.Wd>:
  match v:
    case Some{_}:
      Some{w}
    case None{}:
      None{}

# a word that is a t is the word of that t
def as.wd(t: Nt.Arg, w: Nt.Wd) -> {Maybe.map(&2, Nt.Arg.Of(t), Nt.Wd, v => Nt.Arg.wd(t, v, w), Nt.Wd.as(t, w)) == If(Nt.Arg.Of(t), Nt.Wd.as(t, w), w) : Maybe<&2, Nt.Wd>}:
  match t w:
    case Nt.Arg.none{} _: {==}
    case Nt.Arg.any{} _: {==}
    case Nt.Arg.nat{} Nt.Wd.ptr{_, _, _, _}: {==}
    case Nt.Arg.nat{} Nt.Wd.ctor{_}: {==}
    case Nt.Arg.nat{} Nt.Wd.odd{_}: {==}
    case Nt.Arg.nat{} Nt.Wd.lab{_}: {==}
    case Nt.Arg.nat{} Nt.Wd.rfl{}: {==}
    case Nt.Arg.nat{} Nt.Wd.opq{}: {==}
    case Nt.Arg.nat{} Nt.Wd.nil{}: {==}
    case Nt.Arg.nat{} Nt.Wd.nat{_}: {==}
    case Nt.Arg.nat{} Nt.Wd.word{_, _}: {==}
    case Nt.Arg.nat{} Nt.Wd.u32{_}: {==}
    case Nt.Arg.nat{} Nt.Wd.fun{_}: {==}
    case Nt.Arg.nat{} Nt.Wd.exp{_}: {==}
    case Nt.Arg.nat{} Nt.Wd.none{}: {==}
    case Nt.Arg.nat{} Nt.Wd.hdr{_, _}: {==}
    case Nt.Arg.nat{} Nt.Wd.fwd{_}: {==}
    case Nt.Arg.nat{} Nt.Wd.adr{_}: {==}
    case Nt.Arg.nat{} Nt.Wd.num{_}: {==}
    case Nt.Arg.nat{} Nt.Wd.arr{_, _, _, _}: {==}
    case Nt.Arg.nat{} Nt.Wd.flat{_, _}: {==}
    case Nt.Arg.nat{} Nt.Wd.slot{_, _}: {==}
    case Nt.Arg.nat{} Nt.Wd.raw{_}: {==}
    case Nt.Arg.u32{} Nt.Wd.ptr{_, _, _, _}: {==}
    case Nt.Arg.u32{} Nt.Wd.ctor{_}: {==}
    case Nt.Arg.u32{} Nt.Wd.odd{_}: {==}
    case Nt.Arg.u32{} Nt.Wd.lab{_}: {==}
    case Nt.Arg.u32{} Nt.Wd.rfl{}: {==}
    case Nt.Arg.u32{} Nt.Wd.opq{}: {==}
    case Nt.Arg.u32{} Nt.Wd.nil{}: {==}
    case Nt.Arg.u32{} Nt.Wd.nat{_}: {==}
    case Nt.Arg.u32{} Nt.Wd.word{_, _}: {==}
    case Nt.Arg.u32{} Nt.Wd.u32{_}: {==}
    case Nt.Arg.u32{} Nt.Wd.fun{_}: {==}
    case Nt.Arg.u32{} Nt.Wd.exp{_}: {==}
    case Nt.Arg.u32{} Nt.Wd.none{}: {==}
    case Nt.Arg.u32{} Nt.Wd.hdr{_, _}: {==}
    case Nt.Arg.u32{} Nt.Wd.fwd{_}: {==}
    case Nt.Arg.u32{} Nt.Wd.adr{_}: {==}
    case Nt.Arg.u32{} Nt.Wd.num{_}: {==}
    case Nt.Arg.u32{} Nt.Wd.arr{_, _, _, _}: {==}
    case Nt.Arg.u32{} Nt.Wd.flat{_, _}: {==}
    case Nt.Arg.u32{} Nt.Wd.slot{_, _}: {==}
    case Nt.Arg.u32{} Nt.Wd.raw{_}: {==}
    case Nt.Arg.word{} Nt.Wd.ptr{_, _, _, _}: {==}
    case Nt.Arg.word{} Nt.Wd.ctor{_}: {==}
    case Nt.Arg.word{} Nt.Wd.odd{_}: {==}
    case Nt.Arg.word{} Nt.Wd.lab{_}: {==}
    case Nt.Arg.word{} Nt.Wd.rfl{}: {==}
    case Nt.Arg.word{} Nt.Wd.opq{}: {==}
    case Nt.Arg.word{} Nt.Wd.nil{}: {==}
    case Nt.Arg.word{} Nt.Wd.nat{_}: {==}
    case Nt.Arg.word{} Nt.Wd.word{_, _}: {==}
    case Nt.Arg.word{} Nt.Wd.u32{_}: {==}
    case Nt.Arg.word{} Nt.Wd.fun{_}: {==}
    case Nt.Arg.word{} Nt.Wd.exp{_}: {==}
    case Nt.Arg.word{} Nt.Wd.none{}: {==}
    case Nt.Arg.word{} Nt.Wd.hdr{_, _}: {==}
    case Nt.Arg.word{} Nt.Wd.fwd{_}: {==}
    case Nt.Arg.word{} Nt.Wd.adr{_}: {==}
    case Nt.Arg.word{} Nt.Wd.num{_}: {==}
    case Nt.Arg.word{} Nt.Wd.arr{_, _, _, _}: {==}
    case Nt.Arg.word{} Nt.Wd.flat{_, _}: {==}
    case Nt.Arg.word{} Nt.Wd.slot{_, _}: {==}
    case Nt.Arg.word{} Nt.Wd.raw{_}: {==}
    case Nt.Arg.number{} Nt.Wd.ptr{_, _, _, _}: {==}
    case Nt.Arg.number{} Nt.Wd.ctor{_}: {==}
    case Nt.Arg.number{} Nt.Wd.odd{_}: {==}
    case Nt.Arg.number{} Nt.Wd.lab{_}: {==}
    case Nt.Arg.number{} Nt.Wd.rfl{}: {==}
    case Nt.Arg.number{} Nt.Wd.opq{}: {==}
    case Nt.Arg.number{} Nt.Wd.nil{}: {==}
    case Nt.Arg.number{} Nt.Wd.nat{_}: {==}
    case Nt.Arg.number{} Nt.Wd.word{_, _}: {==}
    case Nt.Arg.number{} Nt.Wd.u32{_}: {==}
    case Nt.Arg.number{} Nt.Wd.fun{_}: {==}
    case Nt.Arg.number{} Nt.Wd.exp{_}: {==}
    case Nt.Arg.number{} Nt.Wd.none{}: {==}
    case Nt.Arg.number{} Nt.Wd.hdr{_, _}: {==}
    case Nt.Arg.number{} Nt.Wd.fwd{_}: {==}
    case Nt.Arg.number{} Nt.Wd.adr{_}: {==}
    case Nt.Arg.number{} Nt.Wd.num{_}: {==}
    case Nt.Arg.number{} Nt.Wd.arr{_, _, _, _}: {==}
    case Nt.Arg.number{} Nt.Wd.flat{_, _}: {==}
    case Nt.Arg.number{} Nt.Wd.slot{_, _}: {==}
    case Nt.Arg.number{} Nt.Wd.raw{_}: {==}
    case Nt.Arg.adr{} Nt.Wd.ptr{_, _, _, _}: {==}
    case Nt.Arg.adr{} Nt.Wd.ctor{_}: {==}
    case Nt.Arg.adr{} Nt.Wd.odd{_}: {==}
    case Nt.Arg.adr{} Nt.Wd.lab{_}: {==}
    case Nt.Arg.adr{} Nt.Wd.rfl{}: {==}
    case Nt.Arg.adr{} Nt.Wd.opq{}: {==}
    case Nt.Arg.adr{} Nt.Wd.nil{}: {==}
    case Nt.Arg.adr{} Nt.Wd.nat{_}: {==}
    case Nt.Arg.adr{} Nt.Wd.word{_, _}: {==}
    case Nt.Arg.adr{} Nt.Wd.u32{_}: {==}
    case Nt.Arg.adr{} Nt.Wd.fun{_}: {==}
    case Nt.Arg.adr{} Nt.Wd.exp{_}: {==}
    case Nt.Arg.adr{} Nt.Wd.none{}: {==}
    case Nt.Arg.adr{} Nt.Wd.hdr{_, _}: {==}
    case Nt.Arg.adr{} Nt.Wd.fwd{_}: {==}
    case Nt.Arg.adr{} Nt.Wd.adr{_}: {==}
    case Nt.Arg.adr{} Nt.Wd.num{_}: {==}
    case Nt.Arg.adr{} Nt.Wd.arr{_, _, _, _}: {==}
    case Nt.Arg.adr{} Nt.Wd.flat{_, _}: {==}
    case Nt.Arg.adr{} Nt.Wd.slot{_, _}: {==}
    case Nt.Arg.adr{} Nt.Wd.raw{_}: {==}
    case Nt.Arg.num{} Nt.Wd.ptr{_, _, _, _}: {==}
    case Nt.Arg.num{} Nt.Wd.ctor{_}: {==}
    case Nt.Arg.num{} Nt.Wd.odd{_}: {==}
    case Nt.Arg.num{} Nt.Wd.lab{_}: {==}
    case Nt.Arg.num{} Nt.Wd.rfl{}: {==}
    case Nt.Arg.num{} Nt.Wd.opq{}: {==}
    case Nt.Arg.num{} Nt.Wd.nil{}: {==}
    case Nt.Arg.num{} Nt.Wd.nat{_}: {==}
    case Nt.Arg.num{} Nt.Wd.word{_, _}: {==}
    case Nt.Arg.num{} Nt.Wd.u32{_}: {==}
    case Nt.Arg.num{} Nt.Wd.fun{_}: {==}
    case Nt.Arg.num{} Nt.Wd.exp{_}: {==}
    case Nt.Arg.num{} Nt.Wd.none{}: {==}
    case Nt.Arg.num{} Nt.Wd.hdr{_, _}: {==}
    case Nt.Arg.num{} Nt.Wd.fwd{_}: {==}
    case Nt.Arg.num{} Nt.Wd.adr{_}: {==}
    case Nt.Arg.num{} Nt.Wd.num{_}: {==}
    case Nt.Arg.num{} Nt.Wd.arr{_, _, _, _}: {==}
    case Nt.Arg.num{} Nt.Wd.flat{_, _}: {==}
    case Nt.Arg.num{} Nt.Wd.slot{_, _}: {==}
    case Nt.Arg.num{} Nt.Wd.raw{_}: {==}
    case Nt.Arg.lab{} Nt.Wd.ptr{_, _, _, _}: {==}
    case Nt.Arg.lab{} Nt.Wd.ctor{_}: {==}
    case Nt.Arg.lab{} Nt.Wd.odd{_}: {==}
    case Nt.Arg.lab{} Nt.Wd.lab{_}: {==}
    case Nt.Arg.lab{} Nt.Wd.rfl{}: {==}
    case Nt.Arg.lab{} Nt.Wd.opq{}: {==}
    case Nt.Arg.lab{} Nt.Wd.nil{}: {==}
    case Nt.Arg.lab{} Nt.Wd.nat{_}: {==}
    case Nt.Arg.lab{} Nt.Wd.word{_, _}: {==}
    case Nt.Arg.lab{} Nt.Wd.u32{_}: {==}
    case Nt.Arg.lab{} Nt.Wd.fun{_}: {==}
    case Nt.Arg.lab{} Nt.Wd.exp{_}: {==}
    case Nt.Arg.lab{} Nt.Wd.none{}: {==}
    case Nt.Arg.lab{} Nt.Wd.hdr{_, _}: {==}
    case Nt.Arg.lab{} Nt.Wd.fwd{_}: {==}
    case Nt.Arg.lab{} Nt.Wd.adr{_}: {==}
    case Nt.Arg.lab{} Nt.Wd.num{_}: {==}
    case Nt.Arg.lab{} Nt.Wd.arr{_, _, _, _}: {==}
    case Nt.Arg.lab{} Nt.Wd.flat{_, _}: {==}
    case Nt.Arg.lab{} Nt.Wd.slot{_, _}: {==}
    case Nt.Arg.lab{} Nt.Wd.raw{_}: {==}
    case Nt.Arg.ptr{} Nt.Wd.ptr{_, _, _, _}: {==}
    case Nt.Arg.ptr{} Nt.Wd.ctor{_}: {==}
    case Nt.Arg.ptr{} Nt.Wd.odd{_}: {==}
    case Nt.Arg.ptr{} Nt.Wd.lab{_}: {==}
    case Nt.Arg.ptr{} Nt.Wd.rfl{}: {==}
    case Nt.Arg.ptr{} Nt.Wd.opq{}: {==}
    case Nt.Arg.ptr{} Nt.Wd.nil{}: {==}
    case Nt.Arg.ptr{} Nt.Wd.nat{_}: {==}
    case Nt.Arg.ptr{} Nt.Wd.word{_, _}: {==}
    case Nt.Arg.ptr{} Nt.Wd.u32{_}: {==}
    case Nt.Arg.ptr{} Nt.Wd.fun{_}: {==}
    case Nt.Arg.ptr{} Nt.Wd.exp{_}: {==}
    case Nt.Arg.ptr{} Nt.Wd.none{}: {==}
    case Nt.Arg.ptr{} Nt.Wd.hdr{_, _}: {==}
    case Nt.Arg.ptr{} Nt.Wd.fwd{_}: {==}
    case Nt.Arg.ptr{} Nt.Wd.adr{_}: {==}
    case Nt.Arg.ptr{} Nt.Wd.num{_}: {==}
    case Nt.Arg.ptr{} Nt.Wd.arr{_, _, _, _}: {==}
    case Nt.Arg.ptr{} Nt.Wd.flat{_, _}: {==}
    case Nt.Arg.ptr{} Nt.Wd.slot{_, _}: {==}
    case Nt.Arg.ptr{} Nt.Wd.raw{_}: {==}
    case Nt.Arg.arr{} Nt.Wd.ptr{_, _, _, _}: {==}
    case Nt.Arg.arr{} Nt.Wd.ctor{_}: {==}
    case Nt.Arg.arr{} Nt.Wd.odd{_}: {==}
    case Nt.Arg.arr{} Nt.Wd.lab{_}: {==}
    case Nt.Arg.arr{} Nt.Wd.rfl{}: {==}
    case Nt.Arg.arr{} Nt.Wd.opq{}: {==}
    case Nt.Arg.arr{} Nt.Wd.nil{}: {==}
    case Nt.Arg.arr{} Nt.Wd.nat{_}: {==}
    case Nt.Arg.arr{} Nt.Wd.word{_, _}: {==}
    case Nt.Arg.arr{} Nt.Wd.u32{_}: {==}
    case Nt.Arg.arr{} Nt.Wd.fun{_}: {==}
    case Nt.Arg.arr{} Nt.Wd.exp{_}: {==}
    case Nt.Arg.arr{} Nt.Wd.none{}: {==}
    case Nt.Arg.arr{} Nt.Wd.hdr{_, _}: {==}
    case Nt.Arg.arr{} Nt.Wd.fwd{_}: {==}
    case Nt.Arg.arr{} Nt.Wd.adr{_}: {==}
    case Nt.Arg.arr{} Nt.Wd.num{_}: {==}
    case Nt.Arg.arr{} Nt.Wd.arr{_, _, _, _}: {==}
    case Nt.Arg.arr{} Nt.Wd.flat{_, _}: {==}
    case Nt.Arg.arr{} Nt.Wd.slot{_, _}: {==}
    case Nt.Arg.arr{} Nt.Wd.raw{_}: {==}

def as.is(+t: Nt.Arg, +w: Nt.Wd, +v: Nt.Arg.Of(t), +h: {Nt.Wd.as(t, w) == Some{v} : Maybe<&2, Nt.Arg.Of(t)>}) -> {Nt.Arg.wd(t, v, w) == w : Nt.Wd}:
  K.some.inj(Nt.Wd, Nt.Arg.wd(t, v, w), w, %h : {Maybe.map(&2, Nt.Arg.Of(t), Nt.Wd, x => Nt.Arg.wd(t, x, w), _) == If(Nt.Arg.Of(t), _, w) : Maybe<&2, Nt.Wd>}; as.wd(t, w))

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

# P holds for what p gives, when it does for what it gives for its operands
def run.in(-B: Data, m: Maybe<&2, B>, -f: B -> Maybe<&2, Nt.Number>, -P: Maybe<&2, Nt.Number> -> Type, n: P(None{}), k: @+b: B -> P(f(b))) -> P(Maybe.bind(&2, B, Nt.Number, m, f)):
  match m:
    case Some{+b}: k(b)
    case None{}: n

def run.at(-A: Data, -B: Data, m: Maybe<&2, A>, u: Maybe<&2, B>, -f: A -> B -> Maybe<&2, Nt.Number>, -P: Maybe<&2, Nt.Number> -> Type, n: P(None{}), k: @+a: A -> @+b: B -> P(f(a)(b))) ->
  P(Maybe.bind(&2, A, Nt.Number, m, a => Maybe.bind(&2, B, Nt.Number, u, b => f(a)(b)))):
  match m:
    case Some{+a}: run.in(B, u, b => f(a)(b), P, n, +b => k(a)(b))
    case None{}: n

def run(+p: Nt.Prim, +x: Nt.Number, +y: Nt.Number, -P: Maybe<&2, Nt.Number> -> Type, n: P(None{}), k: @+a: Nt.Arg.Of(Nt.Prim.first(p)) -> @+b: Nt.Arg.Of(Nt.Prim.second(p)) -> P(Nt.Prim.value(p, a, b))) -> P(Nt.Prim.run(p, x, y)):
  run.at(Nt.Arg.Of(Nt.Prim.first(p)), Nt.Arg.Of(Nt.Prim.second(p)), Nt.Number.as(Nt.Prim.first(p), x), Nt.Number.as(Nt.Prim.second(p), y), a => b => Nt.Prim.value(p, a, b), P, n, k)

def flo.one(-o: F32.Flo, x: Maybe<&2, Word(32n)>, -y: Maybe<&2, Word(32n)>, -z: Maybe<&2, Word(32n)>) -> {Nt.Flo.number(False{}, o, x, y) == Nt.Flo.number(False{}, o, x, z) : Maybe<&2, Nt.Number>}:
  match x:
    case Some{_}: {==}
    case None{}: {==}

def flo.if(two: Bool, -o: F32.Flo, +x: Nt.Number, -y: Nt.Number) ->
  {Maybe.bind(&2, Nt.Arg.Of(Bool.pick(Nt.Arg, two, Nt.Arg.number{}, Nt.Arg.none{})), Nt.Number, Nt.Number.as(Bool.pick(Nt.Arg, two, Nt.Arg.number{}, Nt.Arg.none{}), y), b => Nt.Flo.value(two, o, x, b)) == Nt.Flo.number(two, o, Nt.Number.float(x), Nt.Number.float(y)) : Maybe<&2, Nt.Number>}:
  match two:
    case True{}: {==}
    case False{}: flo.one(o, Nt.Number.float(x), None{}, Nt.Number.float(y))

# an operation on floats, from the bits of its numbers
def flo(+o: F32.Flo, +x: Nt.Number, -y: Nt.Number) -> {Nt.Prim.run(Nt.Prim.f32{o}, x, y) == Nt.Flo.number(F32.Flo.is_two(o), o, Nt.Number.float(x), Nt.Number.float(y)) : Maybe<&2, Nt.Number>}:
  flo.if(F32.Flo.is_two(o), o, x, y)

# a number and its word are the same operand
def as.raw(t: Nt.Arg, x: Nt.Number) -> {Nt.Wd.as(t, Nt.Number.raw(x)) == Nt.Number.as(t, x) : Maybe<&2, Nt.Arg.Of(t)>}:
  match t x:
    case Nt.Arg.none{} _: {==}
    case Nt.Arg.any{} _: {==}
    case Nt.Arg.nat{} Nt.Number.nat{_}: {==}
    case Nt.Arg.nat{} Nt.Number.u32{U32{_}}: {==}
    case Nt.Arg.nat{} Nt.Number.word{_, _}: {==}
    case Nt.Arg.u32{} Nt.Number.nat{_}: {==}
    case Nt.Arg.u32{} Nt.Number.u32{U32{_}}: {==}
    case Nt.Arg.u32{} Nt.Number.word{_, _}: {==}
    case Nt.Arg.word{} Nt.Number.nat{_}: {==}
    case Nt.Arg.word{} Nt.Number.u32{U32{_}}: {==}
    case Nt.Arg.word{} Nt.Number.word{_, _}: {==}
    case Nt.Arg.number{} Nt.Number.nat{_}: {==}
    case Nt.Arg.number{} Nt.Number.u32{U32{_}}: {==}
    case Nt.Arg.number{} Nt.Number.word{_, _}: {==}
    case Nt.Arg.adr{} Nt.Number.nat{_}: {==}
    case Nt.Arg.adr{} Nt.Number.u32{U32{_}}: {==}
    case Nt.Arg.adr{} Nt.Number.word{_, _}: {==}
    case Nt.Arg.num{} Nt.Number.nat{_}: {==}
    case Nt.Arg.num{} Nt.Number.u32{U32{_}}: {==}
    case Nt.Arg.num{} Nt.Number.word{_, _}: {==}
    case Nt.Arg.lab{} Nt.Number.nat{_}: {==}
    case Nt.Arg.lab{} Nt.Number.u32{U32{_}}: {==}
    case Nt.Arg.lab{} Nt.Number.word{_, _}: {==}
    case Nt.Arg.ptr{} Nt.Number.nat{_}: {==}
    case Nt.Arg.ptr{} Nt.Number.u32{U32{_}}: {==}
    case Nt.Arg.ptr{} Nt.Number.word{_, _}: {==}
    case Nt.Arg.arr{} Nt.Number.nat{_}: {==}
    case Nt.Arg.arr{} Nt.Number.u32{U32{_}}: {==}
    case Nt.Arg.arr{} Nt.Number.word{_, _}: {==}

def as.number(+t: Nt.Arg, +w: Nt.Wd, +x: Nt.Number, h: {Nt.Wd.number(w) == Some{x} : Maybe<&2, Nt.Number>}) -> {Nt.Wd.as(t, w) == Nt.Number.as(t, x) : Maybe<&2, Nt.Arg.Of(t)>}:
  %as.is(Nt.Arg.number{}, w, x, h) : {Nt.Wd.as(t, _) == Nt.Number.as(t, x) : Maybe<&2, Nt.Arg.Of(t)>}
  as.raw(t, x)

# the second number y is the number z of a word, when there is one
def Second(two: Bool, +y: Nt.Number, +z: Maybe<&2, Nt.Number>) -> Data:
  match two:
    case True{}:
      {z == Some{y} : Maybe<&2, Nt.Number>}
    case False{}:
      Unit

def as.holds(t: Nt.Arg, +v: Nt.Wd, +y: Nt.Number, h: Second(Nt.Arg.is_word(t), y, Nt.Wd.number(v))) -> {Nt.Wd.as(t, v) == Nt.Number.as(t, y) : Maybe<&2, Nt.Arg.Of(t)>}:
  match t h:
    case Nt.Arg.none{} _: {==}
    case Nt.Arg.any{} h0: as.number(Nt.Arg.any{}, v, y, h0)
    case Nt.Arg.nat{} h0: as.number(Nt.Arg.nat{}, v, y, h0)
    case Nt.Arg.u32{} h0: as.number(Nt.Arg.u32{}, v, y, h0)
    case Nt.Arg.word{} h0: as.number(Nt.Arg.word{}, v, y, h0)
    case Nt.Arg.number{} h0: as.number(Nt.Arg.number{}, v, y, h0)
    case Nt.Arg.adr{} h0: as.number(Nt.Arg.adr{}, v, y, h0)
    case Nt.Arg.num{} h0: as.number(Nt.Arg.num{}, v, y, h0)
    case Nt.Arg.lab{} h0: as.number(Nt.Arg.lab{}, v, y, h0)
    case Nt.Arg.ptr{} h0: as.number(Nt.Arg.ptr{}, v, y, h0)
    case Nt.Arg.arr{} h0: as.number(Nt.Arg.arr{}, v, y, h0)

# c is a, when a is b and b is c
def to(-A: Data, +a: Maybe<&2, A>, +b: Maybe<&2, A>, +c: Maybe<&2, A>, e: {a == b : Maybe<&2, A>}, f: {b == c : Maybe<&2, A>}) -> {c == a : Maybe<&2, A>}:
  Equal.sym(Maybe<&2, A>, a, c, Equal.trans(Maybe<&2, A>, a, b, c, e, f))

# FACT: an operation on words gives the word of what it gives on their numbers
def prim.calc(+p: Nt.Prim, +w: Nt.Wd, +v: Nt.Wd, +x: Nt.Number, +y: Nt.Number, +z: Nt.Number, hx: {Nt.Wd.number(w) == Some{x} : Maybe<&2, Nt.Number>}, hy: Second(Nt.Prim.is_two(p), y, Nt.Wd.number(v)), h: {Nt.Prim.run(p, x, y) == Some{z} : Maybe<&2, Nt.Number>}) ->
  {Nt.Op.calc(Nt.Op.prim{p}, w, v) == Some{Nt.Number.wd(z)} : Maybe<&2, Nt.Wd>}:
  prim(p, x, y, z, {Nt.Op.calc(Nt.Op.prim{p}, w, v) == Some{Nt.Number.wd(z)} : Maybe<&2, Nt.Wd>}, h, +a => +b => +ea => +eb => +e =>
    %to(Nt.Arg.Of(Nt.Prim.first(p)), Nt.Wd.as(Nt.Prim.first(p), w), Nt.Number.as(Nt.Prim.first(p), x), Some{a}, as.number(Nt.Prim.first(p), w, x, hx), ea) : {Maybe.bind(&2, Nt.Arg.Of(Nt.Prim.first(p)), Nt.Wd, _, c => Maybe.bind(&2, Nt.Arg.Of(Nt.Prim.second(p)), Nt.Wd, Nt.Wd.as(Nt.Prim.second(p), v), d => Nt.Op.value(Nt.Op.prim{p}, c, d))) == Some{Nt.Number.wd(z)} : Maybe<&2, Nt.Wd>}
    %to(Nt.Arg.Of(Nt.Prim.second(p)), Nt.Wd.as(Nt.Prim.second(p), v), Nt.Number.as(Nt.Prim.second(p), y), Some{b}, as.holds(Nt.Prim.second(p), v, y, hy), eb) : {Maybe.bind(&2, Nt.Arg.Of(Nt.Prim.second(p)), Nt.Wd, _, d => Nt.Op.value(Nt.Op.prim{p}, a, d)) == Some{Nt.Number.wd(z)} : Maybe<&2, Nt.Wd>}
    %Equal.sym(Maybe<&2, Nt.Number>, Nt.Prim.value(p, a, b), Some{z}, e) : {Nt.Number.some(_) == Some{Nt.Number.wd(z)} : Maybe<&2, Nt.Wd>}
    {==})

# a word of no shape is none, whatever it is
def as.none(t: Nt.Arg, -y1: Nt.Wd, -y2: Nt.Wd, h: {Nt.Arg.is_word(t) == False{} : Bool}) -> {Nt.Wd.as(t, y1) == Nt.Wd.as(t, y2) : Maybe<&2, Nt.Arg.Of(t)>}:
  match t h:
    case Nt.Arg.none{} _: {==}
    case Nt.Arg.any{} h0: K.ft({Nt.Wd.as(Nt.Arg.any{}, y1) == Nt.Wd.as(Nt.Arg.any{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.any{})>}, h0)
    case Nt.Arg.nat{} h0: K.ft({Nt.Wd.as(Nt.Arg.nat{}, y1) == Nt.Wd.as(Nt.Arg.nat{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.nat{})>}, h0)
    case Nt.Arg.u32{} h0: K.ft({Nt.Wd.as(Nt.Arg.u32{}, y1) == Nt.Wd.as(Nt.Arg.u32{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.u32{})>}, h0)
    case Nt.Arg.word{} h0: K.ft({Nt.Wd.as(Nt.Arg.word{}, y1) == Nt.Wd.as(Nt.Arg.word{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.word{})>}, h0)
    case Nt.Arg.number{} h0: K.ft({Nt.Wd.as(Nt.Arg.number{}, y1) == Nt.Wd.as(Nt.Arg.number{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.number{})>}, h0)
    case Nt.Arg.adr{} h0: K.ft({Nt.Wd.as(Nt.Arg.adr{}, y1) == Nt.Wd.as(Nt.Arg.adr{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.adr{})>}, h0)
    case Nt.Arg.num{} h0: K.ft({Nt.Wd.as(Nt.Arg.num{}, y1) == Nt.Wd.as(Nt.Arg.num{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.num{})>}, h0)
    case Nt.Arg.lab{} h0: K.ft({Nt.Wd.as(Nt.Arg.lab{}, y1) == Nt.Wd.as(Nt.Arg.lab{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.lab{})>}, h0)
    case Nt.Arg.ptr{} h0: K.ft({Nt.Wd.as(Nt.Arg.ptr{}, y1) == Nt.Wd.as(Nt.Arg.ptr{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.ptr{})>}, h0)
    case Nt.Arg.arr{} h0: K.ft({Nt.Wd.as(Nt.Arg.arr{}, y1) == Nt.Wd.as(Nt.Arg.arr{}, y2) : Maybe<&2, Nt.Arg.Of(Nt.Arg.arr{})>}, h0)

# FACT: an operation with one operand does not read a second one
def alone(+o: Nt.Op, +x: Nt.Wd, -y1: Nt.Wd, -y2: Nt.Wd, h: {Nt.Op.is_two(o) == False{} : Bool}) -> {Nt.Op.run(o, x, y1) == Nt.Op.run(o, x, y2) : Maybe<&2, Nt.Wd>}:
  %as.none(Nt.Op.second(o), y1, y2, h) : {Nt.Op.run(o, x, y1) == Maybe.bind(&2, Nt.Wd, Nt.Wd, Maybe.bind(&2, Nt.Arg.Of(Nt.Op.first(o)), Nt.Wd, Nt.Wd.as(Nt.Op.first(o), x), a => Maybe.bind(&2, Nt.Arg.Of(Nt.Op.second(o)), Nt.Wd, _, b => Nt.Op.value(o, a, b))), w => Nt.Wd.fit(w)) : Maybe<&2, Nt.Wd>}
  {==}
