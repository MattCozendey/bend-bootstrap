# Link: the numbers that an operation takes
# =========================================
#
# An operation on numbers asks a word for its number and nothing else (Nt.Wd.number). So a proof about one looks at a
# word that is a number of the right kind, and all other words are done here, once.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Shared/proofs/kit.bend as K

def at(+idx: Nat, -A: Data, x: Nt.Wd, -F: Nt.Wd -> Maybe<&2, A>, -w: A, -P: Nt.Wd -> Type,
  +e: {F(x) == Some{w} : Maybe<&2, A>},
  em: {Nv.wd.mask_f(idx, Maybe<&2, A>, F, _ => None{}) == Nv.wd.def_f(Maybe<&2, A>, _ => None{}) : Nt.Wd -> Maybe<&2, A>},
  hit: Nv.Wd.HitF(idx, Maybe<&2, A>, F, u => r => @+e0: {r == Some{w} : Maybe<&2, A>} -> P(u))) -> P(x):
  Nv.wd.at.f(idx, Maybe<&2, A>, x, F, _ => None{}, u => r => @+e0: {r == Some{w} : Maybe<&2, A>} -> P(u),
    +u => +h => K.none.some(A, P(u), w, h), em, hit)(e)

def at2(+i0: Nat, +i1: Nat, -A: Data, x: Nt.Wd, -F: Nt.Wd -> Maybe<&2, A>, -w: A, -P: Nt.Wd -> Type,
  +e: {F(x) == Some{w} : Maybe<&2, A>},
  em: {Nv.wd.mask_f2(i0, i1, Maybe<&2, A>, F, _ => None{}) == Nv.wd.def_f(Maybe<&2, A>, _ => None{}) : Nt.Wd -> Maybe<&2, A>},
  h0: Nv.Wd.HitF(i0, Maybe<&2, A>, F, u => r => @+e0: {r == Some{w} : Maybe<&2, A>} -> P(u)),
  h1: Nv.Wd.HitF(i1, Maybe<&2, A>, F, u => r => @+e0: {r == Some{w} : Maybe<&2, A>} -> P(u))) -> P(x):
  Nv.wd.at.f2(i0, i1, Maybe<&2, A>, x, F, _ => None{}, u => r => @+e0: {r == Some{w} : Maybe<&2, A>} -> P(u),
    +u => +h => K.none.some(A, P(u), w, h), em, h0, h1)(e)

# P at each word, from P at each kind of number, and at the words with no number
def by(x: Nt.Wd, -P: Nt.Wd -> Type, nat: @+n: Nat -> P(Nt.Wd.nat{n}), u32: @+w: Word(32n) -> P(Nt.Wd.u32{w}), word: @+n: Nat -> @+w: Word(n) -> P(Nt.Wd.word{n, w}),
  no: @+v: Nt.Wd -> {Nt.Wd.number(v) == None{} : Maybe<&2, Nt.Number>} -> P(v)) -> P(x):
  match x:
    case Nt.Wd.nat{+n}:
      nat(n)
    case Nt.Wd.u32{+w}:
      u32(w)
    case Nt.Wd.word{+n, +w}:
      word(n, w)
    case Nt.Wd.ptr{+a, +b, +c, +d}:
      no(Nt.Wd.ptr{a, b, c, d}, {==})
    case Nt.Wd.ctor{+a}:
      no(Nt.Wd.ctor{a}, {==})
    case Nt.Wd.odd{+a}:
      no(Nt.Wd.odd{a}, {==})
    case Nt.Wd.lab{+a}:
      no(Nt.Wd.lab{a}, {==})
    case Nt.Wd.rfl{}:
      no(Nt.Wd.rfl{}, {==})
    case Nt.Wd.opq{}:
      no(Nt.Wd.opq{}, {==})
    case Nt.Wd.nil{}:
      no(Nt.Wd.nil{}, {==})
    case Nt.Wd.fun{+a}:
      no(Nt.Wd.fun{a}, {==})
    case Nt.Wd.exp{+a}:
      no(Nt.Wd.exp{a}, {==})
    case Nt.Wd.none{}:
      no(Nt.Wd.none{}, {==})
    case Nt.Wd.hdr{+a, +b}:
      no(Nt.Wd.hdr{a, b}, {==})
    case Nt.Wd.fwd{+a}:
      no(Nt.Wd.fwd{a}, {==})
    case Nt.Wd.adr{+a}:
      no(Nt.Wd.adr{a}, {==})
    case Nt.Wd.num{+a}:
      no(Nt.Wd.num{a}, {==})
    case Nt.Wd.slot{+a, +b}:
      no(Nt.Wd.slot{a, b}, {==})
    case Nt.Wd.raw{+a}:
      no(Nt.Wd.raw{a}, {==})
    case Nt.Wd.flat{+a, +b}:
      no(Nt.Wd.flat{a, b}, {==})
    case Nt.Wd.arr{+a, +b, +c, +d}:
      no(Nt.Wd.arr{a, b, c, d}, {==})

# No result
# ---------

def Gives(+p: Nt.Prim, x: Maybe<&2, Nt.Number>, y: Maybe<&2, Nt.Number>, w: Nt.Wd) -> Data:
  {Nt.Prim.maybe(p, x, y) == Some{w} : Maybe<&2, Nt.Wd>}

def no.first(-G: Type, +p: Nt.Prim, -m: Maybe<&2, Nt.Number>, -y: Maybe<&2, Nt.Number>, -w: Nt.Wd, h: {m == None{} : Maybe<&2, Nt.Number>}, e: Gives(p, m, y, w)) -> G:
  K.none.some(Nt.Wd, G, w, (%h : Gives(p, _, y, w); e))

def no.run.of(-G: Type, r: Maybe<&2, Nt.Number>, -w: Nt.Wd, h: {r == None{} : Maybe<&2, Nt.Number>}, e: {Maybe.map(&2, Nt.Number, Nt.Wd, n => Nt.Number.wd(n), r) == Some{w} : Maybe<&2, Nt.Wd>}) -> G:
  K.none.some(Nt.Wd, G, w, (%h : {Maybe.map(&2, Nt.Number, Nt.Wd, n => Nt.Number.wd(n), _) == Some{w} : Maybe<&2, Nt.Wd>}; e))

def no.run(-G: Type, +p: Nt.Prim, +a: Nt.Number, m: Maybe<&2, Nt.Number>, -w: Nt.Wd, h: @+b: Nt.Number -> {Nt.Prim.run(p, a, b) == None{} : Maybe<&2, Nt.Number>},
  e: {Maybe.bind(&2, Nt.Number, Nt.Wd, m, b => Maybe.map(&2, Nt.Number, Nt.Wd, r => Nt.Number.wd(r), Nt.Prim.run(p, a, b))) == Some{w} : Maybe<&2, Nt.Wd>}) -> G:
  match m:
    case None{}:
      K.none.some(Nt.Wd, G, w, e)
    case Some{+b}:
      no.run.of(G, Nt.Prim.run(p, a, b), w, h(b), e)

# the first number: a is of no kind that p takes
def no.one(-G: Type, +p: Nt.Prim, +a: Nt.Number, +y: Maybe<&2, Nt.Number>, -w: Nt.Wd, h: @+b: Nt.Number -> {Nt.Prim.run(p, a, b) == None{} : Maybe<&2, Nt.Number>}, e: Gives(p, Some{a}, y, w)) -> G:
  no.run(G, p, a, Nt.Number.second(Nt.Prim.is_two(p), a, y), w, h, e)

# the second one, y: p looks at it
def no.two(-G: Type, +p: Nt.Prim, +a: Nt.Number, -y: Maybe<&2, Nt.Number>, -w: Nt.Wd, t: {Nt.Prim.is_two(p) == True{} : Bool}, h: {y == None{} : Maybe<&2, Nt.Number>}, e: Gives(p, Some{a}, y, w)) -> G:
  K.none.some(Nt.Wd, G, w, (%h : {Maybe.bind(&2, Nt.Number, Nt.Wd, _, b => Maybe.map(&2, Nt.Number, Nt.Wd, r => Nt.Number.wd(r), Nt.Prim.run(p, a, b))) == Some{w} : Maybe<&2, Nt.Wd>};
    (%t : {Maybe.bind(&2, Nt.Number, Nt.Wd, Nt.Number.second(_, a, y), b => Maybe.map(&2, Nt.Number, Nt.Wd, r => Nt.Number.wd(r), Nt.Prim.run(p, a, b))) == Some{w} : Maybe<&2, Nt.Wd>}; e)))

def no.both(-G: Type, +p: Nt.Prim, +a: Nt.Number, +b: Nt.Number, -w: Nt.Wd, t: {Nt.Prim.is_two(p) == True{} : Bool}, h: {Nt.Prim.run(p, a, b) == None{} : Maybe<&2, Nt.Number>}, e: Gives(p, Some{a}, Some{b}, w)) -> G:
  no.run.of(G, Nt.Prim.run(p, a, b), w, h,
    (%t : {Maybe.bind(&2, Nt.Number, Nt.Wd, Nt.Number.second(_, a, Some{b}), c => Maybe.map(&2, Nt.Number, Nt.Wd, r => Nt.Number.wd(r), Nt.Prim.run(p, a, c))) == Some{w} : Maybe<&2, Nt.Wd>}; e))

# The first word
# --------------

# P at x, when p takes a Nat there
def one.nat(x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd, +p: Nt.Prim, -P: Nt.Wd -> Type, 
  n0: @+v: Word(32n) -> @+b: Nt.Number -> {Nt.Prim.run(p, Nt.Number.u32{U32{v}}, b) == None{} : Maybe<&2, Nt.Number>},
  n1: @+n: Nat -> @+v: Word(n) -> @+b: Nt.Number -> {Nt.Prim.run(p, Nt.Number.word{n, v}, b) == None{} : Maybe<&2, Nt.Number>},
  hit: @+n: Nat -> P(Nt.Wd.nat{n}), e: {Nt.Op.calc(Nt.Op.prim{p}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> P(x):
  by(x, u => {Nt.Op.calc(Nt.Op.prim{p}, u, y) == Some{w} : Maybe<&2, Nt.Wd>} -> P(u),
    +n => f => hit(n),
    +v => f => no.one(P(Nt.Wd.u32{v}), p, Nt.Number.u32{U32{v}}, Nt.Wd.number(y), w, +b => n0(v, b), f),
    +n => +v => f => no.one(P(Nt.Wd.word{n, v}), p, Nt.Number.word{n, v}, Nt.Wd.number(y), w, +b => n1(n, v, b), f),
    +u => g => f => no.first(P(u), p, Nt.Wd.number(u), Nt.Wd.number(y), w, g, f))(e)

# P at x, when p takes a U32 there
def one.u32(x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd, +p: Nt.Prim, -P: Nt.Wd -> Type, 
  n0: @+n: Nat -> @+b: Nt.Number -> {Nt.Prim.run(p, Nt.Number.nat{n}, b) == None{} : Maybe<&2, Nt.Number>},
  n1: @+n: Nat -> @+v: Word(n) -> @+b: Nt.Number -> {Nt.Prim.run(p, Nt.Number.word{n, v}, b) == None{} : Maybe<&2, Nt.Number>},
  hit: @+v: Word(32n) -> P(Nt.Wd.u32{v}), e: {Nt.Op.calc(Nt.Op.prim{p}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> P(x):
  by(x, u => {Nt.Op.calc(Nt.Op.prim{p}, u, y) == Some{w} : Maybe<&2, Nt.Wd>} -> P(u),
    +n => f => no.one(P(Nt.Wd.nat{n}), p, Nt.Number.nat{n}, Nt.Wd.number(y), w, +b => n0(n, b), f),
    +v => f => hit(v),
    +n => +v => f => no.one(P(Nt.Wd.word{n, v}), p, Nt.Number.word{n, v}, Nt.Wd.number(y), w, +b => n1(n, v, b), f),
    +u => g => f => no.first(P(u), p, Nt.Wd.number(u), Nt.Wd.number(y), w, g, f))(e)

# P at x, when p takes a Word there
def one.word(x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd, +p: Nt.Prim, -P: Nt.Wd -> Type, 
  n0: @+n: Nat -> @+b: Nt.Number -> {Nt.Prim.run(p, Nt.Number.nat{n}, b) == None{} : Maybe<&2, Nt.Number>},
  n1: @+v: Word(32n) -> @+b: Nt.Number -> {Nt.Prim.run(p, Nt.Number.u32{U32{v}}, b) == None{} : Maybe<&2, Nt.Number>},
  hit: @+n: Nat -> @+v: Word(n) -> P(Nt.Wd.word{n, v}), e: {Nt.Op.calc(Nt.Op.prim{p}, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> P(x):
  by(x, u => {Nt.Op.calc(Nt.Op.prim{p}, u, y) == Some{w} : Maybe<&2, Nt.Wd>} -> P(u),
    +n => f => no.one(P(Nt.Wd.nat{n}), p, Nt.Number.nat{n}, Nt.Wd.number(y), w, +b => n0(n, b), f),
    +v => f => no.one(P(Nt.Wd.u32{v}), p, Nt.Number.u32{U32{v}}, Nt.Wd.number(y), w, +b => n1(v, b), f),
    +n => +v => f => hit(n, v),
    +u => g => f => no.first(P(u), p, Nt.Wd.number(u), Nt.Wd.number(y), w, g, f))(e)

# The second word
# ---------------

# P at y, when p takes a Nat there
def two.nat(y: Nt.Wd, +a: Nt.Number, +w: Nt.Wd, +p: Nt.Prim, -P: Nt.Wd -> Type, t: {Nt.Prim.is_two(p) == True{} : Bool}, 
  n0: @+v: Word(32n) -> {Nt.Prim.run(p, a, Nt.Number.u32{U32{v}}) == None{} : Maybe<&2, Nt.Number>},
  n1: @+n: Nat -> @+v: Word(n) -> {Nt.Prim.run(p, a, Nt.Number.word{n, v}) == None{} : Maybe<&2, Nt.Number>},
  hit: @+n: Nat -> P(Nt.Wd.nat{n}), e: Gives(p, Some{a}, Nt.Wd.number(y), w)) -> P(y):
  by(y, u => {Nt.Prim.is_two(p) == True{} : Bool} -> Gives(p, Some{a}, Nt.Wd.number(u), w) -> P(u),
    +n => t => f => hit(n),
    +v => t => f => no.both(P(Nt.Wd.u32{v}), p, a, Nt.Number.u32{U32{v}}, w, t, n0(v), f),
    +n => +v => t => f => no.both(P(Nt.Wd.word{n, v}), p, a, Nt.Number.word{n, v}, w, t, n1(n, v), f),
    +u => g => t => f => no.two(P(u), p, a, Nt.Wd.number(u), w, t, g, f))(t, e)

# P at y, when p takes a U32 there
def two.u32(y: Nt.Wd, +a: Nt.Number, +w: Nt.Wd, +p: Nt.Prim, -P: Nt.Wd -> Type, t: {Nt.Prim.is_two(p) == True{} : Bool}, 
  n0: @+n: Nat -> {Nt.Prim.run(p, a, Nt.Number.nat{n}) == None{} : Maybe<&2, Nt.Number>},
  n1: @+n: Nat -> @+v: Word(n) -> {Nt.Prim.run(p, a, Nt.Number.word{n, v}) == None{} : Maybe<&2, Nt.Number>},
  hit: @+v: Word(32n) -> P(Nt.Wd.u32{v}), e: Gives(p, Some{a}, Nt.Wd.number(y), w)) -> P(y):
  by(y, u => {Nt.Prim.is_two(p) == True{} : Bool} -> Gives(p, Some{a}, Nt.Wd.number(u), w) -> P(u),
    +n => t => f => no.both(P(Nt.Wd.nat{n}), p, a, Nt.Number.nat{n}, w, t, n0(n), f),
    +v => t => f => hit(v),
    +n => +v => t => f => no.both(P(Nt.Wd.word{n, v}), p, a, Nt.Number.word{n, v}, w, t, n1(n, v), f),
    +u => g => t => f => no.two(P(u), p, a, Nt.Wd.number(u), w, t, g, f))(t, e)
