# Link: the numbers that an operation takes
# =========================================
#
# An operation on numbers asks a word for its number and nothing else (Nt.Wd.number). So a proof about one looks at a
# word that is a number of the right kind, and all other words are done here, once.

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K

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

# Words of any kind
# -----------------
#
# What else looks at a word (F) looks at its constructor. So a proof says of each one that F gives nothing there
# (Miss), or how P follows from what it gives (Hit).

type Arm<-A: Data, -F: Nt.Wd -> Maybe<&2, A>, -w: A, -P: Nt.Wd -> Type, -v: Nt.Wd> is Type:
  Miss{h: {F(v) == None{} : Maybe<&2, A>}}
  Hit{h: @+e: {F(v) == Some{w} : Maybe<&2, A>} -> P(v)}

def Arm.end(-A: Data, -F: Nt.Wd -> Maybe<&2, A>, -w: A, -P: Nt.Wd -> Type, -v: Nt.Wd, a: Arm<A, F, w, P, v>, +e: {F(v) == Some{w} : Maybe<&2, A>}) -> P(v):
  match a:
    case Miss{h}:
      K.none.some(A, P(v), w, (%h : {_ == Some{w} : Maybe<&2, A>}; e))
    case Hit{h}:
      h(e)

# P at x, when F gives w there
def any(-A: Data, x: Nt.Wd, -F: Nt.Wd -> Maybe<&2, A>, -w: A, -P: Nt.Wd -> Type, +e: {F(x) == Some{w} : Maybe<&2, A>},
  ptr_: @+a: Nt.Cell -> @+b: Bool -> @+c: Nat -> @+d: Bool -> Arm<A, F, w, P, Nt.Wd.ptr{a, b, c, d}>,
  ctor_: @+a: List<&2, Word(8n)> -> Arm<A, F, w, P, Nt.Wd.ctor{a}>,
  odd_: @+a: List<&2, Word(8n)> -> Arm<A, F, w, P, Nt.Wd.odd{a}>,
  lab_: @+a: List<&2, Word(8n)> -> Arm<A, F, w, P, Nt.Wd.lab{a}>,
  rfl_: Arm<A, F, w, P, Nt.Wd.rfl{}>,
  opq_: Arm<A, F, w, P, Nt.Wd.opq{}>,
  nil_: Arm<A, F, w, P, Nt.Wd.nil{}>,
  nat_: @+a: Nat -> Arm<A, F, w, P, Nt.Wd.nat{a}>,
  word_: @+a: Nat -> @+b: Word(a) -> Arm<A, F, w, P, Nt.Wd.word{a, b}>,
  u32_: @+a: Word(32n) -> Arm<A, F, w, P, Nt.Wd.u32{a}>,
  fun_: @+a: Nt.Fn -> Arm<A, F, w, P, Nt.Wd.fun{a}>,
  exp_: @+a: Nt.Fn -> Arm<A, F, w, P, Nt.Wd.exp{a}>,
  none_: Arm<A, F, w, P, Nt.Wd.none{}>,
  hdr_: @+a: Nat -> @+b: Nt.Fn -> Arm<A, F, w, P, Nt.Wd.hdr{a, b}>,
  fwd_: @+a: Nat -> Arm<A, F, w, P, Nt.Wd.fwd{a}>,
  adr_: @+a: Nat -> Arm<A, F, w, P, Nt.Wd.adr{a}>,
  num_: @+a: Nat -> Arm<A, F, w, P, Nt.Wd.num{a}>,
  slot_: @+a: Nat -> @+b: Nat -> Arm<A, F, w, P, Nt.Wd.slot{a, b}>,
  raw_: @+a: List<&2, Word(8n)> -> Arm<A, F, w, P, Nt.Wd.raw{a}>,
  flat_: @+a: List<&2, Nt.Wd> -> @+b: Nat -> Arm<A, F, w, P, Nt.Wd.flat{a, b}>,
  arr_: @+a: Nat -> @+b: Nat -> @+c: Nat -> @+d: Bool -> Arm<A, F, w, P, Nt.Wd.arr{a, b, c, d}>) -> P(x):
  match x:
    case Nt.Wd.ptr{+a, +b, +c, +d}:
      Arm.end(A, F, w, P, Nt.Wd.ptr{a, b, c, d}, ptr_(a, b, c, d), e)
    case Nt.Wd.ctor{+a}:
      Arm.end(A, F, w, P, Nt.Wd.ctor{a}, ctor_(a), e)
    case Nt.Wd.odd{+a}:
      Arm.end(A, F, w, P, Nt.Wd.odd{a}, odd_(a), e)
    case Nt.Wd.lab{+a}:
      Arm.end(A, F, w, P, Nt.Wd.lab{a}, lab_(a), e)
    case Nt.Wd.rfl{}:
      Arm.end(A, F, w, P, Nt.Wd.rfl{}, rfl_, e)
    case Nt.Wd.opq{}:
      Arm.end(A, F, w, P, Nt.Wd.opq{}, opq_, e)
    case Nt.Wd.nil{}:
      Arm.end(A, F, w, P, Nt.Wd.nil{}, nil_, e)
    case Nt.Wd.nat{+a}:
      Arm.end(A, F, w, P, Nt.Wd.nat{a}, nat_(a), e)
    case Nt.Wd.word{+a, +b}:
      Arm.end(A, F, w, P, Nt.Wd.word{a, b}, word_(a, b), e)
    case Nt.Wd.u32{+a}:
      Arm.end(A, F, w, P, Nt.Wd.u32{a}, u32_(a), e)
    case Nt.Wd.fun{+a}:
      Arm.end(A, F, w, P, Nt.Wd.fun{a}, fun_(a), e)
    case Nt.Wd.exp{+a}:
      Arm.end(A, F, w, P, Nt.Wd.exp{a}, exp_(a), e)
    case Nt.Wd.none{}:
      Arm.end(A, F, w, P, Nt.Wd.none{}, none_, e)
    case Nt.Wd.hdr{+a, +b}:
      Arm.end(A, F, w, P, Nt.Wd.hdr{a, b}, hdr_(a, b), e)
    case Nt.Wd.fwd{+a}:
      Arm.end(A, F, w, P, Nt.Wd.fwd{a}, fwd_(a), e)
    case Nt.Wd.adr{+a}:
      Arm.end(A, F, w, P, Nt.Wd.adr{a}, adr_(a), e)
    case Nt.Wd.num{+a}:
      Arm.end(A, F, w, P, Nt.Wd.num{a}, num_(a), e)
    case Nt.Wd.slot{+a, +b}:
      Arm.end(A, F, w, P, Nt.Wd.slot{a, b}, slot_(a, b), e)
    case Nt.Wd.raw{+a}:
      Arm.end(A, F, w, P, Nt.Wd.raw{a}, raw_(a), e)
    case Nt.Wd.flat{+a, +b}:
      Arm.end(A, F, w, P, Nt.Wd.flat{a, b}, flat_(a, b), e)
    case Nt.Wd.arr{+a, +b, +c, +d}:
      Arm.end(A, F, w, P, Nt.Wd.arr{a, b, c, d}, arr_(a, b, c, d), e)

# P at x, from each cell and each number that the test of a constructor can tell apart
def cells(-A: Data, x: Nt.Wd, -F: Nt.Wd -> Maybe<&2, A>, -w: A, -P: Nt.Wd -> Type, +e: {F(x) == Some{w} : Maybe<&2, A>},
  ctor_: @+k: List<&2, Word(8n)> -> @+n: Nat -> @+d: Bool -> @+a: Nat -> @+u: Bool -> Arm<A, F, w, P, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, d, a, u}>,
  p_pair: @+q: Bk.Quan -> @+d: Bool -> @+a: Nat -> @+u: Bool -> Arm<A, F, w, P, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}>,
  p_con: @+d: Bool -> @+a: Nat -> @+u: Bool -> Arm<A, F, w, P, Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}>,
  p_fun: @+d: Bool -> @+a: Nat -> @+u: Bool -> Arm<A, F, w, P, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}>,
  p_exp: @+d: Bool -> @+a: Nat -> @+u: Bool -> Arm<A, F, w, P, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}>,
  p_frame: @+d: Bool -> @+a: Nat -> @+u: Bool -> Arm<A, F, w, P, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}>,
  w_ctor: @+k: List<&2, Word(8n)> -> Arm<A, F, w, P, Nt.Wd.ctor{k}>,
  w_odd: @+k: List<&2, Word(8n)> -> Arm<A, F, w, P, Nt.Wd.odd{k}>,
  w_lab: @+k: List<&2, Word(8n)> -> Arm<A, F, w, P, Nt.Wd.lab{k}>,
  w_rfl: Arm<A, F, w, P, Nt.Wd.rfl{}>,
  w_opq: Arm<A, F, w, P, Nt.Wd.opq{}>,
  w_nil: Arm<A, F, w, P, Nt.Wd.nil{}>,
  zero: Arm<A, F, w, P, Nt.Wd.nat{0n}>,
  succ: @+n: Nat -> Arm<A, F, w, P, Nt.Wd.nat{1n+n}>,
  wnil: Arm<A, F, w, P, Nt.Wd.word{0n, WNil{}}>,
  wcon: @+n: Nat -> @+b: Bool -> @+z: Word(n) -> Arm<A, F, w, P, Nt.Wd.word{1n+n, WCon{b, z}}>,
  w_u32: @+z: Word(32n) -> Arm<A, F, w, P, Nt.Wd.u32{z}>,
  w_fun: @+f: Nt.Fn -> Arm<A, F, w, P, Nt.Wd.fun{f}>,
  w_exp: @+f: Nt.Fn -> Arm<A, F, w, P, Nt.Wd.exp{f}>,
  w_none: Arm<A, F, w, P, Nt.Wd.none{}>,
  w_hdr: @+n: Nat -> @+f: Nt.Fn -> Arm<A, F, w, P, Nt.Wd.hdr{n, f}>,
  w_fwd: @+a: Nat -> Arm<A, F, w, P, Nt.Wd.fwd{a}>,
  w_adr: @+a: Nat -> Arm<A, F, w, P, Nt.Wd.adr{a}>,
  w_num: @+n: Nat -> Arm<A, F, w, P, Nt.Wd.num{n}>,
  w_slot: @+a: Nat -> @+n: Nat -> Arm<A, F, w, P, Nt.Wd.slot{a, n}>,
  w_raw: @+k: List<&2, Word(8n)> -> Arm<A, F, w, P, Nt.Wd.raw{k}>,
  w_flat: @+ws: List<&2, Nt.Wd> -> @+n: Nat -> Arm<A, F, w, P, Nt.Wd.flat{ws, n}>,
  w_arr: @+a: Nat -> @+s: Nat -> @+k: Nat -> @+u: Bool -> Arm<A, F, w, P, Nt.Wd.arr{a, s, k, u}>) -> P(x):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +n}, +d, +a, +u}:
      Arm.end(A, F, w, P, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, d, a, u}, ctor_(k, n, d, a, u), e)
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u}:
      Arm.end(A, F, w, P, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, p_pair(q, d, a, u), e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u}:
      Arm.end(A, F, w, P, Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}, p_con(d, a, u), e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u}:
      Arm.end(A, F, w, P, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, p_fun(d, a, u), e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u}:
      Arm.end(A, F, w, P, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, p_exp(d, a, u), e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u}:
      Arm.end(A, F, w, P, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, p_frame(d, a, u), e)
    case Nt.Wd.ctor{+k}:
      Arm.end(A, F, w, P, Nt.Wd.ctor{k}, w_ctor(k), e)
    case Nt.Wd.odd{+k}:
      Arm.end(A, F, w, P, Nt.Wd.odd{k}, w_odd(k), e)
    case Nt.Wd.lab{+k}:
      Arm.end(A, F, w, P, Nt.Wd.lab{k}, w_lab(k), e)
    case Nt.Wd.rfl{}:
      Arm.end(A, F, w, P, Nt.Wd.rfl{}, w_rfl, e)
    case Nt.Wd.opq{}:
      Arm.end(A, F, w, P, Nt.Wd.opq{}, w_opq, e)
    case Nt.Wd.nil{}:
      Arm.end(A, F, w, P, Nt.Wd.nil{}, w_nil, e)
    case Nt.Wd.nat{0n}:
      Arm.end(A, F, w, P, Nt.Wd.nat{0n}, zero, e)
    case Nt.Wd.nat{1n++n}:
      Arm.end(A, F, w, P, Nt.Wd.nat{1n+n}, succ(n), e)
    case Nt.Wd.word{0n, WNil{}}:
      Arm.end(A, F, w, P, Nt.Wd.word{0n, WNil{}}, wnil, e)
    case Nt.Wd.word{1n++n, WCon{+b, +z}}:
      Arm.end(A, F, w, P, Nt.Wd.word{1n+n, WCon{b, z}}, wcon(n, b, z), e)
    case Nt.Wd.u32{+z}:
      Arm.end(A, F, w, P, Nt.Wd.u32{z}, w_u32(z), e)
    case Nt.Wd.fun{+f}:
      Arm.end(A, F, w, P, Nt.Wd.fun{f}, w_fun(f), e)
    case Nt.Wd.exp{+f}:
      Arm.end(A, F, w, P, Nt.Wd.exp{f}, w_exp(f), e)
    case Nt.Wd.none{}:
      Arm.end(A, F, w, P, Nt.Wd.none{}, w_none, e)
    case Nt.Wd.hdr{+n, +f}:
      Arm.end(A, F, w, P, Nt.Wd.hdr{n, f}, w_hdr(n, f), e)
    case Nt.Wd.fwd{+a}:
      Arm.end(A, F, w, P, Nt.Wd.fwd{a}, w_fwd(a), e)
    case Nt.Wd.adr{+a}:
      Arm.end(A, F, w, P, Nt.Wd.adr{a}, w_adr(a), e)
    case Nt.Wd.num{+n}:
      Arm.end(A, F, w, P, Nt.Wd.num{n}, w_num(n), e)
    case Nt.Wd.slot{+a, +n}:
      Arm.end(A, F, w, P, Nt.Wd.slot{a, n}, w_slot(a, n), e)
    case Nt.Wd.raw{+k}:
      Arm.end(A, F, w, P, Nt.Wd.raw{k}, w_raw(k), e)
    case Nt.Wd.flat{+ws, +n}:
      Arm.end(A, F, w, P, Nt.Wd.flat{ws, n}, w_flat(ws, n), e)
    case Nt.Wd.arr{+a, +s, +k, +u}:
      Arm.end(A, F, w, P, Nt.Wd.arr{a, s, k, u}, w_arr(a, s, k, u), e)

# What a test says
# ----------------
#
# A test F gives a Bool r. A proof that G is that Bool says of each word that F gives nothing there (Mute), that F gives
# G there (Same), or why G is r (Then), with what is known of the word (O). It looks at the words as cells does.

type Say<-F: Nt.Wd -> Maybe<&2, Bool>, -G: Nt.Wd -> Bool, -r: Bool, -O: Nt.Wd -> Type, -v: Nt.Wd> is Type:
  Mute{h: {F(v) == None{} : Maybe<&2, Bool>}}
  Same{h: {F(v) == Some{G(v)} : Maybe<&2, Bool>}}
  Then{h: @o: O(v) -> @+e: {F(v) == Some{r} : Maybe<&2, Bool>} -> {G(v) == r : Bool}}

def Say.end(-F: Nt.Wd -> Maybe<&2, Bool>, -G: Nt.Wd -> Bool, -r: Bool, -O: Nt.Wd -> Type, -v: Nt.Wd, a: Say<F, G, r, O, v>, o: O(v), +e: {F(v) == Some{r} : Maybe<&2, Bool>}) -> {G(v) == r : Bool}:
  match a:
    case Mute{h}:
      K.none.some(Bool, {G(v) == r : Bool}, r, (%h : {_ == Some{r} : Maybe<&2, Bool>}; e))
    case Same{h}:
      Equal.cong(Maybe<&2, Bool>, Bool, m => K.Maybe.or_else(Bool, m, True{}), Some{G(v)}, Some{r}, (%h : {_ == Some{r} : Maybe<&2, Bool>}; e))
    case Then{h}:
      h(o, e)

def says(x: Nt.Wd, -F: Nt.Wd -> Maybe<&2, Bool>, -G: Nt.Wd -> Bool, -r: Bool, -O: Nt.Wd -> Type, o: O(x), +e: {F(x) == Some{r} : Maybe<&2, Bool>},
  ctor_: @+k: List<&2, Word(8n)> -> @+n: Nat -> @+d: Bool -> @+a: Nat -> @+u: Bool -> Say<F, G, r, O, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, d, a, u}>,
  p_pair: @+q: Bk.Quan -> @+d: Bool -> @+a: Nat -> @+u: Bool -> Say<F, G, r, O, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}>,
  p_con: @+d: Bool -> @+a: Nat -> @+u: Bool -> Say<F, G, r, O, Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}>,
  p_fun: @+d: Bool -> @+a: Nat -> @+u: Bool -> Say<F, G, r, O, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}>,
  p_exp: @+d: Bool -> @+a: Nat -> @+u: Bool -> Say<F, G, r, O, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}>,
  p_frame: @+d: Bool -> @+a: Nat -> @+u: Bool -> Say<F, G, r, O, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}>,
  w_ctor: @+k: List<&2, Word(8n)> -> Say<F, G, r, O, Nt.Wd.ctor{k}>,
  w_odd: @+k: List<&2, Word(8n)> -> Say<F, G, r, O, Nt.Wd.odd{k}>,
  w_lab: @+k: List<&2, Word(8n)> -> Say<F, G, r, O, Nt.Wd.lab{k}>,
  w_rfl: Say<F, G, r, O, Nt.Wd.rfl{}>,
  w_opq: Say<F, G, r, O, Nt.Wd.opq{}>,
  w_nil: Say<F, G, r, O, Nt.Wd.nil{}>,
  zero: Say<F, G, r, O, Nt.Wd.nat{0n}>,
  succ: @+n: Nat -> Say<F, G, r, O, Nt.Wd.nat{1n+n}>,
  wnil: Say<F, G, r, O, Nt.Wd.word{0n, WNil{}}>,
  wcon: @+n: Nat -> @+b: Bool -> @+w: Word(n) -> Say<F, G, r, O, Nt.Wd.word{1n+n, WCon{b, w}}>,
  w_u32: @+w: Word(32n) -> Say<F, G, r, O, Nt.Wd.u32{w}>,
  w_fun: @+f: Nt.Fn -> Say<F, G, r, O, Nt.Wd.fun{f}>,
  w_exp: @+f: Nt.Fn -> Say<F, G, r, O, Nt.Wd.exp{f}>,
  w_none: Say<F, G, r, O, Nt.Wd.none{}>,
  w_hdr: @+n: Nat -> @+f: Nt.Fn -> Say<F, G, r, O, Nt.Wd.hdr{n, f}>,
  w_fwd: @+a: Nat -> Say<F, G, r, O, Nt.Wd.fwd{a}>,
  w_adr: @+a: Nat -> Say<F, G, r, O, Nt.Wd.adr{a}>,
  w_num: @+n: Nat -> Say<F, G, r, O, Nt.Wd.num{n}>,
  w_slot: @+a: Nat -> @+n: Nat -> Say<F, G, r, O, Nt.Wd.slot{a, n}>,
  w_raw: @+k: List<&2, Word(8n)> -> Say<F, G, r, O, Nt.Wd.raw{k}>,
  w_flat: @+ws: List<&2, Nt.Wd> -> @+n: Nat -> Say<F, G, r, O, Nt.Wd.flat{ws, n}>,
  w_arr: @+a: Nat -> @+s: Nat -> @+k: Nat -> @+u: Bool -> Say<F, G, r, O, Nt.Wd.arr{a, s, k, u}>) -> {G(x) == r : Bool}:
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +n}, +d, +a, +u}:
      Say.end(F, G, r, O, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, d, a, u}, ctor_(k, n, d, a, u), o, e)
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u}:
      Say.end(F, G, r, O, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, p_pair(q, d, a, u), o, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u}:
      Say.end(F, G, r, O, Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}, p_con(d, a, u), o, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u}:
      Say.end(F, G, r, O, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, p_fun(d, a, u), o, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u}:
      Say.end(F, G, r, O, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, p_exp(d, a, u), o, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u}:
      Say.end(F, G, r, O, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, p_frame(d, a, u), o, e)
    case Nt.Wd.ctor{+k}:
      Say.end(F, G, r, O, Nt.Wd.ctor{k}, w_ctor(k), o, e)
    case Nt.Wd.odd{+k}:
      Say.end(F, G, r, O, Nt.Wd.odd{k}, w_odd(k), o, e)
    case Nt.Wd.lab{+k}:
      Say.end(F, G, r, O, Nt.Wd.lab{k}, w_lab(k), o, e)
    case Nt.Wd.rfl{}:
      Say.end(F, G, r, O, Nt.Wd.rfl{}, w_rfl, o, e)
    case Nt.Wd.opq{}:
      Say.end(F, G, r, O, Nt.Wd.opq{}, w_opq, o, e)
    case Nt.Wd.nil{}:
      Say.end(F, G, r, O, Nt.Wd.nil{}, w_nil, o, e)
    case Nt.Wd.nat{0n}:
      Say.end(F, G, r, O, Nt.Wd.nat{0n}, zero, o, e)
    case Nt.Wd.nat{1n++n}:
      Say.end(F, G, r, O, Nt.Wd.nat{1n+n}, succ(n), o, e)
    case Nt.Wd.word{0n, WNil{}}:
      Say.end(F, G, r, O, Nt.Wd.word{0n, WNil{}}, wnil, o, e)
    case Nt.Wd.word{1n++n, WCon{+b, +w}}:
      Say.end(F, G, r, O, Nt.Wd.word{1n+n, WCon{b, w}}, wcon(n, b, w), o, e)
    case Nt.Wd.u32{+w}:
      Say.end(F, G, r, O, Nt.Wd.u32{w}, w_u32(w), o, e)
    case Nt.Wd.fun{+f}:
      Say.end(F, G, r, O, Nt.Wd.fun{f}, w_fun(f), o, e)
    case Nt.Wd.exp{+f}:
      Say.end(F, G, r, O, Nt.Wd.exp{f}, w_exp(f), o, e)
    case Nt.Wd.none{}:
      Say.end(F, G, r, O, Nt.Wd.none{}, w_none, o, e)
    case Nt.Wd.hdr{+n, +f}:
      Say.end(F, G, r, O, Nt.Wd.hdr{n, f}, w_hdr(n, f), o, e)
    case Nt.Wd.fwd{+a}:
      Say.end(F, G, r, O, Nt.Wd.fwd{a}, w_fwd(a), o, e)
    case Nt.Wd.adr{+a}:
      Say.end(F, G, r, O, Nt.Wd.adr{a}, w_adr(a), o, e)
    case Nt.Wd.num{+n}:
      Say.end(F, G, r, O, Nt.Wd.num{n}, w_num(n), o, e)
    case Nt.Wd.slot{+a, +n}:
      Say.end(F, G, r, O, Nt.Wd.slot{a, n}, w_slot(a, n), o, e)
    case Nt.Wd.raw{+k}:
      Say.end(F, G, r, O, Nt.Wd.raw{k}, w_raw(k), o, e)
    case Nt.Wd.flat{+ws, +n}:
      Say.end(F, G, r, O, Nt.Wd.flat{ws, n}, w_flat(ws, n), o, e)
    case Nt.Wd.arr{+a, +s, +k, +u}:
      Say.end(F, G, r, O, Nt.Wd.arr{a, s, k, u}, w_arr(a, s, k, u), o, e)
