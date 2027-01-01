# Native: what an operation gives has few fields
# ==============================================
#
# The count of a word that an operation gives, by its value for operands of its shapes (calc.bend).

import Base
import ../impl.bend as Nt
import ../../../Shared/shared.bend as Sd
import ./calc.bend as Nc

# a cell has fewer than 16 fields
def Few(w: Nt.Wd) -> Bool:
  Nat.is_lt(Nt.Wd.count(w), 16n)

def ptr(t: Nt.Cell, +d1: Bool, +a1: Nat, +u1: Bool, +d2: Bool, +a2: Nat, +u2: Bool,
  h: {Few(Nt.Wd.ptr{t, d1, a1, u1}) == True{} : Bool}) -> {Few(Nt.Wd.ptr{t, d2, a2, u2}) == True{} : Bool}:
  match t h:
    case Nt.Cell.ctor{_, _} h0: h0
    case Nt.Cell.pair{_} _: {==}
    case Nt.Cell.con{} _: {==}
    case Nt.Cell.fun{} _: {==}
    case Nt.Cell.exp{} _: {==}
    case Nt.Cell.frame{} _: {==}

def with_u(w: Nt.Wd, +b: Bool, h: {Few(w) == True{} : Bool}) ->
  {Few(Nt.Wd.with_u(w, b)) == True{} : Bool}:
  match w h:
    case Nt.Wd.ptr{t, d, a, _} h0:
      match t h0:
        case Nt.Cell.ctor{_, _} h1: h1
        case Nt.Cell.pair{_} _: {==}
        case Nt.Cell.con{} _: {==}
        case Nt.Cell.fun{} _: {==}
        case Nt.Cell.exp{} _: {==}
        case Nt.Cell.frame{} _: {==}
    case Nt.Wd.arr{_, _, _, _} _: {==}
    case Nt.Wd.ctor{_} _: {==}
    case Nt.Wd.odd{_} _: {==}
    case Nt.Wd.lab{_} _: {==}
    case Nt.Wd.rfl{} _: {==}
    case Nt.Wd.opq{} _: {==}
    case Nt.Wd.nil{} _: {==}
    case Nt.Wd.nat{0n} _: {==}
    case Nt.Wd.nat{1n+_} _: {==}
    case Nt.Wd.word{0n, _} _: {==}
    case Nt.Wd.word{1n+_, _} _: {==}
    case Nt.Wd.u32{_} _: {==}
    case Nt.Wd.fun{_} _: {==}
    case Nt.Wd.exp{_} _: {==}
    case Nt.Wd.none{} _: {==}
    case Nt.Wd.hdr{_, _} _: {==}
    case Nt.Wd.fwd{_} _: {==}
    case Nt.Wd.adr{_} _: {==}
    case Nt.Wd.num{_} _: {==}
    case Nt.Wd.flat{_, _} _: {==}
    case Nt.Wd.slot{_, _} _: {==}
    case Nt.Wd.raw{_} _: {==}

def nat(m: Nat) -> {Few(Nt.Wd.nat{m}) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+_: {==}

def word(m: Nat, +t: Word(m)) -> {Few(Nt.Wd.word{m, t}) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+_: {==}

def nat.if(ok: Bool, +m: Nat) -> {Few(Nt.Wd.nat.if(ok, m)) == True{} : Bool}:
  match ok:
    case True{}: nat(m)
    case False{}: {==}

def number(num: Nt.Number) -> {Few(Nt.Number.wd(num)) == True{} : Bool}:
  match num:
    case Nt.Number.nat{+m}: nat.if(Nt.Nat.fits(m), m)
    case Nt.Number.u32{U32{_}}: {==}
    case Nt.Number.word{+m, +w0}: word(m, w0)

def place(p: Nt.Place) -> {Few(Nt.Place.adr(p)) == True{} : Bool}:
  match p:
    case Nt.Place{_, _}: {==}

# the word that there may be has few fields
def All(m: Maybe<&2, Nt.Wd>) -> Data:
  match m:
    case Some{w}: {Few(w) == True{} : Bool}
    case None{}: Unit

def all.get(-m: Maybe<&2, Nt.Wd>, -w: Nt.Wd, e: {m == Some{w} : Maybe<&2, Nt.Wd>}, a: All(m)) -> {Few(w) == True{} : Bool}:
  %e : All(_)
  a

def fit(b: Bool, -w: Nt.Wd, h: {b == True{} : Bool} -> {Few(w) == True{} : Bool}) -> All(Nt.Op.fit(b, w)):
  match b:
    case True{}: h({==})
    case False{}: Unit{}

def number.some(m: Maybe<&2, Nt.Number>) -> All(Nt.Number.some(m)):
  match m:
    case Some{r}: number(r)
    case None{}: Unit{}

def q1(t: Nt.Cell, -d: Bool, -a: Nat) -> All(Nt.Cell.q1(t, d, a)):
  match t:
    case Nt.Cell.ctor{_, _}: Unit{}
    case Nt.Cell.pair{_}: {==}
    case Nt.Cell.con{}: Unit{}
    case Nt.Cell.fun{}: Unit{}
    case Nt.Cell.exp{}: Unit{}
    case Nt.Cell.frame{}: Unit{}

def cons(m: Maybe<&2, Bool>, -n: Nat, -x: Word(n)) -> All(Nt.Op.cons.of(m, n, x)):
  match m:
    case Some{_}: {==}
    case None{}: Unit{}

def snoc(m: Maybe<&2, Bool>, -n: Nat, -x: Word(n)) -> All(Nt.Op.snoc.of(m, n, x)):
  match m:
    case Some{_}: {==}
    case None{}: Unit{}

def to_u32(b: Bool, -w: Word(32n)) -> All(Nt.Op.to_u32.if(b, w)):
  match b:
    case True{}: {==}
    case False{}: Unit{}

def u32(b: Bool, u: U32) -> All(Nt.Op.u32.of(b, u)):
  match b u:
    case True{} U32{_}: {==}
    case False{} U32{_}: Unit{}

def label(m: Maybe<&2, List<&2, Word(8n)>>) -> All(Maybe.map(&2, List<&2, Word(8n)>, Nt.Wd, k => Nt.Wd.lab{k}, m)):
  match m:
    case Some{_}: {==}
    case None{}: Unit{}

def adr(m: Maybe<&2, Nat>) -> All(Maybe.map(&2, Nat, Nt.Wd, a => Nt.Wd.adr{a}, m)):
  match m:
    case Some{_}: {==}
    case None{}: Unit{}

def arr(-a: Nat, m: Maybe<&2, Nat>) -> All(Maybe.map(&2, Nat, Nt.Wd, k => Nt.Wd.arr{a, 0n, k, True{}}, m)):
  match m:
    case Some{_}: {==}
    case None{}: Unit{}

def half(up: Bool, r: Nt.Arr) -> All(Nt.Arr.half(up, r)):
  match up r:
    case True{} Nt.Arr{_, _, 0n, _}: Unit{}
    case True{} Nt.Arr{_, _, 1n+_, _}: {==}
    case False{} Nt.Arr{_, _, 0n, _}: Unit{}
    case False{} Nt.Arr{_, _, 1n+_, _}: {==}

def build(+k: List<&2, Word(8n)>, n: Nat) -> All(Nt.Op.build.of(k, n)):
  match n:
    case 0n: {==}
    case 1n+(+p): fit(Nat.is_lt(p, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p}, False{}, 0n, False{}}, h => h)

def move(w: Nt.Wd, +a: Nat, +h: {Few(w) == True{} : Bool}) -> All(Nt.Wd.move(w, a)):
  match w h:
    case Nt.Wd.ptr{t, +d, +b, +u} h0: ptr(t, d, b, u, d, a, u, h0)
    case Nt.Wd.ctor{_} _: Unit{}
    case Nt.Wd.odd{_} _: Unit{}
    case Nt.Wd.lab{_} _: Unit{}
    case Nt.Wd.rfl{} _: Unit{}
    case Nt.Wd.opq{} _: Unit{}
    case Nt.Wd.nil{} _: Unit{}
    case Nt.Wd.nat{_} _: Unit{}
    case Nt.Wd.word{_, _} _: Unit{}
    case Nt.Wd.u32{_} _: Unit{}
    case Nt.Wd.fun{_} _: Unit{}
    case Nt.Wd.exp{_} _: Unit{}
    case Nt.Wd.none{} _: Unit{}
    case Nt.Wd.hdr{_, _} _: Unit{}
    case Nt.Wd.fwd{_} _: Unit{}
    case Nt.Wd.adr{_} _: Unit{}
    case Nt.Wd.num{_} _: Unit{}
    case Nt.Wd.arr{_, _, _, _} _: {==}
    case Nt.Wd.flat{_, _} _: Unit{}
    case Nt.Wd.slot{_, _} _: Unit{}
    case Nt.Wd.raw{_} _: Unit{}

def size.hdr(x: Nt.Wd) -> All(Nt.Hdr.size(x)):
  match x:
    case Nt.Wd.ptr{_, _, _, _}: Unit{}
    case Nt.Wd.ctor{_}: Unit{}
    case Nt.Wd.odd{_}: Unit{}
    case Nt.Wd.lab{_}: Unit{}
    case Nt.Wd.rfl{}: Unit{}
    case Nt.Wd.opq{}: Unit{}
    case Nt.Wd.nil{}: Unit{}
    case Nt.Wd.nat{_}: Unit{}
    case Nt.Wd.word{_, _}: Unit{}
    case Nt.Wd.u32{_}: Unit{}
    case Nt.Wd.fun{_}: Unit{}
    case Nt.Wd.exp{_}: Unit{}
    case Nt.Wd.none{}: Unit{}
    case Nt.Wd.hdr{_, _}: {==}
    case Nt.Wd.fwd{_}: Unit{}
    case Nt.Wd.adr{_}: Unit{}
    case Nt.Wd.num{_}: Unit{}
    case Nt.Wd.arr{_, _, _, _}: Unit{}
    case Nt.Wd.flat{_, _}: Unit{}
    case Nt.Wd.slot{_, _}: Unit{}
    case Nt.Wd.raw{_}: Unit{}

def size(t: Nt.Cell, x: Nt.Wd) -> All(Nt.Op.size.of(t, x)):
  match t:
    case Nt.Cell.ctor{_, _}: {==}
    case Nt.Cell.pair{_}: {==}
    case Nt.Cell.con{}: {==}
    case Nt.Cell.fun{}: size.hdr(x)
    case Nt.Cell.exp{}: size.hdr(x)
    case Nt.Cell.frame{}: size.hdr(x)

def value(o: Nt.Op, a: Nt.Arg.Of(Nt.Op.first(o)), b: Nt.Arg.Of(Nt.Op.second(o)), +x: Nt.Wd, +h: {Few(Nt.Arg.wd(Nt.Op.first(o), a, x)) == True{} : Bool}) -> All(Nt.Op.value(o, a, b)):
  match o a b h:
    case Nt.Op.prim{p} a0 b0 _: number.some(Nt.Prim.value(p, a0, b0))
    case Nt.Op.q1{} Nt.Ptr{t, +d, +a0, _} _ _: q1(t, d, a0)
    case Nt.Op.data{} Nt.Ptr{t, +d, +a0, +u} _ h0: ptr(t, d, a0, u, True{}, a0, u, h0)
    case Nt.Op.succ{} _ _ _: {==}
    case Nt.Op.cons{} w Nt.Bits{+n, +y} _: cons(Nt.Wd.bit(w), n, y)
    case Nt.Op.snoc{} w Nt.Bits{+n, +y} _: snoc(Nt.Wd.bit(w), n, y)
    case Nt.Op.to_u32{} Nt.Bits{+n, +w} _ _: to_u32(Nat.is_eq(n, 32n), Sd.Word.resize(n, 32n, w))
    case Nt.Op.label{} w _ _: label(Nt.Wd.name(w))
    case Nt.Op.build{} k n _: build(k, n)
    case Nt.Op.odd{} _ _ _: {==}
    case Nt.Op.move{} w a0 h0: move(w, a0, h0)
    case Nt.Op.adr{} w _ _: adr(Nt.Wd.at(w))
    case Nt.Op.fwd{} _ _ _: {==}
    case Nt.Op.size{} w Nt.Ptr{t, _, _, _} _: size(t, w)
    case Nt.Op.plus{} _ _ _: {==}
    case Nt.Op.minus{} +a0 +n _: fit(Nat.is_le(n, a0), Nt.Wd.adr{Nat.sub(a0, n)}, _ => {==})
    case Nt.Op.at{} a0 n _: place(Nt.Place.of(n, a0))
    case Nt.Op.span{} +a0 +n _: fit(Nat.is_le(n, a0), Nt.Wd.num{Nat.sub(a0, n)}, _ => {==})
    case Nt.Op.add{} _ _ _: {==}
    case Nt.Op.mul{} _ _ _: {==}
    case Nt.Op.sub{} +a0 +n _: fit(Nat.is_le(n, a0), Nt.Wd.num{Nat.sub(a0, n)}, _ => {==})
    case Nt.Op.half{} _ _ _: {==}
    case Nt.Op.words{} _ _ _: {==}
    case Nt.Op.slot{} _ _ _: {==}
    case Nt.Op.left{} r _ _: half(False{}, r)
    case Nt.Op.right{} r _ _: half(True{}, r)
    case Nt.Op.from{} Nt.Arr{_, _, _, _} _ _: {==}
    case Nt.Op.count{} Nt.Arr{_, _, k, _} _ _: number(Nt.Number.u32{U32.from_nat(Nt.Flat.size(k))})
    case Nt.Op.arr{} +a0 n _: arr(a0, Nt.Flat.log(1n+Nt.Flat.depth(), n))
    case Nt.Op.num{} _ _ _: {==}
    case Nt.Op.u32_of_num{} +n _ _: u32(Nat.is_eq(U32.to_nat(U32.from_nat(n)), n), U32.from_nat(n))
    case Nt.Op.share{} +w _ h0: fit(Nt.Wd.is_value(w), Nt.Wd.with_u(w, False{}), _ => with_u(w, False{}, h0))
    case Nt.Op.keep{} +w +v h0: fit(Nt.Wd.is_value(w) && Nt.Wd.is_value(v), Nt.Wd.with_u(w, Nt.Wd.u(w) && Nt.Wd.u(v)), _ => with_u(w, Nt.Wd.u(w) && Nt.Wd.u(v), h0))
    case Nt.Op.own{} +w +v h0: fit(Nt.Wd.has_room(w) && Nt.Wd.is_value(v), Nt.Wd.with_u(w, Nt.Wd.u(w) || Nt.Wd.u(v)), _ => with_u(w, Nt.Wd.u(w) || Nt.Wd.u(v), h0))
    case Nt.Op.fresh{} +w _ h0: fit(Nt.Wd.has_room(w), Nt.Wd.with_u(w, True{}), _ => with_u(w, True{}, h0))

# FACT: what o gives has few fields, when its first operand has few
def calc(+o: Nt.Op, +x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd, h: {Few(x) == True{} : Bool}, e: {Nt.Op.calc(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Few(w) == True{} : Bool}:
  Nc.calc(o, x, y, w, u => v => {Few(u) == True{} : Bool} -> {Few(w) == True{} : Bool}, e,
    +a => +b => ev => g => all.get(Nt.Op.value(o, a, b), w, ev, value(o, a, b, x, g)))(h)
