# Native: what an operation gives has few fields
# ==============================================
#
# The count of a word that an operation gives, by its value for operands of its shapes (calc.bend).

import Base
import ../impl.bend as Nt
import ../../../Shared/shared.bend as Sd
import ./calc.bend as Nc
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K

# a cell has fewer than 16 fields
def Few(w: Nt.Wd) -> Bool:
  Nat.is_lt(Nt.Wd.count(w), 16n)

def ptr(t: Nt.Cell, +d1: Bool, +a1: Nat, +u1: Bool, +d2: Bool, +a2: Nat, +u2: Bool,
  h: K.Yes(Few(Nt.Wd.ptr{t, d1, a1, u1}))) -> K.Yes(Few(Nt.Wd.ptr{t, d2, a2, u2})):
  match t h:
    case Nt.Cell.ctor{_, _} h0: h0
    case Nt.Cell.pair{_} _: {==}
    case Nt.Cell.con{} _: {==}
    case Nt.Cell.fun{} _: {==}
    case Nt.Cell.exp{} _: {==}
    case Nt.Cell.frame{} _: {==}

def with_u(w: Nt.Wd, +b: Bool, h: K.Yes(Few(w))) ->
  K.Yes(Few(Nt.Wd.with_u(w, b))):
  match w h:
    case Nt.Wd.ptr{t, _, _, _} h0:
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

def nat(m: Nat) -> K.Yes(Few(Nt.Wd.nat{m})):
  match m:
    case 0n: {==}
    case 1n+_: {==}

def word(m: Nat, +t: Word(m)) -> K.Yes(Few(Nt.Wd.word{m, t})):
  match m:
    case 0n: {==}
    case 1n+_: {==}

def number(num: Nt.Number) -> K.Yes(Few(Nt.Number.wd(num))):
  match num:
    case Nt.Number.nat{+m}: By.bool(Nt.Nat.fits(m), ok => K.Yes(Few(Nt.Wd.nat.if(ok, m))), nat(m), {==})
    case Nt.Number.u32{U32{_}}: {==}
    case Nt.Number.word{+m, +w0}: word(m, w0)

# the word that there may be has few fields
def All(m: Maybe<&2, Nt.Wd>) -> Data:
  match m:
    case Some{w}: K.Yes(Few(w))
    case None{}: Unit

def fit(b: Bool, -w: Nt.Wd, h: K.Yes(b) -> K.Yes(Few(w))) -> All(Nt.Op.fit(b, w)):
  match b:
    case True{}: h({==})
    case False{}: Unit{}

def half(up: Bool, r: Nt.Arr) -> All(Nt.Arr.half(up, r)):
  match up r:
    case True{} Nt.Arr{_, _, 0n, _}: Unit{}
    case True{} Nt.Arr{_, _, 1n+_, _}: {==}
    case False{} Nt.Arr{_, _, 0n, _}: Unit{}
    case False{} Nt.Arr{_, _, 1n+_, _}: {==}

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

def value(o: Nt.Op, a: Nt.Arg.Of(Nt.Op.first(o)), b: Nt.Arg.Of(Nt.Op.second(o)), +x: Nt.Wd, +h: K.Yes(Few(Nt.Arg.wd(Nt.Op.first(o), a, x)))) -> All(Nt.Op.value(o, a, b)):
  match o a b h:
    case Nt.Op.prim{p} a0 b0 _: By.maybe(Nt.Number, Nt.Prim.value(p, a0, b0), m => All(Nt.Number.some(m)), Unit{}, r2 => number(r2))
    case Nt.Op.q1{} Nt.Ptr{t, +d, +a0, _} _ _: {\{Nt.Cell.ctor: _ => _ => Unit{}; \{Nt.Cell.pair: _ => {==}; \{Nt.Cell.con: Unit{}; \{Nt.Cell.fun: Unit{}; \{Nt.Cell.exp: Unit{}; \{Nt.Cell.frame: Unit{}; \{}}}}}}} : @t2: Nt.Cell -> All(Nt.Cell.q1(t2, d, a0))}(t)
    case Nt.Op.data{} Nt.Ptr{t, +d, +a0, +u} _ h0: ptr(t, d, a0, u, True{}, a0, u, h0)
    case Nt.Op.succ{} _ _ _: {==}
    case Nt.Op.cons{} w Nt.Bits{+n, +y} _: By.maybe(Bool, Nt.Wd.bit(w), m2 => All(Nt.Op.cons.of(m2, n, y)), Unit{}, _ => {==})
    case Nt.Op.snoc{} w Nt.Bits{+n, +y} _: By.maybe(Bool, Nt.Wd.bit(w), m3 => All(Nt.Op.snoc.of(m3, n, y)), Unit{}, _ => {==})
    case Nt.Op.to_u32{} Nt.Bits{+n, +w} _ _: By.bool(Nat.is_eq(n, 32n), b2 => All(Nt.Op.to_u32.if(b2, Sd.Word.resize(n, 32n, w))), {==}, Unit{})
    case Nt.Op.label{} w _ _: By.maybe(List<&2, Word(8n)>, Nt.Wd.name(w), m4 => All(Maybe.map(&2, List<&2, Word(8n)>, Nt.Wd, k2 => Nt.Wd.lab{k2}, m4)), Unit{}, _ => {==})
    case Nt.Op.build{} +k +n _: By.nat(n, n2 => All(Nt.Op.build.of(k, n2)), {==}, +p2 => fit(Nat.is_lt(p2, 15n), Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+p2}, False{}, 0n, False{}}, h2 => h2))
    case Nt.Op.odd{} _ _ _: {==}
    case Nt.Op.move{} w a0 h0: {\{Nt.Wd.ptr: t3 => +d2 => b4 => +u3 => h02 => ptr(t3, d2, b4, u3, d2, a0, u3, h02); \{Nt.Wd.ctor: _ => _ => Unit{}; \{Nt.Wd.odd: _ => _ => Unit{}; \{Nt.Wd.lab: _ => _ => Unit{}; \{Nt.Wd.rfl: _ => Unit{}; \{Nt.Wd.opq: _ => Unit{}; \{Nt.Wd.nil: _ => Unit{}; \{Nt.Wd.nat: _ => _ => Unit{}; \{Nt.Wd.word: _ => _ => _ => Unit{}; \{Nt.Wd.u32: _ => _ => Unit{}; \{Nt.Wd.fun: _ => _ => Unit{}; \{Nt.Wd.exp: _ => _ => Unit{}; \{Nt.Wd.none: _ => Unit{}; \{Nt.Wd.hdr: _ => _ => _ => Unit{}; \{Nt.Wd.fwd: _ => _ => Unit{}; \{Nt.Wd.adr: _ => _ => Unit{}; \{Nt.Wd.num: _ => _ => Unit{}; \{Nt.Wd.arr: _ => _ => _ => _ => _ => {==}; \{Nt.Wd.flat: _ => _ => _ => Unit{}; \{Nt.Wd.slot: _ => _ => _ => Unit{}; \{Nt.Wd.raw: _ => _ => Unit{}; \{}}}}}}}}}}}}}}}}}}}}}} : @w2: Nt.Wd -> @+h3: K.Yes(Few(w2)) -> All(Nt.Wd.move(w2, a0))}(w, h0)
    case Nt.Op.adr{} w _ _: By.maybe(Nat, Nt.Wd.at(w), m5 => All(Maybe.map(&2, Nat, Nt.Wd, a2 => Nt.Wd.adr{a2}, m5)), Unit{}, _ => {==})
    case Nt.Op.fwd{} _ _ _: {==}
    case Nt.Op.size{} w Nt.Ptr{t, _, _, _} _: {\{Nt.Cell.ctor: _ => _ => {==}; \{Nt.Cell.pair: _ => {==}; \{Nt.Cell.con: {==}; \{Nt.Cell.fun: size.hdr(w); \{Nt.Cell.exp: size.hdr(w); \{Nt.Cell.frame: size.hdr(w); \{}}}}}}} : @t4: Nt.Cell -> All(Nt.Op.size.of(t4, w))}(t)
    case Nt.Op.plus{} _ _ _: {==}
    case Nt.Op.minus{} +a0 +n _: fit(Nat.is_le(n, a0), Nt.Wd.adr{Nat.sub(a0, n)}, _ => {==})
    case Nt.Op.at{} a0 +n _: {\{Nt.Place: _ => _ => {==}; \{}} : @p3: Nt.Place -> K.Yes(Few(Nt.Place.adr(p3)))}(Nt.Place.of(n, a0))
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
    case Nt.Op.count{} Nt.Arr{_, _, +k, _} _ _: number(Nt.Number.u32{U32.from_nat(Nt.Flat.size(k))})
    case Nt.Op.arr{} +a0 +n _: By.maybe(Nat, Nt.Flat.log(1n+Nt.Flat.depth(), n), m6 => All(Maybe.map(&2, Nat, Nt.Wd, k3 => Nt.Wd.arr{a0, 0n, k3, True{}}, m6)), Unit{}, _ => {==})
    case Nt.Op.num{} _ _ _: {==}
    case Nt.Op.u32_of_num{} +n _ _: {\{True: \{U32: _ => {==}; \{}}; \{False: \{U32: _ => Unit{}; \{}}; \{}}} : @b3: Bool -> @u2: U32 -> All(Nt.Op.u32.of(b3, u2))}(Nat.is_eq(U32.to_nat(U32.from_nat(n)), n), U32.from_nat(n))
    case Nt.Op.share{} +w _ h0: fit(Nt.Wd.is_value(w), Nt.Wd.with_u(w, False{}), _ => with_u(w, False{}, h0))
    case Nt.Op.keep{} +w +v h0: fit(Nt.Wd.is_value(w) && Nt.Wd.is_value(v), Nt.Wd.with_u(w, Nt.Wd.u(w) && Nt.Wd.u(v)), _ => with_u(w, Nt.Wd.u(w) && Nt.Wd.u(v), h0))
    case Nt.Op.own{} +w +v h0: fit(Nt.Wd.has_room(w) && Nt.Wd.is_value(v), Nt.Wd.with_u(w, Nt.Wd.u(w) || Nt.Wd.u(v)), _ => with_u(w, Nt.Wd.u(w) || Nt.Wd.u(v), h0))
    case Nt.Op.fresh{} +w _ h0: fit(Nt.Wd.has_room(w), Nt.Wd.with_u(w, True{}), _ => with_u(w, True{}, h0))

def all.get(-m: Maybe<&2, Nt.Wd>, -w: Nt.Wd, e: {m == Some{w} : Maybe<&2, Nt.Wd>}, a: All(m)) -> {Few(w) == True{} : Bool}:
  %e : All(_)
  a

# FACT: what o gives has few fields, when its first operand has few
def calc(+o: Nt.Op, +x: Nt.Wd, +y: Nt.Wd, +w: Nt.Wd, h: {Few(x) == True{} : Bool}, e: {Nt.Op.calc(o, x, y) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Few(w) == True{} : Bool}:
  Nc.calc(o, x, y, w, u => v => {Few(u) == True{} : Bool} -> {Few(w) == True{} : Bool}, e,
    +a => +b => ev => g => all.get(Nt.Op.value(o, a, b), w, ev, value(o, a, b, x, g)))(h)
