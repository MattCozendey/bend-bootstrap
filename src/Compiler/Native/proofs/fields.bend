# Native: the fields of a word
# ============================
#
# A field of a constructor is a word of its cell, what is below a Succ, the bit or the rest of a
# Word, or the bits of a U32. No other word has a field.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Program/impl.bend as Pg
import ../impl.bend as Nt
import ../../../Shared/proofs/kit.bend as K
import ../../Select/proofs/terms.bend as Te
import ../../Spirv/Link/proofs/terms.bend as Te2

def ok(b: Bool, -m: List<&2, Nt.Wd>, -pages: Nat, -x: Nt.Wd, -i: Nat, -w: Nt.Wd, e: {Nt.Exp.field.if(b, m, pages, x, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> K.Yes(b):
  match b:
    case True{}:
      {==}
    case False{}:
      K.none.some(Nt.Wd, K.Yes(False{}), w, e)

# what a test that holds gives
def had(b: Bool, -m: List<&2, Nt.Wd>, -pages: Nat, -x: Nt.Wd, -i: Nat, -w: Nt.Wd, e: {Nt.Exp.field.if(b, m, pages, x, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.Exp.field.if(True{}, m, pages, x, i) == Some{w} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      e
    case False{}:
      K.none.some(Nt.Wd, {Nt.Exp.field.if(True{}, m, pages, x, i) == Some{w} : Maybe<&2, Nt.Wd>}, w, e)

# FACT: G holds for a word, a field of it and its word, when it does for each of these
def field(+k: List<&2, Word(8n)>, +x: Nt.Wd, +i: Nat, -m: List<&2, Nt.Wd>, -pages: Nat, +w: Nt.Wd, -G: Nt.Wd -> Nat -> Nt.Wd -> Type, +e: {Nt.Exp.field.run(m, pages, k, Some{x}, i) == Some{w} : Maybe<&2, Nt.Wd>},
  cell: @+j: List<&2, Word(8n)> -> @+c: Nat -> @+d: Bool -> @+a: Nat -> @+u: Bool -> @+e: {Nt.Mem.load(m, pages, Te.ptr.ctor(j, c, d, a, u), i) == Some{w} : Maybe<&2, Nt.Wd>} -> G(Te.ptr.ctor(j, c, d, a, u), i, w),
  succ: @+n: Nat -> @+ek: K.Yes(Te2.is_eq.succ(k)) -> G(Nt.Wd.nat{1n+n}, 0n, Nt.Wd.nat{n}),
  bit: @+c: Nat -> @+b: Bool -> @+y: Word(c) -> @+ek: K.Yes(Te2.is_eq.wcon(k)) -> G(Nt.Wd.word{1n+c, WCon{b, y}}, 0n, Nt.Wd.ctor{Nt.Name.bool(b)}),
  rest: @+c: Nat -> @+b: Bool -> @+y: Word(c) -> @+ek: K.Yes(Te2.is_eq.wcon(k)) -> G(Nt.Wd.word{1n+c, WCon{b, y}}, 1n, Nt.Wd.word{c, y}),
  u32: @+y: Word(32n) -> @+ek: K.Yes(Te2.is_eq.u32(k)) -> G(Nt.Wd.u32{y}, 0n, Nt.Wd.word{32n, y})) -> G(x, i, w):
  match x:
    case Nt.Wd.ptr{Nt.Cell.ctor{+j, +c}, +d, +a, +u}:
      cell(j)(c)(d)(a)(u)(had(Sd.Name.is_eq(j, k) && Nat.is_lt(i, c), m, pages, Te.ptr.ctor(j, c, d, a, u), i, w, e))
    case Nt.Wd.ptr{Nt.Cell.pair{_}, _, _, _}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.ctor{+j}:
      K.lt.zero(G(x, i, w), i, K.and.r(Sd.Name.is_eq(j, k), Nat.is_lt(i, 0n), ok(Sd.Name.is_eq(j, k) && Nat.is_lt(i, 0n), m, pages, x, i, w, e)))
    case Nt.Wd.odd{+j}:
      K.lt.zero(G(x, i, w), i, K.and.r(Sd.Name.is_eq(j, k), Nat.is_lt(i, 0n), ok(Sd.Name.is_eq(j, k) && Nat.is_lt(i, 0n), m, pages, x, i, w, e)))
    case Nt.Wd.nat{0n}:
      K.lt.zero(G(x, i, w), i, K.and.r(Te2.is_eq.zero(k), Nat.is_lt(i, 0n), ok(Te2.is_eq.zero(k) && Nat.is_lt(i, 0n), m, pages, x, i, w, e)))
    case Nt.Wd.nat{1n++n}:
      match i:
        case 0n:
          %K.some.inj(Nt.Wd, Nt.Wd.nat{n}, w, had(Te2.is_eq.succ(k) && True{}, m, pages, Nt.Wd.nat{1n+n}, 0n, w, e)) : G(Nt.Wd.nat{1n+n}, 0n, _)
          succ(n)(K.and.l(Te2.is_eq.succ(k), True{}, ok(Te2.is_eq.succ(k) && True{}, m, pages, Nt.Wd.nat{1n+n}, 0n, w, e)))
        case 1n++j:
          K.lt.zero(G(Nt.Wd.nat{1n+n}, 1n+j, w), j, K.and.r(Te2.is_eq.succ(k), Nat.is_lt(j, 0n), ok(Te2.is_eq.succ(k) && Nat.is_lt(j, 0n), m, pages, Nt.Wd.nat{1n+n}, 1n+j, w, e)))
    case Nt.Wd.word{0n, WNil{}}:
      K.lt.zero(G(x, i, w), i, K.and.r(Te2.is_eq.wnil(k), Nat.is_lt(i, 0n), ok(Te2.is_eq.wnil(k) && Nat.is_lt(i, 0n), m, pages, x, i, w, e)))
    case Nt.Wd.word{1n++c, WCon{+b, +y}}:
      match i:
        case 0n:
          %K.some.inj(Nt.Wd, Nt.Wd.ctor{Nt.Name.bool(b)}, w, had(Te2.is_eq.wcon(k) && True{}, m, pages, Nt.Wd.word{1n+c, WCon{b, y}}, 0n, w, e)) : G(Nt.Wd.word{1n+c, WCon{b, y}}, 0n, _)
          bit(c)(b)(y)(K.and.l(Te2.is_eq.wcon(k), True{}, ok(Te2.is_eq.wcon(k) && True{}, m, pages, Nt.Wd.word{1n+c, WCon{b, y}}, 0n, w, e)))
        case 1n:
          %K.some.inj(Nt.Wd, Nt.Wd.word{c, y}, w, had(Te2.is_eq.wcon(k) && True{}, m, pages, Nt.Wd.word{1n+c, WCon{b, y}}, 1n, w, e)) : G(Nt.Wd.word{1n+c, WCon{b, y}}, 1n, _)
          rest(c)(b)(y)(K.and.l(Te2.is_eq.wcon(k), True{}, ok(Te2.is_eq.wcon(k) && True{}, m, pages, Nt.Wd.word{1n+c, WCon{b, y}}, 1n, w, e)))
        case 2n++j:
          K.lt.zero(G(Nt.Wd.word{1n+c, WCon{b, y}}, 2n+j, w), j, K.and.r(Te2.is_eq.wcon(k), Nat.is_lt(j, 0n), ok(Te2.is_eq.wcon(k) && Nat.is_lt(j, 0n), m, pages, Nt.Wd.word{1n+c, WCon{b, y}}, 2n+j, w, e)))
    case Nt.Wd.u32{+y}:
      match i:
        case 0n:
          %K.some.inj(Nt.Wd, Nt.Wd.word{32n, y}, w, had(Te2.is_eq.u32(k) && True{}, m, pages, Nt.Wd.u32{y}, 0n, w, e)) : G(Nt.Wd.u32{y}, 0n, _)
          u32(y)(K.and.l(Te2.is_eq.u32(k), True{}, ok(Te2.is_eq.u32(k) && True{}, m, pages, Nt.Wd.u32{y}, 0n, w, e)))
        case 1n++j:
          K.lt.zero(G(Nt.Wd.u32{y}, 1n+j, w), j, K.and.r(Te2.is_eq.u32(k), Nat.is_lt(j, 0n), ok(Te2.is_eq.u32(k) && Nat.is_lt(j, 0n), m, pages, Nt.Wd.u32{y}, 1n+j, w, e)))
    case Nt.Wd.lab{_}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.rfl{}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.opq{}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.nil{}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.fun{_}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.exp{_}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.none{}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.hdr{_, _}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.fwd{_}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.adr{_}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.num{_}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.slot{_, _}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.raw{_}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.flat{_, _}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
    case Nt.Wd.arr{_, _, _, _}:
      K.none.some(Nt.Wd, G(x, i, w), w, e)
