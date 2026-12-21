import Base
import ../../Shared/shared.bend as Sd
import ../i32/impl.bend as Old
import ./facts.bend as F

# Decoding: lengths
# =================
#
# Each value that the old decoder (Wasm/i32/impl.bend) reads leaves no more bytes than
# it was given (F.Sh). The decoder reads an expression with the fuel of the
# length of its section, and an item of a section starts in its content, so
# that fuel suffices for each (decode_instrs.bend).

def le.zero(n: Nat) -> {Nat.is_le(0n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def leb.if(last: Bool, ok: Bool, +x: U32, +rest: List<&2, Word(8n)>, -more: List<&2, Word(8n)> -> Maybe<&2, Old.Wasm.Decoded<U32>>,
  +y: U32, +r: List<&2, Word(8n)>,
  hm: @y2:U32 -> @r2:List<&2, Word(8n)> -> {more(rest) == Some{Old.Wasm.Decoded{y2, r2}} : Maybe<&2, Old.Wasm.Decoded<U32>>} -> {Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool},
  h: {Old.Wasm.decode.leb.if(last, ok, x, rest, more) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
) -> {Nat.is_le(F.len(r), F.len(rest)) == True{} : Bool}:
  match last:
    case True{}:
      F.sh.keep(U32, ok, x, rest, y, r, h)
    case False{}:
      hm(y, r, h)

def leb.more(-G: Type, +v: U32, m: Maybe<&2, Old.Wasm.Decoded<U32>>, +y: U32, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.leb.more(v, m) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>},
  k: @x:U32 -> {m == Some{Old.Wasm.Decoded{x, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>} -> G
) -> G:
  match m:
    case None{}:
      F.none.some(Old.Wasm.Decoded<U32>, G, Old.Wasm.Decoded{y, r}, h)
    case Some{Old.Wasm.Decoded{+x, +r1}}:
      F.od.inj(U32, G, U32.or(U32.and(v, 127), U32.shln(x, 7n)), r1, y, r, h, +ey => +er =>
        k(x, Equal.cong(List<&2, Word(8n)>, Maybe<&2, Old.Wasm.Decoded<U32>>, l => Some{Old.Wasm.Decoded{x, l}}, r1, r, er)))

# uN
def uleb(n: Nat, bs: List<&2, Word(8n)>, +y: U32, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.uleb(n, bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  match n:
    case 0n:
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
        case Con{+b, +rest}:
          +v = Sd.Byte.to_u32(b)
          F.le.succ(F.len(r), F.len(rest), leb.if(U32.is_lt(v, 128), U32.is_lt(v, U32.shln(1, 0n)), v, rest, r2 => None{}, y, r,
            +y2 => +r2 => +e => F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool}, Old.Wasm.Decoded{y2, r2}, e), h))
    case 1n:
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
        case Con{+b, +rest}:
          +v = Sd.Byte.to_u32(b)
          F.le.succ(F.len(r), F.len(rest), leb.if(U32.is_lt(v, 128), U32.is_lt(v, U32.shln(1, 1n)), v, rest, r2 => None{}, y, r,
            +y2 => +r2 => +e => F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool}, Old.Wasm.Decoded{y2, r2}, e), h))
    case 2n:
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
        case Con{+b, +rest}:
          +v = Sd.Byte.to_u32(b)
          F.le.succ(F.len(r), F.len(rest), leb.if(U32.is_lt(v, 128), U32.is_lt(v, U32.shln(1, 2n)), v, rest, r2 => None{}, y, r,
            +y2 => +r2 => +e => F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool}, Old.Wasm.Decoded{y2, r2}, e), h))
    case 3n:
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
        case Con{+b, +rest}:
          +v = Sd.Byte.to_u32(b)
          F.le.succ(F.len(r), F.len(rest), leb.if(U32.is_lt(v, 128), U32.is_lt(v, U32.shln(1, 3n)), v, rest, r2 => None{}, y, r,
            +y2 => +r2 => +e => F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool}, Old.Wasm.Decoded{y2, r2}, e), h))
    case 4n:
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
        case Con{+b, +rest}:
          +v = Sd.Byte.to_u32(b)
          F.le.succ(F.len(r), F.len(rest), leb.if(U32.is_lt(v, 128), U32.is_lt(v, U32.shln(1, 4n)), v, rest, r2 => None{}, y, r,
            +y2 => +r2 => +e => F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool}, Old.Wasm.Decoded{y2, r2}, e), h))
    case 5n:
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
        case Con{+b, +rest}:
          +v = Sd.Byte.to_u32(b)
          F.le.succ(F.len(r), F.len(rest), leb.if(U32.is_lt(v, 128), U32.is_lt(v, U32.shln(1, 5n)), v, rest, r2 => None{}, y, r,
            +y2 => +r2 => +e => F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool}, Old.Wasm.Decoded{y2, r2}, e), h))
    case 6n:
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
        case Con{+b, +rest}:
          +v = Sd.Byte.to_u32(b)
          F.le.succ(F.len(r), F.len(rest), leb.if(U32.is_lt(v, 128), U32.is_lt(v, U32.shln(1, 6n)), v, rest, r2 => None{}, y, r,
            +y2 => +r2 => +e => F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool}, Old.Wasm.Decoded{y2, r2}, e), h))
    case 7n:
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
        case Con{+b, +rest}:
          +v = Sd.Byte.to_u32(b)
          F.le.succ(F.len(r), F.len(rest), leb.if(U32.is_lt(v, 128), U32.is_lt(v, U32.shln(1, 7n)), v, rest, r2 => None{}, y, r,
            +y2 => +r2 => +e => F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool}, Old.Wasm.Decoded{y2, r2}, e), h))
    case 8n+(+p):
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
        case Con{+b, +rest}:
          +v = Sd.Byte.to_u32(b)
          F.le.succ(F.len(r), F.len(rest), leb.if(U32.is_lt(v, 128), True{}, v, rest,
            r2 => Old.Wasm.decode.leb.more(v, Old.Wasm.decode.uleb(1n+p, r2)), y, r,
            +y2 => +r2 => +e => leb.more({Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool}, v, Old.Wasm.decode.uleb(1n+p, rest), y2, r2, e,
              +x => +e2 => uleb(1n+p, rest, x, r2, e2)), h))

# sN
def sleb(n: Nat, bs: List<&2, Word(8n)>, +y: U32, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.sleb(n, bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  match n:
    case 0n:
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
        case Con{+b, +rest}:
          +v = Sd.Byte.to_u32(b)
          F.le.succ(F.len(r), F.len(rest), leb.if(U32.is_lt(v, 128), Old.Wasm.decode.sleb.last(0n, v), Old.Wasm.decode.sleb.sign(v), rest, r2 => None{}, y, r,
            +y2 => +r2 => +e => F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool}, Old.Wasm.Decoded{y2, r2}, e), h))
    case 1n:
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
        case Con{+b, +rest}:
          +v = Sd.Byte.to_u32(b)
          F.le.succ(F.len(r), F.len(rest), leb.if(U32.is_lt(v, 128), Old.Wasm.decode.sleb.last(1n, v), Old.Wasm.decode.sleb.sign(v), rest, r2 => None{}, y, r,
            +y2 => +r2 => +e => F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool}, Old.Wasm.Decoded{y2, r2}, e), h))
    case 2n:
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
        case Con{+b, +rest}:
          +v = Sd.Byte.to_u32(b)
          F.le.succ(F.len(r), F.len(rest), leb.if(U32.is_lt(v, 128), Old.Wasm.decode.sleb.last(2n, v), Old.Wasm.decode.sleb.sign(v), rest, r2 => None{}, y, r,
            +y2 => +r2 => +e => F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool}, Old.Wasm.Decoded{y2, r2}, e), h))
    case 3n:
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
        case Con{+b, +rest}:
          +v = Sd.Byte.to_u32(b)
          F.le.succ(F.len(r), F.len(rest), leb.if(U32.is_lt(v, 128), Old.Wasm.decode.sleb.last(3n, v), Old.Wasm.decode.sleb.sign(v), rest, r2 => None{}, y, r,
            +y2 => +r2 => +e => F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool}, Old.Wasm.Decoded{y2, r2}, e), h))
    case 4n:
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
        case Con{+b, +rest}:
          +v = Sd.Byte.to_u32(b)
          F.le.succ(F.len(r), F.len(rest), leb.if(U32.is_lt(v, 128), Old.Wasm.decode.sleb.last(4n, v), Old.Wasm.decode.sleb.sign(v), rest, r2 => None{}, y, r,
            +y2 => +r2 => +e => F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool}, Old.Wasm.Decoded{y2, r2}, e), h))
    case 5n:
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
        case Con{+b, +rest}:
          +v = Sd.Byte.to_u32(b)
          F.le.succ(F.len(r), F.len(rest), leb.if(U32.is_lt(v, 128), Old.Wasm.decode.sleb.last(5n, v), Old.Wasm.decode.sleb.sign(v), rest, r2 => None{}, y, r,
            +y2 => +r2 => +e => F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool}, Old.Wasm.Decoded{y2, r2}, e), h))
    case 6n:
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
        case Con{+b, +rest}:
          +v = Sd.Byte.to_u32(b)
          F.le.succ(F.len(r), F.len(rest), leb.if(U32.is_lt(v, 128), Old.Wasm.decode.sleb.last(6n, v), Old.Wasm.decode.sleb.sign(v), rest, r2 => None{}, y, r,
            +y2 => +r2 => +e => F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool}, Old.Wasm.Decoded{y2, r2}, e), h))
    case 7n:
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
        case Con{+b, +rest}:
          +v = Sd.Byte.to_u32(b)
          F.le.succ(F.len(r), F.len(rest), leb.if(U32.is_lt(v, 128), Old.Wasm.decode.sleb.last(7n, v), Old.Wasm.decode.sleb.sign(v), rest, r2 => None{}, y, r,
            +y2 => +r2 => +e => F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool}, Old.Wasm.Decoded{y2, r2}, e), h))
    case 8n+(+p):
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
        case Con{+b, +rest}:
          +v = Sd.Byte.to_u32(b)
          F.le.succ(F.len(r), F.len(rest), leb.if(U32.is_lt(v, 128), True{}, Old.Wasm.decode.sleb.sign(v), rest,
            r2 => Old.Wasm.decode.leb.more(v, Old.Wasm.decode.sleb(1n+p, r2)), y, r,
            +y2 => +r2 => +e => leb.more({Nat.is_le(F.len(r2), F.len(rest)) == True{} : Bool}, v, Old.Wasm.decode.sleb(1n+p, rest), y2, r2, e,
              +x => +e2 => sleb(1n+p, rest, x, r2, e2)), h))

def u32(+bs: List<&2, Word(8n)>, +y: U32, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.u32(bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  uleb(32n, bs, y, r, h)

# a byte of the value b
def byte(+b: U32, bs: List<&2, Word(8n)>, +y: U32, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.byte(b, bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  match bs:
    case Nil{}:
      F.none.some(Old.Wasm.Decoded<U32>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
    case Con{+c, +rest}:
      F.le.succ(F.len(r), F.len(rest), F.sh.keep(U32, U32.is_eq(b, Sd.Byte.to_u32(c)), Sd.Byte.to_u32(c), rest, y, r, h))

def count.if(z: Bool, +n: U32, +r1: List<&2, Word(8n)>, +y: Nat, +r: List<&2, Word(8n)>,
  +h: {Old.Wasm.decode.count.if(z, n, r1) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<Nat>>}
) -> {Nat.is_le(F.len(r), F.len(r1)) == True{} : Bool}:
  match z:
    case True{}:
      F.od.inj(Nat, {Nat.is_le(F.len(r), F.len(r1)) == True{} : Bool}, U32.to_nat(n), r1, y, r, h, +ey => +er =>
        %er : {Nat.is_le(F.len(_), F.len(r1)) == True{} : Bool}
        F.le.refl(F.len(r1)))
    case False{}:
      F.none.some(Old.Wasm.Decoded<Nat>, {Nat.is_le(F.len(r), F.len(r1)) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)

# the length of a list
def count(+bs: List<&2, Word(8n)>, +y: Nat, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.count(bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<Nat>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  F.sh.bind(U32, Nat, bs, Old.Wasm.decode.u32(bs), +n => +r => Old.Wasm.decode.count.if(Old.Wasm.has(r, n), n, r), y, r,
    +o => +r1 => +e => u32(bs, o, r1, e), +o => +r1 => +e => count.if(Old.Wasm.has(r1, o), o, r1, y, r, e), h)

# n bytes: what is left, and what is taken
def take(n: Nat, +bs: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.take(n, bs) == Some{Old.Wasm.Decoded{c, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  match n:
    case 0n:
      F.od.inj(List<&2, Word(8n)>, {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}, Nil{}, bs, c, r, h, +ec => +er =>
        %er : {Nat.is_le(F.len(_), F.len(bs)) == True{} : Bool}
        F.le.refl(F.len(bs)))
    case 1n+(+p):
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<List<&2, Word(8n)>>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{c, r}, h)
        case Con{+b, +rest}:
          F.ocons.inv(Word(8n), {Nat.is_le(F.len(r), F.len(Con{b, rest})) == True{} : Bool}, b, Old.Wasm.decode.take(p, rest), c, r, h,
            +ys => +r1 => +em => +ec => +er =>
              %er : {Nat.is_le(F.len(_), F.len(Con{b, rest})) == True{} : Bool}
              F.le.succ(F.len(r1), F.len(rest), take(p, rest, ys, r1, em)))

def take.len(n: Nat, +bs: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.take(n, bs) == Some{Old.Wasm.Decoded{c, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>}
) -> {Nat.is_le(F.len(c), F.len(bs)) == True{} : Bool}:
  match n:
    case 0n:
      F.od.inj(List<&2, Word(8n)>, {Nat.is_le(F.len(c), F.len(bs)) == True{} : Bool}, Nil{}, bs, c, r, h, +ec => +er =>
        %ec : {Nat.is_le(F.len(_), F.len(bs)) == True{} : Bool}
        le.zero(F.len(bs)))
    case 1n+(+p):
      match bs:
        case Nil{}:
          F.none.some(Old.Wasm.Decoded<List<&2, Word(8n)>>, {Nat.is_le(F.len(c), 0n) == True{} : Bool}, Old.Wasm.Decoded{c, r}, h)
        case Con{+b, +rest}:
          F.ocons.inv(Word(8n), {Nat.is_le(F.len(c), F.len(Con{b, rest})) == True{} : Bool}, b, Old.Wasm.decode.take(p, rest), c, r, h,
            +ys => +r1 => +em => +ec => +er =>
              %ec : {Nat.is_le(F.len(_), F.len(Con{b, rest})) == True{} : Bool}
              take.len(p, rest, ys, r1, em))

# a list of bytes
def bytes(+bs: List<&2, Word(8n)>, +y: List<&2, Word(8n)>, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.bytes(bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  F.sh.bind(Nat, List<&2, Word(8n)>, bs, Old.Wasm.decode.count(bs), n => r => Old.Wasm.decode.take(n, r), y, r,
    +o => +r1 => +e => count(bs, o, r1, e), +o => +r1 => +e => take(o, r1, y, r, e), h)

# a memory index, 0
def memidx(+bs: List<&2, Word(8n)>, +y: U32, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.memidx(bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  F.sh.bind(U32, U32, bs, Old.Wasm.decode.u32(bs), +x => r => Old.Wasm.decode.keep(U32, U32.is_zero(x), x, r), y, r,
    +o => +r1 => +e => u32(bs, o, r1, e), +o => +r1 => +e => F.sh.keep(U32, U32.is_zero(o), o, r1, y, r, e), h)

def done(-A: Data, +x: A, +r1: List<&2, Word(8n)>, +y: A, +r: List<&2, Word(8n)>,
  +h: {Some{Old.Wasm.Decoded{x, r1}} == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<A>>}
) -> {Nat.is_le(F.len(r), F.len(r1)) == True{} : Bool}:
  F.od.inj(A, {Nat.is_le(F.len(r), F.len(r1)) == True{} : Bool}, x, r1, y, r, h, +ex => +er =>
    %er : {Nat.is_le(F.len(_), F.len(r1)) == True{} : Bool}
    F.le.refl(F.len(r1)))

# a group of locals
def local(+bs: List<&2, Word(8n)>, +y: U32, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.local(bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<U32>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  F.sh.bind(U32, U32, bs, Old.Wasm.decode.u32(bs),
    n => r => Old.Wasm.decode.bind(U32, U32, Old.Wasm.decode.byte(127, r), t => r2 => Some{Old.Wasm.Decoded{n, r2}}), y, r,
    +o => +r1 => +e => u32(bs, o, r1, e),
    +o => +r1 => +e => F.sh.bind(U32, U32, r1, Old.Wasm.decode.byte(127, r1), t => r2 => Some{Old.Wasm.Decoded{o, r2}}, y, r,
      +o2 => +r2 => +e2 => byte(127, r1, o2, r2, e2), +o2 => +r2 => +e2 => done(U32, o, r2, y, r, e2), e), h)

# n items, each of which leaves no more bytes than it was given
def items(~B: Data, ~d: List<&2, Word(8n)> -> Maybe<&2, Old.Wasm.Decoded<B>>,
  ~hs: @bs:List<&2, Word(8n)> -> @o:B -> @r:List<&2, Word(8n)> -> {d(bs) == Some{Old.Wasm.Decoded{o, r}} : Maybe<&2, Old.Wasm.Decoded<B>>} ->
    {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool},
  n: Nat, +bs: List<&2, Word(8n)>, +os: List<&2, B>, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.items(~B, ~d, n, bs) == Some{Old.Wasm.Decoded{os, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, B>>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  match n:
    case 0n:
      done(List<&2, B>, Nil{}, bs, os, r, h)
    case 1n+(+p):
      F.sh.bind(B, List<&2, B>, bs, d(bs), x => r => Old.Wasm.decode.cons(B, x, Old.Wasm.decode.items(~B, ~d, p, r)), os, r,
        +o => +r1 => +e => hs(bs, o, r1, e),
        +o => +r1 => +e => F.ocons.inv(B, {Nat.is_le(F.len(r), F.len(r1)) == True{} : Bool}, o, Old.Wasm.decode.items(~B, ~d, p, r1), os, r, e,
          +ys => +r2 => +em => +eo => +er =>
            %er : {Nat.is_le(F.len(_), F.len(r1)) == True{} : Bool}
            items(~B, ~d, ~hs, p, r1, ys, r2, em)), h)

# a list of items
def vec(~B: Data, ~d: List<&2, Word(8n)> -> Maybe<&2, Old.Wasm.Decoded<B>>,
  ~hs: @bs:List<&2, Word(8n)> -> @o:B -> @r:List<&2, Word(8n)> -> {d(bs) == Some{Old.Wasm.Decoded{o, r}} : Maybe<&2, Old.Wasm.Decoded<B>>} ->
    {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool},
  +bs: List<&2, Word(8n)>, +os: List<&2, B>, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.vec(~B, ~d, bs) == Some{Old.Wasm.Decoded{os, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, B>>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  F.sh.bind(Nat, List<&2, B>, bs, Old.Wasm.decode.count(bs), n => r => Old.Wasm.decode.items(~B, ~d, n, r), os, r,
    +o => +r1 => +e => count(bs, o, r1, e), +o => +r1 => +e => items(~B, ~d, ~hs, o, r1, os, r, e), h)

# a name
def name(+bs: List<&2, Word(8n)>, +y: List<&2, Word(8n)>, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.name(bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<List<&2, Word(8n)>>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  F.sh.bind(List<&2, Word(8n)>, List<&2, Word(8n)>, bs, Old.Wasm.decode.bytes(bs), +xs => r => Old.Wasm.decode.keep(List<&2, Word(8n)>, Old.Wasm.is_ascii(xs), xs, r), y, r,
    +o => +r1 => +e => bytes(bs, o, r1, e), +o => +r1 => +e => F.sh.keep(List<&2, Word(8n)>, Old.Wasm.is_ascii(o), o, r1, y, r, e), h)

# a result type: i32s
def i32s(+bs: List<&2, Word(8n)>, +y: Nat, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.i32s(bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<Nat>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  F.sh.bind(List<&2, Word(8n)>, Nat, bs, Old.Wasm.decode.bytes(bs), +xs => r => Old.Wasm.decode.keep(Nat, Old.Wasm.is_i32s(xs), List.length(&2, Word(8n), xs), r), y, r,
    +o => +r1 => +e => bytes(bs, o, r1, e), +o => +r1 => +e => F.sh.keep(Nat, Old.Wasm.is_i32s(o), List.length(&2, Word(8n), o), r1, y, r, e), h)

# a function type
def functype(+bs: List<&2, Word(8n)>, +y: Old.Wasm.Type, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.functype(bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Type>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  F.sh.bind(U32, Old.Wasm.Type, bs, Old.Wasm.decode.byte(96, bs),
    t => r => Old.Wasm.decode.bind(Nat, Old.Wasm.Type, Old.Wasm.decode.i32s(r), p => r2 =>
      Old.Wasm.decode.bind(Nat, Old.Wasm.Type, Old.Wasm.decode.i32s(r2), q => r3 => Some{Old.Wasm.Decoded{Old.Wasm.Type{p, q}, r3}})), y, r,
    +o => +r1 => +e => byte(96, bs, o, r1, e),
    +o => +r1 => +e => F.sh.bind(Nat, Old.Wasm.Type, r1, Old.Wasm.decode.i32s(r1),
      p => r2 => Old.Wasm.decode.bind(Nat, Old.Wasm.Type, Old.Wasm.decode.i32s(r2), q => r3 => Some{Old.Wasm.Decoded{Old.Wasm.Type{p, q}, r3}}), y, r,
      +p => +r2 => +e2 => i32s(r1, p, r2, e2),
      +p => +r2 => +e2 => F.sh.bind(Nat, Old.Wasm.Type, r2, Old.Wasm.decode.i32s(r2), q => r3 => Some{Old.Wasm.Decoded{Old.Wasm.Type{p, q}, r3}}, y, r,
        +q => +r3 => +e3 => i32s(r2, q, r3, e3), +q => +r3 => +e3 => done(Old.Wasm.Type, Old.Wasm.Type{p, q}, r3, y, r, e3), e2), e), h)

# a memory type
def limits(+bs: List<&2, Word(8n)>, +y: Old.Wasm.Limits, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.limits(bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Limits>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  F.sh.bind(U32, Old.Wasm.Limits, bs, Old.Wasm.decode.byte(0, bs),
    f => r => Old.Wasm.decode.bind(U32, Old.Wasm.Limits, Old.Wasm.decode.u32(r), n => r2 => Some{Old.Wasm.Decoded{Old.Wasm.Limits{n}, r2}}), y, r,
    +o => +r1 => +e => byte(0, bs, o, r1, e),
    +o => +r1 => +e => F.sh.bind(U32, Old.Wasm.Limits, r1, Old.Wasm.decode.u32(r1), n => r2 => Some{Old.Wasm.Decoded{Old.Wasm.Limits{n}, r2}}, y, r,
      +n => +r2 => +e2 => u32(r1, n, r2, e2), +n => +r2 => +e2 => done(Old.Wasm.Limits, Old.Wasm.Limits{n}, r2, y, r, e2), e), h)

def export.kind(k: Nat, +nm: List<&2, Word(8n)>, +rest: List<&2, Word(8n)>, +y: Old.Wasm.Export, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.export.kind(k, nm, rest) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Export>>}
) -> {Nat.is_le(F.len(r), F.len(rest)) == True{} : Bool}:
  match k:
    case 0n:
      F.sh.bind(U32, Old.Wasm.Export, rest, Old.Wasm.decode.u32(rest), i => r => Some{Old.Wasm.Decoded{Old.Wasm.Export.func{nm, i}, r}}, y, r,
        +o => +r1 => +e => u32(rest, o, r1, e), +o => +r1 => +e => done(Old.Wasm.Export, Old.Wasm.Export.func{nm, o}, r1, y, r, e), h)
    case 1n:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Export>, {Nat.is_le(F.len(r), F.len(rest)) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
    case 2n:
      F.sh.bind(U32, Old.Wasm.Export, rest, Old.Wasm.decode.memidx(rest), i => r => Some{Old.Wasm.Decoded{Old.Wasm.Export.memory{nm}, r}}, y, r,
        +o => +r1 => +e => memidx(rest, o, r1, e), +o => +r1 => +e => done(Old.Wasm.Export, Old.Wasm.Export.memory{nm}, r1, y, r, e), h)
    case 3n+q:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Export>, {Nat.is_le(F.len(r), F.len(rest)) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)

def export.of(+nm: List<&2, Word(8n)>, bs: List<&2, Word(8n)>, +y: Old.Wasm.Export, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.export.of(nm, bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Export>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  match bs:
    case Nil{}:
      F.none.some(Old.Wasm.Decoded<Old.Wasm.Export>, {Nat.is_le(F.len(r), 0n) == True{} : Bool}, Old.Wasm.Decoded{y, r}, h)
    case Con{kind, +rest}:
      F.le.succ(F.len(r), F.len(rest), export.kind(Word.to_nat(8n, kind), nm, rest, y, r, h))

# an export
def export(+bs: List<&2, Word(8n)>, +y: Old.Wasm.Export, +r: List<&2, Word(8n)>,
  h: {Old.Wasm.decode.export(bs) == Some{Old.Wasm.Decoded{y, r}} : Maybe<&2, Old.Wasm.Decoded<Old.Wasm.Export>>}
) -> {Nat.is_le(F.len(r), F.len(bs)) == True{} : Bool}:
  F.sh.bind(List<&2, Word(8n)>, Old.Wasm.Export, bs, Old.Wasm.decode.name(bs), n => r => Old.Wasm.decode.export.of(n, r), y, r,
    +o => +r1 => +e => name(bs, o, r1, e), +o => +r1 => +e => export.of(o, r1, y, r, e), h)
