import Base
import ../Shared/shared.bend as Sd
import ./impl.bend as W

# Limbs follow Wasm memory order. A shift reads only the low six bits
# of its second operand, including when the full value is above 2^32.
type I64 is Data:
  I64{lo: U32, hi: U32}

def I64.wrap(x: I64) -> U32:
  match x:
    case I64{lo, hi}: lo

def I64.extend(x: U32) -> I64:
  I64{x, 0}

def I64.add(a: I64, b: I64) -> I64:
  match a b:
    case I64{+x, y} I64{u, v}:
      +lo = U32.add(x, u)
      I64{lo, U32.add(U32.add(y, v), Bool.to_u32(U32.is_lt(lo, x)))}

def I64.sub(a: I64, b: I64) -> I64:
  match a b:
    case I64{+x, y} I64{+u, v}:
      I64{U32.sub(x, u), U32.sub(U32.sub(y, v), Bool.to_u32(U32.is_lt(x, u)))}

def I64.and(a: I64, b: I64) -> I64:
  match a b:
    case I64{x, y} I64{u, v}: I64{U32.and(x, u), U32.and(y, v)}

def I64.or(a: I64, b: I64) -> I64:
  match a b:
    case I64{x, y} I64{u, v}: I64{U32.or(x, u), U32.or(y, v)}

def I64.xor(a: I64, b: I64) -> I64:
  match a b:
    case I64{x, y} I64{u, v}: I64{U32.xor(x, u), U32.xor(y, v)}

def I64.eqz(a: I64) -> U32:
  match a:
    case I64{x, y}: Bool.to_u32(U32.is_zero(U32.or(x, y)))

def I64.eq(a: I64, b: I64) -> U32:
  match a b:
    case I64{x, y} I64{u, v}: Bool.to_u32(U32.is_eq(x, u) && U32.is_eq(y, v))

def I64.ne(a: I64, b: I64) -> U32:
  U32.xor(1, I64.eq(a, b))

def I64.left(low: Bool, a: I64, +n: Nat) -> I64:
  match low a:
    case True{} I64{+x, y}:
      I64{U32.shln(x, n), U32.or(U32.shln(y, n), U32.shrn(x, Nat.sub(32n, n)))}
    case False{} I64{x, y}: I64{0, U32.shln(x, n)}

def I64.right(low: Bool, a: I64, +n: Nat) -> I64:
  match low a:
    case True{} I64{x, +y}:
      I64{U32.or(U32.shrn(x, n), U32.shln(y, Nat.sub(32n, n))), U32.shrn(y, n)}
    case False{} I64{x, y}: I64{U32.shrn(y, n), 0}

def I64.shl(a: I64, b: I64) -> I64:
  +k = I64.wrap(b)
  I64.left(U32.is_zero(U32.and(k, 32)), a, U32.to_nat(U32.and(k, 31)))

def I64.shr_u(a: I64, b: I64) -> I64:
  +k = I64.wrap(b)
  I64.right(U32.is_zero(U32.and(k, 32)), a, U32.to_nat(U32.and(k, 31)))

type V128 is Data:
  V128{a: U32, b: U32, c: U32, d: U32}

def V128.and(x: V128, y: V128) -> V128:
  match x y:
    case V128{a, b, c, d} V128{e, f, g, h}:
      V128{U32.and(a, e), U32.and(b, f), U32.and(c, g), U32.and(d, h)}

def V128.or(x: V128, y: V128) -> V128:
  match x y:
    case V128{a, b, c, d} V128{e, f, g, h}:
      V128{U32.or(a, e), U32.or(b, f), U32.or(c, g), U32.or(d, h)}

def V128.xor(x: V128, y: V128) -> V128:
  match x y:
    case V128{a, b, c, d} V128{e, f, g, h}:
      V128{U32.xor(a, e), U32.xor(b, f), U32.xor(c, g), U32.xor(d, h)}

def V128.splat(x: U32) -> V128:
  +byte = U32.and(x, 255)
  +pair = U32.or(byte, U32.shln(byte, 8n))
  +quad = U32.or(pair, U32.shln(pair, 16n))
  V128{quad, quad, quad, quad}

# Adding 0x7f to each low seven bits sets the high bit iff those
# bits are nonzero, with no carry between lanes. Keep each zero
# lane's 0x80 and expand it to 0xff.
def V128.eq4(a: U32, b: U32) -> U32:
  +x = U32.xor(a, b)
  moved = U32.add(U32.and(x, 2139062143), 2139062143)
  +signs = U32.and(U32.not(U32.or(x, moved)), 2155905152)
  U32.or(signs, U32.sub(signs, U32.shrn(signs, 7n)))

def V128.eq(x: V128, y: V128) -> V128:
  match x y:
    case V128{a, b, c, d} V128{e, f, g, h}:
      V128{V128.eq4(a, e), V128.eq4(b, f), V128.eq4(c, g), V128.eq4(d, h)}

# Pack each adjacent pair of sign bits, then join the two pairs.
def V128.mask4(x: U32) -> U32:
  +bits = U32.and(U32.shrn(x, 7n), 16843009)
  +pairs = U32.and(U32.or(bits, U32.shrn(bits, 7n)), 196611)
  U32.and(U32.or(pairs, U32.shrn(pairs, 14n)), 15)

def V128.bitmask(x: V128) -> U32:
  match x:
    case V128{a, b, c, d}:
      lo = U32.or(V128.mask4(a), U32.shln(V128.mask4(b), 4n))
      hi = U32.or(V128.mask4(c), U32.shln(V128.mask4(d), 4n))
      U32.or(lo, U32.shln(hi, 8n))

# Signed LEB128. Once five groups are consumed, the remaining signed
# 29 bits fit the scalar decoder, including its final-byte range check.
def I64.sign(+x: U32, rest: List<&2, Word(8n)>) -> Maybe<&2, W.Wasm.Decoded<I64>>:
  hi = U32.sub(0, U32.shrn(x, 31n))
  Some{W.Wasm.Decoded{I64{x, hi}, rest}}

def I64.prepend(b: U32, tail: I64, rest: List<&2, Word(8n)>) -> Maybe<&2, W.Wasm.Decoded<I64>>:
  match tail:
    case I64{+x, y}:
      lo = U32.or(U32.and(b, 127), U32.shln(x, 7n))
      hi = U32.or(U32.shrn(x, 25n), U32.shln(y, 7n))
      Some{W.Wasm.Decoded{I64{lo, hi}, rest}}

def I64.group(last: Bool, +v: U32, rest: List<&2, Word(8n)>,
  more: List<&2, Word(8n)> -> Maybe<&2, W.Wasm.Decoded<I64>>) -> Maybe<&2, W.Wasm.Decoded<I64>>:
  match last:
    case True{}: I64.sign(W.Wasm.decode.sleb.sign(v), rest)
    case False{}:
      W.Wasm.decode.bind(I64, I64, more(rest), t => r => I64.prepend(v, t, r))

def I64.leb(n: Nat, bs: List<&2, Word(8n)>) -> Maybe<&2, W.Wasm.Decoded<I64>>:
  match n bs:
    case 0n xs:
      W.Wasm.decode.bind(U32, I64, W.Wasm.decode.sleb(29n, xs), x => r => I64.sign(x, r))
    case 1n+p Nil{}:
      None{}
    case 1n+p Con{b, rest}:
      +v = Sd.Byte.to_u32(b)
      I64.group(U32.is_lt(v, 128), v, rest, r => I64.leb(p, r))

def I64.decode(bs: List<&2, Word(8n)>) -> Maybe<&2, W.Wasm.Decoded<I64>>:
  I64.leb(5n, bs)

def V128.read4(bs: List<&2, Word(8n)>) -> Maybe<&2, W.Wasm.Decoded<U32>>:
  match bs:
    case Con{a, Con{b, Con{c, Con{d, rest}}}}:
      lo = U32.or(Sd.Byte.to_u32(a), U32.shln(Sd.Byte.to_u32(b), 8n))
      hi = U32.or(Sd.Byte.to_u32(c), U32.shln(Sd.Byte.to_u32(d), 8n))
      Some{W.Wasm.Decoded{U32.or(lo, U32.shln(hi, 16n)), rest}}
    case _: None{}

def V128.decode(bs: List<&2, Word(8n)>) -> Maybe<&2, W.Wasm.Decoded<V128>>:
  W.Wasm.decode.bind(U32, V128, V128.read4(bs), a => s =>
    W.Wasm.decode.bind(U32, V128, V128.read4(s), b => t =>
      W.Wasm.decode.bind(U32, V128, V128.read4(t), c => u =>
        W.Wasm.decode.bind(U32, V128, V128.read4(u), d => rest =>
          Some{W.Wasm.Decoded{V128{a, b, c, d}, rest}}))))
