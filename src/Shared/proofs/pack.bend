# Facts about Wasm: up to four bytes in one number
# ================================================
#
# Object keeps up to three bytes of code in a number, the first one lowest, until the
# fourth one comes: more1, more2 and more3 are for one byte more after 1, 2 and 3.
# Four writes the bytes of a number, the lowest one first.

import Base
import ../shared.bend as Sd
import ./word.bend as W
import ./half.bend as H
import ./u32.bend as U321

# a number of four bytes
def Of(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> U32:
  U32{Sd.Word.cat(8n, 24n, a, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, Sd.Word.cat(8n, 0n, d, WNil{}))))}

def Z() -> Word(8n):
  Word.zero(8n)

def or.of(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n), a1: Word(8n), b1: Word(8n), c1: Word(8n), d1: Word(8n)) ->
  {U32.or(Of(a, b, c, d), Of(a1, b1, c1, d1)) == Of(Word.or(8n, a, a1), Word.or(8n, b, b1), Word.or(8n, c, c1), Word.or(8n, d, d1)) : U32}:
  match a b c d a1 b1 c1 d1:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def up8(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> {U32.shln(Of(a, b, c, d), 8n) == Of(Z(), a, b, c) : U32}:
  match a b c d:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def up16(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n)) -> {U32.shln(Of(a, b, c, d), 16n) == Of(Z(), Z(), a, b) : U32}:
  %Equal.sym(U32, U32.shln(Of(a, b, c, d), 8n), Of(Z(), a, b, c), up8(a, b, c, d)) : {U32.shln(_, 8n) == Of(Z(), Z(), a, b) : U32}
  up8(Z(), a, b, c)

# One byte more
# -------------

def More1(w: U32, b: U32) -> U32:
  U32.or(U32.and(w, 255), U32.shln(b, 8n))

def More2(w: U32, b: U32) -> U32:
  U32.or(U32.and(w, 65535), U32.shln(b, 16n))

def More3(w: U32, b: U32) -> U32:
  U32.or(U32.and(w, 16777215), U32.shln(b, 24n))

# the low k bits of w, then those of z
def join(k: Nat, +m: Nat, w: Word(Nat.add(k, m)), +z: Word(m)) ->
  {Word.or(Nat.add(k, m), Word.and(Nat.add(k, m), w, W.cat(k, m, W.ones(k), Word.zero(m))), W.cat(k, m, Word.zero(k), z)) == W.cat(k, m, Sd.Word.low(k, m, w), z) : Word(Nat.add(k, m))}:
  match k w:
    case 0n +w:
      %Equal.sym(Word(m), Word.and(m, w, Word.zero(m)), Word.zero(m), W.and.zero(m, w)) : {Word.or(m, _, z) == z : Word(m)}
      W.zero.or(m, z)
    case 1n++p WCon{True{}, +t}:
      W.con.eq(Nat.add(p, m), True{}, Word.or(Nat.add(p, m), Word.and(Nat.add(p, m), t, W.cat(p, m, W.ones(p), Word.zero(m))), W.cat(p, m, Word.zero(p), z)), W.cat(p, m, Sd.Word.low(p, m, t), z), join(p, m, t, z))
    case 1n++p WCon{False{}, +t}:
      W.con.eq(Nat.add(p, m), False{}, Word.or(Nat.add(p, m), Word.and(Nat.add(p, m), t, W.cat(p, m, W.ones(p), Word.zero(m))), W.cat(p, m, Word.zero(p), z)), W.cat(p, m, Sd.Word.low(p, m, t), z), join(p, m, t, z))

def up8.bits(b: U32) -> {U32.shln(b, 8n) == U32{W.cat(8n, 24n, Word.zero(8n), Sd.Word.low(24n, 8n, H.bits(b)))} : U32}:
  match b:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def up16.bits(b: U32) -> {U32.shln(b, 16n) == U32{W.cat(16n, 16n, Word.zero(16n), Sd.Word.low(16n, 16n, H.bits(b)))} : U32}:
  match b:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def up24.bits(b: U32) -> {U32.shln(b, 24n) == U32{W.cat(24n, 8n, Word.zero(24n), Sd.Word.low(8n, 24n, H.bits(b)))} : U32}:
  match b:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# the low 8 bits of w, then those of b
def Join8(w: U32, b: U32) -> U32:
  U32{W.cat(8n, 24n, Sd.Word.low(8n, 24n, H.bits(w)), Sd.Word.low(24n, 8n, H.bits(b)))}

def more1.eq(w: U32, b: U32) -> {More1(w, b) == Join8(w, b) : U32}:
  match w b:
    case U32{+x} U32{+y}:
      +z = Sd.Word.low(24n, 8n, y)
      %Equal.sym(U32, U32.shln(U32{y}, 8n), U32{W.cat(8n, 24n, Word.zero(8n), z)}, up8.bits(U32{y})) : {U32.or(U32.and(U32{x}, 255), _) == Join8(U32{x}, U32{y}) : U32}
      %join(8n, 24n, x, z) : {U32{Word.or(32n, Word.and(32n, x, W.cat(8n, 24n, W.ones(8n), Word.zero(24n))), W.cat(8n, 24n, Word.zero(8n), z))} == U32{_} : U32}
      {==}

def more1.put(w: U32, b: U32, -r: List<&2, Word(8n)>) -> {Sd.Byte.put(Join8(w, b), Sd.Byte.put(U32.shrn(Join8(w, b), 8n), r)) == Sd.Byte.put(w, Sd.Byte.put(b, r)) : List<&2, Word(8n)>}:
  match w b:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# the low 16 bits of w, then those of b
def Join16(w: U32, b: U32) -> U32:
  U32{W.cat(16n, 16n, Sd.Word.low(16n, 16n, H.bits(w)), Sd.Word.low(16n, 16n, H.bits(b)))}

def more2.eq(w: U32, b: U32) -> {More2(w, b) == Join16(w, b) : U32}:
  match w b:
    case U32{+x} U32{+y}:
      +z = Sd.Word.low(16n, 16n, y)
      %Equal.sym(U32, U32.shln(U32{y}, 16n), U32{W.cat(16n, 16n, Word.zero(16n), z)}, up16.bits(U32{y})) : {U32.or(U32.and(U32{x}, 65535), _) == Join16(U32{x}, U32{y}) : U32}
      %join(16n, 16n, x, z) : {U32{Word.or(32n, Word.and(32n, x, W.cat(16n, 16n, W.ones(16n), Word.zero(16n))), W.cat(16n, 16n, Word.zero(16n), z))} == U32{_} : U32}
      {==}

def more2.put(w: U32, b: U32, -r: List<&2, Word(8n)>) -> {Sd.Byte.put(Join16(w, b), Sd.Byte.put(U32.shrn(Join16(w, b), 8n), Sd.Byte.put(U32.shrn(Join16(w, b), 16n), r))) == Sd.Byte.put(w, Sd.Byte.put(U32.shrn(w, 8n), Sd.Byte.put(b, r))) : List<&2, Word(8n)>}:
  match w b:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# the low 24 bits of w, then those of b
def Join24(w: U32, b: U32) -> U32:
  U32{W.cat(24n, 8n, Sd.Word.low(24n, 8n, H.bits(w)), Sd.Word.low(8n, 24n, H.bits(b)))}

def more3.eq(w: U32, b: U32) -> {More3(w, b) == Join24(w, b) : U32}:
  match w b:
    case U32{+x} U32{+y}:
      +z = Sd.Word.low(8n, 24n, y)
      %Equal.sym(U32, U32.shln(U32{y}, 24n), U32{W.cat(24n, 8n, Word.zero(24n), z)}, up24.bits(U32{y})) : {U32.or(U32.and(U32{x}, 16777215), _) == Join24(U32{x}, U32{y}) : U32}
      %join(24n, 8n, x, z) : {U32{Word.or(32n, Word.and(32n, x, W.cat(24n, 8n, W.ones(24n), Word.zero(8n))), W.cat(24n, 8n, Word.zero(24n), z))} == U32{_} : U32}
      {==}

def more3.put(w: U32, b: U32, -r: List<&2, Word(8n)>) -> {Sd.Byte.put4(Join24(w, b), r) == Sd.Byte.put(w, Sd.Byte.put(U32.shrn(w, 8n), Sd.Byte.put(U32.shrn(w, 16n), Sd.Byte.put(b, r)))) : List<&2, Word(8n)>}:
  match w b:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}} U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
