import Base
import ./kit.bend as K
import ./num.bend as N
import ./word.bend as W
import ./half.bend as H
import ./nums.bend as Nu

# The keys of a tree
# ==================
#
# What a step from k to (k - 1) / 2 keeps: the bits, and how many of them there can be.

# Bit decomposition of U32 keys
# -----------------------------

def u32.odd_bit(b: Bool, +t: Word(Nu.n31())) -> {U32.is_eq(U32.and(U32{WCon{b, t}}, 1), 1) == b : Bool}:
  match b:
    case True{}:
      %Equal.sym(Word(Nu.n31()), Word.and(Nu.n31(), t, Word.zero(Nu.n31())), Word.zero(Nu.n31()), W.and.zero(Nu.n31(), t)) : {U32.is_eq(U32{WCon{True{}, _}}, 1) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Word(Nu.n31()), Word.and(Nu.n31(), t, Word.zero(Nu.n31())), Word.zero(Nu.n31()), W.and.zero(Nu.n31(), t)) : {U32.is_eq(U32{WCon{False{}, _}}, 1) == False{} : Bool}
      {==}

def word.hd(-p: Nat, z: Word(1n+p)) -> Bool:
  match z:
    case WCon{c, _}:
      c

def word.tl(-p: Nat, z: Word(1n+p)) -> Word(p):
  match z:
    case WCon{_, r}:
      r

def word.pad_inj(w: Nat, x: Word(w), y: Word(w), +h: {Word.shr.pad(w, x) == Word.shr.pad(w, y) : Word(1n+w)}) -> {x == y : Word(w)}:
  match w x y:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+a, +xt} WCon{+b, +yt}:
      +hb = Equal.cong(Word(2n+p), Bool, z => word.hd(1n+p, z), WCon{a, Word.shr.pad(p, xt)}, WCon{b, Word.shr.pad(p, yt)}, h)
      +ht = Equal.cong(Word(2n+p), Word(1n+p), z => word.tl(1n+p, z), WCon{a, Word.shr.pad(p, xt)}, WCon{b, Word.shr.pad(p, yt)}, h)
      %hb : {WCon{a, xt} == WCon{_, yt} : Word(1n+p)}
      Equal.cong(Word(p), Word(1n+p), r => WCon{a, r}, xt, yt, word.pad_inj(p, xt, yt, ht))

def u32.sub_inj(a: U32, b: U32, h: {U32.sub(a, 1) == U32.sub(b, 1) : U32}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      +hs = Equal.cong(U32, Word(Nu.n32()), u => H.bits(u), U32{Word.sub(Nu.n32(), x, N.from(Nu.n32(), 1n))}, U32{Word.sub(Nu.n32(), y, N.from(Nu.n32(), 1n))}, h)
      +ha = Equal.cong(Word(Nu.n32()), Word(Nu.n32()), z => Word.adc(Nu.n32(), z, N.from(Nu.n32(), 1n), False{}, False{}), Word.sub(Nu.n32(), x, N.from(Nu.n32(), 1n)), Word.sub(Nu.n32(), y, N.from(Nu.n32(), 1n)), hs)
      Equal.cong(Word(Nu.n32()), U32, z => U32{z}, x, y,
        Equal.trans(Word(Nu.n32()), x, Word.adc(Nu.n32(), Word.sub(Nu.n32(), x, N.from(Nu.n32(), 1n)), N.from(Nu.n32(), 1n), False{}, False{}), y,
          Equal.sym(Word(Nu.n32()), Word.adc(Nu.n32(), Word.sub(Nu.n32(), x, N.from(Nu.n32(), 1n)), N.from(Nu.n32(), 1n), False{}, False{}), x, N.sub.add(Nu.n32(), x, N.from(Nu.n32(), 1n), True{})),
          Equal.trans(Word(Nu.n32()), Word.adc(Nu.n32(), Word.sub(Nu.n32(), x, N.from(Nu.n32(), 1n)), N.from(Nu.n32(), 1n), False{}, False{}), Word.adc(Nu.n32(), Word.sub(Nu.n32(), y, N.from(Nu.n32(), 1n)), N.from(Nu.n32(), 1n), False{}, False{}), y,
            ha, N.sub.add(Nu.n32(), y, N.from(Nu.n32(), 1n), True{}))))

def u32.bits_inj(j1: U32, j2: U32, ho: {U32.is_eq(U32.and(j1, 1), 1) == U32.is_eq(U32.and(j2, 1), 1) : Bool}, hs: {U32.shr(j1) == U32.shr(j2) : U32}) -> {j1 == j2 : U32}:
  match j1 j2:
    case U32{WCon{+b1, +t1}} U32{WCon{+b2, +t2}}:
      +hb = Equal.trans(Bool, b1, U32.is_eq(U32.and(U32{WCon{b1, t1}}, 1), 1), b2,
        Equal.sym(Bool, U32.is_eq(U32.and(U32{WCon{b1, t1}}, 1), 1), b1, u32.odd_bit(b1, t1)),
        Equal.trans(Bool, U32.is_eq(U32.and(U32{WCon{b1, t1}}, 1), 1), U32.is_eq(U32.and(U32{WCon{b2, t2}}, 1), 1), b2, ho, u32.odd_bit(b2, t2)))
      +ht = word.pad_inj(Nu.n31(), t1, t2, Equal.cong(U32, Word(Nu.n32()), u => H.bits(u), U32{Word.shr.pad(Nu.n31(), t1)}, U32{Word.shr.pad(Nu.n31(), t2)}, hs))
      %hb : {U32{WCon{b1, t1}} == U32{WCon{_, t2}} : U32}
      %ht : {U32{WCon{b1, t1}} == U32{WCon{b1, _}} : U32}
      {==}

# Bit-width bound for the walks of a tree
# ---------------------------------------

# whether all bits of x at index >= d are False
def hi_zero(w: Nat, d: Nat, x: Word(w)) -> Bool:
  match w d x:
    case 0n _ WNil{}:
      True{}
    case 1n+p 0n WCon{False{}, t}:
      hi_zero(p, 0n, t)
    case 1n+_ 0n WCon{True{}, _}:
      False{}
    case 1n+p 1n+q WCon{_, t}:
      hi_zero(p, q, t)

def hi_zero.all(w: Nat, x: Word(w)) -> {hi_zero(w, w, x) == True{} : Bool}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{_, t}:
      hi_zero.all(p, t)

def hi_zero.zero(w: Nat, x: Word(w), h: {hi_zero(w, 0n, x) == True{} : Bool}) -> {x == Word.zero(w) : Word(w)}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, t, Word.zero(p), hi_zero.zero(p, t, h))
    case 1n+p WCon{True{}, t}:
      K.ff({WCon{True{}, t} == Word.zero(1n+p) : Word(1n+p)}, h)

def hi_zero.pad(w: Nat, d: Nat, x: Word(w), h: {hi_zero(w, d, x) == True{} : Bool}) -> {hi_zero(1n+w, d, Word.shr.pad(w, x)) == True{} : Bool}:
  match w d x:
    case 0n 0n WNil{}:
      {==}
    case 0n 1n+_ WNil{}:
      {==}
    case 1n+p 0n WCon{False{}, t}:
      hi_zero.pad(p, 0n, t, h)
    case 1n+p 0n WCon{True{}, t}:
      K.ff({hi_zero(2n+p, 0n, Word.shr.pad(1n+p, WCon{True{}, t})) == True{} : Bool}, h)
    case 1n+p 1n+q WCon{_, t}:
      hi_zero.pad(p, q, t, h)

def hi_zero.shr(w: Nat, d: Nat, x: Word(1n+w), h: {hi_zero(1n+w, 1n+d, x) == True{} : Bool}) -> {hi_zero(1n+w, d, Word.shr(1n+w, x)) == True{} : Bool}:
  match x:
    case WCon{_, t}:
      hi_zero.pad(w, d, t, h)

def word.is_z(w: Nat, x: Word(w)) -> Bool:
  hi_zero(w, 0n, x)

def word.is_z.zero(w: Nat) -> {word.is_z(w, Word.zero(w)) == True{} : Bool}:
  match w:
    case 0n:
      {==}
    case 1n+p:
      word.is_z.zero(p)

def hi_zero.dec(w: Nat, d: Nat, x: Word(w), h: {hi_zero(w, d, x) == True{} : Bool}, hz: {word.is_z(w, x) == False{} : Bool}) -> {hi_zero(w, d, Word.adc(w, x, Word.zero(w), True{}, False{})) == True{} : Bool}:
  match w d x:
    case 0n _ WNil{}:
      K.ft({True{} == True{} : Bool}, hz)
    case 1n++p 0n WCon{False{}, +t}:
      +ez = hi_zero.zero(p, t, h)
      K.ff({hi_zero(1n+p, 0n, Word.adc(1n+p, WCon{False{}, t}, Word.zero(1n+p), True{}, False{})) == True{} : Bool},
        Equal.trans(Bool, False{}, word.is_z(p, Word.zero(p)), True{},
          Equal.sym(Bool, word.is_z(p, Word.zero(p)), False{}, (%ez : {word.is_z(p, _) == False{} : Bool}; hz)),
          word.is_z.zero(p)))
    case 1n+p 0n WCon{True{}, t}:
      K.ff({hi_zero(1n+p, 0n, Word.adc(1n+p, WCon{True{}, t}, Word.zero(1n+p), True{}, False{})) == True{} : Bool}, h)
    case 1n+p 1n+q WCon{True{}, +t}:
      %Equal.sym(Word(p), Word.adc(p, t, Word.zero(p), True{}, True{}), t, W.sbc.zero(p, t)) : {hi_zero(p, q, _) == True{} : Bool}
      h
    case 1n+p 1n+q WCon{False{}, t}:
      hi_zero.dec(p, q, t, h, hz)

def hi_zero.sub1(w: Nat, d: Nat, x: Word(1n+w), h: {hi_zero(1n+w, 1n+d, x) == True{} : Bool}, hz: {word.is_z(1n+w, x) == False{} : Bool}) -> {hi_zero(1n+w, 1n+d, Word.sub(1n+w, x, N.from(1n+w, 1n))) == True{} : Bool}:
  match x:
    case WCon{True{}, +t}:
      %Equal.sym(Word(w), Word.adc(w, t, Word.zero(w), True{}, True{}), t, W.sbc.zero(w, t)) : {hi_zero(w, d, _) == True{} : Bool}
      h
    case WCon{False{}, t}:
      hi_zero.dec(w, d, t, h, hz)

def u32.hi_zero(d: Nat, k: U32) -> Bool:
  match k:
    case U32{x}:
      hi_zero(Nu.n32(), d, x)

def u32.not_z.go(b: Bool, +x: Word(Nu.n32()), e: {word.is_z(Nu.n32(), x) == b : Bool}, hz: {U32.is_zero(U32{x}) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, (%hi_zero.zero(Nu.n32(), x, e) : {U32.is_zero(U32{_}) == False{} : Bool}; hz))

def u32.hi_zero.step(k: U32, +d: Nat, h: {u32.hi_zero(1n+d, k) == True{} : Bool}, hz: {U32.is_zero(k) == False{} : Bool}) -> {u32.hi_zero(d, U32.shr(U32.sub(k, 1))) == True{} : Bool}:
  match k:
    case U32{+x}:
      hi_zero.shr(Nu.n31(), d, Word.sub(Nu.n32(), x, N.from(Nu.n32(), 1n)), hi_zero.sub1(Nu.n31(), d, x, h, u32.not_z.go(word.is_z(Nu.n32(), x), x, {==}, hz)))

def u32.hi_zero.zero(k: U32, h: {u32.hi_zero(0n, k) == True{} : Bool}) -> {U32.is_zero(k) == True{} : Bool}:
  match k:
    case U32{+x}:
      %Equal.sym(Word(Nu.n32()), x, Word.zero(Nu.n32()), hi_zero.zero(Nu.n32(), x, h)) : {U32.is_zero(U32{_}) == True{} : Bool}
      {==}
