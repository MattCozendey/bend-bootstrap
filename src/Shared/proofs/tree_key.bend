import Base
import ./kit.bend as K
import ./num.bend as N
import ./numop.bend as Q

# The keys of a tree
# ==================
#
# What a step from k to (k - 1) / 2 keeps: the bits, and how many of them there can be.

# Bit decomposition of U32 keys
# --------------------------------------

def word.and_zero(w: Nat, x: Word(w)) -> {Word.and(w, x, Word.zero(w)) == Word.zero(w) : Word(w)}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{b, +t}:
      %Equal.sym(Bool, Bool.and(b, False{}), False{}, K.and.f(b)) : {WCon{_, Word.and(p, t, Word.zero(p))} == WCon{False{}, Word.zero(p)} : Word(1n+p)}
      Equal.cong(Word(p), Word(1n+p), y => WCon{False{}, y}, Word.and(p, t, Word.zero(p)), Word.zero(p), word.and_zero(p, t))

def u32.odd_bit(b: Bool, +t: Word(31n)) -> {U32.is_eq(U32.and(U32{WCon{b, t}}, 1), 1) == b : Bool}:
  match b:
    case True{}:
      %Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), word.and_zero(31n, t)) : {U32.is_eq(U32{WCon{True{}, _}}, 1) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), word.and_zero(31n, t)) : {U32.is_eq(U32{WCon{False{}, _}}, 1) == False{} : Bool}
      {==}

def word.hd(-p: Nat, z: Word(1n+p)) -> Bool:
  match z:
    case WCon{c, _}:
      c

def word.tl(-p: Nat, z: Word(1n+p)) -> Word(p):
  match z:
    case WCon{_, r}:
      r

def u32.val(u: U32) -> Word(32n):
  match u:
    case U32{z}:
      z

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
      +hs = Equal.cong(U32, Word(32n), u => u32.val(u), U32{Word.sub(32n, x, N.from(32n, 1n))}, U32{Word.sub(32n, y, N.from(32n, 1n))}, h)
      +ha = Equal.cong(Word(32n), Word(32n), z => Word.adc(32n, z, N.from(32n, 1n), False{}, False{}), Word.sub(32n, x, N.from(32n, 1n)), Word.sub(32n, y, N.from(32n, 1n)), hs)
      Equal.cong(Word(32n), U32, z => U32{z}, x, y,
        Equal.trans(Word(32n), x, Word.adc(32n, Word.sub(32n, x, N.from(32n, 1n)), N.from(32n, 1n), False{}, False{}), y,
          Equal.sym(Word(32n), Word.adc(32n, Word.sub(32n, x, N.from(32n, 1n)), N.from(32n, 1n), False{}, False{}), x, N.sub.add(32n, x, N.from(32n, 1n), True{})),
          Equal.trans(Word(32n), Word.adc(32n, Word.sub(32n, x, N.from(32n, 1n)), N.from(32n, 1n), False{}, False{}), Word.adc(32n, Word.sub(32n, y, N.from(32n, 1n)), N.from(32n, 1n), False{}, False{}), y,
            ha, N.sub.add(32n, y, N.from(32n, 1n), True{}))))

def u32.bits_inj(j1: U32, j2: U32, ho: {U32.is_eq(U32.and(j1, 1), 1) == U32.is_eq(U32.and(j2, 1), 1) : Bool}, hs: {U32.shr(j1) == U32.shr(j2) : U32}) -> {j1 == j2 : U32}:
  match j1 j2:
    case U32{WCon{+b1, +t1}} U32{WCon{+b2, +t2}}:
      +hb = Equal.trans(Bool, b1, U32.is_eq(U32.and(U32{WCon{b1, t1}}, 1), 1), b2,
        Equal.sym(Bool, U32.is_eq(U32.and(U32{WCon{b1, t1}}, 1), 1), b1, u32.odd_bit(b1, t1)),
        Equal.trans(Bool, U32.is_eq(U32.and(U32{WCon{b1, t1}}, 1), 1), U32.is_eq(U32.and(U32{WCon{b2, t2}}, 1), 1), b2, ho, u32.odd_bit(b2, t2)))
      +ht = word.pad_inj(31n, t1, t2, Equal.cong(U32, Word(32n), u => u32.val(u), U32{Word.shr.pad(31n, t1)}, U32{Word.shr.pad(31n, t2)}, hs))
      %hb : {U32{WCon{b1, t1}} == U32{WCon{_, t2}} : U32}
      %ht : {U32{WCon{b1, t1}} == U32{WCon{b1, _}} : U32}
      {==}

def u32.step_ne.go(c: Bool, +k1: U32, +k2: U32, e: {U32.is_eq(U32.shr(U32.sub(k1, 1)), U32.shr(U32.sub(k2, 1))) == c : Bool},
  hne: {U32.is_eq(k1, k2) == False{} : Bool}, ho: {U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1) == U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1) : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      +eq = u32.sub_inj(k1, k2, u32.bits_inj(U32.sub(k1, 1), U32.sub(k2, 1), ho, Q.eq.of(U32.shr(U32.sub(k1, 1)), U32.shr(U32.sub(k2, 1)), e)))
      K.ff({True{} == False{} : Bool}, Equal.trans(Bool, False{}, U32.is_eq(k1, k1), True{},
        Equal.sym(Bool, U32.is_eq(k1, k1), False{}, (%Equal.sym(U32, k1, k2, eq) : {U32.is_eq(k1, _) == False{} : Bool}; hne)), Q.eq.same(k1)))

def u32.step_ne(+k1: U32, +k2: U32, hne: {U32.is_eq(k1, k2) == False{} : Bool}, ho: {U32.is_eq(U32.and(U32.sub(k1, 1), 1), 1) == U32.is_eq(U32.and(U32.sub(k2, 1), 1), 1) : Bool})
  -> {U32.is_eq(U32.shr(U32.sub(k1, 1)), U32.shr(U32.sub(k2, 1))) == False{} : Bool}:
  u32.step_ne.go(U32.is_eq(U32.shr(U32.sub(k1, 1)), U32.shr(U32.sub(k2, 1))), k1, k2, {==}, hne, ho)

def u32.both_zero(-G: Type, +k1: U32, +k2: U32, h1: {U32.is_zero(k1) == True{} : Bool}, h2: {U32.is_zero(k2) == True{} : Bool}, hne: {U32.is_eq(k1, k2) == False{} : Bool}) -> G:
  +e1 = Q.eq.of(k1, 0, h1)
  +e2 = Q.eq.of(k2, 0, h2)
  K.ff(G, Equal.trans(Bool, False{}, U32.is_eq(0, 0), True{},
    Equal.sym(Bool, U32.is_eq(0, 0), False{}, (%e2 : {U32.is_eq(0, _) == False{} : Bool}; (%e1 : {U32.is_eq(_, k2) == False{} : Bool}; hne))), {==}))

# Bit-width bound for the walks of a tree
# --------------------------------------------------------------------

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

def word.sub_zero(w: Nat, x: Word(w)) -> {Word.adc(w, x, Word.zero(w), True{}, True{}) == x : Word(w)}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, Word.adc(p, t, Word.zero(p), True{}, True{}), t, word.sub_zero(p, t))
    case 1n++p WCon{True{}, +t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r}, Word.adc(p, t, Word.zero(p), True{}, True{}), t, word.sub_zero(p, t))

def word.is_z(w: Nat, x: Word(w)) -> Bool:
  match w x:
    case 0n WNil{}:
      True{}
    case 1n+p WCon{False{}, t}:
      word.is_z(p, t)
    case 1n+_ WCon{True{}, _}:
      False{}

def word.is_z.zero(w: Nat) -> {word.is_z(w, Word.zero(w)) == True{} : Bool}:
  match w:
    case 0n:
      {==}
    case 1n+p:
      word.is_z.zero(p)

def word.is_z.eq(w: Nat, x: Word(w), h: {word.is_z(w, x) == True{} : Bool}) -> {x == Word.zero(w) : Word(w)}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, t, Word.zero(p), word.is_z.eq(p, t, h))
    case 1n+p WCon{True{}, t}:
      K.ff({WCon{True{}, t} == Word.zero(1n+p) : Word(1n+p)}, h)

def hi_zero.dec(w: Nat, d: Nat, x: Word(w), h: {hi_zero(w, d, x) == True{} : Bool}, hz: {word.is_z(w, x) == False{} : Bool}) -> {hi_zero(w, d, Word.adc(w, x, Word.zero(w), True{}, False{})) == True{} : Bool}:
  match w d x:
    case 0n _ WNil{}:
      K.ff({True{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, hz))
    case 1n++p 0n WCon{False{}, +t}:
      +ez = hi_zero.zero(p, t, h)
      K.ff({hi_zero(1n+p, 0n, Word.adc(1n+p, WCon{False{}, t}, Word.zero(1n+p), True{}, False{})) == True{} : Bool},
        Equal.trans(Bool, False{}, word.is_z(p, Word.zero(p)), True{},
          Equal.sym(Bool, word.is_z(p, Word.zero(p)), False{}, (%ez : {word.is_z(p, _) == False{} : Bool}; hz)),
          word.is_z.zero(p)))
    case 1n+p 0n WCon{True{}, t}:
      K.ff({hi_zero(1n+p, 0n, Word.adc(1n+p, WCon{True{}, t}, Word.zero(1n+p), True{}, False{})) == True{} : Bool}, h)
    case 1n+p 1n+q WCon{True{}, +t}:
      %Equal.sym(Word(p), Word.adc(p, t, Word.zero(p), True{}, True{}), t, word.sub_zero(p, t)) : {hi_zero(p, q, _) == True{} : Bool}
      h
    case 1n+p 1n+q WCon{False{}, t}:
      hi_zero.dec(p, q, t, h, hz)

def hi_zero.sub1(w: Nat, d: Nat, x: Word(1n+w), h: {hi_zero(1n+w, 1n+d, x) == True{} : Bool}, hz: {word.is_z(1n+w, x) == False{} : Bool}) -> {hi_zero(1n+w, 1n+d, Word.sub(1n+w, x, N.from(1n+w, 1n))) == True{} : Bool}:
  match x:
    case WCon{True{}, +t}:
      %Equal.sym(Word(w), Word.adc(w, t, Word.zero(w), True{}, True{}), t, word.sub_zero(w, t)) : {hi_zero(w, d, _) == True{} : Bool}
      h
    case WCon{False{}, t}:
      hi_zero.dec(w, d, t, h, hz)

def u32.hi_zero(d: Nat, k: U32) -> Bool:
  match k:
    case U32{x}:
      hi_zero(32n, d, x)

def u32.not_z.go(b: Bool, +x: Word(32n), e: {word.is_z(32n, x) == b : Bool}, hz: {U32.is_zero(U32{x}) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +eq = word.is_z.eq(32n, x, e)
      K.ff({True{} == False{} : Bool}, Equal.sym(Bool, True{}, False{}, (%eq : {U32.is_zero(U32{_}) == False{} : Bool}; hz)))

def u32.hi_zero.step(k: U32, +d: Nat, h: {u32.hi_zero(1n+d, k) == True{} : Bool}, hz: {U32.is_zero(k) == False{} : Bool}) -> {u32.hi_zero(d, U32.shr(U32.sub(k, 1))) == True{} : Bool}:
  match k:
    case U32{+x}:
      hi_zero.shr(31n, d, Word.sub(32n, x, N.from(32n, 1n)), hi_zero.sub1(31n, d, x, h, u32.not_z.go(word.is_z(32n, x), x, {==}, hz)))

def u32.hi_zero.zero(k: U32, h: {u32.hi_zero(0n, k) == True{} : Bool}) -> {U32.is_zero(k) == True{} : Bool}:
  match k:
    case U32{+x}:
      %Equal.sym(Word(32n), x, Word.zero(32n), hi_zero.zero(32n, x, h)) : {U32.is_zero(U32{_}) == True{} : Bool}
      {==}
