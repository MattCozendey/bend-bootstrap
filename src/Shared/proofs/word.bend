# Words of any width
# ==================
#
# Words of any width, as Base computes with them: words in two parts, masks,
# sums and differences with a carry, and the order.

import Base
import ../shared.bend as Sd
import ./kit.bend as K
import ./nums.bend as Nu

def cat(n: Nat, -m: Nat, a: Word(n), b: Word(m)) -> Word(Nat.add(n, m)):
  Sd.Word.cat(n, m, a, b)

def ones(n: Nat) -> Word(n):
  Sd.Word.fill(n, True{})

# w with one more bit, the lowest
def con.eq(-p: Nat, -b: Bool, -s: Word(p), -t: Word(p), h: {s == t : Word(p)}) -> {WCon{b, s} == WCon{b, t} : Word(1n+p)}:
  Equal.cong(Word(p), Word(1n+p), w => WCon{b, w}, s, t, h)

# Two parts
# ---------

def low.cat(n: Nat, -m: Nat, a: Word(n), +b: Word(m)) -> {Sd.Word.low(n, m, cat(n, m, a, b)) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, +t}:
      con.eq(p, x, Sd.Word.low(p, m, cat(p, m, t, b)), t, low.cat(p, m, t, b))

def high.cat(n: Nat, -m: Nat, a: Word(n), +b: Word(m)) -> {Sd.Word.high(n, m, cat(n, m, a, b)) == b : Word(m)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, +t}:
      high.cat(p, m, t, b)

def cat.eta(n: Nat, -m: Nat, w: Word(Nat.add(n, m))) -> {cat(n, m, Sd.Word.low(n, m, w), Sd.Word.high(n, m, w)) == w : Word(Nat.add(n, m))}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      match w:
        case WCon{+x, +t}:
          con.eq(Nat.add(p, m), x, cat(p, m, Sd.Word.low(p, m, t), Sd.Word.high(p, m, t)), t, cat.eta(p, m, t))

def pad.cat(n: Nat, +m: Nat, a: Word(n)) -> {Sd.Word.pad(n, m, a) == cat(n, m, a, Word.zero(m)) : Word(Nat.add(n, m))}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, +t}:
      con.eq(Nat.add(p, m), x, Sd.Word.pad(p, m, t), cat(p, m, t, Word.zero(m)), pad.cat(p, m, t))

def zero.cat(n: Nat, +m: Nat) -> {cat(n, m, Word.zero(n), Word.zero(m)) == Word.zero(Nat.add(n, m)) : Word(Nat.add(n, m))}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      con.eq(Nat.add(p, m), False{}, cat(p, m, Word.zero(p), Word.zero(m)), Word.zero(Nat.add(p, m)), zero.cat(p, m))

# And, or, xor
# ------------

def and.cat(n: Nat, +m: Nat, a: Word(n), b: Word(n), +c: Word(m), +d: Word(m)) ->
  {Word.and(Nat.add(n, m), cat(n, m, a, c), cat(n, m, b, d)) == cat(n, m, Word.and(n, a, b), Word.and(m, c, d)) : Word(Nat.add(n, m))}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      con.eq(Nat.add(p, m), Bool.and(x, y), Word.and(Nat.add(p, m), cat(p, m, t, c), cat(p, m, u, d)),
        cat(p, m, Word.and(p, t, u), Word.and(m, c, d)), and.cat(p, m, t, u, c, d))

def or.cat(n: Nat, +m: Nat, a: Word(n), b: Word(n), +c: Word(m), +d: Word(m)) ->
  {Word.or(Nat.add(n, m), cat(n, m, a, c), cat(n, m, b, d)) == cat(n, m, Word.or(n, a, b), Word.or(m, c, d)) : Word(Nat.add(n, m))}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      con.eq(Nat.add(p, m), Bool.or(x, y), Word.or(Nat.add(p, m), cat(p, m, t, c), cat(p, m, u, d)),
        cat(p, m, Word.or(p, t, u), Word.or(m, c, d)), or.cat(p, m, t, u, c, d))

def xor.cat(n: Nat, +m: Nat, a: Word(n), b: Word(n), +c: Word(m), +d: Word(m)) ->
  {Word.xor(Nat.add(n, m), cat(n, m, a, c), cat(n, m, b, d)) == cat(n, m, Word.xor(n, a, b), Word.xor(m, c, d)) : Word(Nat.add(n, m))}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      con.eq(Nat.add(p, m), Bool.xor(x, y), Word.xor(Nat.add(p, m), cat(p, m, t, c), cat(p, m, u, d)),
        cat(p, m, Word.xor(p, t, u), Word.xor(m, c, d)), xor.cat(p, m, t, u, c, d))

# two equal bits, then two equal words
def con2.eq(-p: Nat, -a: Bool, -b: Bool, -s: Word(p), -t: Word(p), g: {a == b : Bool}, h: {s == t : Word(p)}) ->
  {WCon{a, s} == WCon{b, t} : Word(1n+p)}:
  %g : {WCon{a, s} == WCon{_, t} : Word(1n+p)}
  con.eq(p, a, s, t, h)

def and.ones(n: Nat, a: Word(n)) -> {Word.and(n, a, ones(n)) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, +t}:
      con2.eq(p, Bool.and(x, True{}), x, Word.and(p, t, ones(p)), t, K.and.t(x), and.ones(p, t))

def and.zero(n: Nat, a: Word(n)) -> {Word.and(n, a, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, +t}:
      con2.eq(p, Bool.and(x, False{}), False{}, Word.and(p, t, Word.zero(p)), Word.zero(p), K.and.f(x), and.zero(p, t))

def or.zero(n: Nat, a: Word(n)) -> {Word.or(n, a, Word.zero(n)) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, +t}:
      con2.eq(p, Bool.or(x, False{}), x, Word.or(p, t, Word.zero(p)), t, K.or.f(x), or.zero(p, t))

def zero.or(n: Nat, a: Word(n)) -> {Word.or(n, Word.zero(n), a) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, +t}:
      con.eq(p, x, Word.or(p, Word.zero(p), t), t, zero.or(p, t))

def w.xor.zero(n: Nat, a: Word(n)) -> {Word.xor(n, a, Word.zero(n)) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +r}:
      con.eq(p, False{}, Word.xor(p, r, Word.zero(p)), r, w.xor.zero(p, r))
    case 1n++p WCon{True{}, +r}:
      con.eq(p, True{}, Word.xor(p, r, Word.zero(p)), r, w.xor.zero(p, r))

def xor.zero(a: U32) -> {U32.xor(a, 0) == a : U32}:
  match a:
    case U32{+x}:
      Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.xor(Nu.n32(), x, Word.zero(Nu.n32())), x, w.xor.zero(Nu.n32(), x))

def w.xor.back(n: Nat, a: Word(n), b: Word(n)) -> {Word.xor(n, Word.xor(n, a, b), a) == b : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{False{}, +r} WCon{False{}, +s}:
      con.eq(p, False{}, Word.xor(p, Word.xor(p, r, s), r), s, w.xor.back(p, r, s))
    case 1n++p WCon{False{}, +r} WCon{True{}, +s}:
      con.eq(p, True{}, Word.xor(p, Word.xor(p, r, s), r), s, w.xor.back(p, r, s))
    case 1n++p WCon{True{}, +r} WCon{False{}, +s}:
      con.eq(p, False{}, Word.xor(p, Word.xor(p, r, s), r), s, w.xor.back(p, r, s))
    case 1n++p WCon{True{}, +r} WCon{True{}, +s}:
      con.eq(p, True{}, Word.xor(p, Word.xor(p, r, s), r), s, w.xor.back(p, r, s))

def xor.back(a: U32, b: U32) -> {U32.xor(U32.xor(a, b), a) == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.xor(Nu.n32(), Word.xor(Nu.n32(), x, y), x), y, w.xor.back(Nu.n32(), x, y))

# the mask of the low n bits, and of the others
def mask.low(+n: Nat, +m: Nat, +a: Word(n), +b: Word(m)) ->
  {Word.and(Nat.add(n, m), cat(n, m, a, b), cat(n, m, ones(n), Word.zero(m))) == cat(n, m, a, Word.zero(m)) : Word(Nat.add(n, m))}:
  %and.ones(n, a) : {Word.and(Nat.add(n, m), cat(n, m, a, b), cat(n, m, ones(n), Word.zero(m))) == cat(n, m, _, Word.zero(m)) : Word(Nat.add(n, m))}
  %and.zero(m, b) : {Word.and(Nat.add(n, m), cat(n, m, a, b), cat(n, m, ones(n), Word.zero(m))) == cat(n, m, Word.and(n, a, ones(n)), _) : Word(Nat.add(n, m))}
  and.cat(n, m, a, ones(n), b, Word.zero(m))

# Sums and differences
# --------------------

def out.next(x: Bool, y: Bool, c: Bool) -> Bool:
  match x:
    case False{}:
      Bool.and(y, c)
    case True{}:
      Bool.or(y, c)

# the carry out of a + b + c; with f, out of a + not b + c, where False is a
# borrow
def out(n: Nat, a: Word(n), b: Word(n), f: Bool, c: Bool) -> Bool:
  match n:
    case 0n:
      c
    case 1n+p:
      match a b f:
        case WCon{x, at} WCon{y, bt} False{}:
          out(p, at, bt, False{}, out.next(x, y, c))
        case WCon{x, at} WCon{y, bt} True{}:
          out(p, at, bt, True{}, out.next(x, Bool.not(y), c))

def adc.cat(n: Nat, +m: Nat, a: Word(n), b: Word(n), +c: Word(m), +d: Word(m), f: Bool, +k: Bool) ->
  {Word.adc(Nat.add(n, m), cat(n, m, a, c), cat(n, m, b, d), f, k) ==
    cat(n, m, Word.adc(n, a, b, f, k), Word.adc(m, c, d, f, out(n, a, b, f, k))) : Word(Nat.add(n, m))}:
  match n a b f:
    case 0n WNil{} WNil{} _:
      {==}
    case 1n++p WCon{False{}, +t} WCon{+y, +u} False{}:
      con.eq(Nat.add(p, m), Bool.xor(y, k), Word.adc(Nat.add(p, m), cat(p, m, t, c), cat(p, m, u, d), False{}, Bool.and(y, k)),
        cat(p, m, Word.adc(p, t, u, False{}, Bool.and(y, k)), Word.adc(m, c, d, False{}, out(p, t, u, False{}, Bool.and(y, k)))),
        adc.cat(p, m, t, u, c, d, False{}, Bool.and(y, k)))
    case 1n++p WCon{True{}, +t} WCon{+y, +u} False{}:
      con.eq(Nat.add(p, m), Bool.not(Bool.xor(y, k)), Word.adc(Nat.add(p, m), cat(p, m, t, c), cat(p, m, u, d), False{}, Bool.or(y, k)),
        cat(p, m, Word.adc(p, t, u, False{}, Bool.or(y, k)), Word.adc(m, c, d, False{}, out(p, t, u, False{}, Bool.or(y, k)))),
        adc.cat(p, m, t, u, c, d, False{}, Bool.or(y, k)))
    case 1n++p WCon{False{}, +t} WCon{+y, +u} True{}:
      con.eq(Nat.add(p, m), Bool.xor(Bool.not(y), k), Word.adc(Nat.add(p, m), cat(p, m, t, c), cat(p, m, u, d), True{}, Bool.and(Bool.not(y), k)),
        cat(p, m, Word.adc(p, t, u, True{}, Bool.and(Bool.not(y), k)), Word.adc(m, c, d, True{}, out(p, t, u, True{}, Bool.and(Bool.not(y), k)))),
        adc.cat(p, m, t, u, c, d, True{}, Bool.and(Bool.not(y), k)))
    case 1n++p WCon{True{}, +t} WCon{+y, +u} True{}:
      con.eq(Nat.add(p, m), Bool.not(Bool.xor(Bool.not(y), k)), Word.adc(Nat.add(p, m), cat(p, m, t, c), cat(p, m, u, d), True{}, Bool.or(Bool.not(y), k)),
        cat(p, m, Word.adc(p, t, u, True{}, Bool.or(Bool.not(y), k)), Word.adc(m, c, d, True{}, out(p, t, u, True{}, Bool.or(Bool.not(y), k)))),
        adc.cat(p, m, t, u, c, d, True{}, Bool.or(Bool.not(y), k)))

def adc.zero(n: Nat, a: Word(n)) -> {Word.adc(n, a, Word.zero(n), False{}, False{}) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      con.eq(p, False{}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, adc.zero(p, t))
    case 1n++p WCon{True{}, +t}:
      con.eq(p, True{}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, adc.zero(p, t))

def out.zero(n: Nat, a: Word(n)) -> {out(n, a, Word.zero(n), False{}, False{}) == False{} : Bool}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      out.zero(p, t)
    case 1n+p WCon{True{}, t}:
      out.zero(p, t)

def sbc.zero(n: Nat, a: Word(n)) -> {Word.adc(n, a, Word.zero(n), True{}, True{}) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      con.eq(p, False{}, Word.adc(p, t, Word.zero(p), True{}, True{}), t, sbc.zero(p, t))
    case 1n++p WCon{True{}, +t}:
      con.eq(p, True{}, Word.adc(p, t, Word.zero(p), True{}, True{}), t, sbc.zero(p, t))

def bout.zero(n: Nat, a: Word(n)) -> {out(n, a, Word.zero(n), True{}, True{}) == True{} : Bool}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      bout.zero(p, t)
    case 1n+p WCon{True{}, t}:
      bout.zero(p, t)

# Order
# -----

# the order of two words, from that of their high parts, then their low ones
def seq(hi: Cmp, lo: Cmp) -> Cmp:
  match hi:
    case LT{}:
      LT{}
    case EQ{}:
      lo
    case GT{}:
      GT{}

def seq.fin(hi: Cmp, -x: Bool, -y: Bool, -lo: Cmp) -> {Word.cmp.fin(x, y, seq(hi, lo)) == seq(hi, Word.cmp.fin(x, y, lo)) : Cmp}:
  match hi:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def cmp.cat.nil(c: Cmp) -> {c == seq(c, EQ{}) : Cmp}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def cmp.cat(n: Nat, +m: Nat, a: Word(n), b: Word(n), +c: Word(m), +d: Word(m)) ->
  {Word.cmp(Nat.add(n, m), cat(n, m, a, c), cat(n, m, b, d)) == seq(Word.cmp(m, c, d), Word.cmp(n, a, b)) : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}:
      cmp.cat.nil(Word.cmp(m, c, d))
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      %seq.fin(Word.cmp(m, c, d), x, y, Word.cmp(p, t, u)) : {Word.cmp.fin(x, y, Word.cmp(Nat.add(p, m), cat(p, m, t, c), cat(p, m, u, d))) == _ : Cmp}
      Equal.cong(Cmp, Cmp, r => Word.cmp.fin(x, y, r), Word.cmp(Nat.add(p, m), cat(p, m, t, c), cat(p, m, u, d)), seq(Word.cmp(m, c, d), Word.cmp(p, t, u)),
        cmp.cat(p, m, t, u, c, d))

def cmp.same.bit(x: Bool) -> {Word.cmp.fin(x, x, EQ{}) == EQ{} : Cmp}:
  match x:
    case False{}:
      {==}
    case True{}:
      {==}

def cmp.same(n: Nat, a: Word(n)) -> {Word.cmp(n, a, a) == EQ{} : Cmp}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, +t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, cmp.same(p, t)) : {Word.cmp.fin(x, x, _) == EQ{} : Cmp}
      cmp.same.bit(x)

def fin.eq(x: Bool, y: Bool, c: Cmp, h: {Word.cmp.fin(x, y, c) == EQ{} : Cmp}) -> K.P2({x == y : Bool}, {c == EQ{} : Cmp}):
  match x y c:
    case False{} False{} EQ{}:
      ({==}, {==})
    case True{} True{} EQ{}:
      ({==}, {==})
    case False{} True{} EQ{}:
      K.ff(K.P2({False{} == True{} : Bool}, {EQ{} == EQ{} : Cmp}), Equal.cong(Cmp, Bool, k => Cmp.is_eq(k), LT{}, EQ{}, h))
    case True{} False{} EQ{}:
      K.ff(K.P2({True{} == False{} : Bool}, {EQ{} == EQ{} : Cmp}), Equal.cong(Cmp, Bool, k => Cmp.is_eq(k), GT{}, EQ{}, h))
    case +x0 +y0 LT{}:
      K.ff(K.P2({x0 == y0 : Bool}, {LT{} == EQ{} : Cmp}), Equal.cong(Cmp, Bool, k => Cmp.is_eq(k), LT{}, EQ{}, h))
    case +x0 +y0 GT{}:
      K.ff(K.P2({x0 == y0 : Bool}, {GT{} == EQ{} : Cmp}), Equal.cong(Cmp, Bool, k => Cmp.is_eq(k), GT{}, EQ{}, h))

def eq.word.con(-p: Nat, -x: Bool, -y: Bool, -t: Word(p), -u: Word(p), r: K.P2({x == y : Bool}, {Word.cmp(p, t, u) == EQ{} : Cmp}),
  ih: {Word.cmp(p, t, u) == EQ{} : Cmp} -> {t == u : Word(p)}) -> {WCon{x, t} == WCon{y, u} : Word(1n+p)}:
  (a, b) = r
  con2.eq(p, x, y, t, u, a, ih(b))

# words that compare as equal are the same
def eq.word(n: Nat, a: Word(n), b: Word(n), h: {Word.cmp(n, a, b) == EQ{} : Cmp}) -> {a == b : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      eq.word.con(p, x, y, t, u, fin.eq(x, y, Word.cmp(p, t, u), h), e => eq.word(p, t, u, e))

def is_eq.cmp(c: Cmp, h: {Cmp.is_eq(c) == True{} : Bool}) -> {c == EQ{} : Cmp}:
  match c:
    case LT{}:
      K.ff({LT{} == EQ{} : Cmp}, h)
    case EQ{}:
      {==}
    case GT{}:
      K.ff({GT{} == EQ{} : Cmp}, h)

def byte_same(+a: Word(8n), +b: Word(8n), h: {Sd.Byte.is_eq(a, b) == True{} : Bool}) -> {a == b : Word(8n)}:
  eq.word(8n, a, b, is_eq.cmp(Word.cmp(8n, a, b), h))

# what out gives of a difference, from the order of its terms
def over(c: Cmp, k: Bool) -> Bool:
  match c:
    case LT{}:
      False{}
    case EQ{}:
      k
    case GT{}:
      True{}

def over.fin(c: Cmp, x: Bool, y: Bool, -k: Bool) -> {over(c, out.next(x, Bool.not(y), k)) == over(Word.cmp.fin(x, y, c), k) : Bool}:
  match c x y:
    case LT{} _ _:
      {==}
    case GT{} _ _:
      {==}
    case EQ{} False{} False{}:
      {==}
    case EQ{} False{} True{}:
      {==}
    case EQ{} True{} False{}:
      {==}
    case EQ{} True{} True{}:
      {==}

def out.cmp(n: Nat, a: Word(n), b: Word(n), +k: Bool) -> {out(n, a, b, True{}, k) == over(Word.cmp(n, a, b), k) : Bool}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      Equal.trans(Bool, out(p, t, u, True{}, out.next(x, Bool.not(y), k)), over(Word.cmp(p, t, u), out.next(x, Bool.not(y), k)),
        over(Word.cmp.fin(x, y, Word.cmp(p, t, u)), k), out.cmp(p, t, u, out.next(x, Bool.not(y), k)), over.fin(Word.cmp(p, t, u), x, y, k))

# No bit is set
# -------------

def is_zero(n: Nat, w: Word(n)) -> Bool:
  match n w:
    case 0n WNil{}:
      True{}
    case 1n+p WCon{b, t}:
      Bool.not(b) && is_zero(p, t)

def zero.eq(n: Nat, w: Word(n), +h: {is_zero(n, w) == True{} : Bool}) -> {w == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      con2.eq(p, b, False{}, t, Word.zero(p), K.not.t(b, K.and.l(Bool.not(b), is_zero(p, t), h)), zero.eq(p, t, K.and.r(Bool.not(b), is_zero(p, t), h)))

# Sizes
# -----

def resize.none(m: Nat, w: Word(m)) -> {Sd.Word.resize(m, 0n, w) == WNil{} : Word(0n)}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def resize.zero(m: Nat) -> {Sd.Word.resize(0n, m, WNil{}) == Word.zero(m) : Word(m)}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def resize.low(n: Nat, +m: Nat, w: Word(Nat.add(n, m))) -> {Sd.Word.resize(Nat.add(n, m), n, w) == Sd.Word.low(n, m, w) : Word(n)}:
  match n:
    case 0n:
      resize.none(m, w)
    case 1n++p:
      match w:
        case WCon{+b, +t}:
          con.eq(p, b, Sd.Word.resize(Nat.add(p, m), p, t), Sd.Word.low(p, m, t), resize.low(p, m, t))

def resize.pad(n: Nat, +m: Nat, w: Word(n)) -> {Sd.Word.resize(n, Nat.add(n, m), w) == Sd.Word.pad(n, m, w) : Word(Nat.add(n, m))}:
  match n w:
    case 0n WNil{}:
      resize.zero(m)
    case 1n++p WCon{+b, +t}:
      con.eq(Nat.add(p, m), b, Sd.Word.resize(p, Nat.add(p, m), t), Sd.Word.pad(p, m, t), resize.pad(p, m, t))
