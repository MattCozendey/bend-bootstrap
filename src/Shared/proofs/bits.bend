# How Base counts bits
# ====================
#
# U32.popcount adds the bits of fields of 2, of 4 and of 8 bits, and then the four bytes. Each word on the way is a D.Row, and each
# step is a sum of two rows. A mask stands first in an and, where it takes the bits with no look at them.

import Base
import ../shared.bend as Sd
import ../num/int.bend as In
import ./kit.bend as K
import ./word.bend as W
import ./num.bend as N
import ./numop.bend as Q
import ./double.bend as Dou
import ./sums.bend as U
import ./half.bend as H
import ./lin.bend as L
import ./arith.bend as A
import ./logic.bend as Lo
import ./digits.bend as D
import ./nat.bend as Na
import ./split.bend as By
import ./u32.bend as U321

def Ones(n: Nat, w: Word(n)) -> Nat:
  match n w:
    case 0n WNil{}:
      0n
    case 1n+p WCon{False{}, t}:
      Ones(p, t)
    case 1n+p WCon{True{}, t}:
      1n+Ones(p, t)

def ones.le(n: Nat, w: Word(n)) -> K.Yes(Nat.is_le(Ones(n, w), n)):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{True{}, t}:
      ones.le(p, t)
    case 1n++p WCon{False{}, +t}:
      K.le.succ(Ones(p, t), p, ones.le(p, t))

def ones.cat(n: Nat, -m: Nat, x: Word(n), -y: Word(m)) -> {Ones(Nat.add(n, m), W.cat(n, m, x, y)) == Nat.add(Ones(n, x), Ones(m, y)) : Nat}:
  match n x:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      ones.cat(p, m, t, y)
    case 1n+p WCon{True{}, t}:
      %ones.cat(p, m, t, y) : {1n+Ones(Nat.add(p, m), W.cat(p, m, t, y)) == 1n+_ : Nat}
      {==}

# the 1 bits of each field
def Counts(+k: Nat, m: Nat, +w: Word(Nat.mul(m, k))) -> D.Vec(m):
  match m:
    case 0n:
      Unit{}
    case 1n++p:
      (Ones(k, Sd.Word.low(k, Nat.mul(p, k), w)), Counts(k, p, Sd.Word.high(k, Nat.mul(p, k), w)))

def counts.le(+k: Nat, m: Nat, +w: Word(Nat.mul(m, k))) -> D.Most(k, m, Counts(k, m, w)):
  match m:
    case 0n:
      Unit{}
    case 1n++p:
      (ones.le(k, Sd.Word.low(k, Nat.mul(p, k), w)), counts.le(k, p, Sd.Word.high(k, Nat.mul(p, k), w)))

def Sum(m: Nat, v: D.Vec(m)) -> Nat:
  match m v:
    case 0n _:
      0n
    case 1n+p Tuple{x, r}:
      Nat.add(x, Sum(p, r))

def counts.sum(+k: Nat, m: Nat, +w: Word(Nat.mul(m, k))) -> {Sum(m, Counts(k, m, w)) == Ones(Nat.mul(m, k), w) : Nat}:
  match m:
    case 0n:
      {\{WNil: {==}; \{}} : @w2: Word(0n) -> {0n == Ones(0n, w2) : Nat}}(w)
    case 1n++p:
      +q = Nat.mul(p, k)
      +x = Sd.Word.low(k, q, w)
      +y = Sd.Word.high(k, q, w)
      %Equal.sym(Nat, Sum(p, Counts(k, p, y)), Ones(q, y), counts.sum(k, p, y)) : {Nat.add(Ones(k, x), _) == Ones(Nat.add(k, q), w) : Nat}
      %ones.cat(k, q, x, y) : {_ == Ones(Nat.add(k, q), w) : Nat}
      %W.cat.eta(k, q, w) : {Ones(Nat.add(k, q), W.cat(k, q, x, y)) == Ones(Nat.add(k, q), _) : Nat}
      {==}

# One bit to the right
# --------------------

def Hd(n: Nat, w: Word(n)) -> Bool:
  match n w:
    case 0n WNil{}:
      False{}
    case 1n+p WCon{b, _}:
      b

def Shr(n: Nat, w: Word(n)) -> Word(n):
  match n w:
    case 0n WNil{}:
      w
    case 1n++p WCon{_, +t}:
      WCon{Hd(p, t), Shr(p, t)}

def pad.is(n: Nat, w: Word(n)) -> {Word.shr.pad(n, w) == WCon{Hd(n, w), Shr(n, w)} : Word(1n+n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      W.con.eq(1n+p, b, Word.shr.pad(p, t), WCon{Hd(p, t), Shr(p, t)}, pad.is(p, t))

def shr.is(n: Nat, w: Word(n)) -> {Word.shr(n, w) == Shr(n, w) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{_, +t}:
      pad.is(p, t)

def masked(+n: Nat, +w: Word(n), +m: Word(n)) -> {Word.and(n, Word.shr(n, w), m) == Word.and(n, m, Shr(n, w)) : Word(n)}:
  %shr.is(n, w) : {Word.and(n, Word.shr(n, w), m) == Word.and(n, m, _) : Word(n)}
  Lo.and.comm(n, Word.shr(n, w), m)

# The first two steps
# -------------------

# m times the bits a b c d
def Mask(m: Nat, +a: Bool, +b: Bool, +c: Bool, +d: Bool) -> Word(Nat.mul(m, 4n)):
  match m:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{a, WCon{b, WCon{c, WCon{d, Mask(p, a, b, c, d)}}}}

def Twos(+m: Nat, +w: Word(Nat.mul(m, 4n))) -> Word(Nat.mul(m, 4n)):
  Word.sub(Nat.mul(m, 4n), w, Word.and(Nat.mul(m, 4n), Mask(m, True{}, False{}, True{}, False{}), Shr(Nat.mul(m, 4n), w)))

def Fours(+m: Nat, +a: Word(Nat.mul(m, 4n))) -> Word(Nat.mul(m, 4n)):
  +n = Nat.mul(m, 4n)
  +k = Mask(m, True{}, True{}, False{}, False{})
  Word.add(n, Word.and(n, k, a), Word.and(n, k, Shr(n, Shr(n, a))))

def two(-n: Nat, x: Bool, y: Bool, -t: Word(n), -u: Word(n)) -> {Word.sub(2n+n, WCon{x, WCon{y, t}}, WCon{y, WCon{False{}, u}}) == WCon{Bool.xor(x, y), WCon{Bool.and(x, y), Word.sub(n, t, u)}} : Word(2n+n)}:
  match x y:
    case True{} True{}:
      {==}
    case _ False{}:
      {==}
    case False{} True{}:
      {==}
def four(-n: Nat, x: Bool, y: Bool, z: Bool, v: Bool, -t: Word(n), -u: Word(n)) ->
  {Word.add(4n+n, WCon{Bool.xor(x, y), WCon{Bool.and(x, y), WCon{False{}, WCon{False{}, t}}}}, WCon{Bool.xor(z, v), WCon{Bool.and(z, v), WCon{False{}, WCon{False{}, u}}}})
    == W.cat(4n, n, D.Digits(4n, Ones(4n, WCon{x, WCon{y, WCon{z, WCon{v, WNil{}}}}})), Word.add(n, t, u)) : Word(4n+n)}:
  match x y z v:
    case True{} True{} True{} True{}:
      {==}
    case _ True{} True{} False{}:
      {==}
    case _ True{} False{} True{}:
      {==}
    case _ True{} False{} False{}:
      {==}
    case _ False{} True{} True{}:
      {==}
    case _ False{} True{} False{}:
      {==}
    case _ False{} False{} True{}:
      {==}
    case _ False{} False{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}
def fours(m: Nat, w: Word(Nat.mul(m, 4n))) -> {Fours(m, Twos(m, w)) == D.Row(4n, m, Counts(4n, m, w)) : Word(Nat.mul(m, 4n))}:
  match m w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, WCon{+y, WCon{+z, WCon{+v, +t}}}}:
      -t1 = Twos(1n+p, WCon{x, WCon{y, WCon{z, WCon{v, t}}}})
      +n = Nat.mul(p, 4n)
      +a = Twos(p, t)
      +u = Word.and(n, Mask(p, True{}, False{}, True{}, False{}), Shr(n, t))
      +k = Mask(p, True{}, True{}, False{}, False{})
      +d = D.Digits(4n, Ones(4n, WCon{x, WCon{y, WCon{z, WCon{v, WNil{}}}}}))
      %fours(p, t) : {Fours(1n+p, t1) == W.cat(4n, n, d, _) : Word(4n+n)}
      %four(n, x, y, z, v, Word.and(n, k, a), Word.and(n, k, Shr(n, Shr(n, a)))) : {Fours(1n+p, t1) == _ : Word(4n+n)}
      Equal.cong(Word(4n+n), Word(4n+n), a2 => Fours(1n+p, a2), t1, WCon{Bool.xor(x, y), WCon{Bool.and(x, y), WCon{Bool.xor(z, v), WCon{Bool.and(z, v), a}}}},
        (%two(n, z, v, t, u) : {t1 == WCon{Bool.xor(x, y), WCon{Bool.and(x, y), _}} : Word(4n+n)};
         two(2n+n, x, y, WCon{z, WCon{v, t}}, WCon{v, WCon{False{}, u}})))

# The last two steps
# ------------------

def mul.comm(+n: Nat, +a: Word(n), +b: Word(n)) -> {Word.mul(n, a, b) == Word.mul(n, b, a) : Word(n)}:
  +x = N.to(n, a)
  +y = N.to(n, b)
  -t1 = Word.mul(n, N.from(n, y), N.from(n, x))
  %Q.inc.to(n, a) : {Word.mul(n, _, b) == Word.mul(n, b, _) : Word(n)}
  %Q.inc.to(n, b) : {Word.mul(n, N.from(n, x), _) == Word.mul(n, _, N.from(n, x)) : Word(n)}
  %Equal.sym(Word(n), Word.mul(n, N.from(n, x), N.from(n, y)), N.from(n, Nat.mul(x, y)), U.mul(n, x, y, Dou.fits.to(n, a))) : {_ == t1 : Word(n)}
  %L.mul.flip(y, x) : {N.from(n, _) == t1 : Word(n)}
  Equal.sym(Word(n), t1, N.from(n, Nat.mul(y, x)), U.mul(n, y, x, Dou.fits.to(n, b)))

def Bytes(+b: Word(32n)) -> Word(32n):
  Word.and(32n, Word.add(32n, b, Word.shr(32n, Word.shr(32n, Word.shr(32n, Word.shr(32n, b))))), H.bits(252645135))

def Top(c: Word(32n)) -> Nat:
  U32.to_nat(U32.shrn(U32{Word.mul(32n, c, H.bits(16843009))}, 24n))

def top.is(+a: Nat, +b: Nat, +c: Nat, +d: Nat, m: D.Most(8n, 4n, (a, (b, (c, (d, Unit{}))))))
  -> {Top(D.Row(8n, 4n, (a, (b, (c, (d, Unit{})))))) == Nat.add(Nat.add(Nat.add(d, c), b), a) : Nat}:
  (+ha, (+hb, (+hc, (+hd, _)))) = m
  +v0 = {(a, (b, (c, (d, Unit{})))) : D.Vec(4n)}
  +v1 = {(0n, (a, (b, (c, Unit{})))) : D.Vec(4n)}
  +v2 = {(0n, (0n, (a, (b, Unit{})))) : D.Vec(4n)}
  +v3 = {(0n, (0n, (0n, (a, Unit{})))) : D.Vec(4n)}
  +s1 = D.Plus(4n, v0, v1)
  +s2 = D.Plus(4n, s1, v2)
  +h0 = {(ha, (hb, (hc, (hd, Unit{})))) : D.Most(8n, 4n, v0)}
  +h1 = {({==}, (ha, (hb, (hc, Unit{})))) : D.Most(8n, 4n, v1)}
  +h2 = {({==}, ({==}, (ha, (hb, Unit{})))) : D.Most(8n, 4n, v2)}
  +h3 = {({==}, ({==}, ({==}, (ha, Unit{})))) : D.Most(8n, 4n, v3)}
  +m1 = D.most.plus(4n, 8n, 8n, v0, v1, h0, h1)
  +m2 = D.most.plus(4n, 16n, 8n, s1, v2, m1, h2)
  +r = Nat.add(Nat.add(Nat.add(d, c), b), a)
  +t1 = D.Digits(8n, r)
  +R0 = D.Row(8n, 4n, v0)
  +R1 = D.Row(8n, 4n, v1)
  +R2 = D.Row(8n, 4n, v2)
  +R3 = D.Row(8n, 4n, v3)
  %mul.comm(32n, H.bits(16843009), R0) : {U32.to_nat(U32.shrn(U32{_}, 24n)) == r : Nat}
  %Equal.sym(Word(32n), Word.add(32n, Word.zero(32n), R0), R0, N.zero.add(32n, R0)) : {U32.to_nat(U32.shrn(U32{Word.add(32n, Word.add(32n, Word.add(32n, _, R1), R2), R3)}, 24n)) == r : Nat}
  %Equal.sym(Word(32n), Word.add(32n, R0, R1), D.Row(8n, 4n, s1), D.plus(8n, 4n, v0, v1, 8n, 8n, {==}, h0, h1)) : {U32.to_nat(U32.shrn(U32{Word.add(32n, Word.add(32n, _, R2), R3)}, 24n)) == r : Nat}
  %Equal.sym(Word(32n), Word.add(32n, D.Row(8n, 4n, s1), R2), D.Row(8n, 4n, s2), D.plus(8n, 4n, s1, v2, 16n, 8n, {==}, m1, h2)) : {U32.to_nat(U32.shrn(U32{Word.add(32n, _, R3)}, 24n)) == r : Nat}
  %Equal.sym(Word(32n), Word.add(32n, D.Row(8n, 4n, s2), R3), D.Row(8n, 4n, D.Plus(4n, s2, v3)), D.plus(8n, 4n, s2, v3, 24n, 8n, {==}, m2, h3)) : {U32.to_nat(U32.shrn(U32{_}, 24n)) == r : Nat}
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(8n, 24n, t1)), N.to(8n, t1), N.to.pad(8n, 24n, t1)) : {_ == r : Nat}
  %Equal.sym(Word(8n), t1, N.from(8n, r), D.from(8n, r)) : {N.to(8n, _) == r : Nat}
  N.fits.eq(8n, r, N.fits.le(8n, r, 32n, L.le.sum(Nat.add(Nat.add(d, c), b), 24n, a, 8n, L.le.sum(Nat.add(d, c), 16n, b, 8n, L.le.sum(d, 8n, c, 8n, hd, hc), hb), ha), {==}))

# the eight counts of 4 bits give the count of all
def total(v: D.Vec(8n), m: D.Most(4n, 8n, v)) -> {Top(Bytes(D.Row(4n, 8n, v))) == Sum(8n, v) : Nat}:
  (+a, (+b, (+c, (+d, (+e, (+f, (+g, (+h, Unit{})))))))) = v
  (+ha, (+hb, (+hc, (+hd, (+he, (+hf, (+hg, (+hh, _)))))))) = m
  +v = {(a, (b, (c, (d, (e, (f, (g, (h, Unit{})))))))) : D.Vec(8n)}
  +r = {(b, (c, (d, (e, (f, (g, (h, (0n, Unit{})))))))) : D.Vec(8n)}
  +s = D.Plus(8n, v, r)
  +t = {(Nat.add(a, b), (Nat.add(c, d), (Nat.add(e, f), (Nat.add(g, h), Unit{})))) : D.Vec(4n)}
  +z = {(Nat.add(a, b), (0n, (Nat.add(c, d), (0n, (Nat.add(e, f), (0n, (Nat.add(g, h), (0n, Unit{})))))))) : D.Vec(8n)}
  +x = L.le.sum(a, 4n, b, 4n, ha, hb)
  +y = L.le.sum(c, 4n, d, 4n, hc, hd)
  +i = L.le.sum(e, 4n, f, 4n, he, hf)
  +j = L.le.sum(g, 4n, h, 4n, hg, hh)
  +n = Sum(8n, v)
  %Equal.sym(Word(32n), Word.add(32n, D.Row(4n, 8n, v), D.Row(4n, 8n, r)), D.Row(4n, 8n, s), D.plus(4n, 8n, v, r, 4n, 4n, {==}, (ha, (hb, (hc, (hd, (he, (hf, (hg, (hh, Unit{})))))))), (hb, (hc, (hd, (he, (hf, (hg, (hh, ({==}, Unit{})))))))))) : {Top(Word.and(32n, _, H.bits(252645135))) == n : Nat}
  %Lo.and.comm(32n, H.bits(252645135), D.Row(4n, 8n, s)) : {Top(_) == n : Nat}
  %Equal.sym(Word(32n), D.Row(4n, 8n, z), N.from(32n, D.Val(4n, 8n, z)), D.row(4n, 8n, z, 8n, {==}, (x, ({==}, (y, ({==}, (i, ({==}, (j, ({==}, Unit{})))))))))) : {Top(_) == n : Nat}
  %D.row(8n, 4n, t, 8n, {==}, (x, (y, (i, (j, Unit{}))))) : {Top(_) == n : Nat}
  %Equal.sym(Nat, Top(D.Row(8n, 4n, t)), Nat.add(Nat.add(Nat.add(Nat.add(g, h), Nat.add(e, f)), Nat.add(c, d)), Nat.add(a, b)), top.is(Nat.add(a, b), Nat.add(c, d), Nat.add(e, f), Nat.add(g, h), (x, (y, (i, (j, Unit{})))))) : {_ == n : Nat}
  L.eq([a, b, c, d, e, f, g, h], [], L.P{L.P{L.P{L.P{L.V{6n}, L.V{7n}}, L.P{L.V{4n}, L.V{5n}}}, L.P{L.V{2n}, L.V{3n}}}, L.P{L.V{0n}, L.V{1n}}},
    L.P{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{L.V{3n}, L.P{L.V{4n}, L.P{L.V{5n}, L.P{L.V{6n}, L.P{L.V{7n}, L.C{0n}}}}}}}}}, {==})

def popcount.w(+w: Word(32n)) -> {U32.popcount(U32{w}) == Ones(32n, w) : Nat}:
  +m = H.bits(858993459)
  +a = Twos(8n, w)
  +n = Ones(32n, w)
  %Equal.sym(Word(32n), Word.and(32n, Word.shr(32n, w), H.bits(1431655765)), Word.and(32n, H.bits(1431655765), Shr(32n, w)), masked(32n, w, H.bits(1431655765))) : {(a2 => Top(Bytes(Word.add(32n, Word.and(32n, a2, m), Word.and(32n, Word.shr(32n, Word.shr(32n, a2)), m)))) : @+a2: Word(32n) -> Nat)(Word.sub(32n, w, _)) == n : Nat}
  %Lo.and.comm(32n, m, a) : {Top(Bytes(Word.add(32n, _, Word.and(32n, Word.shr(32n, Word.shr(32n, a)), m)))) == n : Nat}
  %Equal.sym(Word(32n), Word.shr(32n, a), Shr(32n, a), shr.is(32n, a)) : {Top(Bytes(Word.add(32n, Word.and(32n, m, a), Word.and(32n, Word.shr(32n, _), m)))) == n : Nat}
  %Equal.sym(Word(32n), Word.and(32n, Word.shr(32n, Shr(32n, a)), m), Word.and(32n, m, Shr(32n, Shr(32n, a))), masked(32n, Shr(32n, a), m)) : {Top(Bytes(Word.add(32n, Word.and(32n, m, a), _))) == n : Nat}
  %Equal.sym(Word(32n), Fours(8n, a), D.Row(4n, 8n, Counts(4n, 8n, w)), fours(8n, w)) : {Top(Bytes(_)) == n : Nat}
  %counts.sum(4n, 8n, w) : {Top(Bytes(D.Row(4n, 8n, Counts(4n, 8n, w)))) == _ : Nat}
  total(Counts(4n, 8n, w), counts.le(4n, 8n, w))

# The counts of Wasm
# ------------------

# n bits hold the number n
def wide(n: Nat) -> K.Yes(N.fits(n, n)):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+p):
      N.fits.le(2n+p, 2n+p, Nat.double(1n+p), (%Equal.sym(Nat, Nat.double(p), Nat.add(p, p), Q.twice(p)) : K.Yes(Nat.is_le(p, _)); K.le.add(p, p)), Q.fits.double(1n+p, 1n+p, wide(1n+p)))

def small(+n: Nat, +m: Nat, +h: K.Yes(Nat.is_le(m, n))) -> K.Yes(N.fits(n, m)):
  N.fits.le(n, m, n, h, wide(n))

def pad1(+p: Nat, +m: Nat, +h: K.Yes(Nat.is_le(m, p))) -> {Word.shr.pad(p, N.from(p, m)) == N.from(1n+p, m) : Word(1n+p)}:
  Q.pad1(m, p, small(p, m, h))

def popcnt.is(n: Nat, w: Word(n)) -> {In.Int.popcnt(n, w) == N.from(n, Ones(n, w)) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      %Equal.sym(Word(p), In.Int.popcnt(p, t), N.from(p, Ones(p, t)), popcnt.is(p, t)) : {Word.shr.pad(p, _) == N.from(1n+p, Ones(p, t)) : Word(1n+p)}
      pad1(p, Ones(p, t), ones.le(p, t))
    case 1n++p WCon{True{}, +t}:
      %Equal.sym(Word(p), In.Int.popcnt(p, t), N.from(p, Ones(p, t)), popcnt.is(p, t)) : {Word.inc(1n+p, Word.shr.pad(p, _)) == N.from(1n+p, 1n+Ones(p, t)) : Word(1n+p)}
      %pad1(p, Ones(p, t), ones.le(p, t)) : {Word.inc(1n+p, Word.shr.pad(p, N.from(p, Ones(p, t)))) == Word.inc(1n+p, _) : Word(1n+p)}
      {==}

def Tz(n: Nat, w: Word(n)) -> Nat:
  match n w:
    case 0n WNil{}:
      0n
    case 1n+p WCon{True{}, _}:
      0n
    case 1n+p WCon{False{}, t}:
      1n+Tz(p, t)

def tz.le(n: Nat, w: Word(n)) -> K.Yes(Nat.is_le(Tz(n, w), n)):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{True{}, _}:
      {==}
    case 1n+p WCon{False{}, t}:
      tz.le(p, t)

def ctz.is(n: Nat, w: Word(n)) -> {In.Int.ctz(n, w) == N.from(n, Tz(n, w)) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{True{}, _}:
      {==}
    case 1n++p WCon{False{}, +t}:
      %Equal.sym(Word(p), In.Int.ctz(p, t), N.from(p, Tz(p, t)), ctz.is(p, t)) : {Word.inc(1n+p, Word.shr.pad(p, _)) == N.from(1n+p, 1n+Tz(p, t)) : Word(1n+p)}
      %pad1(p, Tz(p, t), tz.le(p, t)) : {Word.inc(1n+p, Word.shr.pad(p, N.from(p, Tz(p, t)))) == Word.inc(1n+p, _) : Word(1n+p)}
      {==}

# a 1 bit above
def tz.cat(n: Nat, -m: Nat, x: Word(n)) -> {Tz(Nat.add(n, 1n+m), W.cat(n, 1n+m, x, WCon{True{}, Word.zero(m)})) == Tz(n, x) : Nat}:
  match n x:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{True{}, _}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      %tz.cat(p, m, t) : {1n+Tz(Nat.add(p, 1n+m), W.cat(p, 1n+m, t, WCon{True{}, Word.zero(m)})) == 1n+_ : Nat}
      {==}

def none.both(n: Nat, w: Word(n)) -> {Ones(n, Word.and(n, Word.not(n, w), w)) == 0n : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{True{}, t}:
      none.both(p, t)
    case 1n+p WCon{False{}, t}:
      none.both(p, t)

def below(n: Nat, w: Word(n)) -> {Ones(n, Word.and(n, Word.not(n, w), Word.adc(n, w, Word.zero(n), True{}, False{}))) == Tz(n, w) : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{True{}, +t}:
      %Equal.sym(Word(p), Word.adc(p, t, Word.zero(p), True{}, True{}), t, W.sbc.zero(p, t)) : {Ones(p, Word.and(p, Word.not(p, t), _)) == 0n : Nat}
      none.both(p, t)
    case 1n+(+p) WCon{False{}, +t}:
      %below(p, t) : {1n+Ones(p, Word.and(p, Word.not(p, t), Word.adc(p, t, Word.zero(p), True{}, False{}))) == 1n+_ : Nat}
      {==}

# The length of a number
# ----------------------

def Len.if(k: Nat, b: Bool) -> Nat:
  match k b:
    case 0n False{}:
      0n
    case 0n True{}:
      1n
    case 1n+p _:
      2n+p

def Len(n: Nat, w: Word(n)) -> Nat:
  match n w:
    case 0n WNil{}:
      0n
    case 1n+p WCon{b, t}:
      Len.if(Len(p, t), b)

def Le32(u: U32) -> Nat:
  Len(32n, H.bits(u))

def len.le(n: Nat, w: Word(n)) -> K.Yes(Nat.is_le(Len(n, w), n)):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{b, +t}:
      {\{Zero: \{False: h2 => {==}; \{True: h2 => K.le.of_zero(p); \{}}}; \{Succ: _ => _ => h2 => h2; \{}}} : @k2: Nat -> @b2: Bool -> @h2: K.Yes(Nat.is_le(k2, p)) -> K.Yes(Nat.is_le(Len.if(k2, b2), 1n+p))}(Len(p, t), b, len.le(p, t))

# without its lowest bit
def len.shr(n: Nat, +b: Bool, w: Word(n)) -> {Len(1n+n, Shr(1n+n, WCon{b, w})) == Len(n, w) : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+c, +t}:
      %len.shr(p, c, t) : {Len.if(Len(1n+p, Shr(1n+p, WCon{c, t})), c) == Len.if(_, c) : Nat}
      {==}

def len.pred(k: Nat, b: Bool) -> {k == Nat.sub(Len.if(k, b), 1n) : Nat}:
  match k b:
    case 0n False{}:
      {==}
    case 0n True{}:
      {==}
    case 1n+_ _:
      {==}

def len.shrn(+u: U32, s: Nat) -> {Le32(U32.shrn(u, s)) == Nat.sub(Le32(u), s) : Nat}:
  match s:
    case 0n:
      Equal.sym(Nat, Nat.sub(Le32(u), 0n), Le32(u), K.sub.zero(Le32(u)))
    case 1n++p:
      -t1 = U32.shr(U32.shrn(u, p))
      %K.add.comm(p, 1n) : {Le32(t1) == Nat.sub(Le32(u), _) : Nat}
      %A.sub.sub(Le32(u), p, 1n) : {Le32(t1) == _ : Nat}
      %len.shrn(u, p) : {Le32(t1) == Nat.sub(_, 1n) : Nat}
      {\{U32: \{WCon: +b => +t => (%Equal.sym(Word(32n), Word.shr(32n, WCon{b, t}), Shr(32n, WCon{b, t}), shr.is(32n, WCon{b, t})) : {Len(32n, _) == Nat.sub(Len.if(Len(31n, t), b), 1n) : Nat}; %len.pred(Len(31n, t), b) : {Len(32n, Shr(32n, WCon{b, t})) == _ : Nat}; len.shr(31n, b, t)); \{}}; \{}} : @u2: U32 -> {Le32(U32.shr(u2)) == Nat.sub(Le32(u2), 1n) : Nat}}(U32.shrn(u, p))

def Sign(k: Nat) -> Cmp:
  match k:
    case 0n:
      EQ{}
    case 1n+_:
      GT{}

def sign.is(n: Nat, w: Word(n)) -> {Word.cmp(n, w, Word.zero(n)) == Sign(Len(n, w)) : Cmp}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      %Equal.sym(Cmp, Word.cmp(p, t, Word.zero(p)), Sign(Len(p, t)), sign.is(p, t)) : {Word.cmp.fin(b, False{}, _) == Sign(Len.if(Len(p, t), b)) : Cmp}
      {\{Zero: \{False: {==}; \{True: {==}; \{}}}; \{Succ: _ => _ => {==}; \{}}} : @k2: Nat -> @b2: Bool -> {Word.cmp.fin(b2, False{}, Sign(k2)) == Sign(Len.if(k2, b2)) : Cmp}}(Len(p, t), b)

# Base's log2
# -----------

# 2^p as Base has it
def S(p: Nat) -> Nat:
  U32.to_nat(U32.shln(1, p))

def Prev(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      S(p)

def big(+u: U32) -> {U32.is_ne(u, 0) == Bool.not(Cmp.is_eq(Sign(Le32(u)))) : Bool}:
  {\{U32: +w => (%sign.is(32n, w) : {Bool.not(Cmp.is_eq(Word.cmp(32n, w, Word.zero(32n)))) == Bool.not(Cmp.is_eq(_)) : Bool}; {==}); \{}} : @u2: U32 -> {U32.is_ne(u2, 0) == Bool.not(Cmp.is_eq(Sign(Le32(u2)))) : Bool}}(u)

# a step takes s bits off when there are more
def Step(+p: Nat, +u: U32, +b: Nat, +d: Nat) -> Nat:
  +t = Nat.mul(S(p), U32.to_nat(Bool.to_u32(Bool.not(Cmp.is_eq(Sign(d))))))
  U32.log2.go(p, U32.shrn(u, t), Nat.add(b, t))

def step.is(+p: Nat, +u: U32, +b: Nat) -> {U32.log2.go(1n+p, u, b) == Step(p, u, b, Nat.sub(Le32(u), S(p))) : Nat}:
  %len.shrn(u, S(p)) : {U32.log2.go(1n+p, u, b) == Step(p, u, b, _) : Nat}
  %big(U32.shrn(u, S(p))) : {U32.log2.go(1n+p, u, b) == (x => (+t = Nat.mul(S(p), U32.to_nat(Bool.to_u32(x))); U32.log2.go(p, U32.shrn(u, t), Nat.add(b, t))) : Bool -> Nat)(_) : Nat}
  {==}

# the last step leaves at most one bit
def log.last(l: Nat, +b: Nat, h: K.Yes(Nat.is_le(l, 1n))) -> {b == Nat.add(b, K.pred(l)) : Nat}:
  match l:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b))
    case 1n:
      Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b))
    case 2n++p:
      K.ff({b == Nat.add(b, 1n+p) : Nat}, h)

def log.go(k: Nat, +u: U32, +b: Nat, d: Nat, +e: {Nat.sub(Le32(u), Prev(k)) == d : Nat}, +h: K.Yes(Nat.is_le(Le32(u), S(k))), +g: K.Yes(Nat.is_le(k, 5n))) ->
  {U32.log2.go(k, u, b) == Nat.add(b, K.pred(Le32(u))) : Nat}:
  match k d:
    case 0n _:
      log.last(Le32(u), b, h)
    case 1n++p 0n:
      +want = Nat.add(b, K.pred(Le32(u)))
      %Equal.sym(Nat, U32.log2.go(1n+p, u, b), Step(p, u, b, Nat.sub(Le32(u), S(p))), step.is(p, u, b)) : {_ == want : Nat}
      %Equal.sym(Nat, Nat.sub(Le32(u), S(p)), 0n, e) : {Step(p, u, b, _) == want : Nat}
      %Equal.sym(Nat, Nat.mul(S(p), 0n), 0n, L.mul.zero(S(p))) : {U32.log2.go(p, U32.shrn(u, _), Nat.add(b, _)) == want : Nat}
      %Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : {U32.log2.go(p, u, _) == want : Nat}
      log.go(p, u, b, Nat.sub(Le32(u), Prev(p)), {==}, A.sub.none(Le32(u), S(p), e), K.le.succ(p, 4n, g))
    case 1n++p 1n++j:
      +s = S(p)
      +v = U32.shrn(u, s)
      +want = Nat.add(b, K.pred(Le32(u)))
      +lv = {Equal.trans(Nat, Le32(v), Nat.sub(Le32(u), s), 1n+j, len.shrn(u, s), e) : {Le32(v) == 1n+j : Nat}}
      +lu = {A.sub.some(Le32(u), s, j, e) : {Le32(u) == Nat.add(s, 1n+j) : Nat}}
      %Equal.sym(Nat, U32.log2.go(1n+p, u, b), Step(p, u, b, Nat.sub(Le32(u), s)), step.is(p, u, b)) : {_ == want : Nat}
      %Equal.sym(Nat, Nat.sub(Le32(u), s), 1n+j, e) : {Step(p, u, b, _) == want : Nat}
      %Equal.sym(Nat, Nat.mul(s, 1n), s, L.mul.one(s)) : {U32.log2.go(p, U32.shrn(u, _), Nat.add(b, _)) == want : Nat}
      %Equal.sym(Nat, U32.log2.go(p, v, Nat.add(b, s)), Nat.add(Nat.add(b, s), K.pred(Le32(v))),
        log.go(p, v, Nat.add(b, s), Nat.sub(Le32(v), Prev(p)), {==},
          (%Equal.sym(Nat, Le32(v), 1n+j, lv) : K.Yes(Nat.is_le(_, s));
           L.le.cancel(s, 1n+j, s, (%lu : K.Yes(Nat.is_le(_, Nat.add(s, s))); %K.eq.nat(S(1n+p), Nat.add(S(p), S(p)), K.each(~q => Nat.is_eq(S(1n+q), Nat.add(S(q), S(q))), 4n, p, {==}, g)) : K.Yes(Nat.is_le(Le32(u), _)); h))),
          K.le.succ(p, 4n, g))) : {_ == want : Nat}
      %Equal.sym(Nat, Le32(v), 1n+j, lv) : {Nat.add(Nat.add(b, s), K.pred(_)) == want : Nat}
      %Equal.sym(Nat, Le32(u), Nat.add(s, 1n+j), lu) : {Nat.add(Nat.add(b, s), j) == Nat.add(b, K.pred(_)) : Nat}
      %Equal.sym(Nat, Nat.add(s, 1n+j), 1n+Nat.add(s, j), K.add.succ(s, j)) : {Nat.add(Nat.add(b, s), j) == Nat.add(b, K.pred(_)) : Nat}
      K.add.assoc(b, s, j)

def log2.is(+u: U32) -> {U32.log2(u) == K.pred(Le32(u)) : Nat}:
  log.go(5n, u, 0n, Nat.sub(Le32(u), 16n), {==}, len.le(32n, H.bits(u)), {==})

# The count of the high 0 bits
# ----------------------------

def Aft(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      n
    case False{}:
      1n+n

def push.all(n: Nat, +b: Bool, x: Word(n), h: {Tz(n, x) == n : Nat}) -> {Tz(1n+n, Sd.Word.push(n, b, x)) == Aft(b, n) : Nat}:
  match n x:
    case 0n WNil{}:
      By.bool(b, b3 => {Tz(1n, Sd.Word.push(0n, b3, WNil{})) == Aft(b3, 0n) : Nat}, {==}, {==})
    case 1n+(+p) WCon{True{}, _}:
      K.zero.succ({0n == Aft(b, 1n+p) : Nat}, p, h)
    case 1n+(+p) WCon{False{}, +t}:
      %By.bool(b, b2 => {1n+Aft(b2, p) == Aft(b2, 1n+p) : Nat}, {==}, {==}) : {1n+Tz(1n+p, Sd.Word.push(p, b, t)) == _ : Nat}
      %push.all(p, b, t, K.succ.inj(Tz(p, t), p, h)) : {1n+Tz(1n+p, Sd.Word.push(p, b, t)) == 1n+_ : Nat}
      {==}

def push.some(n: Nat, -b: Bool, x: Word(n), -k: Nat, h: {Nat.add(Tz(n, x), 1n+k) == n : Nat}) -> {Tz(1n+n, Sd.Word.push(n, b, x)) == Tz(n, x) : Nat}:
  match n x:
    case 0n WNil{}:
      K.zero.succ({Tz(1n, Sd.Word.push(0n, b, WNil{})) == 0n : Nat}, k, Equal.sym(Nat, 1n+k, 0n, h))
    case 1n+_ WCon{True{}, _}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      %push.some(p, b, t, k, K.succ.inj(Nat.add(Tz(p, t), 1n+k), p, h)) : {1n+Tz(1n+p, Sd.Word.push(p, b, t)) == 1n+_ : Nat}
      {==}

def rev.con(+p: Nat, +b: Bool, +x: Word(p), l: Nat, +h: {Nat.add(Tz(p, x), l) == p : Nat}) -> {Nat.add(Tz(1n+p, Sd.Word.push(p, b, x)), Len.if(l, b)) == 1n+p : Nat}:
  match l:
    case 0n:
      +h2 = {Equal.trans(Nat, Tz(p, x), Nat.add(Tz(p, x), 0n), p, Equal.sym(Nat, Nat.add(Tz(p, x), 0n), Tz(p, x), K.add.zero(Tz(p, x))), h) : {Tz(p, x) == p : Nat}}
      %Equal.sym(Nat, Tz(1n+p, Sd.Word.push(p, b, x)), Aft(b, p), push.all(p, b, x, h2)) : {Nat.add(_, Len.if(0n, b)) == 1n+p : Nat}
      By.bool(b, b2 => {Nat.add(Aft(b2, p), Len.if(0n, b2)) == 1n+p : Nat}, (%K.add.zero(p) : {Nat.add(p, 1n) == 1n+_ : Nat}; K.add.succ(p, 0n)), (%K.add.zero(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}; {==}))
    case 1n+(+k):
      %Equal.sym(Nat, Tz(1n+p, Sd.Word.push(p, b, x)), Tz(p, x), push.some(p, b, x, k, h)) : {Nat.add(_, 2n+k) == 1n+p : Nat}
      %h : {Nat.add(Tz(p, x), 2n+k) == 1n+_ : Nat}
      K.add.succ(Tz(p, x), 1n+k)

def rev.sum(n: Nat, w: Word(n)) -> {Nat.add(Tz(n, In.Int.rev(n, w)), Len(n, w)) == n : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      rev.con(p, b, In.Int.rev(p, t), Len(p, t), rev.sum(p, t))

# On 64 bits
# ----------

def ones.zero(m: Nat) -> {Ones(m, Word.zero(m)) == 0n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      ones.zero(p)

def len.zero(m: Nat) -> {Len(m, Word.zero(m)) == 0n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, k => Len.if(k, False{}), Len(p, Word.zero(p)), 0n, len.zero(p))

def len.cat(n: Nat, +m: Nat, x: Word(n)) -> {Len(Nat.add(n, m), W.cat(n, m, x, Word.zero(m))) == Len(n, x) : Nat}:
  match n x:
    case 0n WNil{}:
      len.zero(m)
    case 1n+(+p) WCon{+b, +t}:
      %len.cat(p, m, t) : {Len.if(Len(Nat.add(p, m), W.cat(p, m, t, Word.zero(m))), b) == Len.if(_, b) : Nat}
      {==}

def popcount.is_ones(u: U32) -> {U32.popcount(u) == Ones(32n, H.bits(u)) : Nat}:
  match u:
    case U32{+w}:
      popcount.w(w)

def sub.one(-n: Nat, w: Word(1n+n)) -> {Word.sub(1n+n, w, WCon{True{}, Word.zero(n)}) == Word.adc(1n+n, w, Word.zero(1n+n), True{}, False{}) : Word(1n+n)}:
  match w:
    case WCon{True{}, _}:
      {==}
    case WCon{False{}, _}:
      {==}

def ctz.is_tz(u: U32) -> {U32.ctz(u) == Tz(32n, H.bits(u)) : Nat}:
  match u:
    case U32{+w}:
      %below(32n, w) : {U32.ctz(U32{w}) == _ : Nat}
      %sub.one(31n, w) : {U32.ctz(U32{w}) == Ones(32n, Word.and(32n, Word.not(32n, w), _)) : Nat}
      popcount.w(Word.and(32n, Word.not(32n, w), Word.sub(32n, w, H.bits(1))))

def out64(+m: Nat, +h: K.Yes(Nat.is_le(m, 32n))) -> {N.from(64n, m) == H.W64(0, U32.from_nat(m)) : Word(64n)}:
  Equal.sym(Word(64n), H.W64(0, U32.from_nat(m)), N.from(64n, m), Q.wide(m, small(32n, m, h)))

def log2.le(+u: U32) -> K.Yes(Nat.is_le(U32.log2(u), 31n)):
  %Equal.sym(Nat, U32.log2(u), K.pred(Le32(u)), log2.is(u)) : K.Yes(Nat.is_le(_, 31n))
  By.nat(Le32(u), l => @h: K.Yes(Nat.is_le(l, 32n)) -> K.Yes(Nat.is_le(K.pred(l), 31n)), h => {==}, _ => h => h)(len.le(32n, H.bits(u)))
