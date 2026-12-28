# Link: kinds and flags in the high half of a word
# ================================================
#
# Em.Hi(k, f) is 128 k + f, for a kind k below 2^25 and flags f below 128. The bits of f and
# those of k are apart, so a shift or a mask gives one of them back.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/leb.bend as L
import ../../shared/proofs/fixed.bend as Fx
import ../../../../Shared/proofs/u32.bend as U321

# Bits
# ----

# a number below 2^n has n bits
def above(+n: Nat, +p: Nat, +a: Word(n), +b: Word(1n+p), h: {Cmp.is_lt(Word.cmp(Nat.add(n, 1n+p), W.cat(n, 1n+p, a, b), W.cat(n, 1n+p, Word.zero(n), L.one(1n+p)))) == True{} : Bool}) -> {b == Word.zero(1n+p) : Word(1n+p)}:
  L.lt.one(p, b, L.seq.lt.ge(Word.cmp(1n+p, b, L.one(1n+p)), Word.cmp(n, a, Word.zero(n)), U321.ge.zero(n, a),
    (%W.cmp.cat(n, 1n+p, a, Word.zero(n), b, L.one(1n+p)) : {Cmp.is_lt(_) == True{} : Bool}; h : {Cmp.is_lt(W.seq(Word.cmp(1n+p, b, L.one(1n+p)), Word.cmp(n, a, Word.zero(n)))) == True{} : Bool})))

# a kind of 25 bits; flags of 7 bits; and both
def Kd(a: Word(25n)) -> U32:
  U32{W.cat(25n, 7n, a, Word.zero(7n))}

def Fl(f: Word(7n)) -> U32:
  U32{W.cat(7n, 25n, f, Word.zero(25n))}

def Tag(a: Word(25n), f: Word(7n)) -> U32:
  U32{W.cat(7n, 25n, f, a)}

def Few(k: U32) -> Data:
  {U32.is_lt(k, 33554432) == True{} : Bool}

def Seven(f: U32) -> Data:
  {U32.is_lt(f, 128) == True{} : Bool}

def kd.of(k: U32, h: Few(k)) -> Sigma<&2, &2, Word(25n), a => {k == Kd(a) : U32}>:
  match k:
    case U32{+w}:
      +a = Sd.Word.low(25n, 7n, w)
      +b = Sd.Word.high(25n, 7n, w)
      +e = {Equal.sym(Word(32n), W.cat(25n, 7n, a, b), w, W.cat.eta(25n, 7n, w)) : {w == W.cat(25n, 7n, a, b) : Word(32n)}}
      (a, (%above(25n, 6n, a, b, (%e : {Cmp.is_lt(Word.cmp(32n, _, W.cat(25n, 7n, Word.zero(25n), L.one(7n)))) == True{} : Bool}; h : {Cmp.is_lt(Word.cmp(32n, W.cat(25n, 7n, a, b), W.cat(25n, 7n, Word.zero(25n), L.one(7n)))) == True{} : Bool})) :
          {U32{w} == U32{W.cat(25n, 7n, a, _)} : U32};
        Equal.cong(Word(32n), U32, v => U32{v}, w, W.cat(25n, 7n, a, b), e) : {U32{w} == Kd(a) : U32}))

def fl.of(f: U32, h: Seven(f)) -> Sigma<&2, &2, Word(7n), a => {f == Fl(a) : U32}>:
  match f:
    case U32{+w}:
      +a = Sd.Word.low(7n, 25n, w)
      +b = Sd.Word.high(7n, 25n, w)
      +e = {Equal.sym(Word(32n), W.cat(7n, 25n, a, b), w, W.cat.eta(7n, 25n, w)) : {w == W.cat(7n, 25n, a, b) : Word(32n)}}
      (a, (%above(7n, 24n, a, b, (%e : {Cmp.is_lt(Word.cmp(32n, _, W.cat(7n, 25n, Word.zero(7n), L.one(25n)))) == True{} : Bool}; h : {Cmp.is_lt(Word.cmp(32n, W.cat(7n, 25n, a, b), W.cat(7n, 25n, Word.zero(7n), L.one(25n)))) == True{} : Bool})) :
          {U32{w} == U32{W.cat(7n, 25n, a, _)} : U32};
        Equal.cong(Word(32n), U32, v => U32{v}, w, W.cat(7n, 25n, a, b), e) : {U32{w} == Fl(a) : U32}))

def kd.shl(a: Word(25n)) -> {U32.shln(Kd(a), 7n) == Tag(a, Word.zero(7n)) : U32}:
  match a:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def tag.shr(a: Word(25n), f: Word(7n)) -> {U32.shrn(Tag(a, f), 7n) == Kd(a) : U32}:
  match a f:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}} WCon{+f0, WCon{+f1, WCon{+f2, WCon{+f3, WCon{+f4, WCon{+f5, WCon{+f6, WNil{}}}}}}}}:
      {==}

# the kind and the flags are the bits of the high half
def hi.tag(+a: Word(25n), +f: Word(7n)) -> {Em.Hi(Kd(a), Fl(f)) == Tag(a, f) : U32}:
  %Equal.sym(U32, U32.shln(Kd(a), 7n), Tag(a, Word.zero(7n)), kd.shl(a)) : {U32.or(_, Fl(f)) == Tag(a, f) : U32}
  %Equal.sym(Word(32n), Word.or(32n, W.cat(7n, 25n, Word.zero(7n), a), W.cat(7n, 25n, f, Word.zero(25n))), W.cat(7n, 25n, Word.or(7n, Word.zero(7n), f), Word.or(25n, a, Word.zero(25n))), W.or.cat(7n, 25n, Word.zero(7n), f, a, Word.zero(25n))) :
    {U32{_} == Tag(a, f) : U32}
  %Equal.sym(Word(7n), Word.or(7n, Word.zero(7n), f), f, W.zero.or(7n, f)) : {U32{W.cat(7n, 25n, _, Word.or(25n, a, Word.zero(25n)))} == Tag(a, f) : U32}
  %Equal.sym(Word(25n), Word.or(25n, a, Word.zero(25n)), a, W.or.zero(25n, a)) : {U32{W.cat(7n, 25n, f, _)} == Tag(a, f) : U32}
  {==}

def kd.cut(a: Word(25n)) -> {Fx.Cut(Kd(a)) == Kd(a) : U32}:
  match a:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def cut.of(+k: U32, p: Sigma<&2, &2, Word(25n), a => {k == Kd(a) : U32}>) -> {Fx.Cut(k) == k : U32}:
  (+a, e) = p
  %Equal.sym(U32, k, Kd(a), e) : {Fx.Cut(_) == _ : U32}
  kd.cut(a)

# the linker writes all of it as the low half of a word
def few.cut(+k: U32, h: Few(k)) -> {Fx.Cut(k) == k : U32}:
  cut.of(k, kd.of(k, h))

# with the kind k and the flags f of 32 bits
def both.of(+k: U32, +f: U32, -G: U32 -> U32 -> Data, p: Sigma<&2, &2, Word(25n), a => {k == Kd(a) : U32}>, q: Sigma<&2, &2, Word(7n), g => {f == Fl(g) : U32}>, h: @+a: Word(25n) -> @+g: Word(7n) -> G(Kd(a), Fl(g))) -> G(k, f):
  (+a, ea) = p
  (+g, ef) = q
  %Equal.sym(U32, k, Kd(a), ea) : G(_, f)
  %Equal.sym(U32, f, Fl(g), ef) : G(Kd(a), _)
  h(a, g)

def both(+k: U32, +f: U32, -G: U32 -> U32 -> Data, hk: Few(k), hf: Seven(f), h: @+a: Word(25n) -> @+g: Word(7n) -> G(Kd(a), Fl(g))) -> G(k, f):
  both.of(k, f, G, kd.of(k, hk), fl.of(f, hf), h)

# Parts
# -----

def kind(+k: U32, +f: U32, hk: Few(k), hf: Seven(f)) -> {U32.shrn(Em.Hi(k, f), 7n) == k : U32}:
  both(k, f, x => y => {U32.shrn(Em.Hi(x, y), 7n) == x : U32}, hk, hf, a => g =>
    (%Equal.sym(U32, Em.Hi(Kd(a), Fl(g)), Tag(a, g), hi.tag(a, g)) : {U32.shrn(_, 7n) == Kd(a) : U32}; tag.shr(a, g) : {U32.shrn(Em.Hi(Kd(a), Fl(g)), 7n) == Kd(a) : U32}))

# the bit 4 and the bit 5 are flags
def tag.data(a: Word(25n), f: Word(7n)) -> {U321.Bit(U32.shrn(Tag(a, f), 4n)) == U321.Bit(U32.shrn(Fl(f), 4n)) : Bool}:
  match a f:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}} WCon{+f0, WCon{+f1, WCon{+f2, WCon{+f3, WCon{+f4, WCon{+f5, WCon{+f6, WNil{}}}}}}}}:
      {==}

def tag.ptr(a: Word(25n), f: Word(7n)) -> {U321.Bit(U32.shrn(Tag(a, f), 5n)) == U321.Bit(U32.shrn(Fl(f), 5n)) : Bool}:
  match a f:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}} WCon{+f0, WCon{+f1, WCon{+f2, WCon{+f3, WCon{+f4, WCon{+f5, WCon{+f6, WNil{}}}}}}}}:
      {==}

def data(+k: U32, +f: U32, hk: Few(k), hf: Seven(f)) -> {U321.Bit(U32.shrn(Em.Hi(k, f), 4n)) == U321.Bit(U32.shrn(f, 4n)) : Bool}:
  both(k, f, x => y => {U321.Bit(U32.shrn(Em.Hi(x, y), 4n)) == U321.Bit(U32.shrn(y, 4n)) : Bool}, hk, hf, a => g =>
    (%Equal.sym(U32, Em.Hi(Kd(a), Fl(g)), Tag(a, g), hi.tag(a, g)) : {U321.Bit(U32.shrn(_, 4n)) == U321.Bit(U32.shrn(Fl(g), 4n)) : Bool}; tag.data(a, g) : {U321.Bit(U32.shrn(Em.Hi(Kd(a), Fl(g)), 4n)) == U321.Bit(U32.shrn(Fl(g), 4n)) : Bool}))

def ptr(+k: U32, +f: U32, hk: Few(k), hf: Seven(f)) -> {U321.Bit(U32.shrn(Em.Hi(k, f), 5n)) == U321.Bit(U32.shrn(f, 5n)) : Bool}:
  both(k, f, x => y => {U321.Bit(U32.shrn(Em.Hi(x, y), 5n)) == U321.Bit(U32.shrn(y, 5n)) : Bool}, hk, hf, a => g =>
    (%Equal.sym(U32, Em.Hi(Kd(a), Fl(g)), Tag(a, g), hi.tag(a, g)) : {U321.Bit(U32.shrn(_, 5n)) == U321.Bit(U32.shrn(Fl(g), 5n)) : Bool}; tag.ptr(a, g) : {U321.Bit(U32.shrn(Em.Hi(Kd(a), Fl(g)), 5n)) == U321.Bit(U32.shrn(Fl(g), 5n)) : Bool}))

def tag.unique(a: Word(25n), f: Word(7n)) -> {U321.Bit(U32.shrn(Tag(a, f), 6n)) == U321.Bit(U32.shrn(Fl(f), 6n)) : Bool}:
  match a f:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}} WCon{+f0, WCon{+f1, WCon{+f2, WCon{+f3, WCon{+f4, WCon{+f5, WCon{+f6, WNil{}}}}}}}}:
      {==}

def unique(+k: U32, +f: U32, hk: Few(k), hf: Seven(f)) -> {U321.Bit(U32.shrn(Em.Hi(k, f), 6n)) == U321.Bit(U32.shrn(f, 6n)) : Bool}:
  both(k, f, x => y => {U321.Bit(U32.shrn(Em.Hi(x, y), 6n)) == U321.Bit(U32.shrn(y, 6n)) : Bool}, hk, hf, a => g =>
    (%Equal.sym(U32, Em.Hi(Kd(a), Fl(g)), Tag(a, g), hi.tag(a, g)) : {U321.Bit(U32.shrn(_, 6n)) == U321.Bit(U32.shrn(Fl(g), 6n)) : Bool}; tag.unique(a, g) : {U321.Bit(U32.shrn(Em.Hi(Kd(a), Fl(g)), 6n)) == U321.Bit(U32.shrn(Fl(g), 6n)) : Bool}))

def ones.or(n: Nat, a: Word(n)) -> {Word.or(n, a, W.ones(n)) == W.ones(n) : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, +t}:
      W.con2.eq(p, Bool.or(x, True{}), True{}, Word.or(p, t, W.ones(p)), W.ones(p), K.or.t(x), ones.or(p, t))

def tag.orm(+a: Word(25n), +f: Word(7n)) -> {U32.or(Tag(a, f), 4294967231) == U32.or(Fl(f), 4294967231) : U32}:
  +m = {Sd.Word.low(7n, 25n, H.bits(4294967231)) : Word(7n)}
  %Equal.sym(Word(32n), Word.or(32n, W.cat(7n, 25n, f, a), W.cat(7n, 25n, m, W.ones(25n))), W.cat(7n, 25n, Word.or(7n, f, m), Word.or(25n, a, W.ones(25n))), W.or.cat(7n, 25n, f, m, a, W.ones(25n))) : {U32{_} == U32.or(Fl(f), 4294967231) : U32}
  %Equal.sym(Word(25n), Word.or(25n, a, W.ones(25n)), W.ones(25n), ones.or(25n, a)) : {U32{W.cat(7n, 25n, Word.or(7n, f, m), _)} == U32.or(Fl(f), 4294967231) : U32}
  %Equal.sym(Word(32n), Word.or(32n, W.cat(7n, 25n, f, Word.zero(25n)), W.cat(7n, 25n, m, W.ones(25n))), W.cat(7n, 25n, Word.or(7n, f, m), Word.or(25n, Word.zero(25n), W.ones(25n))), W.or.cat(7n, 25n, f, m, Word.zero(25n), W.ones(25n))) : {U32{W.cat(7n, 25n, Word.or(7n, f, m), W.ones(25n))} == U32{_} : U32}
  {==}

def orm(+k: U32, +f: U32, hk: Few(k), hf: Seven(f)) -> {U32.or(Em.Hi(k, f), 4294967231) == U32.or(f, 4294967231) : U32}:
  both(k, f, x => y => {U32.or(Em.Hi(x, y), 4294967231) == U32.or(y, 4294967231) : U32}, hk, hf, a => g =>
    (%Equal.sym(U32, Em.Hi(Kd(a), Fl(g)), Tag(a, g), hi.tag(a, g)) : {U32.or(_, 4294967231) == U32.or(Fl(g), 4294967231) : U32}; tag.orm(a, g) : {U32.or(Em.Hi(Kd(a), Fl(g)), 4294967231) == U32.or(Fl(g), 4294967231) : U32}))

# a mask of flags
def tag.mask(+a: Word(25n), +f: Word(7n), +m: Word(7n)) -> {U32.and(Tag(a, f), Fl(m)) == U32.and(Fl(f), Fl(m)) : U32}:
  %Equal.sym(Word(32n), Word.and(32n, W.cat(7n, 25n, f, a), W.cat(7n, 25n, m, Word.zero(25n))), W.cat(7n, 25n, Word.and(7n, f, m), Word.and(25n, a, Word.zero(25n))), W.and.cat(7n, 25n, f, m, a, Word.zero(25n))) : {U32{_} == U32.and(Fl(f), Fl(m)) : U32}
  %Equal.sym(Word(32n), Word.and(32n, W.cat(7n, 25n, f, Word.zero(25n)), W.cat(7n, 25n, m, Word.zero(25n))), W.cat(7n, 25n, Word.and(7n, f, m), Word.and(25n, Word.zero(25n), Word.zero(25n))), W.and.cat(7n, 25n, f, m, Word.zero(25n), Word.zero(25n))) : {U32{W.cat(7n, 25n, Word.and(7n, f, m), Word.and(25n, a, Word.zero(25n)))} == U32{_} : U32}
  Equal.cong(Word(25n), U32, x => U32{W.cat(7n, 25n, Word.and(7n, f, m), x)}, Word.and(25n, a, Word.zero(25n)), Word.zero(25n), W.and.zero(25n, a))

def mask.of(+k: U32, +f: U32, +m: U32, hk: Few(k), hf: Seven(f), hm: Sigma<&2, &2, Word(7n), g => {m == Fl(g) : U32}>) -> {U32.and(Em.Hi(k, f), m) == U32.and(f, m) : U32}:
  (+w, em) = hm
  %Equal.sym(U32, m, Fl(w), em) : {U32.and(Em.Hi(k, f), _) == U32.and(f, _) : U32}
  both(k, f, x => y => {U32.and(Em.Hi(x, y), Fl(w)) == U32.and(y, Fl(w)) : U32}, hk, hf, a => g =>
    (%Equal.sym(U32, Em.Hi(Kd(a), Fl(g)), Tag(a, g), hi.tag(a, g)) : {U32.and(_, Fl(w)) == U32.and(Fl(g), Fl(w)) : U32}; tag.mask(a, g, w) : {U32.and(Em.Hi(Kd(a), Fl(g)), Fl(w)) == U32.and(Fl(g), Fl(w)) : U32}))

def mask(+k: U32, +f: U32, +m: U32, hk: Few(k), hf: Seven(f), hm: Seven(m)) -> {U32.and(Em.Hi(k, f), m) == U32.and(f, m) : U32}:
  mask.of(k, f, m, hk, hf, fl.of(m, hm))

# more flags
def fl.or(+f: Word(7n), +g: Word(7n)) -> {U32.or(Fl(f), Fl(g)) == Fl(Word.or(7n, f, g)) : U32}:
  %Equal.sym(Word(32n), Word.or(32n, W.cat(7n, 25n, f, Word.zero(25n)), W.cat(7n, 25n, g, Word.zero(25n))), W.cat(7n, 25n, Word.or(7n, f, g), Word.or(25n, Word.zero(25n), Word.zero(25n))), W.or.cat(7n, 25n, f, g, Word.zero(25n), Word.zero(25n))) : {U32{_} == Fl(Word.or(7n, f, g)) : U32}
  {==}

def tag.or(+a: Word(25n), +f: Word(7n), +g: Word(7n)) -> {U32.or(Tag(a, f), Fl(g)) == Tag(a, Word.or(7n, f, g)) : U32}:
  %Equal.sym(Word(32n), Word.or(32n, W.cat(7n, 25n, f, a), W.cat(7n, 25n, g, Word.zero(25n))), W.cat(7n, 25n, Word.or(7n, f, g), Word.or(25n, a, Word.zero(25n))), W.or.cat(7n, 25n, f, g, a, Word.zero(25n))) : {U32{_} == Tag(a, Word.or(7n, f, g)) : U32}
  Equal.cong(Word(25n), U32, x => U32{W.cat(7n, 25n, Word.or(7n, f, g), x)}, Word.or(25n, a, Word.zero(25n)), a, W.or.zero(25n, a))

def or.of(+k: U32, +f: U32, +m: U32, hk: Few(k), hf: Seven(f), hm: Sigma<&2, &2, Word(7n), g => {m == Fl(g) : U32}>) -> {U32.or(Em.Hi(k, f), m) == Em.Hi(k, U32.or(f, m)) : U32}:
  (+w, em) = hm
  %Equal.sym(U32, m, Fl(w), em) : {U32.or(Em.Hi(k, f), _) == Em.Hi(k, U32.or(f, _)) : U32}
  both(k, f, x => y => {U32.or(Em.Hi(x, y), Fl(w)) == Em.Hi(x, U32.or(y, Fl(w))) : U32}, hk, hf, a => g =>
    (%Equal.sym(U32, Em.Hi(Kd(a), Fl(g)), Tag(a, g), hi.tag(a, g)) : {U32.or(_, Fl(w)) == Em.Hi(Kd(a), U32.or(Fl(g), Fl(w))) : U32};
     %Equal.sym(U32, U32.or(Fl(g), Fl(w)), Fl(Word.or(7n, g, w)), fl.or(g, w)) : {U32.or(Tag(a, g), Fl(w)) == Em.Hi(Kd(a), _) : U32};
     %Equal.sym(U32, Em.Hi(Kd(a), Fl(Word.or(7n, g, w))), Tag(a, Word.or(7n, g, w)), hi.tag(a, Word.or(7n, g, w))) : {U32.or(Tag(a, g), Fl(w)) == _ : U32};
     tag.or(a, g, w)
     : {U32.or(Em.Hi(Kd(a), Fl(g)), Fl(w)) == Em.Hi(Kd(a), U32.or(Fl(g), Fl(w))) : U32}))

def or(+k: U32, +f: U32, +m: U32, hk: Few(k), hf: Seven(f), hm: Seven(m)) -> {U32.or(Em.Hi(k, f), m) == Em.Hi(k, U32.or(f, m)) : U32}:
  or.of(k, f, m, hk, hf, fl.of(m, hm))

# Comparisons
# -----------

def cmp.tag(+a: Word(25n), +f: Word(7n), +b: Word(25n), +g: Word(7n)) -> {U32.cmp(Tag(a, f), Tag(b, g)) == W.seq(U32.cmp(Kd(a), Kd(b)), U32.cmp(Fl(f), Fl(g))) : Cmp}:
  %Equal.sym(Cmp, U32.cmp(Kd(a), Kd(b)), W.seq(Word.cmp(7n, Word.zero(7n), Word.zero(7n)), Word.cmp(25n, a, b)), W.cmp.cat(25n, 7n, a, b, Word.zero(7n), Word.zero(7n))) : {U32.cmp(Tag(a, f), Tag(b, g)) == W.seq(_, U32.cmp(Fl(f), Fl(g))) : Cmp}
  %Equal.sym(Cmp, U32.cmp(Fl(f), Fl(g)), W.seq(Word.cmp(25n, Word.zero(25n), Word.zero(25n)), Word.cmp(7n, f, g)), W.cmp.cat(7n, 25n, f, g, Word.zero(25n), Word.zero(25n))) : {U32.cmp(Tag(a, f), Tag(b, g)) == W.seq(Word.cmp(25n, a, b), _) : Cmp}
  W.cmp.cat(7n, 25n, f, g, a, b)

def cmp.of(+k: U32, +f: U32, +j: U32, +g: U32, hk: Few(k), hf: Seven(f), +hj: Few(j), +hg: Seven(g)) -> {U32.cmp(Em.Hi(k, f), Em.Hi(j, g)) == W.seq(U32.cmp(k, j), U32.cmp(f, g)) : Cmp}:
  both(k, f, x => y => {U32.cmp(Em.Hi(x, y), Em.Hi(j, g)) == W.seq(U32.cmp(x, j), U32.cmp(y, g)) : Cmp}, hk, hf, a => c =>
    both(j, g, x => y => {U32.cmp(Em.Hi(Kd(a), Fl(c)), Em.Hi(x, y)) == W.seq(U32.cmp(Kd(a), x), U32.cmp(Fl(c), y)) : Cmp}, hj, hg, b => d =>
      (%Equal.sym(U32, Em.Hi(Kd(a), Fl(c)), Tag(a, c), hi.tag(a, c)) : {U32.cmp(_, Em.Hi(Kd(b), Fl(d))) == W.seq(U32.cmp(Kd(a), Kd(b)), U32.cmp(Fl(c), Fl(d))) : Cmp};
       %Equal.sym(U32, Em.Hi(Kd(b), Fl(d)), Tag(b, d), hi.tag(b, d)) : {U32.cmp(Tag(a, c), _) == W.seq(U32.cmp(Kd(a), Kd(b)), U32.cmp(Fl(c), Fl(d))) : Cmp};
       cmp.tag(a, c, b, d)
       : {U32.cmp(Em.Hi(Kd(a), Fl(c)), Em.Hi(Kd(b), Fl(d))) == W.seq(U32.cmp(Kd(a), Kd(b)), U32.cmp(Fl(c), Fl(d))) : Cmp})))

def eq(+k: U32, +f: U32, +j: U32, +g: U32, hk: Few(k), hf: Seven(f), hj: Few(j), hg: Seven(g)) -> {U32.is_eq(Em.Hi(k, f), Em.Hi(j, g)) == Bool.and(U32.is_eq(k, j), U32.is_eq(f, g)) : Bool}:
  %Equal.sym(Cmp, U32.cmp(Em.Hi(k, f), Em.Hi(j, g)), W.seq(U32.cmp(k, j), U32.cmp(f, g)), cmp.of(k, f, j, g, hk, hf, hj, hg)) : {Cmp.is_eq(_) == Bool.and(U32.is_eq(k, j), U32.is_eq(f, g)) : Bool}
  H.seq.eq(U32.cmp(k, j), U32.cmp(f, g))

def ge.lt(c: Cmp, h: {Cmp.is_ge(c) == True{} : Bool}) -> {Cmp.is_lt(c) == False{} : Bool}:
  match c:
    case LT{}:
      K.ff({Cmp.is_lt(LT{}) == False{} : Bool}, h)
    case EQ{}:
      {==}
    case GT{}:
      {==}

# a high half is below 128 j when its kind is below j
def lt(+k: U32, +f: U32, +j: U32, hk: Few(k), hf: Seven(f), hj: Few(j)) -> {U32.is_lt(Em.Hi(k, f), Em.Hi(j, 0)) == U32.is_lt(k, j) : Bool}:
  %Equal.sym(Cmp, U32.cmp(Em.Hi(k, f), Em.Hi(j, 0)), W.seq(U32.cmp(k, j), U32.cmp(f, 0)), cmp.of(k, f, j, 0, hk, hf, hj, {==})) : {Cmp.is_lt(_) == U32.is_lt(k, j) : Bool}
  %Equal.sym(Bool, Cmp.is_lt(W.seq(U32.cmp(k, j), U32.cmp(f, 0))), Bool.or(U32.is_lt(k, j), Bool.and(U32.is_eq(k, j), U32.is_lt(f, 0))), H.seq.lt(U32.cmp(k, j), U32.cmp(f, 0))) : {_ == U32.is_lt(k, j) : Bool}
  %Equal.sym(Bool, U32.is_lt(f, 0), False{}, ge.lt(U32.cmp(f, 0), H.ge.zero(f))) : {Bool.or(U32.is_lt(k, j), Bool.and(U32.is_eq(k, j), _)) == U32.is_lt(k, j) : Bool}
  %Equal.sym(Bool, Bool.and(U32.is_eq(k, j), False{}), False{}, K.and.f(U32.is_eq(k, j))) : {Bool.or(U32.is_lt(k, j), _) == U32.is_lt(k, j) : Bool}
  K.or.f(U32.is_lt(k, j))

# Flags of a pointer
# ------------------
#
# A cell has fewer than 16 words, or its flags say 0.

def flags.six(d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U32.is_lt(Em.Wd.ptr.flags(d, m), 64) == True{} : Bool}:
  match d m:
    case True{} 0n:
      {==}
    case True{} 1n:
      {==}
    case True{} 2n:
      {==}
    case True{} 3n:
      {==}
    case True{} 4n:
      {==}
    case True{} 5n:
      {==}
    case True{} 6n:
      {==}
    case True{} 7n:
      {==}
    case True{} 8n:
      {==}
    case True{} 9n:
      {==}
    case True{} 10n:
      {==}
    case True{} 11n:
      {==}
    case True{} 12n:
      {==}
    case True{} 13n:
      {==}
    case True{} 14n:
      {==}
    case True{} 15n:
      {==}
    case False{} 0n:
      {==}
    case False{} 1n:
      {==}
    case False{} 2n:
      {==}
    case False{} 3n:
      {==}
    case False{} 4n:
      {==}
    case False{} 5n:
      {==}
    case False{} 6n:
      {==}
    case False{} 7n:
      {==}
    case False{} 8n:
      {==}
    case False{} 9n:
      {==}
    case False{} 10n:
      {==}
    case False{} 11n:
      {==}
    case False{} 12n:
      {==}
    case False{} 13n:
      {==}
    case False{} 14n:
      {==}
    case False{} 15n:
      {==}
    case +d0 16n++q:
      K.lt.zero({U32.is_lt(Em.Wd.ptr.flags(d0, 16n+q), 64) == True{} : Bool}, q, h)

# the flags f, with the bit of one owner when u
def Owned(u: Bool, f: U32) -> U32:
  match u:
    case False{}:
      f
    case True{}:
      U32.or(64, f)

def owned.seven(u: Bool, d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> Seven(Owned(u, Em.Wd.ptr.flags(d, m))):
  match u d m:
    case True{} True{} 0n:
      {==}
    case True{} True{} 1n:
      {==}
    case True{} True{} 2n:
      {==}
    case True{} True{} 3n:
      {==}
    case True{} True{} 4n:
      {==}
    case True{} True{} 5n:
      {==}
    case True{} True{} 6n:
      {==}
    case True{} True{} 7n:
      {==}
    case True{} True{} 8n:
      {==}
    case True{} True{} 9n:
      {==}
    case True{} True{} 10n:
      {==}
    case True{} True{} 11n:
      {==}
    case True{} True{} 12n:
      {==}
    case True{} True{} 13n:
      {==}
    case True{} True{} 14n:
      {==}
    case True{} True{} 15n:
      {==}
    case True{} False{} 0n:
      {==}
    case True{} False{} 1n:
      {==}
    case True{} False{} 2n:
      {==}
    case True{} False{} 3n:
      {==}
    case True{} False{} 4n:
      {==}
    case True{} False{} 5n:
      {==}
    case True{} False{} 6n:
      {==}
    case True{} False{} 7n:
      {==}
    case True{} False{} 8n:
      {==}
    case True{} False{} 9n:
      {==}
    case True{} False{} 10n:
      {==}
    case True{} False{} 11n:
      {==}
    case True{} False{} 12n:
      {==}
    case True{} False{} 13n:
      {==}
    case True{} False{} 14n:
      {==}
    case True{} False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n:
      {==}
    case False{} True{} 2n:
      {==}
    case False{} True{} 3n:
      {==}
    case False{} True{} 4n:
      {==}
    case False{} True{} 5n:
      {==}
    case False{} True{} 6n:
      {==}
    case False{} True{} 7n:
      {==}
    case False{} True{} 8n:
      {==}
    case False{} True{} 9n:
      {==}
    case False{} True{} 10n:
      {==}
    case False{} True{} 11n:
      {==}
    case False{} True{} 12n:
      {==}
    case False{} True{} 13n:
      {==}
    case False{} True{} 14n:
      {==}
    case False{} True{} 15n:
      {==}
    case False{} False{} 0n:
      {==}
    case False{} False{} 1n:
      {==}
    case False{} False{} 2n:
      {==}
    case False{} False{} 3n:
      {==}
    case False{} False{} 4n:
      {==}
    case False{} False{} 5n:
      {==}
    case False{} False{} 6n:
      {==}
    case False{} False{} 7n:
      {==}
    case False{} False{} 8n:
      {==}
    case False{} False{} 9n:
      {==}
    case False{} False{} 10n:
      {==}
    case False{} False{} 11n:
      {==}
    case False{} False{} 12n:
      {==}
    case False{} False{} 13n:
      {==}
    case False{} False{} 14n:
      {==}
    case False{} False{} 15n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero(Seven(Owned(u0, Em.Wd.ptr.flags(d0, 16n+q))), q, h)

def flags.ptr(d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U321.Bit(U32.shrn(Em.Wd.ptr.flags(d, m), 5n)) == True{} : Bool}:
  match d m:
    case True{} 0n:
      {==}
    case True{} 1n:
      {==}
    case True{} 2n:
      {==}
    case True{} 3n:
      {==}
    case True{} 4n:
      {==}
    case True{} 5n:
      {==}
    case True{} 6n:
      {==}
    case True{} 7n:
      {==}
    case True{} 8n:
      {==}
    case True{} 9n:
      {==}
    case True{} 10n:
      {==}
    case True{} 11n:
      {==}
    case True{} 12n:
      {==}
    case True{} 13n:
      {==}
    case True{} 14n:
      {==}
    case True{} 15n:
      {==}
    case False{} 0n:
      {==}
    case False{} 1n:
      {==}
    case False{} 2n:
      {==}
    case False{} 3n:
      {==}
    case False{} 4n:
      {==}
    case False{} 5n:
      {==}
    case False{} 6n:
      {==}
    case False{} 7n:
      {==}
    case False{} 8n:
      {==}
    case False{} 9n:
      {==}
    case False{} 10n:
      {==}
    case False{} 11n:
      {==}
    case False{} 12n:
      {==}
    case False{} 13n:
      {==}
    case False{} 14n:
      {==}
    case False{} 15n:
      {==}
    case +d0 16n++q:
      K.lt.zero({U321.Bit(U32.shrn(Em.Wd.ptr.flags(d0, 16n+q), 5n)) == True{} : Bool}, q, h)

def flags.data(d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U321.Bit(U32.shrn(Em.Wd.ptr.flags(d, m), 4n)) == d : Bool}:
  match d m:
    case True{} 0n:
      {==}
    case True{} 1n:
      {==}
    case True{} 2n:
      {==}
    case True{} 3n:
      {==}
    case True{} 4n:
      {==}
    case True{} 5n:
      {==}
    case True{} 6n:
      {==}
    case True{} 7n:
      {==}
    case True{} 8n:
      {==}
    case True{} 9n:
      {==}
    case True{} 10n:
      {==}
    case True{} 11n:
      {==}
    case True{} 12n:
      {==}
    case True{} 13n:
      {==}
    case True{} 14n:
      {==}
    case True{} 15n:
      {==}
    case False{} 0n:
      {==}
    case False{} 1n:
      {==}
    case False{} 2n:
      {==}
    case False{} 3n:
      {==}
    case False{} 4n:
      {==}
    case False{} 5n:
      {==}
    case False{} 6n:
      {==}
    case False{} 7n:
      {==}
    case False{} 8n:
      {==}
    case False{} 9n:
      {==}
    case False{} 10n:
      {==}
    case False{} 11n:
      {==}
    case False{} 12n:
      {==}
    case False{} 13n:
      {==}
    case False{} 14n:
      {==}
    case False{} 15n:
      {==}
    case +d0 16n++q:
      K.lt.zero({U321.Bit(U32.shrn(Em.Wd.ptr.flags(d0, 16n+q), 4n)) == d0 : Bool}, q, h)

def flags.count(d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U32.and(Em.Wd.ptr.flags(d, m), 47) == U32.or(Em.Flag.ptr(), U32.from_nat(m)) : U32}:
  match d m:
    case True{} 0n:
      {==}
    case True{} 1n:
      {==}
    case True{} 2n:
      {==}
    case True{} 3n:
      {==}
    case True{} 4n:
      {==}
    case True{} 5n:
      {==}
    case True{} 6n:
      {==}
    case True{} 7n:
      {==}
    case True{} 8n:
      {==}
    case True{} 9n:
      {==}
    case True{} 10n:
      {==}
    case True{} 11n:
      {==}
    case True{} 12n:
      {==}
    case True{} 13n:
      {==}
    case True{} 14n:
      {==}
    case True{} 15n:
      {==}
    case False{} 0n:
      {==}
    case False{} 1n:
      {==}
    case False{} 2n:
      {==}
    case False{} 3n:
      {==}
    case False{} 4n:
      {==}
    case False{} 5n:
      {==}
    case False{} 6n:
      {==}
    case False{} 7n:
      {==}
    case False{} 8n:
      {==}
    case False{} 9n:
      {==}
    case False{} 10n:
      {==}
    case False{} 11n:
      {==}
    case False{} 12n:
      {==}
    case False{} 13n:
      {==}
    case False{} 14n:
      {==}
    case False{} 15n:
      {==}
    case +d0 16n++q:
      K.lt.zero({U32.and(Em.Wd.ptr.flags(d0, 16n+q), 47) == U32.or(Em.Flag.ptr(), U32.from_nat(16n+q)) : U32}, q, h)

def flags.words(d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U32.and(Em.Wd.ptr.flags(d, m), 15) == U32.from_nat(m) : U32}:
  match d m:
    case True{} 0n:
      {==}
    case True{} 1n:
      {==}
    case True{} 2n:
      {==}
    case True{} 3n:
      {==}
    case True{} 4n:
      {==}
    case True{} 5n:
      {==}
    case True{} 6n:
      {==}
    case True{} 7n:
      {==}
    case True{} 8n:
      {==}
    case True{} 9n:
      {==}
    case True{} 10n:
      {==}
    case True{} 11n:
      {==}
    case True{} 12n:
      {==}
    case True{} 13n:
      {==}
    case True{} 14n:
      {==}
    case True{} 15n:
      {==}
    case False{} 0n:
      {==}
    case False{} 1n:
      {==}
    case False{} 2n:
      {==}
    case False{} 3n:
      {==}
    case False{} 4n:
      {==}
    case False{} 5n:
      {==}
    case False{} 6n:
      {==}
    case False{} 7n:
      {==}
    case False{} 8n:
      {==}
    case False{} 9n:
      {==}
    case False{} 10n:
      {==}
    case False{} 11n:
      {==}
    case False{} 12n:
      {==}
    case False{} 13n:
      {==}
    case False{} 14n:
      {==}
    case False{} 15n:
      {==}
    case +d0 16n++q:
      K.lt.zero({U32.and(Em.Wd.ptr.flags(d0, 16n+q), 15) == U32.from_nat(16n+q) : U32}, q, h)

def flags.no_cell(d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U32.is_eq(U32.and(Em.Wd.ptr.flags(d, m), 63), 16) == False{} : Bool}:
  match d m:
    case True{} 0n:
      {==}
    case True{} 1n:
      {==}
    case True{} 2n:
      {==}
    case True{} 3n:
      {==}
    case True{} 4n:
      {==}
    case True{} 5n:
      {==}
    case True{} 6n:
      {==}
    case True{} 7n:
      {==}
    case True{} 8n:
      {==}
    case True{} 9n:
      {==}
    case True{} 10n:
      {==}
    case True{} 11n:
      {==}
    case True{} 12n:
      {==}
    case True{} 13n:
      {==}
    case True{} 14n:
      {==}
    case True{} 15n:
      {==}
    case False{} 0n:
      {==}
    case False{} 1n:
      {==}
    case False{} 2n:
      {==}
    case False{} 3n:
      {==}
    case False{} 4n:
      {==}
    case False{} 5n:
      {==}
    case False{} 6n:
      {==}
    case False{} 7n:
      {==}
    case False{} 8n:
      {==}
    case False{} 9n:
      {==}
    case False{} 10n:
      {==}
    case False{} 11n:
      {==}
    case False{} 12n:
      {==}
    case False{} 13n:
      {==}
    case False{} 14n:
      {==}
    case False{} 15n:
      {==}
    case +d0 16n++q:
      K.lt.zero({U32.is_eq(U32.and(Em.Wd.ptr.flags(d0, 16n+q), 63), 16) == False{} : Bool}, q, h)

def flags.more(d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U32.or(Em.Wd.ptr.flags(d, m), 16) == Em.Wd.ptr.flags(True{}, m) : U32}:
  match d m:
    case True{} 0n:
      {==}
    case True{} 1n:
      {==}
    case True{} 2n:
      {==}
    case True{} 3n:
      {==}
    case True{} 4n:
      {==}
    case True{} 5n:
      {==}
    case True{} 6n:
      {==}
    case True{} 7n:
      {==}
    case True{} 8n:
      {==}
    case True{} 9n:
      {==}
    case True{} 10n:
      {==}
    case True{} 11n:
      {==}
    case True{} 12n:
      {==}
    case True{} 13n:
      {==}
    case True{} 14n:
      {==}
    case True{} 15n:
      {==}
    case False{} 0n:
      {==}
    case False{} 1n:
      {==}
    case False{} 2n:
      {==}
    case False{} 3n:
      {==}
    case False{} 4n:
      {==}
    case False{} 5n:
      {==}
    case False{} 6n:
      {==}
    case False{} 7n:
      {==}
    case False{} 8n:
      {==}
    case False{} 9n:
      {==}
    case False{} 10n:
      {==}
    case False{} 11n:
      {==}
    case False{} 12n:
      {==}
    case False{} 13n:
      {==}
    case False{} 14n:
      {==}
    case False{} 15n:
      {==}
    case +d0 16n++q:
      K.lt.zero({U32.or(Em.Wd.ptr.flags(d0, 16n+q), 16) == Em.Wd.ptr.flags(True{}, 16n+q) : U32}, q, h)

def owned.data(u: Bool, d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U321.Bit(U32.shrn(Owned(u, Em.Wd.ptr.flags(d, m)), 4n)) == d : Bool}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case True{} True{} 1n:
      {==}
    case True{} True{} 2n:
      {==}
    case True{} True{} 3n:
      {==}
    case True{} True{} 4n:
      {==}
    case True{} True{} 5n:
      {==}
    case True{} True{} 6n:
      {==}
    case True{} True{} 7n:
      {==}
    case True{} True{} 8n:
      {==}
    case True{} True{} 9n:
      {==}
    case True{} True{} 10n:
      {==}
    case True{} True{} 11n:
      {==}
    case True{} True{} 12n:
      {==}
    case True{} True{} 13n:
      {==}
    case True{} True{} 14n:
      {==}
    case True{} True{} 15n:
      {==}
    case True{} False{} 0n:
      {==}
    case True{} False{} 1n:
      {==}
    case True{} False{} 2n:
      {==}
    case True{} False{} 3n:
      {==}
    case True{} False{} 4n:
      {==}
    case True{} False{} 5n:
      {==}
    case True{} False{} 6n:
      {==}
    case True{} False{} 7n:
      {==}
    case True{} False{} 8n:
      {==}
    case True{} False{} 9n:
      {==}
    case True{} False{} 10n:
      {==}
    case True{} False{} 11n:
      {==}
    case True{} False{} 12n:
      {==}
    case True{} False{} 13n:
      {==}
    case True{} False{} 14n:
      {==}
    case True{} False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n:
      {==}
    case False{} True{} 2n:
      {==}
    case False{} True{} 3n:
      {==}
    case False{} True{} 4n:
      {==}
    case False{} True{} 5n:
      {==}
    case False{} True{} 6n:
      {==}
    case False{} True{} 7n:
      {==}
    case False{} True{} 8n:
      {==}
    case False{} True{} 9n:
      {==}
    case False{} True{} 10n:
      {==}
    case False{} True{} 11n:
      {==}
    case False{} True{} 12n:
      {==}
    case False{} True{} 13n:
      {==}
    case False{} True{} 14n:
      {==}
    case False{} True{} 15n:
      {==}
    case False{} False{} 0n:
      {==}
    case False{} False{} 1n:
      {==}
    case False{} False{} 2n:
      {==}
    case False{} False{} 3n:
      {==}
    case False{} False{} 4n:
      {==}
    case False{} False{} 5n:
      {==}
    case False{} False{} 6n:
      {==}
    case False{} False{} 7n:
      {==}
    case False{} False{} 8n:
      {==}
    case False{} False{} 9n:
      {==}
    case False{} False{} 10n:
      {==}
    case False{} False{} 11n:
      {==}
    case False{} False{} 12n:
      {==}
    case False{} False{} 13n:
      {==}
    case False{} False{} 14n:
      {==}
    case False{} False{} 15n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U321.Bit(U32.shrn(Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 4n)) == d0 : Bool}, q, h)

def owned.ptr(u: Bool, d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U321.Bit(U32.shrn(Owned(u, Em.Wd.ptr.flags(d, m)), 5n)) == True{} : Bool}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case True{} True{} 1n:
      {==}
    case True{} True{} 2n:
      {==}
    case True{} True{} 3n:
      {==}
    case True{} True{} 4n:
      {==}
    case True{} True{} 5n:
      {==}
    case True{} True{} 6n:
      {==}
    case True{} True{} 7n:
      {==}
    case True{} True{} 8n:
      {==}
    case True{} True{} 9n:
      {==}
    case True{} True{} 10n:
      {==}
    case True{} True{} 11n:
      {==}
    case True{} True{} 12n:
      {==}
    case True{} True{} 13n:
      {==}
    case True{} True{} 14n:
      {==}
    case True{} True{} 15n:
      {==}
    case True{} False{} 0n:
      {==}
    case True{} False{} 1n:
      {==}
    case True{} False{} 2n:
      {==}
    case True{} False{} 3n:
      {==}
    case True{} False{} 4n:
      {==}
    case True{} False{} 5n:
      {==}
    case True{} False{} 6n:
      {==}
    case True{} False{} 7n:
      {==}
    case True{} False{} 8n:
      {==}
    case True{} False{} 9n:
      {==}
    case True{} False{} 10n:
      {==}
    case True{} False{} 11n:
      {==}
    case True{} False{} 12n:
      {==}
    case True{} False{} 13n:
      {==}
    case True{} False{} 14n:
      {==}
    case True{} False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n:
      {==}
    case False{} True{} 2n:
      {==}
    case False{} True{} 3n:
      {==}
    case False{} True{} 4n:
      {==}
    case False{} True{} 5n:
      {==}
    case False{} True{} 6n:
      {==}
    case False{} True{} 7n:
      {==}
    case False{} True{} 8n:
      {==}
    case False{} True{} 9n:
      {==}
    case False{} True{} 10n:
      {==}
    case False{} True{} 11n:
      {==}
    case False{} True{} 12n:
      {==}
    case False{} True{} 13n:
      {==}
    case False{} True{} 14n:
      {==}
    case False{} True{} 15n:
      {==}
    case False{} False{} 0n:
      {==}
    case False{} False{} 1n:
      {==}
    case False{} False{} 2n:
      {==}
    case False{} False{} 3n:
      {==}
    case False{} False{} 4n:
      {==}
    case False{} False{} 5n:
      {==}
    case False{} False{} 6n:
      {==}
    case False{} False{} 7n:
      {==}
    case False{} False{} 8n:
      {==}
    case False{} False{} 9n:
      {==}
    case False{} False{} 10n:
      {==}
    case False{} False{} 11n:
      {==}
    case False{} False{} 12n:
      {==}
    case False{} False{} 13n:
      {==}
    case False{} False{} 14n:
      {==}
    case False{} False{} 15n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U321.Bit(U32.shrn(Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 5n)) == True{} : Bool}, q, h)

def owned.count(u: Bool, d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U32.and(Owned(u, Em.Wd.ptr.flags(d, m)), 47) == U32.or(Em.Flag.ptr(), U32.from_nat(m)) : U32}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case True{} True{} 1n:
      {==}
    case True{} True{} 2n:
      {==}
    case True{} True{} 3n:
      {==}
    case True{} True{} 4n:
      {==}
    case True{} True{} 5n:
      {==}
    case True{} True{} 6n:
      {==}
    case True{} True{} 7n:
      {==}
    case True{} True{} 8n:
      {==}
    case True{} True{} 9n:
      {==}
    case True{} True{} 10n:
      {==}
    case True{} True{} 11n:
      {==}
    case True{} True{} 12n:
      {==}
    case True{} True{} 13n:
      {==}
    case True{} True{} 14n:
      {==}
    case True{} True{} 15n:
      {==}
    case True{} False{} 0n:
      {==}
    case True{} False{} 1n:
      {==}
    case True{} False{} 2n:
      {==}
    case True{} False{} 3n:
      {==}
    case True{} False{} 4n:
      {==}
    case True{} False{} 5n:
      {==}
    case True{} False{} 6n:
      {==}
    case True{} False{} 7n:
      {==}
    case True{} False{} 8n:
      {==}
    case True{} False{} 9n:
      {==}
    case True{} False{} 10n:
      {==}
    case True{} False{} 11n:
      {==}
    case True{} False{} 12n:
      {==}
    case True{} False{} 13n:
      {==}
    case True{} False{} 14n:
      {==}
    case True{} False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n:
      {==}
    case False{} True{} 2n:
      {==}
    case False{} True{} 3n:
      {==}
    case False{} True{} 4n:
      {==}
    case False{} True{} 5n:
      {==}
    case False{} True{} 6n:
      {==}
    case False{} True{} 7n:
      {==}
    case False{} True{} 8n:
      {==}
    case False{} True{} 9n:
      {==}
    case False{} True{} 10n:
      {==}
    case False{} True{} 11n:
      {==}
    case False{} True{} 12n:
      {==}
    case False{} True{} 13n:
      {==}
    case False{} True{} 14n:
      {==}
    case False{} True{} 15n:
      {==}
    case False{} False{} 0n:
      {==}
    case False{} False{} 1n:
      {==}
    case False{} False{} 2n:
      {==}
    case False{} False{} 3n:
      {==}
    case False{} False{} 4n:
      {==}
    case False{} False{} 5n:
      {==}
    case False{} False{} 6n:
      {==}
    case False{} False{} 7n:
      {==}
    case False{} False{} 8n:
      {==}
    case False{} False{} 9n:
      {==}
    case False{} False{} 10n:
      {==}
    case False{} False{} 11n:
      {==}
    case False{} False{} 12n:
      {==}
    case False{} False{} 13n:
      {==}
    case False{} False{} 14n:
      {==}
    case False{} False{} 15n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U32.and(Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 47) == U32.or(Em.Flag.ptr(), U32.from_nat(16n+q)) : U32}, q, h)

def owned.words(u: Bool, d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U32.and(Owned(u, Em.Wd.ptr.flags(d, m)), 15) == U32.from_nat(m) : U32}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case True{} True{} 1n:
      {==}
    case True{} True{} 2n:
      {==}
    case True{} True{} 3n:
      {==}
    case True{} True{} 4n:
      {==}
    case True{} True{} 5n:
      {==}
    case True{} True{} 6n:
      {==}
    case True{} True{} 7n:
      {==}
    case True{} True{} 8n:
      {==}
    case True{} True{} 9n:
      {==}
    case True{} True{} 10n:
      {==}
    case True{} True{} 11n:
      {==}
    case True{} True{} 12n:
      {==}
    case True{} True{} 13n:
      {==}
    case True{} True{} 14n:
      {==}
    case True{} True{} 15n:
      {==}
    case True{} False{} 0n:
      {==}
    case True{} False{} 1n:
      {==}
    case True{} False{} 2n:
      {==}
    case True{} False{} 3n:
      {==}
    case True{} False{} 4n:
      {==}
    case True{} False{} 5n:
      {==}
    case True{} False{} 6n:
      {==}
    case True{} False{} 7n:
      {==}
    case True{} False{} 8n:
      {==}
    case True{} False{} 9n:
      {==}
    case True{} False{} 10n:
      {==}
    case True{} False{} 11n:
      {==}
    case True{} False{} 12n:
      {==}
    case True{} False{} 13n:
      {==}
    case True{} False{} 14n:
      {==}
    case True{} False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n:
      {==}
    case False{} True{} 2n:
      {==}
    case False{} True{} 3n:
      {==}
    case False{} True{} 4n:
      {==}
    case False{} True{} 5n:
      {==}
    case False{} True{} 6n:
      {==}
    case False{} True{} 7n:
      {==}
    case False{} True{} 8n:
      {==}
    case False{} True{} 9n:
      {==}
    case False{} True{} 10n:
      {==}
    case False{} True{} 11n:
      {==}
    case False{} True{} 12n:
      {==}
    case False{} True{} 13n:
      {==}
    case False{} True{} 14n:
      {==}
    case False{} True{} 15n:
      {==}
    case False{} False{} 0n:
      {==}
    case False{} False{} 1n:
      {==}
    case False{} False{} 2n:
      {==}
    case False{} False{} 3n:
      {==}
    case False{} False{} 4n:
      {==}
    case False{} False{} 5n:
      {==}
    case False{} False{} 6n:
      {==}
    case False{} False{} 7n:
      {==}
    case False{} False{} 8n:
      {==}
    case False{} False{} 9n:
      {==}
    case False{} False{} 10n:
      {==}
    case False{} False{} 11n:
      {==}
    case False{} False{} 12n:
      {==}
    case False{} False{} 13n:
      {==}
    case False{} False{} 14n:
      {==}
    case False{} False{} 15n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U32.and(Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 15) == U32.from_nat(16n+q) : U32}, q, h)

def owned.no_cell(u: Bool, d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U32.is_eq(U32.and(Owned(u, Em.Wd.ptr.flags(d, m)), 63), 16) == False{} : Bool}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case True{} True{} 1n:
      {==}
    case True{} True{} 2n:
      {==}
    case True{} True{} 3n:
      {==}
    case True{} True{} 4n:
      {==}
    case True{} True{} 5n:
      {==}
    case True{} True{} 6n:
      {==}
    case True{} True{} 7n:
      {==}
    case True{} True{} 8n:
      {==}
    case True{} True{} 9n:
      {==}
    case True{} True{} 10n:
      {==}
    case True{} True{} 11n:
      {==}
    case True{} True{} 12n:
      {==}
    case True{} True{} 13n:
      {==}
    case True{} True{} 14n:
      {==}
    case True{} True{} 15n:
      {==}
    case True{} False{} 0n:
      {==}
    case True{} False{} 1n:
      {==}
    case True{} False{} 2n:
      {==}
    case True{} False{} 3n:
      {==}
    case True{} False{} 4n:
      {==}
    case True{} False{} 5n:
      {==}
    case True{} False{} 6n:
      {==}
    case True{} False{} 7n:
      {==}
    case True{} False{} 8n:
      {==}
    case True{} False{} 9n:
      {==}
    case True{} False{} 10n:
      {==}
    case True{} False{} 11n:
      {==}
    case True{} False{} 12n:
      {==}
    case True{} False{} 13n:
      {==}
    case True{} False{} 14n:
      {==}
    case True{} False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n:
      {==}
    case False{} True{} 2n:
      {==}
    case False{} True{} 3n:
      {==}
    case False{} True{} 4n:
      {==}
    case False{} True{} 5n:
      {==}
    case False{} True{} 6n:
      {==}
    case False{} True{} 7n:
      {==}
    case False{} True{} 8n:
      {==}
    case False{} True{} 9n:
      {==}
    case False{} True{} 10n:
      {==}
    case False{} True{} 11n:
      {==}
    case False{} True{} 12n:
      {==}
    case False{} True{} 13n:
      {==}
    case False{} True{} 14n:
      {==}
    case False{} True{} 15n:
      {==}
    case False{} False{} 0n:
      {==}
    case False{} False{} 1n:
      {==}
    case False{} False{} 2n:
      {==}
    case False{} False{} 3n:
      {==}
    case False{} False{} 4n:
      {==}
    case False{} False{} 5n:
      {==}
    case False{} False{} 6n:
      {==}
    case False{} False{} 7n:
      {==}
    case False{} False{} 8n:
      {==}
    case False{} False{} 9n:
      {==}
    case False{} False{} 10n:
      {==}
    case False{} False{} 11n:
      {==}
    case False{} False{} 12n:
      {==}
    case False{} False{} 13n:
      {==}
    case False{} False{} 14n:
      {==}
    case False{} False{} 15n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U32.is_eq(U32.and(Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 63), 16) == False{} : Bool}, q, h)

def owned.more(u: Bool, d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U32.or(Owned(u, Em.Wd.ptr.flags(d, m)), 16) == Owned(u, Em.Wd.ptr.flags(True{}, m)) : U32}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case True{} True{} 1n:
      {==}
    case True{} True{} 2n:
      {==}
    case True{} True{} 3n:
      {==}
    case True{} True{} 4n:
      {==}
    case True{} True{} 5n:
      {==}
    case True{} True{} 6n:
      {==}
    case True{} True{} 7n:
      {==}
    case True{} True{} 8n:
      {==}
    case True{} True{} 9n:
      {==}
    case True{} True{} 10n:
      {==}
    case True{} True{} 11n:
      {==}
    case True{} True{} 12n:
      {==}
    case True{} True{} 13n:
      {==}
    case True{} True{} 14n:
      {==}
    case True{} True{} 15n:
      {==}
    case True{} False{} 0n:
      {==}
    case True{} False{} 1n:
      {==}
    case True{} False{} 2n:
      {==}
    case True{} False{} 3n:
      {==}
    case True{} False{} 4n:
      {==}
    case True{} False{} 5n:
      {==}
    case True{} False{} 6n:
      {==}
    case True{} False{} 7n:
      {==}
    case True{} False{} 8n:
      {==}
    case True{} False{} 9n:
      {==}
    case True{} False{} 10n:
      {==}
    case True{} False{} 11n:
      {==}
    case True{} False{} 12n:
      {==}
    case True{} False{} 13n:
      {==}
    case True{} False{} 14n:
      {==}
    case True{} False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n:
      {==}
    case False{} True{} 2n:
      {==}
    case False{} True{} 3n:
      {==}
    case False{} True{} 4n:
      {==}
    case False{} True{} 5n:
      {==}
    case False{} True{} 6n:
      {==}
    case False{} True{} 7n:
      {==}
    case False{} True{} 8n:
      {==}
    case False{} True{} 9n:
      {==}
    case False{} True{} 10n:
      {==}
    case False{} True{} 11n:
      {==}
    case False{} True{} 12n:
      {==}
    case False{} True{} 13n:
      {==}
    case False{} True{} 14n:
      {==}
    case False{} True{} 15n:
      {==}
    case False{} False{} 0n:
      {==}
    case False{} False{} 1n:
      {==}
    case False{} False{} 2n:
      {==}
    case False{} False{} 3n:
      {==}
    case False{} False{} 4n:
      {==}
    case False{} False{} 5n:
      {==}
    case False{} False{} 6n:
      {==}
    case False{} False{} 7n:
      {==}
    case False{} False{} 8n:
      {==}
    case False{} False{} 9n:
      {==}
    case False{} False{} 10n:
      {==}
    case False{} False{} 11n:
      {==}
    case False{} False{} 12n:
      {==}
    case False{} False{} 13n:
      {==}
    case False{} False{} 14n:
      {==}
    case False{} False{} 15n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U32.or(Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 16) == Owned(u0, Em.Wd.ptr.flags(True{}, 16n+q)) : U32}, q, h)

def owned.unique(u: Bool, d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U321.Bit(U32.shrn(Owned(u, Em.Wd.ptr.flags(d, m)), 6n)) == u : Bool}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case True{} True{} 1n:
      {==}
    case True{} True{} 2n:
      {==}
    case True{} True{} 3n:
      {==}
    case True{} True{} 4n:
      {==}
    case True{} True{} 5n:
      {==}
    case True{} True{} 6n:
      {==}
    case True{} True{} 7n:
      {==}
    case True{} True{} 8n:
      {==}
    case True{} True{} 9n:
      {==}
    case True{} True{} 10n:
      {==}
    case True{} True{} 11n:
      {==}
    case True{} True{} 12n:
      {==}
    case True{} True{} 13n:
      {==}
    case True{} True{} 14n:
      {==}
    case True{} True{} 15n:
      {==}
    case True{} False{} 0n:
      {==}
    case True{} False{} 1n:
      {==}
    case True{} False{} 2n:
      {==}
    case True{} False{} 3n:
      {==}
    case True{} False{} 4n:
      {==}
    case True{} False{} 5n:
      {==}
    case True{} False{} 6n:
      {==}
    case True{} False{} 7n:
      {==}
    case True{} False{} 8n:
      {==}
    case True{} False{} 9n:
      {==}
    case True{} False{} 10n:
      {==}
    case True{} False{} 11n:
      {==}
    case True{} False{} 12n:
      {==}
    case True{} False{} 13n:
      {==}
    case True{} False{} 14n:
      {==}
    case True{} False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n:
      {==}
    case False{} True{} 2n:
      {==}
    case False{} True{} 3n:
      {==}
    case False{} True{} 4n:
      {==}
    case False{} True{} 5n:
      {==}
    case False{} True{} 6n:
      {==}
    case False{} True{} 7n:
      {==}
    case False{} True{} 8n:
      {==}
    case False{} True{} 9n:
      {==}
    case False{} True{} 10n:
      {==}
    case False{} True{} 11n:
      {==}
    case False{} True{} 12n:
      {==}
    case False{} True{} 13n:
      {==}
    case False{} True{} 14n:
      {==}
    case False{} True{} 15n:
      {==}
    case False{} False{} 0n:
      {==}
    case False{} False{} 1n:
      {==}
    case False{} False{} 2n:
      {==}
    case False{} False{} 3n:
      {==}
    case False{} False{} 4n:
      {==}
    case False{} False{} 5n:
      {==}
    case False{} False{} 6n:
      {==}
    case False{} False{} 7n:
      {==}
    case False{} False{} 8n:
      {==}
    case False{} False{} 9n:
      {==}
    case False{} False{} 10n:
      {==}
    case False{} False{} 11n:
      {==}
    case False{} False{} 12n:
      {==}
    case False{} False{} 13n:
      {==}
    case False{} False{} 14n:
      {==}
    case False{} False{} 15n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U321.Bit(U32.shrn(Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 6n)) == u0 : Bool}, q, h)

# The mask without the bit of Data
# --------------------------------

def tag.clear(+a: Word(25n), +f: Word(7n)) -> {U32.and(Tag(a, f), 4294967215) == Tag(a, Word.and(7n, f, Sd.Word.low(7n, 25n, H.bits(47)))) : U32}:
  %Equal.sym(Word(32n), Word.and(32n, W.cat(7n, 25n, f, a), W.cat(7n, 25n, Sd.Word.low(7n, 25n, H.bits(47)), W.ones(25n))), W.cat(7n, 25n, Word.and(7n, f, Sd.Word.low(7n, 25n, H.bits(47))), Word.and(25n, a, W.ones(25n))), W.and.cat(7n, 25n, f, Sd.Word.low(7n, 25n, H.bits(47)), a, W.ones(25n))) :
    {U32{_} == Tag(a, Word.and(7n, f, Sd.Word.low(7n, 25n, H.bits(47)))) : U32}
  Equal.cong(Word(25n), U32, x => U32{W.cat(7n, 25n, Word.and(7n, f, Sd.Word.low(7n, 25n, H.bits(47))), x)}, Word.and(25n, a, W.ones(25n)), a, W.and.ones(25n, a))

def fl.seven(f: Word(7n)) -> Seven(Fl(f)):
  match f:
    case WCon{+f0, WCon{+f1, WCon{+f2, WCon{+f3, WCon{+f4, WCon{+f5, WCon{+f6, WNil{}}}}}}}}:
      {==}

def fl.clear(+f: Word(7n)) -> {U32.and(Fl(f), 47) == Fl(Word.and(7n, f, Sd.Word.low(7n, 25n, H.bits(47)))) : U32}:
  %Equal.sym(Word(32n), Word.and(32n, W.cat(7n, 25n, f, Word.zero(25n)), W.cat(7n, 25n, Sd.Word.low(7n, 25n, H.bits(47)), Word.zero(25n))), W.cat(7n, 25n, Word.and(7n, f, Sd.Word.low(7n, 25n, H.bits(47))), Word.and(25n, Word.zero(25n), Word.zero(25n))), W.and.cat(7n, 25n, f, Sd.Word.low(7n, 25n, H.bits(47)), Word.zero(25n), Word.zero(25n))) :
    {U32{_} == Fl(Word.and(7n, f, Sd.Word.low(7n, 25n, H.bits(47)))) : U32}
  {==}

def and.six.of(+f: U32, p: Sigma<&2, &2, Word(7n), g => {f == Fl(g) : U32}>) -> Seven(U32.and(f, 47)):
  (+g, e) = p
  %Equal.sym(U32, f, Fl(g), e) : Seven(U32.and(_, 47))
  %Equal.sym(U32, U32.and(Fl(g), 47), Fl(Word.and(7n, g, Sd.Word.low(7n, 25n, H.bits(47)))), fl.clear(g)) : Seven(_)
  fl.seven(Word.and(7n, g, Sd.Word.low(7n, 25n, H.bits(47))))

def and.six(+f: U32, h: Seven(f)) -> Seven(U32.and(f, 47)):
  and.six.of(f, fl.of(f, h))

def clear(+k: U32, +f: U32, hk: Few(k), hf: Seven(f)) -> {U32.and(Em.Hi(k, f), 4294967215) == Em.Hi(k, U32.and(f, 47)) : U32}:
  both(k, f, x => y => {U32.and(Em.Hi(x, y), 4294967215) == Em.Hi(x, U32.and(y, 47)) : U32}, hk, hf, a => g =>
    (%Equal.sym(U32, Em.Hi(Kd(a), Fl(g)), Tag(a, g), hi.tag(a, g)) : {U32.and(_, 4294967215) == Em.Hi(Kd(a), U32.and(Fl(g), 47)) : U32};
     %Equal.sym(U32, U32.and(Fl(g), 47), Fl(Word.and(7n, g, Sd.Word.low(7n, 25n, H.bits(47)))), fl.clear(g)) : {U32.and(Tag(a, g), 4294967215) == Em.Hi(Kd(a), _) : U32};
     %Equal.sym(U32, Em.Hi(Kd(a), Fl(Word.and(7n, g, Sd.Word.low(7n, 25n, H.bits(47))))), Tag(a, Word.and(7n, g, Sd.Word.low(7n, 25n, H.bits(47)))), hi.tag(a, Word.and(7n, g, Sd.Word.low(7n, 25n, H.bits(47))))) : {U32.and(Tag(a, g), 4294967215) == _ : U32};
     tag.clear(a, g)
     : {U32.and(Em.Hi(Kd(a), Fl(g)), 4294967215) == Em.Hi(Kd(a), U32.and(Fl(g), 47)) : U32}))

# The mask without the bit of one owner
# --------------------------------------

def tag.no_u(+a: Word(25n), +f: Word(7n)) -> {U32.and(Tag(a, f), 4294967231) == Tag(a, Word.and(7n, f, Sd.Word.low(7n, 25n, H.bits(63)))) : U32}:
  %Equal.sym(Word(32n), Word.and(32n, W.cat(7n, 25n, f, a), W.cat(7n, 25n, Sd.Word.low(7n, 25n, H.bits(63)), W.ones(25n))), W.cat(7n, 25n, Word.and(7n, f, Sd.Word.low(7n, 25n, H.bits(63))), Word.and(25n, a, W.ones(25n))), W.and.cat(7n, 25n, f, Sd.Word.low(7n, 25n, H.bits(63)), a, W.ones(25n))) :
    {U32{_} == Tag(a, Word.and(7n, f, Sd.Word.low(7n, 25n, H.bits(63)))) : U32}
  Equal.cong(Word(25n), U32, x => U32{W.cat(7n, 25n, Word.and(7n, f, Sd.Word.low(7n, 25n, H.bits(63))), x)}, Word.and(25n, a, W.ones(25n)), a, W.and.ones(25n, a))

def fl.no_u(+f: Word(7n)) -> {U32.and(Fl(f), 63) == Fl(Word.and(7n, f, Sd.Word.low(7n, 25n, H.bits(63)))) : U32}:
  %Equal.sym(Word(32n), Word.and(32n, W.cat(7n, 25n, f, Word.zero(25n)), W.cat(7n, 25n, Sd.Word.low(7n, 25n, H.bits(63)), Word.zero(25n))), W.cat(7n, 25n, Word.and(7n, f, Sd.Word.low(7n, 25n, H.bits(63))), Word.and(25n, Word.zero(25n), Word.zero(25n))), W.and.cat(7n, 25n, f, Sd.Word.low(7n, 25n, H.bits(63)), Word.zero(25n), Word.zero(25n))) :
    {U32{_} == Fl(Word.and(7n, f, Sd.Word.low(7n, 25n, H.bits(63)))) : U32}
  {==}

def no_u(+k: U32, +f: U32, hk: Few(k), hf: Seven(f)) -> {U32.and(Em.Hi(k, f), 4294967231) == Em.Hi(k, U32.and(f, 63)) : U32}:
  both(k, f, x => y => {U32.and(Em.Hi(x, y), 4294967231) == Em.Hi(x, U32.and(y, 63)) : U32}, hk, hf, a => g =>
    (%Equal.sym(U32, Em.Hi(Kd(a), Fl(g)), Tag(a, g), hi.tag(a, g)) : {U32.and(_, 4294967231) == Em.Hi(Kd(a), U32.and(Fl(g), 63)) : U32};
     %Equal.sym(U32, U32.and(Fl(g), 63), Fl(Word.and(7n, g, Sd.Word.low(7n, 25n, H.bits(63)))), fl.no_u(g)) : {U32.and(Tag(a, g), 4294967231) == Em.Hi(Kd(a), _) : U32};
     %Equal.sym(U32, Em.Hi(Kd(a), Fl(Word.and(7n, g, Sd.Word.low(7n, 25n, H.bits(63))))), Tag(a, Word.and(7n, g, Sd.Word.low(7n, 25n, H.bits(63)))), hi.tag(a, Word.and(7n, g, Sd.Word.low(7n, 25n, H.bits(63))))) : {U32.and(Tag(a, g), 4294967231) == _ : U32};
     tag.no_u(a, g)
     : {U32.and(Em.Hi(Kd(a), Fl(g)), 4294967231) == Em.Hi(Kd(a), U32.and(Fl(g), 63)) : U32}))

# Counts
# ------

# the flags of a cell of m words, less that of Data
def Count(m: Nat) -> U32:
  U32.or(Em.Flag.ptr(), U32.from_nat(m))

def count.six(m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> Seven(Count(m)):
  match m:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n++q:
      K.lt.zero(Seven(Count(16n+q)), q, h)

def count.some(m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {U32.is_eq(0, Count(m)) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n++q:
      K.lt.zero({U32.is_eq(0, Count(16n+q)) == False{} : Bool}, q, h)

def count.sum(m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {Count(m) == U.U(32n+m) : U32}:
  match m:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n++q:
      K.lt.zero({Count(16n+q) == U.U(48n+q) : U32}, q, h)

def count.eq(+m: Nat, +n: Nat, +h: {Nat.is_lt(m, 16n) == True{} : Bool}, +g: {Nat.is_lt(n, 16n) == True{} : Bool}) -> {U32.is_eq(Count(m), Count(n)) == Nat.is_eq(m, n) : Bool}:
  %Equal.sym(U32, Count(m), U.U(32n+m), count.sum(m, h)) : {U32.is_eq(_, Count(n)) == Nat.is_eq(m, n) : Bool}
  %Equal.sym(U32, Count(n), U.U(32n+n), count.sum(n, g)) : {U32.is_eq(U.U(32n+m), _) == Nat.is_eq(m, n) : Bool}
  %Equal.sym(Cmp, U32.cmp(U.U(32n+m), U.U(32n+n)), Nat.cmp(32n+m, 32n+n), U.cmp(32n+m, 32n+n, N.fits.le(32n, 32n+m, 48n, K.lt.weak(m, 16n, h), {==}), N.fits.le(32n, 32n+n, 48n, K.lt.weak(n, 16n, g), {==}))) : {Cmp.is_eq(_) == Nat.is_eq(m, n) : Bool}
  {==}
