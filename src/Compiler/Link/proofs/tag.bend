# Link: kinds and flags in the high half of a word
# ================================================
#
# Em.Hi(k, f) is 64 k + f, for a kind k below 2^26 and flags f below 64. The bits of f and
# those of k are apart, so a shift or a mask gives one of them back.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Emit/impl.bend as Em
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/sums.bend as U
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/leb.bend as L
import ../../shared/wasm/fixed.bend as Fx
import ../../shared/wasm/frag.bend as Fg

# Bits
# ----

# a number below 2^n has n bits
def above(+n: Nat, +p: Nat, +a: Word(n), +b: Word(1n+p), h: {Cmp.is_lt(Word.cmp(Nat.add(n, 1n+p), W.cat(n, 1n+p, a, b), W.cat(n, 1n+p, Word.zero(n), L.one(1n+p)))) == True{} : Bool}) -> {b == Word.zero(1n+p) : Word(1n+p)}:
  L.lt.one(p, b, L.seq.lt.ge(Word.cmp(1n+p, b, L.one(1n+p)), Word.cmp(n, a, Word.zero(n)), L.ge.zero(n, a),
    (%W.cmp.cat(n, 1n+p, a, Word.zero(n), b, L.one(1n+p)) : {Cmp.is_lt(_) == True{} : Bool}; h : {Cmp.is_lt(W.seq(Word.cmp(1n+p, b, L.one(1n+p)), Word.cmp(n, a, Word.zero(n)))) == True{} : Bool})))

# a kind of 26 bits; flags of 6 bits; and both
def Kd(a: Word(26n)) -> U32:
  U32{W.cat(26n, 6n, a, Word.zero(6n))}

def Fl(f: Word(6n)) -> U32:
  U32{W.cat(6n, 26n, f, Word.zero(26n))}

def Tag(a: Word(26n), f: Word(6n)) -> U32:
  U32{W.cat(6n, 26n, f, a)}

def Few(k: U32) -> Data:
  {U32.is_lt(k, 67108864) == True{} : Bool}

def Six(f: U32) -> Data:
  {U32.is_lt(f, 64) == True{} : Bool}

def kd.of(k: U32, h: Few(k)) -> Sigma<&2, &2, Word(26n), a => {k == Kd(a) : U32}>:
  match k:
    case U32{+w}:
      +a = Sd.Word.low(26n, 6n, w)
      +b = Sd.Word.high(26n, 6n, w)
      +e = {Equal.sym(Word(32n), W.cat(26n, 6n, a, b), w, W.cat.eta(26n, 6n, w)) : {w == W.cat(26n, 6n, a, b) : Word(32n)}}
      (a, (%above(26n, 5n, a, b, (%e : {Cmp.is_lt(Word.cmp(32n, _, W.cat(26n, 6n, Word.zero(26n), L.one(6n)))) == True{} : Bool}; h : {Cmp.is_lt(Word.cmp(32n, W.cat(26n, 6n, a, b), W.cat(26n, 6n, Word.zero(26n), L.one(6n)))) == True{} : Bool})) :
          {U32{w} == U32{W.cat(26n, 6n, a, _)} : U32};
        Equal.cong(Word(32n), U32, v => U32{v}, w, W.cat(26n, 6n, a, b), e) : {U32{w} == Kd(a) : U32}))

def fl.of(f: U32, h: Six(f)) -> Sigma<&2, &2, Word(6n), a => {f == Fl(a) : U32}>:
  match f:
    case U32{+w}:
      +a = Sd.Word.low(6n, 26n, w)
      +b = Sd.Word.high(6n, 26n, w)
      +e = {Equal.sym(Word(32n), W.cat(6n, 26n, a, b), w, W.cat.eta(6n, 26n, w)) : {w == W.cat(6n, 26n, a, b) : Word(32n)}}
      (a, (%above(6n, 25n, a, b, (%e : {Cmp.is_lt(Word.cmp(32n, _, W.cat(6n, 26n, Word.zero(6n), L.one(26n)))) == True{} : Bool}; h : {Cmp.is_lt(Word.cmp(32n, W.cat(6n, 26n, a, b), W.cat(6n, 26n, Word.zero(6n), L.one(26n)))) == True{} : Bool})) :
          {U32{w} == U32{W.cat(6n, 26n, a, _)} : U32};
        Equal.cong(Word(32n), U32, v => U32{v}, w, W.cat(6n, 26n, a, b), e) : {U32{w} == Fl(a) : U32}))

def kd.shl(a: Word(26n)) -> {U32.shln(Kd(a), 6n) == Tag(a, Word.zero(6n)) : U32}:
  match a:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def tag.shr(a: Word(26n), f: Word(6n)) -> {U32.shrn(Tag(a, f), 6n) == Kd(a) : U32}:
  match a f:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}} WCon{+f0, WCon{+f1, WCon{+f2, WCon{+f3, WCon{+f4, WCon{+f5, WNil{}}}}}}}:
      {==}

# the kind and the flags are the bits of the high half
def hi.tag(+a: Word(26n), +f: Word(6n)) -> {Em.Hi(Kd(a), Fl(f)) == Tag(a, f) : U32}:
  %Equal.sym(U32, U32.shln(Kd(a), 6n), Tag(a, Word.zero(6n)), kd.shl(a)) : {U32.or(_, Fl(f)) == Tag(a, f) : U32}
  %Equal.sym(Word(32n), Word.or(32n, W.cat(6n, 26n, Word.zero(6n), a), W.cat(6n, 26n, f, Word.zero(26n))), W.cat(6n, 26n, Word.or(6n, Word.zero(6n), f), Word.or(26n, a, Word.zero(26n))), W.or.cat(6n, 26n, Word.zero(6n), f, a, Word.zero(26n))) :
    {U32{_} == Tag(a, f) : U32}
  %Equal.sym(Word(6n), Word.or(6n, Word.zero(6n), f), f, W.zero.or(6n, f)) : {U32{W.cat(6n, 26n, _, Word.or(26n, a, Word.zero(26n)))} == Tag(a, f) : U32}
  %Equal.sym(Word(26n), Word.or(26n, a, Word.zero(26n)), a, W.or.zero(26n, a)) : {U32{W.cat(6n, 26n, f, _)} == Tag(a, f) : U32}
  {==}

def kd.cut(a: Word(26n)) -> {Fx.Cut(Kd(a)) == Kd(a) : U32}:
  match a:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def cut.of(+k: U32, p: Sigma<&2, &2, Word(26n), a => {k == Kd(a) : U32}>) -> {Fx.Cut(k) == k : U32}:
  (+a, e) = p
  %Equal.sym(U32, k, Kd(a), e) : {Fx.Cut(_) == _ : U32}
  kd.cut(a)

# the linker writes all of it as the low half of a word
def few.cut(+k: U32, h: Few(k)) -> {Fx.Cut(k) == k : U32}:
  cut.of(k, kd.of(k, h))

# with the kind k and the flags f of 32 bits
def both.of(+k: U32, +f: U32, -G: U32 -> U32 -> Data, p: Sigma<&2, &2, Word(26n), a => {k == Kd(a) : U32}>, q: Sigma<&2, &2, Word(6n), g => {f == Fl(g) : U32}>, h: @+a: Word(26n) -> @+g: Word(6n) -> G(Kd(a), Fl(g))) -> G(k, f):
  (+a, ea) = p
  (+g, ef) = q
  %Equal.sym(U32, k, Kd(a), ea) : G(_, f)
  %Equal.sym(U32, f, Fl(g), ef) : G(Kd(a), _)
  h(a, g)

def both(+k: U32, +f: U32, -G: U32 -> U32 -> Data, hk: Few(k), hf: Six(f), h: @+a: Word(26n) -> @+g: Word(6n) -> G(Kd(a), Fl(g))) -> G(k, f):
  both.of(k, f, G, kd.of(k, hk), fl.of(f, hf), h)

# Parts
# -----

def kind(+k: U32, +f: U32, hk: Few(k), hf: Six(f)) -> {U32.shrn(Em.Hi(k, f), 6n) == k : U32}:
  both(k, f, x => y => {U32.shrn(Em.Hi(x, y), 6n) == x : U32}, hk, hf, a => g =>
    (%Equal.sym(U32, Em.Hi(Kd(a), Fl(g)), Tag(a, g), hi.tag(a, g)) : {U32.shrn(_, 6n) == Kd(a) : U32}; tag.shr(a, g) : {U32.shrn(Em.Hi(Kd(a), Fl(g)), 6n) == Kd(a) : U32}))

# the bit 4 and the bit 5 are flags
def tag.data(a: Word(26n), f: Word(6n)) -> {Fg.Bit(U32.shrn(Tag(a, f), 4n)) == Fg.Bit(U32.shrn(Fl(f), 4n)) : Bool}:
  match a f:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}} WCon{+f0, WCon{+f1, WCon{+f2, WCon{+f3, WCon{+f4, WCon{+f5, WNil{}}}}}}}:
      {==}

def tag.ptr(a: Word(26n), f: Word(6n)) -> {Fg.Bit(U32.shrn(Tag(a, f), 5n)) == Fg.Bit(U32.shrn(Fl(f), 5n)) : Bool}:
  match a f:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}} WCon{+f0, WCon{+f1, WCon{+f2, WCon{+f3, WCon{+f4, WCon{+f5, WNil{}}}}}}}:
      {==}

def data(+k: U32, +f: U32, hk: Few(k), hf: Six(f)) -> {Fg.Bit(U32.shrn(Em.Hi(k, f), 4n)) == Fg.Bit(U32.shrn(f, 4n)) : Bool}:
  both(k, f, x => y => {Fg.Bit(U32.shrn(Em.Hi(x, y), 4n)) == Fg.Bit(U32.shrn(y, 4n)) : Bool}, hk, hf, a => g =>
    (%Equal.sym(U32, Em.Hi(Kd(a), Fl(g)), Tag(a, g), hi.tag(a, g)) : {Fg.Bit(U32.shrn(_, 4n)) == Fg.Bit(U32.shrn(Fl(g), 4n)) : Bool}; tag.data(a, g) : {Fg.Bit(U32.shrn(Em.Hi(Kd(a), Fl(g)), 4n)) == Fg.Bit(U32.shrn(Fl(g), 4n)) : Bool}))

def ptr(+k: U32, +f: U32, hk: Few(k), hf: Six(f)) -> {Fg.Bit(U32.shrn(Em.Hi(k, f), 5n)) == Fg.Bit(U32.shrn(f, 5n)) : Bool}:
  both(k, f, x => y => {Fg.Bit(U32.shrn(Em.Hi(x, y), 5n)) == Fg.Bit(U32.shrn(y, 5n)) : Bool}, hk, hf, a => g =>
    (%Equal.sym(U32, Em.Hi(Kd(a), Fl(g)), Tag(a, g), hi.tag(a, g)) : {Fg.Bit(U32.shrn(_, 5n)) == Fg.Bit(U32.shrn(Fl(g), 5n)) : Bool}; tag.ptr(a, g) : {Fg.Bit(U32.shrn(Em.Hi(Kd(a), Fl(g)), 5n)) == Fg.Bit(U32.shrn(Fl(g), 5n)) : Bool}))

# a mask of flags
def tag.mask(+a: Word(26n), +f: Word(6n), +m: Word(6n)) -> {U32.and(Tag(a, f), Fl(m)) == U32.and(Fl(f), Fl(m)) : U32}:
  %Equal.sym(Word(32n), Word.and(32n, W.cat(6n, 26n, f, a), W.cat(6n, 26n, m, Word.zero(26n))), W.cat(6n, 26n, Word.and(6n, f, m), Word.and(26n, a, Word.zero(26n))), W.and.cat(6n, 26n, f, m, a, Word.zero(26n))) : {U32{_} == U32.and(Fl(f), Fl(m)) : U32}
  %Equal.sym(Word(32n), Word.and(32n, W.cat(6n, 26n, f, Word.zero(26n)), W.cat(6n, 26n, m, Word.zero(26n))), W.cat(6n, 26n, Word.and(6n, f, m), Word.and(26n, Word.zero(26n), Word.zero(26n))), W.and.cat(6n, 26n, f, m, Word.zero(26n), Word.zero(26n))) : {U32{W.cat(6n, 26n, Word.and(6n, f, m), Word.and(26n, a, Word.zero(26n)))} == U32{_} : U32}
  Equal.cong(Word(26n), U32, x => U32{W.cat(6n, 26n, Word.and(6n, f, m), x)}, Word.and(26n, a, Word.zero(26n)), Word.zero(26n), W.and.zero(26n, a))

def mask.of(+k: U32, +f: U32, +m: U32, hk: Few(k), hf: Six(f), hm: Sigma<&2, &2, Word(6n), g => {m == Fl(g) : U32}>) -> {U32.and(Em.Hi(k, f), m) == U32.and(f, m) : U32}:
  (+w, em) = hm
  %Equal.sym(U32, m, Fl(w), em) : {U32.and(Em.Hi(k, f), _) == U32.and(f, _) : U32}
  both(k, f, x => y => {U32.and(Em.Hi(x, y), Fl(w)) == U32.and(y, Fl(w)) : U32}, hk, hf, a => g =>
    (%Equal.sym(U32, Em.Hi(Kd(a), Fl(g)), Tag(a, g), hi.tag(a, g)) : {U32.and(_, Fl(w)) == U32.and(Fl(g), Fl(w)) : U32}; tag.mask(a, g, w) : {U32.and(Em.Hi(Kd(a), Fl(g)), Fl(w)) == U32.and(Fl(g), Fl(w)) : U32}))

def mask(+k: U32, +f: U32, +m: U32, hk: Few(k), hf: Six(f), hm: Six(m)) -> {U32.and(Em.Hi(k, f), m) == U32.and(f, m) : U32}:
  mask.of(k, f, m, hk, hf, fl.of(m, hm))

# more flags
def fl.or(+f: Word(6n), +g: Word(6n)) -> {U32.or(Fl(f), Fl(g)) == Fl(Word.or(6n, f, g)) : U32}:
  %Equal.sym(Word(32n), Word.or(32n, W.cat(6n, 26n, f, Word.zero(26n)), W.cat(6n, 26n, g, Word.zero(26n))), W.cat(6n, 26n, Word.or(6n, f, g), Word.or(26n, Word.zero(26n), Word.zero(26n))), W.or.cat(6n, 26n, f, g, Word.zero(26n), Word.zero(26n))) : {U32{_} == Fl(Word.or(6n, f, g)) : U32}
  {==}

def tag.or(+a: Word(26n), +f: Word(6n), +g: Word(6n)) -> {U32.or(Tag(a, f), Fl(g)) == Tag(a, Word.or(6n, f, g)) : U32}:
  %Equal.sym(Word(32n), Word.or(32n, W.cat(6n, 26n, f, a), W.cat(6n, 26n, g, Word.zero(26n))), W.cat(6n, 26n, Word.or(6n, f, g), Word.or(26n, a, Word.zero(26n))), W.or.cat(6n, 26n, f, g, a, Word.zero(26n))) : {U32{_} == Tag(a, Word.or(6n, f, g)) : U32}
  Equal.cong(Word(26n), U32, x => U32{W.cat(6n, 26n, Word.or(6n, f, g), x)}, Word.or(26n, a, Word.zero(26n)), a, W.or.zero(26n, a))

def or.of(+k: U32, +f: U32, +m: U32, hk: Few(k), hf: Six(f), hm: Sigma<&2, &2, Word(6n), g => {m == Fl(g) : U32}>) -> {U32.or(Em.Hi(k, f), m) == Em.Hi(k, U32.or(f, m)) : U32}:
  (+w, em) = hm
  %Equal.sym(U32, m, Fl(w), em) : {U32.or(Em.Hi(k, f), _) == Em.Hi(k, U32.or(f, _)) : U32}
  both(k, f, x => y => {U32.or(Em.Hi(x, y), Fl(w)) == Em.Hi(x, U32.or(y, Fl(w))) : U32}, hk, hf, a => g =>
    (%Equal.sym(U32, Em.Hi(Kd(a), Fl(g)), Tag(a, g), hi.tag(a, g)) : {U32.or(_, Fl(w)) == Em.Hi(Kd(a), U32.or(Fl(g), Fl(w))) : U32};
     %Equal.sym(U32, U32.or(Fl(g), Fl(w)), Fl(Word.or(6n, g, w)), fl.or(g, w)) : {U32.or(Tag(a, g), Fl(w)) == Em.Hi(Kd(a), _) : U32};
     %Equal.sym(U32, Em.Hi(Kd(a), Fl(Word.or(6n, g, w))), Tag(a, Word.or(6n, g, w)), hi.tag(a, Word.or(6n, g, w))) : {U32.or(Tag(a, g), Fl(w)) == _ : U32};
     tag.or(a, g, w)
     : {U32.or(Em.Hi(Kd(a), Fl(g)), Fl(w)) == Em.Hi(Kd(a), U32.or(Fl(g), Fl(w))) : U32}))

def or(+k: U32, +f: U32, +m: U32, hk: Few(k), hf: Six(f), hm: Six(m)) -> {U32.or(Em.Hi(k, f), m) == Em.Hi(k, U32.or(f, m)) : U32}:
  or.of(k, f, m, hk, hf, fl.of(m, hm))

# Comparisons
# -----------

def cmp.tag(+a: Word(26n), +f: Word(6n), +b: Word(26n), +g: Word(6n)) -> {U32.cmp(Tag(a, f), Tag(b, g)) == W.seq(U32.cmp(Kd(a), Kd(b)), U32.cmp(Fl(f), Fl(g))) : Cmp}:
  %Equal.sym(Cmp, U32.cmp(Kd(a), Kd(b)), W.seq(Word.cmp(6n, Word.zero(6n), Word.zero(6n)), Word.cmp(26n, a, b)), W.cmp.cat(26n, 6n, a, b, Word.zero(6n), Word.zero(6n))) : {U32.cmp(Tag(a, f), Tag(b, g)) == W.seq(_, U32.cmp(Fl(f), Fl(g))) : Cmp}
  %Equal.sym(Cmp, U32.cmp(Fl(f), Fl(g)), W.seq(Word.cmp(26n, Word.zero(26n), Word.zero(26n)), Word.cmp(6n, f, g)), W.cmp.cat(6n, 26n, f, g, Word.zero(26n), Word.zero(26n))) : {U32.cmp(Tag(a, f), Tag(b, g)) == W.seq(Word.cmp(26n, a, b), _) : Cmp}
  W.cmp.cat(6n, 26n, f, g, a, b)

def cmp.of(+k: U32, +f: U32, +j: U32, +g: U32, hk: Few(k), hf: Six(f), +hj: Few(j), +hg: Six(g)) -> {U32.cmp(Em.Hi(k, f), Em.Hi(j, g)) == W.seq(U32.cmp(k, j), U32.cmp(f, g)) : Cmp}:
  both(k, f, x => y => {U32.cmp(Em.Hi(x, y), Em.Hi(j, g)) == W.seq(U32.cmp(x, j), U32.cmp(y, g)) : Cmp}, hk, hf, a => c =>
    both(j, g, x => y => {U32.cmp(Em.Hi(Kd(a), Fl(c)), Em.Hi(x, y)) == W.seq(U32.cmp(Kd(a), x), U32.cmp(Fl(c), y)) : Cmp}, hj, hg, b => d =>
      (%Equal.sym(U32, Em.Hi(Kd(a), Fl(c)), Tag(a, c), hi.tag(a, c)) : {U32.cmp(_, Em.Hi(Kd(b), Fl(d))) == W.seq(U32.cmp(Kd(a), Kd(b)), U32.cmp(Fl(c), Fl(d))) : Cmp};
       %Equal.sym(U32, Em.Hi(Kd(b), Fl(d)), Tag(b, d), hi.tag(b, d)) : {U32.cmp(Tag(a, c), _) == W.seq(U32.cmp(Kd(a), Kd(b)), U32.cmp(Fl(c), Fl(d))) : Cmp};
       cmp.tag(a, c, b, d)
       : {U32.cmp(Em.Hi(Kd(a), Fl(c)), Em.Hi(Kd(b), Fl(d))) == W.seq(U32.cmp(Kd(a), Kd(b)), U32.cmp(Fl(c), Fl(d))) : Cmp})))

def eq(+k: U32, +f: U32, +j: U32, +g: U32, hk: Few(k), hf: Six(f), hj: Few(j), hg: Six(g)) -> {U32.is_eq(Em.Hi(k, f), Em.Hi(j, g)) == Bool.and(U32.is_eq(k, j), U32.is_eq(f, g)) : Bool}:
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

# a high half is below 64 j when its kind is below j
def lt(+k: U32, +f: U32, +j: U32, hk: Few(k), hf: Six(f), hj: Few(j)) -> {U32.is_lt(Em.Hi(k, f), Em.Hi(j, 0)) == U32.is_lt(k, j) : Bool}:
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

def flags.ptr(d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {Fg.Bit(U32.shrn(Em.Wd.ptr.flags(d, m), 5n)) == True{} : Bool}:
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
      K.lt.zero({Fg.Bit(U32.shrn(Em.Wd.ptr.flags(d0, 16n+q), 5n)) == True{} : Bool}, q, h)

def flags.data(d: Bool, m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {Fg.Bit(U32.shrn(Em.Wd.ptr.flags(d, m), 4n)) == d : Bool}:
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
      K.lt.zero({Fg.Bit(U32.shrn(Em.Wd.ptr.flags(d0, 16n+q), 4n)) == d0 : Bool}, q, h)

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

# The mask without the bit of Data
# --------------------------------

def tag.clear(+a: Word(26n), +f: Word(6n)) -> {U32.and(Tag(a, f), 4294967279) == Tag(a, Word.and(6n, f, Sd.Word.low(6n, 26n, H.bits(47)))) : U32}:
  %Equal.sym(Word(32n), Word.and(32n, W.cat(6n, 26n, f, a), W.cat(6n, 26n, Sd.Word.low(6n, 26n, H.bits(47)), W.ones(26n))), W.cat(6n, 26n, Word.and(6n, f, Sd.Word.low(6n, 26n, H.bits(47))), Word.and(26n, a, W.ones(26n))), W.and.cat(6n, 26n, f, Sd.Word.low(6n, 26n, H.bits(47)), a, W.ones(26n))) :
    {U32{_} == Tag(a, Word.and(6n, f, Sd.Word.low(6n, 26n, H.bits(47)))) : U32}
  Equal.cong(Word(26n), U32, x => U32{W.cat(6n, 26n, Word.and(6n, f, Sd.Word.low(6n, 26n, H.bits(47))), x)}, Word.and(26n, a, W.ones(26n)), a, W.and.ones(26n, a))

def fl.six(f: Word(6n)) -> Six(Fl(f)):
  match f:
    case WCon{+f0, WCon{+f1, WCon{+f2, WCon{+f3, WCon{+f4, WCon{+f5, WNil{}}}}}}}:
      {==}

def fl.clear(+f: Word(6n)) -> {U32.and(Fl(f), 47) == Fl(Word.and(6n, f, Sd.Word.low(6n, 26n, H.bits(47)))) : U32}:
  %Equal.sym(Word(32n), Word.and(32n, W.cat(6n, 26n, f, Word.zero(26n)), W.cat(6n, 26n, Sd.Word.low(6n, 26n, H.bits(47)), Word.zero(26n))), W.cat(6n, 26n, Word.and(6n, f, Sd.Word.low(6n, 26n, H.bits(47))), Word.and(26n, Word.zero(26n), Word.zero(26n))), W.and.cat(6n, 26n, f, Sd.Word.low(6n, 26n, H.bits(47)), Word.zero(26n), Word.zero(26n))) :
    {U32{_} == Fl(Word.and(6n, f, Sd.Word.low(6n, 26n, H.bits(47)))) : U32}
  {==}

def and.six.of(+f: U32, p: Sigma<&2, &2, Word(6n), g => {f == Fl(g) : U32}>) -> Six(U32.and(f, 47)):
  (+g, e) = p
  %Equal.sym(U32, f, Fl(g), e) : Six(U32.and(_, 47))
  %Equal.sym(U32, U32.and(Fl(g), 47), Fl(Word.and(6n, g, Sd.Word.low(6n, 26n, H.bits(47)))), fl.clear(g)) : Six(_)
  fl.six(Word.and(6n, g, Sd.Word.low(6n, 26n, H.bits(47))))

def and.six(+f: U32, h: Six(f)) -> Six(U32.and(f, 47)):
  and.six.of(f, fl.of(f, h))

def clear(+k: U32, +f: U32, hk: Few(k), hf: Six(f)) -> {U32.and(Em.Hi(k, f), 4294967279) == Em.Hi(k, U32.and(f, 47)) : U32}:
  both(k, f, x => y => {U32.and(Em.Hi(x, y), 4294967279) == Em.Hi(x, U32.and(y, 47)) : U32}, hk, hf, a => g =>
    (%Equal.sym(U32, Em.Hi(Kd(a), Fl(g)), Tag(a, g), hi.tag(a, g)) : {U32.and(_, 4294967279) == Em.Hi(Kd(a), U32.and(Fl(g), 47)) : U32};
     %Equal.sym(U32, U32.and(Fl(g), 47), Fl(Word.and(6n, g, Sd.Word.low(6n, 26n, H.bits(47)))), fl.clear(g)) : {U32.and(Tag(a, g), 4294967279) == Em.Hi(Kd(a), _) : U32};
     %Equal.sym(U32, Em.Hi(Kd(a), Fl(Word.and(6n, g, Sd.Word.low(6n, 26n, H.bits(47))))), Tag(a, Word.and(6n, g, Sd.Word.low(6n, 26n, H.bits(47)))), hi.tag(a, Word.and(6n, g, Sd.Word.low(6n, 26n, H.bits(47))))) : {U32.and(Tag(a, g), 4294967279) == _ : U32};
     tag.clear(a, g)
     : {U32.and(Em.Hi(Kd(a), Fl(g)), 4294967279) == Em.Hi(Kd(a), U32.and(Fl(g), 47)) : U32}))

# Counts
# ------

# the flags of a cell of m words, less that of Data
def Count(m: Nat) -> U32:
  U32.or(Em.Flag.ptr(), U32.from_nat(m))

def count.six(m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> Six(Count(m)):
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
      K.lt.zero(Six(Count(16n+q)), q, h)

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
