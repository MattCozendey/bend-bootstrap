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
import ../../../../Shared/proofs/logic.bend as Lo
import ./terms.bend as Te
import ../../../Spirv/Link/proofs/terms.bend as Te2

# Bits
# ----

# a number below 2^n has n bits
def low.bits() -> Word(7n):
  Sd.Word.low(7n, 25n, H.bits(63))

def above(+n: Nat, +p: Nat, +a: Word(n), +b: Word(1n+p), h: K.Yes(Cmp.is_lt(Word.cmp(Nat.add(n, 1n+p), W.cat(n, 1n+p, a, b), W.cat(n, 1n+p, Word.zero(n), L.one(1n+p)))))) -> {b == Word.zero(1n+p) : Word(1n+p)}:
  L.lt.one(p, b, L.seq.lt.ge(Word.cmp(1n+p, b, L.one(1n+p)), Word.cmp(n, a, Word.zero(n)), U321.ge.zero(n, a),
    (%W.cmp.cat(n, 1n+p, a, Word.zero(n), b, L.one(1n+p)) : K.Yes(Cmp.is_lt(_)); h : K.Yes(Cmp.is_lt(W.seq(Word.cmp(1n+p, b, L.one(1n+p)), Word.cmp(n, a, Word.zero(n))))))))

# a kind of 25 bits; flags of 7 bits; and both
def Kd(a: Word(25n)) -> U32:
  U32{W.cat(25n, 7n, a, Word.zero(7n))}

def Fl(f: Word(7n)) -> U32:
  U32{W.cat.of2(f)}

def Tag(a: Word(25n), f: Word(7n)) -> U32:
  U32{W.cat(7n, 25n, f, a)}

def Few(k: U32) -> Data:
  K.Yes(U32.is_lt(k, 33554432))

def Seven(f: U32) -> Data:
  K.Yes(U32.is_lt(f, 128))

def kd.of(k: U32, h: Few(k)) -> Sigma<&2, &2, Word(25n), a => {k == Kd(a) : U32}>:
  match k:
    case U32{+w}:
      +a = Sd.Word.low(25n, 7n, w)
      +b = Sd.Word.high(25n, 7n, w)
      +e = {Equal.sym(Word(32n), W.cat(25n, 7n, a, b), w, W.cat.eta(25n, 7n, w)) : {w == W.cat(25n, 7n, a, b) : Word(32n)}}
      (a, (%above(25n, 6n, a, b, (%e : K.Yes(Cmp.is_lt(Word.cmp(32n, _, W.cat(25n, 7n, Word.zero(25n), L.one(7n))))); h : K.Yes(Cmp.is_lt(Word.cmp(32n, W.cat(25n, 7n, a, b), W.cat(25n, 7n, Word.zero(25n), L.one(7n))))))) :
          {k == U32{W.cat(25n, 7n, a, _)} : U32};
        (%e : {U32{w} == U32{_} : U32}; {==}) : {k == Kd(a) : U32}))

def fl.of(f: U32, h: Seven(f)) -> Sigma<&2, &2, Word(7n), a => {f == Fl(a) : U32}>:
  match f:
    case U32{+w}:
      +a = Sd.Word.low(7n, 25n, w)
      +b = Sd.Word.high(7n, 25n, w)
      +e = {Equal.sym(Word(32n), W.cat(7n, 25n, a, b), w, W.cat.eta(7n, 25n, w)) : {w == W.cat(7n, 25n, a, b) : Word(32n)}}
      (a, (%above(7n, 24n, a, b, (%e : K.Yes(Cmp.is_lt(Word.cmp(32n, _, W.cat(7n, 25n, Word.zero(7n), L.one(25n))))); h : K.Yes(Cmp.is_lt(Word.cmp(32n, W.cat(7n, 25n, a, b), W.cat(7n, 25n, Word.zero(7n), L.one(25n))))))) :
          {f == U32{W.cat(7n, 25n, a, _)} : U32};
        (%e : {U32{w} == U32{_} : U32}; {==}) : {f == Fl(a) : U32}))

def kd.shl(a: Word(25n)) -> {U32.shln(Kd(a), 7n) == Tag(a, Word.zero(7n)) : U32}:
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def tag.shr(a: Word(25n), f: Word(7n)) -> {U32.shrn(Tag(a, f), 7n) == Kd(a) : U32}:
  match a f:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}:
      {==}

# the kind and the flags are the bits of the high half
def hi.tag(+a: Word(25n), +f: Word(7n)) -> {Em.Hi(Kd(a), Fl(f)) == Tag(a, f) : U32}:
  %Equal.sym(U32, U32.shln(Kd(a), 7n), Tag(a, Word.zero(7n)), kd.shl(a)) : {U32.or(_, Fl(f)) == Tag(a, f) : U32}
  %Equal.sym(Word(32n), Word.or(32n, W.cat.of4(a), W.cat.of2(f)), W.cat(7n, 25n, Word.or(7n, Word.zero(7n), f), Te2.or.of4(a)), W.or.cat(7n, 25n, Word.zero(7n), f, a, Word.zero(25n))) :
    {U32{_} == Tag(a, f) : U32}
  %Equal.sym(Word(7n), Word.or(7n, Word.zero(7n), f), f, W.zero.or(7n, f)) : {U32{W.cat(7n, 25n, _, Te2.or.of4(a))} == Tag(a, f) : U32}
  %Equal.sym(Word(25n), Te2.or.of4(a), a, W.or.zero(25n, a)) : {U32{W.cat(7n, 25n, f, _)} == Tag(a, f) : U32}
  {==}

def kd.cut(a: Word(25n)) -> {Fx.Cut(Kd(a)) == Kd(a) : U32}:
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# the linker writes all of it as the low half of a word
def few.cut(+k: U32, h: Few(k)) -> {Fx.Cut(k) == k : U32}:
  {\{Tuple: +a => e => (%Equal.sym(U32, k, Kd(a), e) : {Fx.Cut(_) == _ : U32}; kd.cut(a)); \{}} : @p2: Sigma<&2, &2, Word(25n), a2 => {k == Kd(a2) : U32}> -> {Fx.Cut(k) == k : U32}}(kd.of(k, h))

def both(+k: U32, +f: U32, -G: U32 -> U32 -> Data, hk: Few(k), hf: Seven(f), h: @+a: Word(25n) -> @+g: Word(7n) -> G(Kd(a), Fl(g))) -> G(k, f):
  {\{Tuple: +a2 => ea => \{Tuple: +g2 => ef => (%Equal.sym(U32, k, Kd(a2), ea) : G(_, f); %Equal.sym(U32, f, Fl(g2), ef) : G(Kd(a2), _); h(a2, g2)); \{}}; \{}} : @p2: Sigma<&2, &2, Word(25n), a3 => {k == Kd(a3) : U32}> -> @q2: Sigma<&2, &2, Word(7n), g3 => {f == Fl(g3) : U32}> -> G(k, f)}(kd.of(k, hk), fl.of(f, hf))

# Parts
# -----

def kind(+k: U32, +f: U32, hk: Few(k), hf: Seven(f)) -> {U32.shrn(Em.Hi(k, f), 7n) == k : U32}:
  both(k, f, x => y => {U32.shrn(Em.Hi(x, y), 7n) == x : U32}, hk, hf, a => g =>
    (%Equal.sym(U32, Em.Hi(Kd(a), Fl(g)), Tag(a, g), hi.tag(a, g)) : {U32.shrn(_, 7n) == Kd(a) : U32}; tag.shr(a, g) : {U32.shrn(Em.Hi(Kd(a), Fl(g)), 7n) == Kd(a) : U32}))

# the bit 4 and the bit 5 are flags
def tag.data(a: Word(25n), f: Word(7n)) -> {U321.Bit(U32.shrn(Tag(a, f), 4n)) == U321.Bit(U32.shrn(Fl(f), 4n)) : Bool}:
  match a f:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}:
      {==}

def tag.ptr(a: Word(25n), f: Word(7n)) -> {U321.Bit(U32.shrn(Tag(a, f), 5n)) == U321.Bit(U32.shrn(Fl(f), 5n)) : Bool}:
  match a f:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}:
      {==}

def tag.unique(a: Word(25n), f: Word(7n)) -> {U321.Bit(U32.shrn(Tag(a, f), 6n)) == U321.Bit(U32.shrn(Fl(f), 6n)) : Bool}:
  match a f:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}:
      {==}

def mask(+k: U32, +f: U32, +m: U32, hk: Few(k), hf: Seven(f), hm: Seven(m)) -> {U32.and(Em.Hi(k, f), m) == U32.and(f, m) : U32}:
  -t1 = Word.zero(25n)
  {\{Tuple: +w => em => (%Equal.sym(U32, m, Fl(w), em) : {U32.and(Em.Hi(k, f), _) == U32.and(f, _) : U32}; both(k, f, x => y => {U32.and(Em.Hi(x, y), Fl(w)) == U32.and(y, Fl(w)) : U32}, hk, hf, +a => +g => (-t3 = U32.and(Fl(g), Fl(w)); (-t2 = W.cat(7n, 25n, Word.and(7n, g, w), Word.and(25n, a, t1)); (%Equal.sym(U32, Em.Hi(Kd(a), Fl(g)), Tag(a, g), hi.tag(a, g)) : {U32.and(_, Fl(w)) == t3 : U32}; (%Equal.sym(Word(32n), Word.and(32n, W.cat(7n, 25n, g, a), W.cat.of2(w)), t2, W.and.cat(7n, 25n, g, w, a, t1)) : {U32{_} == t3 : U32}; %Equal.sym(Word(32n), Word.and(32n, W.cat.of2(g), W.cat.of2(w)), W.cat(7n, 25n, Word.and(7n, g, w), Word.and(25n, t1, t1)), W.and.cat(7n, 25n, g, w, t1, t1)) : {U32{t2} == U32{_} : U32}; Equal.cong(Word(25n), U32, x2 => U32{W.cat(7n, 25n, Word.and(7n, g, w), x2)}, Word.and(25n, a, t1), t1, W.and.zero(25n, a))) : {U32.and(Em.Hi(Kd(a), Fl(g)), Fl(w)) == t3 : U32}))))); \{}} : @hm2: Sigma<&2, &2, Word(7n), g2 => {m == Fl(g2) : U32}> -> {U32.and(Em.Hi(k, f), m) == U32.and(f, m) : U32}}(fl.of(m, hm))

def tag.or(+a: Word(25n), +f: Word(7n), +g: Word(7n)) -> {U32.or(Tag(a, f), Fl(g)) == Tag(a, Word.or(7n, f, g)) : U32}:
  %Equal.sym(Word(32n), Word.or(32n, W.cat(7n, 25n, f, a), W.cat.of2(g)), W.cat(7n, 25n, Word.or(7n, f, g), Te2.or.of4(a)), W.or.cat(7n, 25n, f, g, a, Word.zero(25n))) : {U32{_} == Tag(a, Word.or(7n, f, g)) : U32}
  Equal.cong(Word(25n), U32, x => U32{W.cat(7n, 25n, Word.or(7n, f, g), x)}, Te2.or.of4(a), a, W.or.zero(25n, a))

def cmp.of(+k: U32, +f: U32, +j: U32, +g: U32, hk: Few(k), hf: Seven(f), +hj: Few(j), +hg: Seven(g)) -> {U32.cmp(Em.Hi(k, f), Em.Hi(j, g)) == W.seq(U32.cmp(k, j), U32.cmp(f, g)) : Cmp}:
  both(k, f, x => y => {U32.cmp(Em.Hi(x, y), Em.Hi(j, g)) == W.seq(U32.cmp(x, j), U32.cmp(y, g)) : Cmp}, hk, hf, +a => +c =>
    both(j, g, x => y => {U32.cmp(Em.Hi(Kd(a), Fl(c)), Em.Hi(x, y)) == W.seq(U32.cmp(Kd(a), x), U32.cmp(Fl(c), y)) : Cmp}, hj, hg, +b => +d =>
      (-t2 = U32.cmp(Fl(c), Fl(d)); (-t1 = W.seq(U32.cmp(Kd(a), Kd(b)), t2); (%Equal.sym(U32, Em.Hi(Kd(a), Fl(c)), Tag(a, c), hi.tag(a, c)) : {U32.cmp(_, Em.Hi(Kd(b), Fl(d))) == t1 : Cmp};
       %Equal.sym(U32, Em.Hi(Kd(b), Fl(d)), Tag(b, d), hi.tag(b, d)) : {U32.cmp(Tag(a, c), _) == t1 : Cmp};
       (%Equal.sym(Cmp, U32.cmp(Kd(a), Kd(b)), W.seq(Word.cmp(7n, Word.zero(7n), Word.zero(7n)), Word.cmp(25n, a, b)), W.cmp.cat(25n, 7n, a, b, Word.zero(7n), Word.zero(7n))) : {U32.cmp(Tag(a, c), Tag(b, d)) == W.seq(_, t2) : Cmp}; %Equal.sym(Cmp, t2, W.seq(Word.cmp(25n, Word.zero(25n), Word.zero(25n)), Word.cmp(7n, c, d)), W.cmp.cat(7n, 25n, c, d, Word.zero(25n), Word.zero(25n))) : {U32.cmp(Tag(a, c), Tag(b, d)) == W.seq(Word.cmp(25n, a, b), _) : Cmp}; W.cmp.cat(7n, 25n, c, d, a, b))
       : {U32.cmp(Em.Hi(Kd(a), Fl(c)), Em.Hi(Kd(b), Fl(d))) == t1 : Cmp})))))

def eq(+k: U32, +f: U32, +j: U32, +g: U32, hk: Few(k), hf: Seven(f), hj: Few(j), hg: Seven(g)) -> {U32.is_eq(Em.Hi(k, f), Em.Hi(j, g)) == Te.and.of2(k, j, f, g) : Bool}:
  %Equal.sym(Cmp, U32.cmp(Em.Hi(k, f), Em.Hi(j, g)), W.seq(U32.cmp(k, j), U32.cmp(f, g)), cmp.of(k, f, j, g, hk, hf, hj, hg)) : {Cmp.is_eq(_) == Te.and.of2(k, j, f, g) : Bool}
  H.seq.eq(U32.cmp(k, j), U32.cmp(f, g))

def ge.lt(c: Cmp, h: K.Yes(Cmp.is_ge(c))) -> K.No(Cmp.is_lt(c)):
  match c:
    case LT{}:
      K.ff(K.No(Cmp.is_lt(c)), h)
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

# the flags f, with the bit of one owner when u
def Owned(u: Bool, f: U32) -> U32:
  match u:
    case False{}:
      f
    case True{}:
      U32.or(64, f)

def Owned.flags(u: Bool, d: Bool, m: Nat) -> U32:
  Owned(u, Em.Wd.ptr.flags(d, m))


def owned.seven(u: Bool, d: Bool, m: Nat, h: K.Yes(Nat.is_lt(m, 16n))) -> Seven(Owned.flags(u, d, m)):
  match u d m:
    case True{} True{} 0n:
      {==}
    case _ True{} 1n:
      {==}
    case _ True{} 2n:
      {==}
    case _ True{} 3n:
      {==}
    case _ True{} 4n:
      {==}
    case _ True{} 5n:
      {==}
    case _ True{} 6n:
      {==}
    case _ True{} 7n:
      {==}
    case _ True{} 8n:
      {==}
    case _ True{} 9n:
      {==}
    case _ True{} 10n:
      {==}
    case _ True{} 11n:
      {==}
    case _ True{} 12n:
      {==}
    case _ True{} 13n:
      {==}
    case _ True{} 14n:
      {==}
    case _ True{} 15n:
      {==}
    case _ False{} 0n:
      {==}
    case _ False{} 1n:
      {==}
    case _ False{} 2n:
      {==}
    case _ False{} 3n:
      {==}
    case _ False{} 4n:
      {==}
    case _ False{} 5n:
      {==}
    case _ False{} 6n:
      {==}
    case _ False{} 7n:
      {==}
    case _ False{} 8n:
      {==}
    case _ False{} 9n:
      {==}
    case _ False{} 10n:
      {==}
    case _ False{} 11n:
      {==}
    case _ False{} 12n:
      {==}
    case _ False{} 13n:
      {==}
    case _ False{} 14n:
      {==}
    case _ False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero(Seven(Owned(u0, Em.Wd.ptr.flags(d0, 16n+q))), q, h)

def owned.data(u: Bool, d: Bool, m: Nat, h: K.Yes(Nat.is_lt(m, 16n))) -> {U321.Bit(U32.shrn(Owned.flags(u, d, m), 4n)) == d : Bool}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case _ True{} 1n:
      {==}
    case _ True{} 2n:
      {==}
    case _ True{} 3n:
      {==}
    case _ True{} 4n:
      {==}
    case _ True{} 5n:
      {==}
    case _ True{} 6n:
      {==}
    case _ True{} 7n:
      {==}
    case _ True{} 8n:
      {==}
    case _ True{} 9n:
      {==}
    case _ True{} 10n:
      {==}
    case _ True{} 11n:
      {==}
    case _ True{} 12n:
      {==}
    case _ True{} 13n:
      {==}
    case _ True{} 14n:
      {==}
    case _ True{} 15n:
      {==}
    case _ False{} 0n:
      {==}
    case _ False{} 1n:
      {==}
    case _ False{} 2n:
      {==}
    case _ False{} 3n:
      {==}
    case _ False{} 4n:
      {==}
    case _ False{} 5n:
      {==}
    case _ False{} 6n:
      {==}
    case _ False{} 7n:
      {==}
    case _ False{} 8n:
      {==}
    case _ False{} 9n:
      {==}
    case _ False{} 10n:
      {==}
    case _ False{} 11n:
      {==}
    case _ False{} 12n:
      {==}
    case _ False{} 13n:
      {==}
    case _ False{} 14n:
      {==}
    case _ False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U321.Bit(U32.shrn(Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 4n)) == d0 : Bool}, q, h)

def owned.ptr(u: Bool, d: Bool, m: Nat, h: K.Yes(Nat.is_lt(m, 16n))) -> K.Yes(U321.Bit(U32.shrn(Owned.flags(u, d, m), 5n))):
  match u d m:
    case True{} True{} 0n:
      {==}
    case _ True{} 1n:
      {==}
    case _ True{} 2n:
      {==}
    case _ True{} 3n:
      {==}
    case _ True{} 4n:
      {==}
    case _ True{} 5n:
      {==}
    case _ True{} 6n:
      {==}
    case _ True{} 7n:
      {==}
    case _ True{} 8n:
      {==}
    case _ True{} 9n:
      {==}
    case _ True{} 10n:
      {==}
    case _ True{} 11n:
      {==}
    case _ True{} 12n:
      {==}
    case _ True{} 13n:
      {==}
    case _ True{} 14n:
      {==}
    case _ True{} 15n:
      {==}
    case _ False{} 0n:
      {==}
    case _ False{} 1n:
      {==}
    case _ False{} 2n:
      {==}
    case _ False{} 3n:
      {==}
    case _ False{} 4n:
      {==}
    case _ False{} 5n:
      {==}
    case _ False{} 6n:
      {==}
    case _ False{} 7n:
      {==}
    case _ False{} 8n:
      {==}
    case _ False{} 9n:
      {==}
    case _ False{} 10n:
      {==}
    case _ False{} 11n:
      {==}
    case _ False{} 12n:
      {==}
    case _ False{} 13n:
      {==}
    case _ False{} 14n:
      {==}
    case _ False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero(K.Yes(U321.Bit(U32.shrn(Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 5n))), q, h)

def owned.count(u: Bool, d: Bool, m: Nat, h: K.Yes(Nat.is_lt(m, 16n))) -> {U32.and(Owned.flags(u, d, m), 47) == U32.or(Em.Flag.ptr(), U32.from_nat(m)) : U32}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case _ True{} 1n:
      {==}
    case _ True{} 2n:
      {==}
    case _ True{} 3n:
      {==}
    case _ True{} 4n:
      {==}
    case _ True{} 5n:
      {==}
    case _ True{} 6n:
      {==}
    case _ True{} 7n:
      {==}
    case _ True{} 8n:
      {==}
    case _ True{} 9n:
      {==}
    case _ True{} 10n:
      {==}
    case _ True{} 11n:
      {==}
    case _ True{} 12n:
      {==}
    case _ True{} 13n:
      {==}
    case _ True{} 14n:
      {==}
    case _ True{} 15n:
      {==}
    case _ False{} 0n:
      {==}
    case _ False{} 1n:
      {==}
    case _ False{} 2n:
      {==}
    case _ False{} 3n:
      {==}
    case _ False{} 4n:
      {==}
    case _ False{} 5n:
      {==}
    case _ False{} 6n:
      {==}
    case _ False{} 7n:
      {==}
    case _ False{} 8n:
      {==}
    case _ False{} 9n:
      {==}
    case _ False{} 10n:
      {==}
    case _ False{} 11n:
      {==}
    case _ False{} 12n:
      {==}
    case _ False{} 13n:
      {==}
    case _ False{} 14n:
      {==}
    case _ False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U32.and(Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 47) == U32.or(Em.Flag.ptr(), U32.from_nat(16n+q)) : U32}, q, h)

def owned.words(u: Bool, d: Bool, m: Nat, h: K.Yes(Nat.is_lt(m, 16n))) -> {U32.and(Owned.flags(u, d, m), 15) == U32.from_nat(m) : U32}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case _ True{} 1n:
      {==}
    case _ True{} 2n:
      {==}
    case _ True{} 3n:
      {==}
    case _ True{} 4n:
      {==}
    case _ True{} 5n:
      {==}
    case _ True{} 6n:
      {==}
    case _ True{} 7n:
      {==}
    case _ True{} 8n:
      {==}
    case _ True{} 9n:
      {==}
    case _ True{} 10n:
      {==}
    case _ True{} 11n:
      {==}
    case _ True{} 12n:
      {==}
    case _ True{} 13n:
      {==}
    case _ True{} 14n:
      {==}
    case _ True{} 15n:
      {==}
    case _ False{} 0n:
      {==}
    case _ False{} 1n:
      {==}
    case _ False{} 2n:
      {==}
    case _ False{} 3n:
      {==}
    case _ False{} 4n:
      {==}
    case _ False{} 5n:
      {==}
    case _ False{} 6n:
      {==}
    case _ False{} 7n:
      {==}
    case _ False{} 8n:
      {==}
    case _ False{} 9n:
      {==}
    case _ False{} 10n:
      {==}
    case _ False{} 11n:
      {==}
    case _ False{} 12n:
      {==}
    case _ False{} 13n:
      {==}
    case _ False{} 14n:
      {==}
    case _ False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U32.and(Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 15) == U32.from_nat(16n+q) : U32}, q, h)

def owned.no_cell(u: Bool, d: Bool, m: Nat, h: K.Yes(Nat.is_lt(m, 16n))) -> K.No(U32.is_eq(U32.and(Owned.flags(u, d, m), 63), 16)):
  match u d m:
    case True{} True{} 0n:
      {==}
    case _ True{} 1n:
      {==}
    case _ True{} 2n:
      {==}
    case _ True{} 3n:
      {==}
    case _ True{} 4n:
      {==}
    case _ True{} 5n:
      {==}
    case _ True{} 6n:
      {==}
    case _ True{} 7n:
      {==}
    case _ True{} 8n:
      {==}
    case _ True{} 9n:
      {==}
    case _ True{} 10n:
      {==}
    case _ True{} 11n:
      {==}
    case _ True{} 12n:
      {==}
    case _ True{} 13n:
      {==}
    case _ True{} 14n:
      {==}
    case _ True{} 15n:
      {==}
    case _ False{} 0n:
      {==}
    case _ False{} 1n:
      {==}
    case _ False{} 2n:
      {==}
    case _ False{} 3n:
      {==}
    case _ False{} 4n:
      {==}
    case _ False{} 5n:
      {==}
    case _ False{} 6n:
      {==}
    case _ False{} 7n:
      {==}
    case _ False{} 8n:
      {==}
    case _ False{} 9n:
      {==}
    case _ False{} 10n:
      {==}
    case _ False{} 11n:
      {==}
    case _ False{} 12n:
      {==}
    case _ False{} 13n:
      {==}
    case _ False{} 14n:
      {==}
    case _ False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero(K.No(U32.is_eq(U32.and(Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 63), 16)), q, h)

def owned.more(u: Bool, d: Bool, m: Nat, h: K.Yes(Nat.is_lt(m, 16n))) -> {U32.or(Owned.flags(u, d, m), 16) == Owned(u, Em.Wd.ptr.flags(True{}, m)) : U32}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case _ True{} 1n:
      {==}
    case _ True{} 2n:
      {==}
    case _ True{} 3n:
      {==}
    case _ True{} 4n:
      {==}
    case _ True{} 5n:
      {==}
    case _ True{} 6n:
      {==}
    case _ True{} 7n:
      {==}
    case _ True{} 8n:
      {==}
    case _ True{} 9n:
      {==}
    case _ True{} 10n:
      {==}
    case _ True{} 11n:
      {==}
    case _ True{} 12n:
      {==}
    case _ True{} 13n:
      {==}
    case _ True{} 14n:
      {==}
    case _ True{} 15n:
      {==}
    case _ False{} 0n:
      {==}
    case _ False{} 1n:
      {==}
    case _ False{} 2n:
      {==}
    case _ False{} 3n:
      {==}
    case _ False{} 4n:
      {==}
    case _ False{} 5n:
      {==}
    case _ False{} 6n:
      {==}
    case _ False{} 7n:
      {==}
    case _ False{} 8n:
      {==}
    case _ False{} 9n:
      {==}
    case _ False{} 10n:
      {==}
    case _ False{} 11n:
      {==}
    case _ False{} 12n:
      {==}
    case _ False{} 13n:
      {==}
    case _ False{} 14n:
      {==}
    case _ False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U32.or(Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 16) == Owned(u0, Em.Wd.ptr.flags(True{}, 16n+q)) : U32}, q, h)

def owned.unique(u: Bool, d: Bool, m: Nat, h: K.Yes(Nat.is_lt(m, 16n))) -> {U321.Bit(U32.shrn(Owned.flags(u, d, m), 6n)) == u : Bool}:
  match u d m:
    case True{} True{} 0n:
      {==}
    case _ True{} 1n:
      {==}
    case _ True{} 2n:
      {==}
    case _ True{} 3n:
      {==}
    case _ True{} 4n:
      {==}
    case _ True{} 5n:
      {==}
    case _ True{} 6n:
      {==}
    case _ True{} 7n:
      {==}
    case _ True{} 8n:
      {==}
    case _ True{} 9n:
      {==}
    case _ True{} 10n:
      {==}
    case _ True{} 11n:
      {==}
    case _ True{} 12n:
      {==}
    case _ True{} 13n:
      {==}
    case _ True{} 14n:
      {==}
    case _ True{} 15n:
      {==}
    case _ False{} 0n:
      {==}
    case _ False{} 1n:
      {==}
    case _ False{} 2n:
      {==}
    case _ False{} 3n:
      {==}
    case _ False{} 4n:
      {==}
    case _ False{} 5n:
      {==}
    case _ False{} 6n:
      {==}
    case _ False{} 7n:
      {==}
    case _ False{} 8n:
      {==}
    case _ False{} 9n:
      {==}
    case _ False{} 10n:
      {==}
    case _ False{} 11n:
      {==}
    case _ False{} 12n:
      {==}
    case _ False{} 13n:
      {==}
    case _ False{} 14n:
      {==}
    case _ False{} 15n:
      {==}
    case False{} True{} 0n:
      {==}
    case +u0 +d0 16n++q:
      K.lt.zero({U321.Bit(U32.shrn(Owned(u0, Em.Wd.ptr.flags(d0, 16n+q)), 6n)) == u0 : Bool}, q, h)

def fl.seven(f: Word(7n)) -> Seven(Fl(f)):
  match f:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}:
      {==}

def fl.clear(+f: Word(7n)) -> {U32.and(Fl(f), 47) == Fl(H.and.bits(f)) : U32}:
  -t1 = Word.zero(25n)
  %Equal.sym(Word(32n), Word.and(32n, W.cat.of2(f), W.cat(7n, 25n, Sd.Word.low(7n, 25n, H.bits(47)), t1)), W.cat(7n, 25n, H.and.bits(f), Word.and(25n, t1, t1)), W.and.cat(7n, 25n, f, Sd.Word.low(7n, 25n, H.bits(47)), t1, t1)) :
    {U32{_} == Fl(H.and.bits(f)) : U32}
  {==}

def no_u(+k: U32, +f: U32, hk: Few(k), hf: Seven(f)) -> {U32.and(Em.Hi(k, f), 4294967231) == Em.Hi(k, U32.and(f, 63)) : U32}:
  -t2 = Word.zero(25n)
  both(k, f, x => y => {U32.and(Em.Hi(x, y), 4294967231) == Em.Hi(x, U32.and(y, 63)) : U32}, hk, hf, +a => +g =>
    (-t1 = Fl(Word.and(7n, g, low.bits())); (%Equal.sym(U32, Em.Hi(Kd(a), Fl(g)), Tag(a, g), hi.tag(a, g)) : {U32.and(_, 4294967231) == Em.Hi(Kd(a), U32.and(Fl(g), 63)) : U32};
     %Equal.sym(U32, U32.and(Fl(g), 63), t1, (%Equal.sym(Word(32n), Word.and(32n, W.cat.of2(g), W.cat(7n, 25n, low.bits(), t2)), W.cat(7n, 25n, Word.and(7n, g, low.bits()), Word.and(25n, t2, t2)), W.and.cat(7n, 25n, g, low.bits(), t2, t2)) : {U32{_} == t1 : U32}; {==})) : {U32.and(Tag(a, g), 4294967231) == Em.Hi(Kd(a), _) : U32};
     %Equal.sym(U32, Em.Hi(Kd(a), t1), Tag(a, Word.and(7n, g, low.bits())), hi.tag(a, Word.and(7n, g, low.bits()))) : {U32.and(Tag(a, g), 4294967231) == _ : U32};
     (%Equal.sym(Word(32n), Word.and(32n, W.cat(7n, 25n, g, a), W.cat(7n, 25n, low.bits(), W.ones(25n))), W.cat(7n, 25n, Word.and(7n, g, low.bits()), Word.and(25n, a, W.ones(25n))), W.and.cat(7n, 25n, g, low.bits(), a, W.ones(25n))) : {U32{_} == Tag(a, Word.and(7n, g, low.bits())) : U32}; Equal.cong(Word(25n), U32, x2 => U32{W.cat(7n, 25n, Word.and(7n, g, low.bits()), x2)}, Word.and(25n, a, W.ones(25n)), a, W.and.ones(25n, a)))
     : {U32.and(Em.Hi(Kd(a), Fl(g)), 4294967231) == Em.Hi(Kd(a), U32.and(Fl(g), 63)) : U32})))

# Counts
# ------

# the flags of a cell of m words, less that of Data
def Count(m: Nat) -> U32:
  U32.or(Em.Flag.ptr(), U32.from_nat(m))

def count.six(m: Nat, h: K.Yes(Nat.is_lt(m, 16n))) -> Seven(Count(m)):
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

def count.some(m: Nat, h: K.Yes(Nat.is_lt(m, 16n))) -> K.No(U32.is_eq(0, Count(m))):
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
      K.lt.zero(K.No(U32.is_eq(0, Count(16n+q))), q, h)

def count.sum(m: Nat, h: K.Yes(Nat.is_lt(m, 16n))) -> {Count(m) == U.U(32n+m) : U32}:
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

def count.eq(+m: Nat, +n: Nat, +h: K.Yes(Nat.is_lt(m, 16n)), +g: K.Yes(Nat.is_lt(n, 16n))) -> {U32.is_eq(Count(m), Count(n)) == Nat.is_eq(m, n) : Bool}:
  %Equal.sym(U32, Count(m), U.U(32n+m), count.sum(m, h)) : {U32.is_eq(_, Count(n)) == Nat.is_eq(m, n) : Bool}
  %Equal.sym(U32, Count(n), U.U(32n+n), count.sum(n, g)) : {U32.is_eq(U.U(32n+m), _) == Nat.is_eq(m, n) : Bool}
  %Equal.sym(Cmp, U32.cmp(U.U(32n+m), U.U(32n+n)), Nat.cmp(32n+m, 32n+n), U.cmp(32n+m, 32n+n, N.fits.le(32n, 32n+m, 48n, K.lt.weak(m, 16n, h), {==}), N.fits.le(32n, 32n+n, 48n, K.lt.weak(n, 16n, g), {==}))) : {Cmp.is_eq(_) == Nat.is_eq(m, n) : Bool}
  {==}
