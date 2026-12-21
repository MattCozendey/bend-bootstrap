import Base
import ../../Shared/shared.bend as Sd
import ../shared/shared/syntax.bend as Sx
import ../shared/decode.bend as Dc
import ../shared/valid.bend as Vd
import ./facts.bend as F

# Numbers of the validators
# =========================
#
# Facts about U32, Nat and Word that the proof of valid_sim.bend uses: a U32
# index below a list's length finds an item, and a 64-bit number that fits 32
# bits compares as its 32 bits.

# Order of Nat
# ------------

# the truth of b as a type
def T(b: Bool) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

# a <= b, as a type
def Le(a: Nat, b: Nat) -> Data:
  T(Nat.is_le(a, b))

def le_zero(b: Nat) -> Le(0n, b):
  match b:
    case 0n:
      Unit{}
    case 1n+q:
      Unit{}

def le_refl(a: Nat) -> Le(a, a):
  match a:
    case 0n:
      Unit{}
    case 1n+p:
      le_refl(p)

def le_succ(a: Nat, b: Nat, h: Le(a, b)) -> Le(a, 1n+b):
  match a:
    case 0n:
      Unit{}
    case 1n+p:
      match b:
        case 0n:
          Empty.absurd(Le(1n+p, 1n), h)
        case 1n+q:
          le_succ(p, q, h)

def weaken(a: Nat, b: Nat, h: Le(1n+a, b)) -> Le(a, b):
  match a:
    case 0n:
      le_zero(b)
    case 1n+p:
      match b:
        case 0n:
          Empty.absurd(Le(1n+p, 0n), h)
        case 1n+q:
          weaken(p, q, h)

def le_trans(+a: Nat, +b: Nat, +c: Nat, h1: Le(a, b), h2: Le(b, c)) -> Le(a, c):
  match a:
    case 0n:
      le_zero(c)
    case 1n+p:
      match b:
        case 0n:
          Empty.absurd(Le(1n+p, c), h1)
        case 1n+q:
          match c:
            case 0n:
              Empty.absurd(Le(1n+p, 0n), h2)
            case 1n+r:
              le_trans(p, q, r, h1, h2)

def double_mono(+a: Nat, +b: Nat, h: Le(a, b)) -> Le(Nat.double(a), Nat.double(b)):
  match a:
    case 0n:
      le_zero(Nat.double(b))
    case 1n+p:
      match b:
        case 0n:
          Empty.absurd(Le(Nat.double(1n+p), 0n), h)
        case 1n+q:
          double_mono(p, q, h)

# Comparison of words
# -------------------

# what a comparison says of the numbers it compares
def Rel(c: Cmp, x: Nat, y: Nat) -> Type:
  match c:
    case LT{}:
      Le(1n+x, y)
    case EQ{}:
      {x == y : Nat}
    case GT{}:
      Le(1n+y, x)

def lt_dd(+x: Nat, +y: Nat, h: Le(1n+x, y)) -> Le(1n+Nat.double(x), Nat.double(y)):
  weaken(1n+Nat.double(x), Nat.double(y), double_mono(1n+x, y, h))

def eq_dd(-x: Nat, -y: Nat, h: {x == y : Nat}) -> {Nat.double(x) == Nat.double(y) : Nat}:
  %h : {Nat.double(x) == Nat.double(_) : Nat}
  {==}

def eq_dd1(-x: Nat, -y: Nat, h: {x == y : Nat}) -> {1n+Nat.double(x) == 1n+Nat.double(y) : Nat}:
  %h : {1n+Nat.double(x) == 1n+Nat.double(_) : Nat}
  {==}

def eq_le1(+x: Nat, -y: Nat, h: {x == y : Nat}) -> Le(1n+Nat.double(x), 1n+Nat.double(y)):
  %h : Le(1n+Nat.double(x), 1n+Nat.double(_))
  le_refl(1n+Nat.double(x))

def rel.ff(c: Cmp, +x: Nat, +y: Nat, h: Rel(c, x, y)) -> Rel(Word.cmp.fin(False{}, False{}, c), Nat.double(x), Nat.double(y)):
  match c:
    case LT{}:
      lt_dd(x, y, h)
    case EQ{}:
      eq_dd(x, y, h)
    case GT{}:
      lt_dd(y, x, h)

def rel.ft(c: Cmp, +x: Nat, +y: Nat, h: Rel(c, x, y)) -> Rel(Word.cmp.fin(False{}, True{}, c), Nat.double(x), 1n+Nat.double(y)):
  match c:
    case LT{}:
      double_mono(x, y, weaken(x, y, h))
    case EQ{}:
      eq_le1(x, y, h)
    case GT{}:
      double_mono(1n+y, x, h)

def rel.tf(c: Cmp, +x: Nat, +y: Nat, h: Rel(c, x, y)) -> Rel(Word.cmp.fin(True{}, False{}, c), 1n+Nat.double(x), Nat.double(y)):
  match c:
    case LT{}:
      double_mono(1n+x, y, h)
    case EQ{}:
      eq_le1(y, x, Equal.sym(Nat, x, y, h))
    case GT{}:
      double_mono(y, x, weaken(y, x, h))

def rel.tt(c: Cmp, +x: Nat, +y: Nat, h: Rel(c, x, y)) -> Rel(Word.cmp.fin(True{}, True{}, c), 1n+Nat.double(x), 1n+Nat.double(y)):
  match c:
    case LT{}:
      lt_dd(x, y, h)
    case EQ{}:
      eq_dd1(x, y, h)
    case GT{}:
      lt_dd(y, x, h)

# a comparison of words says how their numbers compare
def Word.rel(+n: Nat, a: Word(n), b: Word(n)) -> Rel(Word.cmp(n, a, b), Word.to_nat(n, a), Word.to_nat(n, b)):
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{False{}, +at} WCon{False{}, +bt}:
          rel.ff(Word.cmp(p, at, bt), Word.to_nat(p, at), Word.to_nat(p, bt), Word.rel(p, at, bt))
        case WCon{False{}, +at} WCon{True{}, +bt}:
          rel.ft(Word.cmp(p, at, bt), Word.to_nat(p, at), Word.to_nat(p, bt), Word.rel(p, at, bt))
        case WCon{True{}, +at} WCon{False{}, +bt}:
          rel.tf(Word.cmp(p, at, bt), Word.to_nat(p, at), Word.to_nat(p, bt), Word.rel(p, at, bt))
        case WCon{True{}, +at} WCon{True{}, +bt}:
          rel.tt(Word.cmp(p, at, bt), Word.to_nat(p, at), Word.to_nat(p, bt), Word.rel(p, at, bt))

def U32.rel(a: U32, b: U32) -> Rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b)):
  match a b:
    case U32{x} U32{y}:
      Word.rel(32n, x, y)

def rel_lt(c: Cmp, +x: Nat, +y: Nat, h: Rel(c, x, y), e: {Cmp.is_lt(c) == True{} : Bool}) -> Le(1n+x, y):
  match c:
    case LT{}:
      h
    case EQ{}:
      F.ft(Le(1n+x, y), e)
    case GT{}:
      F.ft(Le(1n+x, y), e)

def rel_nz(c: Cmp, +x: Nat, h: Rel(c, x, 0n), e: {Cmp.is_eq(c) == False{} : Bool}) -> Le(1n, x):
  match c:
    case LT{}:
      Empty.absurd(Le(1n, x), h)
    case EQ{}:
      F.tf(Le(1n, x), e)
    case GT{}:
      h

# the increment adds at most 1
def Word.inc_le(+n: Nat, w: Word(n)) -> Le(Word.to_nat(n, Word.inc(n, w)), 1n+Word.to_nat(n, w)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          le_refl(1n+Nat.double(Word.to_nat(p, t)))
        case WCon{True{}, +t}:
          double_mono(Word.to_nat(p, Word.inc(p, t)), 1n+Word.to_nat(p, t), Word.inc_le(p, t))

def U32.inc_le(a: U32) -> Le(U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a)):
  match a:
    case U32{w}:
      Word.inc_le(32n, w)

# the U32 of n is at most n
def from_nat_le(+n: Nat) -> Le(U32.to_nat(U32.from_nat(n)), n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      +k = U32.from_nat(p)
      le_trans(U32.to_nat(U32.inc(k)), 1n+U32.to_nat(k), 1n+p, U32.inc_le(k), from_nat_le(p))

# i < from_nat(n) gives i + 1 <= n
def lt_from_nat(+i: U32, +n: Nat, e: {U32.is_lt(i, U32.from_nat(n)) == True{} : Bool}) -> Le(1n+U32.to_nat(i), n):
  +k = U32.from_nat(n)
  le_trans(1n+U32.to_nat(i), U32.to_nat(k), n, rel_lt(U32.cmp(i, k), U32.to_nat(i), U32.to_nat(k), U32.rel(i, k), e),
    from_nat_le(n))

# Decrement
# ---------

# w plus the word of all ones, plus 1, is w
def sub0(n: Nat, w: Word(n)) -> {Word.adc(n, w, Word.zero(n), True{}, True{}) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          %sub0(p, t) : {WCon{False{}, Word.adc(p, t, Word.zero(p), True{}, True{})} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, t}:
          %sub0(p, t) : {WCon{True{}, Word.adc(p, t, Word.zero(p), True{}, True{})} == WCon{True{}, _} : Word(1n+p)}
          {==}

def dec.lo(x: Nat, h: Le(1n, Nat.double(x))) -> Le(1n, x):
  match x:
    case 0n:
      Empty.absurd(Le(1n, 0n), h)
    case 1n+p:
      le_zero(p)

# w minus 1 is one less than w, when w is not 0
def dec(+n: Nat, w: Word(n), h: Le(1n, Word.to_nat(n, w))) -> {1n+Word.to_nat(n, Word.adc(n, w, Word.zero(n), True{}, False{})) == Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          Empty.absurd({1n+Word.to_nat(0n, Word.adc(0n, WNil{}, Word.zero(0n), True{}, False{})) == Word.to_nat(0n, WNil{}) : Nat}, h)
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          +d = Word.adc(p, t, Word.zero(p), True{}, False{})
          %dec(p, t, dec.lo(Word.to_nat(p, t), h)) : {2n+Nat.double(Word.to_nat(p, d)) == Nat.double(_) : Nat}
          {==}
        case WCon{True{}, +t}:
          %sub0(p, t) : {1n+Nat.double(Word.to_nat(p, Word.adc(p, t, Word.zero(p), True{}, True{}))) == 1n+Nat.double(Word.to_nat(p, _)) : Nat}
          {==}

def u32_sub1(w: Word(32n)) -> {U32.sub(U32{w}, 1) == U32{Word.adc(32n, w, Word.zero(32n), True{}, False{})} : U32}:
  match w:
    case WCon{False{}, t}:
      {==}
    case WCon{True{}, t}:
      {==}

# a U32 that is not 0 is at least 1
def nz(+i: U32, e: {U32.is_zero(i) == False{} : Bool}) -> Le(1n, U32.to_nat(i)):
  rel_nz(U32.cmp(i, 0), U32.to_nat(i), U32.rel(i, 0), e)

# i - 1 is one less than i, when i is not 0
def dec_u32(+i: U32, e: {U32.is_zero(i) == False{} : Bool}) -> {1n+U32.to_nat(U32.sub(i, 1)) == U32.to_nat(i) : Nat}:
  match i:
    case U32{+w}:
      +d = Word.adc(32n, w, Word.zero(32n), True{}, False{})
      %Equal.sym(U32, U32.sub(U32{w}, 1), U32{d}, u32_sub1(w)) : {1n+U32.to_nat(_) == U32.to_nat(U32{w}) : Nat}
      dec(32n, w, nz(U32{w}, e))

# Lists by index
# --------------

def at.if.some(
  -A: Data, b: Bool, +i: U32, x: A, +rest: List<&2, A>, e: {U32.is_zero(i) == b : Bool},
  h: Le(1n+U32.to_nat(i), 1n+List.length(&2, A, rest)),
  ih: @j:U32 -> Le(1n+U32.to_nat(j), List.length(&2, A, rest)) -> {Maybe.is_some(&2, A, Vd.Wasm.at(A, rest, j)) == True{} : Bool}
) -> {Maybe.is_some(&2, A, Vd.Wasm.at.if(A, b, x, u => Vd.Wasm.at(A, rest, U32.sub(i, 1)))) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      +j = U32.sub(i, 1)
      +n = List.length(&2, A, rest)
      ih(j, {(%Equal.sym(Nat, 1n+U32.to_nat(j), U32.to_nat(i), dec_u32(i, e)) : Le(_, n); h) : Le(1n+U32.to_nat(j), n)})

# an index below the length finds an item
def at_some(-A: Data, xs: List<&2, A>, +i: U32, h: Le(1n+U32.to_nat(i), List.length(&2, A, xs))) ->
  {Maybe.is_some(&2, A, Vd.Wasm.at(A, xs, i)) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({Maybe.is_some(&2, A, Vd.Wasm.at(A, Nil{}, i)) == True{} : Bool}, h)
    case Con{x, +rest}:
      at.if.some(A, U32.is_zero(i), i, x, rest, {==}, h, j => hj => at_some(A, rest, j, hj))

def at.if.rep(
  -A: Data, b: Bool, +i: U32, +x: A, -m: Nat, e: {U32.is_zero(i) == b : Bool},
  h: Le(1n+U32.to_nat(i), 1n+m),
  ih: @j:U32 -> Le(1n+U32.to_nat(j), m) -> {Vd.Wasm.at(A, List.replicate(A, m, x), j) == Some{x} : Maybe<&2, A>}
) -> {Vd.Wasm.at.if(A, b, x, u => Vd.Wasm.at(A, List.replicate(A, m, x), U32.sub(i, 1))) == Some{x} : Maybe<&2, A>}:
  match b:
    case True{}:
      {==}
    case False{}:
      +j = U32.sub(i, 1)
      ih(j, {(%Equal.sym(Nat, 1n+U32.to_nat(j), U32.to_nat(i), dec_u32(i, e)) : Le(_, m); h) : Le(1n+U32.to_nat(j), m)})

# an index below m finds x in m copies of x
def at_rep(-A: Data, m: Nat, +x: A, +i: U32, h: Le(1n+U32.to_nat(i), m)) ->
  {Vd.Wasm.at(A, List.replicate(A, m, x), i) == Some{x} : Maybe<&2, A>}:
  match m:
    case 0n:
      Empty.absurd({Vd.Wasm.at(A, List.replicate(A, 0n, x), i) == Some{x} : Maybe<&2, A>}, h)
    case 1n+p:
      at.if.rep(A, U32.is_zero(i), i, x, p, {==}, h, j => hj => at_rep(A, p, x, j, hj))

# Maybe
# -----

def NoneT(-A: Data, m: Maybe<&2, A>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{x}:
      Empty

# None is not Some
def none_some(-A: Data, -G: Type, -v: A, e: {None{} == Some{v} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, {(%e : NoneT(A, _); Unit{}) : Empty})

def some_inj(-A: Data, -a: A, -b: A, e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  %e : {a == Maybe.default(&2, A, _, a) : A}
  {==}

# Words that fit fewer bits
# -------------------------

# a word whose bits are all 0 is 0
def all_zero(n: Nat, w: Word(n), e: {Dc.Wasm.word.is_all(False{}, n, w) == True{} : Bool}) -> {w == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          %all_zero(p, t, e) : {WCon{False{}, t} == WCon{False{}, _} : Word(1n+p)}
          {==}
        case WCon{True{}, t}:
          F.ft({WCon{True{}, t} == Word.zero(1n+p) : Word(1n+p)}, e)

def keep_true(-A: Data, b: Bool, -x: A, -v: A, e: {Dc.Wasm.keep(A, b, x) == Some{v} : Maybe<&2, A>}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      none_some(A, {False{} == True{} : Bool}, v, e)

def fit.con(
  q: Nat, -m: Nat, h: Bool, -t: Word(Nat.add(q, m)), mm: Maybe<&2, Word(q)>, -v: Word(1n+q),
  e: {Dc.Wasm.word.con(q, h, mm) == Some{v} : Maybe<&2, Word(1n+q)>},
  ih: @x:Word(q) -> {mm == Some{x} : Maybe<&2, Word(q)>} -> {t == Sd.Word.pad(q, m, x) : Word(Nat.add(q, m))}
) -> {WCon{h, t} == Sd.Word.pad(1n+q, m, v) : Word(1n+Nat.add(q, m))}:
  match mm:
    case None{}:
      none_some(Word(1n+q), {WCon{h, t} == Sd.Word.pad(1n+q, m, v) : Word(1n+Nat.add(q, m))}, v, e)
    case Some{+x}:
      %some_inj(Word(1n+q), WCon{h, x}, v, e) : {WCon{h, t} == Sd.Word.pad(1n+q, m, _) : Word(1n+Nat.add(q, m))}
      %ih(x, {==}) : {WCon{h, t} == WCon{h, _} : Word(1n+Nat.add(q, m))}
      {==}

# a word that fits k bits is those bits, then 0s
def fit_pad(+k: Nat, +m: Nat, +w: Word(Nat.add(k, m)), -v: Word(k), e: {Dc.Wasm.word.fit(k, Nat.add(k, m), w) == Some{v} : Maybe<&2, Word(k)>}) ->
  {w == Sd.Word.pad(k, m, v) : Word(Nat.add(k, m))}:
  match k:
    case 0n:
      all_zero(m, w, keep_true(Word(0n), Dc.Wasm.word.is_all(False{}, m, w), WNil{}, v, e))
    case 1n+q:
      match w:
        case WCon{h, +t}:
          fit.con(q, m, h, t, Dc.Wasm.word.fit(q, Nat.add(q, m), t), v, e, x => ex => fit_pad(q, m, t, x, ex))

def cmp_zero(n: Nat) -> {Word.cmp(n, Word.zero(n), Word.zero(n)) == EQ{} : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Cmp, Word.cmp(p, Word.zero(p), Word.zero(p)), EQ{}, cmp_zero(p)) : {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
      {==}

# words padded with 0s compare as the words
def cmp_pad(n: Nat, m: Nat, a: Word(n), b: Word(n)) -> {Word.cmp(Nat.add(n, m), Sd.Word.pad(n, m, a), Sd.Word.pad(n, m, b)) == Word.cmp(n, a, b) : Cmp}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          cmp_zero(m)
    case 1n+p:
      match a b:
        case WCon{x, at} WCon{y, bt}:
          %cmp_pad(p, m, at, bt) : {Word.cmp.fin(x, y, Word.cmp(Nat.add(p, m), Sd.Word.pad(p, m, at), Sd.Word.pad(p, m, bt))) == Word.cmp.fin(x, y, _) : Cmp}
          {==}

def fin_lt(x: Bool, y: Bool, c: Cmp, e: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_lt(Word.cmp.fin(x, y, c)) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      F.ft({Cmp.is_lt(Word.cmp.fin(x, y, EQ{})) == True{} : Bool}, e)
    case GT{}:
      e

# a word of n bits, padded, is below 2^n
def pad_lt_bit(+n: Nat, +m: Nat, a: Word(n)) ->
  {Cmp.is_lt(Word.cmp(Nat.add(n, 1n+m), Sd.Word.pad(n, 1n+m, a), Vd.Wasm.valid.bit(Nat.add(n, 1n+m), n))) == True{} : Bool}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          %Equal.sym(Cmp, Word.cmp(m, Word.zero(m), Word.zero(m)), EQ{}, cmp_zero(m)) : {Cmp.is_lt(Word.cmp.fin(False{}, True{}, _)) == True{} : Bool}
          {==}
    case 1n+p:
      match a:
        case WCon{x, +t}:
          +k = Nat.add(p, 1n+m)
          fin_lt(x, False{}, Word.cmp(k, Sd.Word.pad(p, 1n+m, t), Vd.Wasm.valid.bit(k, p)), pad_lt_bit(p, m, t))

# an offset that fits 32 bits is one of a memory of 32-bit addresses
def offset_ok(+o: Word(64n), +v: Word(32n), e: {Dc.Wasm.word.fit(32n, 64n, o) == Some{v} : Maybe<&2, Word(32n)>}) ->
  {Vd.Wasm.valid.is_offset(Sx.Wasm.Addrtype.i32{}, o) == True{} : Bool}:
  %Equal.sym(Word(64n), o, Sd.Word.pad(32n, 32n, v), fit_pad(32n, 32n, o, v, e)) :
    {Cmp.is_lt(Word.cmp(64n, _, Vd.Wasm.valid.bit(64n, 32n))) == True{} : Bool}
  pad_lt_bit(32n, 31n, v)

def bit16_pad() -> {Sd.Word.pad(32n, 32n, Vd.Wasm.valid.bit(32n, 16n)) == Vd.Wasm.valid.bit(64n, 16n) : Word(64n)}:
  {==}

# a minimum that fits 32 bits, at most 2^16 as a U32, is at most 2^16
def min_ok(+min: Word(64n), +v: Word(32n), e: {Dc.Wasm.word.fit(32n, 64n, min) == Some{v} : Maybe<&2, Word(32n)>},
  h: {U32.is_le(U32{v}, 65536) == True{} : Bool}
) -> {Vd.Wasm.valid.is_le64(min, Vd.Wasm.valid.bit(64n, 16n)) == True{} : Bool}:
  +b = Vd.Wasm.valid.bit(32n, 16n)
  %Equal.sym(Word(64n), min, Sd.Word.pad(32n, 32n, v), fit_pad(32n, 32n, min, v, e)) :
    {Vd.Wasm.valid.is_le64(_, Vd.Wasm.valid.bit(64n, 16n)) == True{} : Bool}
  %bit16_pad() : {Vd.Wasm.valid.is_le64(Sd.Word.pad(32n, 32n, v), _) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(64n, Sd.Word.pad(32n, 32n, v), Sd.Word.pad(32n, 32n, b)), Word.cmp(32n, v, b), cmp_pad(32n, 32n, v, b)) :
    {Cmp.is_le(_) == True{} : Bool}
  h
