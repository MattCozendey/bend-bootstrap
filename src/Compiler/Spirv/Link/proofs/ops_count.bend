import Base
import ../../../../Shared/num/int.bend as In
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/bits.bend as B
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/operand.bend as O
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/numop.bend as Q

# Pure bit-count proofs matching Machine/proofs/results.{ones,zeros,log} to Nt.Count.get
# ======================================================================================

# Popcount (ones)
# ---------------

def ones.from(+w: Word(32n)) -> {Me.Ones(U32{w}) == U32.from_nat(B.Ones(32n, w)) : U32}:
  %Equal.sym(U32, U32.from_nat(B.Ones(32n, w)), U32{N.from(32n, B.Ones(32n, w))}, N.u32.from(B.Ones(32n, w))) : {Me.Ones(U32{w}) == _ : U32}
  %B.popcnt.is(32n, w) : {U32{In.Int.popcnt(32n, w)} == U32{_} : U32}
  {==}

def ones.eq(x: U32) -> {Me.Ones(x) == U32.from_nat(U32.popcount(x)) : U32}:
  match x:
    case U32{+w}:
      %Equal.sym(Nat, U32.popcount(x), B.Ones(32n, w), B.popcount.is_ones(x)) : {Me.Ones(x) == U32.from_nat(_) : U32}
      ones.from(w)

# Trailing zeros (ctz) via x & (-x) - 1
# -------------------------------------

def neg.not(n: Nat, w: Word(n)) -> {Word.adc(n, Word.zero(n), w, True{}, False{}) == Word.not(n, w) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      W.con.eq(p, True{}, Word.adc(p, Word.zero(p), t, True{}, False{}), Word.not(p, t), neg.not(p, t))
    case 1n++p WCon{True{}, +t}:
      W.con.eq(p, False{}, Word.adc(p, Word.zero(p), t, True{}, False{}), Word.not(p, t), neg.not(p, t))

def and.not(n: Nat, w: Word(n)) -> {Word.and(n, w, Word.not(n, w)) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      W.con.eq(p, False{}, Word.and(p, t, Word.not(p, t)), Word.zero(p), and.not(p, t))
    case 1n++p WCon{True{}, +t}:
      W.con.eq(p, False{}, Word.and(p, t, Word.not(p, t)), Word.zero(p), and.not(p, t))

def Dec(+n: Nat, w: Word(n)) -> Word(n):
  Word.adc(n, w, Word.zero(n), True{}, False{})

def LowBit(+n: Nat, +w: Word(n)) -> Word(n):
  Word.and(n, w, Word.adc(n, Word.zero(n), w, True{}, True{}))

def dec.lowbit.ones(n: Nat, w: Word(n)) -> {B.Ones(n, Dec(n, LowBit(n, w))) == B.Tz(n, w) : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      %dec.lowbit.ones(p, t) : {1n+B.Ones(p, Dec(p, LowBit(p, t))) == 1n+_ : Nat}
      {==}
    case 1n++p WCon{True{}, +t}:
      %Equal.sym(Word(p), Word.adc(p, Word.zero(p), t, True{}, False{}), Word.not(p, t), neg.not(p, t)) :
        {B.Ones(p, Word.adc(p, Word.and(p, t, _), Word.zero(p), True{}, True{})) == 0n : Nat}
      %Equal.sym(Word(p), Word.and(p, t, Word.not(p, t)), Word.zero(p), and.not(p, t)) :
        {B.Ones(p, Word.adc(p, _, Word.zero(p), True{}, True{})) == 0n : Nat}
      %Equal.sym(Word(p), Word.adc(p, Word.zero(p), Word.zero(p), True{}, True{}), Word.zero(p), W.sbc.zero(p, Word.zero(p))) :
        {B.Ones(p, _) == 0n : Nat}
      B.ones.zero(p)

def zeros.eq(x: U32) -> {Me.Ones(U32.sub(U32.and(x, U32.sub(0, x)), 1)) == U32.from_nat(U32.ctz(x)) : U32}:
  match x:
    case U32{+w}:
      +lb = LowBit(32n, w)
      %Equal.sym(Nat, U32.ctz(x), B.Tz(32n, w), B.ctz.is_tz(x)) :
        {Me.Ones(U32{Word.sub(32n, lb, N.from(32n, 1n))}) == U32.from_nat(_) : U32}
      %Equal.sym(Word(32n), Word.sub(32n, lb, N.from(32n, 1n)), Dec(32n, lb), B.sub.one(31n, lb)) :
        {Me.Ones(U32{_}) == U32.from_nat(B.Tz(32n, w)) : U32}
      %dec.lowbit.ones(32n, w) : {Me.Ones(U32{Dec(32n, lb)}) == U32.from_nat(_) : U32}
      ones.from(Dec(32n, lb))

# Base-2 logarithm (log2) via bit-smearing
# ----------------------------------------

def Bit(n: Nat, w: Word(n), i: Nat) -> Bool:
  match n w:
    case 0n WNil{}:
      False{}
    case 1n++p WCon{b, t}:
      match i:
        case 0n:
          b
        case 1n++j:
          Bit(p, t, j)

def bit.or(n: Nat, u: Word(n), v: Word(n), i: Nat) -> {Bit(n, Word.or(n, u, v), i) == Bool.or(Bit(n, u, i), Bit(n, v, i)) : Bool}:
  match n u v:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{_, +tu} WCon{_, +tv}:
      match i:
        case 0n:
          {==}
        case 1n++j:
          bit.or(p, tu, tv, j)

def bit.u32.or(u: U32, v: U32, +i: Nat) -> {Bit(32n, H.bits(U32.or(u, v)), i) == Bool.or(Bit(32n, H.bits(u), i), Bit(32n, H.bits(v), i)) : Bool}:
  match u v:
    case U32{+wu} U32{+wv}:
      bit.or(32n, wu, wv, i)

def bit.shr.pad(n: Nat, w: Word(n), i: Nat) -> {Bit(1n+n, Word.shr.pad(n, w), i) == Bit(n, w, i) : Bool}:
  match n w:
    case 0n WNil{}:
      match i:
        case 0n:
          {==}
        case 1n++_:
          {==}
    case 1n++p WCon{_, +t}:
      match i:
        case 0n:
          {==}
        case 1n++j:
          bit.shr.pad(p, t, j)

def bit.shr(n: Nat, w: Word(n), +i: Nat) -> {Bit(n, Word.shr(n, w), i) == Bit(n, w, 1n+i) : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{_, +t}:
      bit.shr.pad(p, t, i)

def bit.right(k: Nat, u: U32, +i: Nat) -> {Bit(32n, H.bits(O.Right(u, k)), i) == Bit(32n, H.bits(u), Nat.add(i, k)) : Bool}:
  match k u:
    case 0n U32{+w}:
      %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : {Bit(32n, w, i) == Bit(32n, w, _) : Bool}
      {==}
    case 1n++p U32{+w}:
      -t1 = Bit(32n, H.bits(O.Right(U32{Word.shr(32n, w)}, p)), i)
      %Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), K.add.succ(i, p)) : {t1 == Bit(32n, w, _) : Bool}
      %bit.shr(32n, w, Nat.add(i, p)) : {t1 == _ : Bool}
      bit.right(p, U32{Word.shr(32n, w)}, i)

def bit.ge(n: Nat, w: Word(n), i: Nat, h: K.Yes(Nat.is_le(n, i))) -> K.No(Bit(n, w, i)):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{_, +t}:
      match i:
        case 0n:
          K.ff(K.No(Bit(1n+p, w, 0n)), h)
        case 1n++j:
          bit.ge(p, t, j, h)

# Relating B.Len to Bit
def bit.len.hi.step(l: Nat, b: Bool, i: Nat, +p: Nat, +t: Word(p), +el: {B.Len(p, t) == l : Nat},
  ih: @+j: Nat -> K.Yes(Nat.is_le(B.Len(p, t), j)) -> K.No(Bit(p, t, j)),
  h: K.Yes(Nat.is_le(B.Len.if(l, b), i))) -> K.No(Bit(1n+p, WCon{b, t}, i)):
  match l b i:
    case 0n False{} 0n:
      {==}
    case 0n False{} 1n++j:
      ih(j)((%Equal.sym(Nat, B.Len(p, t), 0n, el) : K.Yes(Nat.is_le(_, j)); K.le.of_zero(j)))
    case 0n True{} 0n:
      K.ff(K.No(b), h)
    case 0n True{} 1n++j:
      ih(j)((%Equal.sym(Nat, B.Len(p, t), 0n, el) : {Nat.is_le(_, j) == b : Bool}; K.le.of_zero(j)))
    case 1n++_ _ 0n:
      K.ff(K.No(Bit(1n+p, WCon{b, t}, 0n)), h)
    case 1n++q _ 1n++j:
      ih(j)((%Equal.sym(Nat, B.Len(p, t), 1n+q, el) : K.Yes(Nat.is_le(_, j)); h))

def bit.len.hi(n: Nat, +i: Nat, w: Word(n), h: K.Yes(Nat.is_le(B.Len(n, w), i))) -> K.No(Bit(n, w, i)):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      bit.len.hi.step(B.Len(p, t), b, i, p, t, {==}, j => hj => bit.len.hi(p, j, t, hj), h)

def bit.len.top.step(l: Nat, b: Bool, k: Nat, +p: Nat, +t: Word(p), +el: {B.Len(p, t) == l : Nat},
  ih: @+j: Nat -> {B.Len(p, t) == 1n+j : Nat} -> K.Yes(Bit(p, t, j)),
  e: {B.Len.if(l, b) == 1n+k : Nat}) -> K.Yes(Bit(1n+p, WCon{b, t}, k)):
  match l b k:
    case 0n False{} k0:
      K.zero.succ(K.Yes(Bit(1n+p, WCon{b, t}, k0)), k0, e)
    case 0n True{} 0n:
      {==}
    case 0n True{} 1n++j:
      K.zero.succ({Bit(1n+p, WCon{b, t}, 1n+j) == b : Bool}, j, K.succ.inj(0n, 1n+j, e))
    case 1n++q _ 0n:
      K.zero.succ(K.Yes(Bit(1n+p, WCon{b, t}, 0n)), q, Equal.sym(Nat, 1n+q, 0n, K.succ.inj(1n+q, 0n, e)))
    case 1n++q _ 1n++j:
      ih(j)(Equal.trans(Nat, B.Len(p, t), 1n+q, 1n+j, el, K.succ.inj(1n+q, 1n+j, e)))

def bit.len.top(n: Nat, +k: Nat, w: Word(n), e: {B.Len(n, w) == 1n+k : Nat}) -> K.Yes(Bit(n, w, k)):
  match n w:
    case 0n WNil{}:
      K.zero.succ(K.Yes(False{}), k, e)
    case 1n++p WCon{+b, +t}:
      bit.len.top.step(B.Len(p, t), b, k, p, t, {==}, j => ej => bit.len.top(p, j, t, ej), e)

def bool.eq.is(a: Bool, b: Bool, h: K.Yes(Sd.Bool.is_eq(a, b))) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({a == b : Bool}, h)
    case False{} True{}:
      K.ff({a == b : Bool}, h)

# Word-structural run predicate (never unrolls on neutral w: Word(32n), and is Data)
def RunBit(+i: Nat, +r: Nat, +l: Nat, +b: Bool) -> Bool:
  Bool.pick(Bool, Nat.is_le(l, i), Bool.not(b), Bool.pick(Bool, Nat.is_le(l, Nat.add(i, r)), b, True{}))

def CheckRun(n: Nat, +i: Nat, +r: Nat, +l: Nat, w: Word(n)) -> Bool:
  match n w:
    case 0n WNil{}:
      True{}
    case 1n++p WCon{b, t}:
      RunBit(i, r, l, b) && CheckRun(p, 1n+i, r, l, t)

def check.run.get(n: Nat, +i: Nat, +r: Nat, +l: Nat, w: Word(n), j: Nat,
  hc: K.Yes(CheckRun(n, i, r, l, w)),
  hjn: K.Yes(Nat.is_lt(j, n))) ->
  K.Yes(RunBit(Nat.add(i, j), r, l, Bit(n, w, j))):
  match n w:
    case 0n WNil{}:
      match j:
        case 0n:
          K.ff(K.Yes(RunBit(Nat.add(i, 0n), r, l, False{})), hjn)
        case 1n++q:
          K.ff(K.Yes(RunBit(Nat.add(i, 1n+q), r, l, False{})), hjn)
    case 1n++p WCon{+b, +t}:
      match j:
        case 0n:
          %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : K.Yes(RunBit(_, r, l, b))
          K.and.l(RunBit(i, r, l, b), CheckRun(p, 1n+i, r, l, t), hc)
        case 1n++q:
          +e = Equal.trans(Nat, Nat.add(i, 1n+q), 1n+Nat.add(i, q), Nat.add(1n+i, q), K.add.succ(i, q), {==})
          %Equal.sym(Nat, Nat.add(i, 1n+q), Nat.add(1n+i, q), e) : K.Yes(RunBit(_, r, l, Bit(p, t, q)))
          check.run.get(p, 1n+i, r, l, t, q, K.and.r(RunBit(i, r, l, b), CheckRun(p, 1n+i, r, l, t), hc), hjn)

def at.hi(+r: Nat, +l: Nat, +u: U32, +j: Nat, hc: K.Yes(CheckRun(32n, 0n, r, l, H.bits(u))), hge: K.Yes(Nat.is_le(l, j))) ->
  K.No(Bit(32n, H.bits(u), j)):
  +t1 = Bit(32n, H.bits(u), j)
  By.bool.of(Nat.is_lt(j, 32n), b => K.No(t1), eb => (+hr = check.run.get(32n, 0n, r, l, H.bits(u), j, hc, eb); +hn = {(%hge : K.Yes(Bool.pick(Bool, _, Bool.not(t1), Bool.pick(Bool, Nat.is_le(l, Nat.add(j, r)), t1, True{}))); hr) : K.Yes(Bool.not(t1))}; K.not.t(t1, hn)), eb => bit.ge(32n, H.bits(u), j, K.lt.not(j, 32n, eb)))

def at.lo(+r: Nat, +l: Nat, +u: U32, +j: Nat,
  hc: K.Yes(CheckRun(32n, 0n, r, l, H.bits(u))),
  hl32: K.Yes(Nat.is_le(l, 32n)),
  +hlt: K.Yes(Nat.is_lt(j, l)),
  hle: K.Yes.of5(l, j, r)) ->
  K.Yes(Bit(32n, H.bits(u), j)):
  -t1 = Bit(32n, H.bits(u), j)
  +hr = check.run.get(32n, 0n, r, l, H.bits(u), j, hc, K.lt.le.lt(j, l, 32n, hlt, hl32))
  %hle : K.Yes(Bool.pick(Bool, _, t1, True{}))
  %K.lt.not.le(j, l, hlt) : K.Yes(Bool.pick(Bool, _, Bool.not(t1), Bool.pick(Bool, Nat.is_le(l, Nat.add(j, r)), t1, True{})))
  hr

def lt.le.succ(a: Nat, b: Nat, h1: K.Yes(Nat.is_lt(a, b)), h2: K.Yes(Nat.is_le(b, Nat.add(a, 1n)))) -> {b == 1n+a : Nat}:
  match a b:
    case 0n 0n:
      K.ff({0n == 1n : Nat}, h1)
    case 0n 1n:
      {==}
    case 0n 2n++q:
      K.ff({2n+q == 1n : Nat}, h2)
    case 1n++p 0n:
      K.ff({0n == 2n+p : Nat}, h1)
    case 1n++p 1n++q:
      %lt.le.succ(p, q, h1, h2) : {1n+q == 1n+_ : Nat}
      {==}

# Tracking that a suffix w matches bits [i, i+n) of u
def Matches.in(+m: Nat, +u: Word(m), n: Nat, +i: Nat, w: Word(n)) -> Bool:
  match n w:
    case 0n WNil{}:
      True{}
    case 1n++p WCon{b, t}:
      Sd.Bool.is_eq(b, Bit(m, u, i)) && Matches.in(m, u, p, 1n+i, t)

def matches.in.shift(+m: Nat, +a: Bool, +u: Word(m), n: Nat, +i: Nat, w: Word(n)) ->
  {Matches.in(1n+m, WCon{a, u}, n, 1n+i, w) == Matches.in(m, u, n, i, w) : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      %matches.in.shift(m, a, u, p, 1n+i, t) : {Sd.Bool.is_eq(b, Bit(m, u, i)) && Matches.in(1n+m, WCon{a, u}, p, 2n+i, t) == Sd.Bool.is_eq(b, Bit(m, u, i)) && _ : Bool}
      {==}

def matches.in.self(m: Nat, u: Word(m)) -> K.Yes(Matches.in(m, u, m, 0n, u)):
  match m u:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      K.and.i(Sd.Bool.is_eq(b, b), Matches.in(1n+p, u, p, 1n, t), Bo.eq.same(b), (%matches.in.self(p, t) : {Matches.in(1n+p, u, p, 1n, t) == _ : Bool}; matches.in.shift(p, b, t, p, 0n, t)))

def init.run(n: Nat, +i: Nat, +u: U32, w: Word(n), +hm: K.Yes(Matches.in(32n, H.bits(u), n, i, w))) ->
  K.Yes(CheckRun(n, i, 1n, B.Le32(u), w)):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      +t1 = Bit(32n, H.bits(u), i)
      -t2 = Bool.pick(Bool, Nat.is_le(B.Le32(u), Nat.add(i, 1n)), t1, True{})
      +hb = bool.eq.is(b, t1, K.and.l(Sd.Bool.is_eq(b, t1), Matches.in(32n, H.bits(u), p, 1n+i, t), hm))
      +ht = K.and.r(Sd.Bool.is_eq(b, t1), Matches.in(32n, H.bits(u), p, 1n+i, t), hm)
      K.and.i(RunBit(i, 1n, B.Le32(u), b), CheckRun(p, 1n+i, 1n, B.Le32(u), t), (%Equal.sym(Bool, b, t1, hb) : K.Yes(RunBit(i, 1n, B.Le32(u), _)); By.bool.of(Nat.is_le(B.Le32(u), i), b2 => K.Yes(RunBit(i, 1n, B.Le32(u), t1)), +eb => (%Equal.sym(Bool, Nat.is_le(B.Le32(u), i), True{}, eb) : K.Yes(Bool.pick(Bool, _, Bool.not(t1), t2)); %Equal.sym(Bool, t1, False{}, bit.len.hi(32n, i, H.bits(u), eb)) : K.Yes(Bool.not(_)); {==}), +eb => (%Equal.sym(Bool, Nat.is_le(B.Le32(u), i), False{}, eb) : K.Yes(Bool.pick(Bool, _, Bool.not(t1), t2)); By.bool.of(Nat.is_le(B.Le32(u), Nat.add(i, 1n)), c => K.Yes(Bool.pick(Bool, c, t1, True{})), ec => bit.len.top(32n, i, H.bits(u), lt.le.succ(i, B.Le32(u), K.le.false.lt(B.Le32(u), i, eb), ec)), ec => {==})))), init.run(p, 1n+i, u, t, ht))

def smear.step.go(n: Nat, +i: Nat, +r: Nat, +l: Nat, +u: U32, w: Word(n),
  +hc: K.Yes(CheckRun(32n, 0n, r, l, H.bits(u))),
  +hl32: K.Yes(Nat.is_le(l, 32n)),
  +hm: K.Yes(Matches.in(32n, H.bits(U32.or(u, O.Right(u, r))), n, i, w))) ->
  K.Yes(CheckRun(n, i, Nat.add(r, r), l, w)):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      -t4 = Bit(32n, H.bits(U32.or(u, O.Right(u, r))), i)
      -t3 = Bit(32n, H.bits(O.Right(u, r)), i)
      +t2 = Bit(32n, H.bits(u), i)
      -t1 = Bit(32n, H.bits(u), Nat.add(i, r))
      +v = U32.or(u, O.Right(u, r))
      +t5 = Bit(32n, H.bits(v), i)
      +hb = bool.eq.is(b, t5, K.and.l(Sd.Bool.is_eq(b, t5), Matches.in(32n, H.bits(v), p, 1n+i, t), hm))
      +ht = K.and.r(Sd.Bool.is_eq(b, t5), Matches.in(32n, H.bits(v), p, 1n+i, t), hm)
      K.and.i(RunBit(i, Nat.add(r, r), l, b), CheckRun(p, 1n+i, Nat.add(r, r), l, t), (%Equal.sym(Bool, b, t5, hb) : K.Yes(RunBit(i, Nat.add(r, r), l, _)); By.bool.of(Nat.is_le(l, i), b3 => K.Yes(RunBit(i, Nat.add(r, r), l, t4)), +eb => (+v2 = U32.or(u, O.Right(u, r)); -t6 = Bit(32n, H.bits(v2), i); %Equal.sym(Bool, Nat.is_le(l, i), True{}, eb) : K.Yes(Bool.pick(Bool, _, Bool.not(t6), Bool.pick(Bool, Nat.is_le(l, Nat.add(i, Nat.add(r, r))), t6, True{}))); %Equal.sym(Bool, t6, Bool.or(t2, t3), bit.u32.or(u, O.Right(u, r), i)) : K.Yes(Bool.not(_)); %Equal.sym(Bool, t3, t1, bit.right(r, u, i)) : K.Yes(Bool.not(Bool.or(t2, _))); %Equal.sym(Bool, t2, False{}, at.hi(r, l, u, i, hc, eb)) : K.Yes(Bool.not(Bool.or(_, t1))); %Equal.sym(Bool, t1, False{}, at.hi(r, l, u, Nat.add(i, r), hc, K.le.trans(l, i, Nat.add(i, r), eb, K.le.add(i, r)))) : K.Yes(Bool.not(_)); {==}), +eb => (+v2 = U32.or(u, O.Right(u, r)); %Equal.sym(Bool, Nat.is_le(l, i), False{}, eb) : K.Yes(Bool.pick(Bool, _, Bool.not(Bit(32n, H.bits(v2), i)), Bool.pick(Bool, Nat.is_le(l, Nat.add(i, Nat.add(r, r))), Bit(32n, H.bits(v2), i), True{}))); By.bool.of(Nat.is_le(l, Nat.add(i, Nat.add(r, r))), c => K.Yes(Bool.pick(Bool, c, t4, True{})), ec => (%Equal.sym(Bool, t4, Bool.or(t2, t3), bit.u32.or(u, O.Right(u, r), i)) : K.Yes(_); %Equal.sym(Bool, t3, t1, bit.right(r, u, i)) : K.Yes(Bool.or(t2, _)); By.bool.of(Nat.is_le(l, Nat.add(i, r)), c2 => K.Yes(Bool.or(t2, t1)), ec2 => (%Equal.sym(Bool, t2, True{}, at.lo(r, l, u, i, hc, hl32, K.le.false.lt(l, i, eb), ec2)) : K.Yes(Bool.or(_, t1)); {==}), ec2 => (+h2 = {(%Equal.sym(Nat, Nat.add(Nat.add(i, r), r), Nat.add(i, Nat.add(r, r)), K.add.assoc(i, r, r)) : K.Yes(Nat.is_le(l, _)); ec) : K.Yes(Nat.is_le(l, Nat.add(Nat.add(i, r), r)))}; %Equal.sym(Bool, t1, True{}, at.lo(r, l, u, Nat.add(i, r), hc, hl32, K.le.false.lt(l, Nat.add(i, r), ec2), h2)) : K.Yes(Bool.or(t2, _)); By.bool(t2, b2 => K.Yes(Bool.or(b2, True{})), {==}, {==})))), ec => {==})))), smear.step.go(p, 1n+i, r, l, u, t, hc, hl32, ht))

def smear.step(+r: Nat, +l: Nat, +u: U32,
  +hc: K.Yes(CheckRun(32n, 0n, r, l, H.bits(u))),
  +hl32: K.Yes(Nat.is_le(l, 32n))) ->
  K.Yes(CheckRun(32n, 0n, Nat.add(r, r), l, H.bits(U32.or(u, O.Right(u, r))))):
  +v = U32.or(u, O.Right(u, r))
  smear.step.go(32n, 0n, r, l, u, H.bits(v), hc, hl32, matches.in.self(32n, H.bits(v)))

def Smear(+x: U32) -> U32:
  +s1 = U32.or(x, O.Right(x, 1n))
  +s2 = U32.or(s1, O.Right(s1, 2n))
  +s4 = U32.or(s2, O.Right(s2, 4n))
  +s8 = U32.or(s4, O.Right(s4, 8n))
  U32.or(s8, O.Right(s8, 16n))

# Count ones of any word matching bits [i, i+n) of Smear(x)
def Matches(n: Nat, +i: Nat, +l: Nat, w: Word(n)) -> Bool:
  match n w:
    case 0n WNil{}:
      True{}
    case 1n++p WCon{b, t}:
      Sd.Bool.is_eq(b, Nat.is_lt(i, l)) && Matches(p, 1n+i, l, t)

def sub.step(l: Nat, i: Nat, h: K.Yes(Nat.is_lt(i, l))) -> {1n+Nat.sub(l, 1n+i) == Nat.sub(l, i) : Nat}:
  match l i:
    case 0n 0n:
      K.ff({1n == 0n : Nat}, h)
    case 0n 1n++q:
      K.ff({1n == 0n : Nat}, h)
    case 1n++p 0n:
      %K.sub.zero(p) : {1n+Nat.sub(p, 0n) == 1n+_ : Nat}
      {==}
    case 1n++p 1n++q:
      sub.step(p, q, h)

def sub.zero(l: Nat, i: Nat, h: K.No(Nat.is_lt(i, l))) -> {Nat.sub(l, i) == 0n : Nat}:
  match l i:
    case 0n _:
      {==}
    case 1n++p 0n:
      K.ft({1n+p == 0n : Nat}, h)
    case 1n++p 1n++q:
      sub.zero(p, q, h)

def matches.ones(n: Nat, +i: Nat, +l: Nat, w: Word(n),
  +hm: K.Yes(Matches(n, i, l, w)),
  hlin: K.Yes.of5(l, i, n)) ->
  {B.Ones(n, w) == Nat.sub(l, i) : Nat}:
  match n w:
    case 0n WNil{}:
      +hli = {(%K.add.zero(i) : K.Yes(Nat.is_le(l, _)); hlin) : K.Yes(Nat.is_le(l, i))}
      Equal.sym(Nat, Nat.sub(l, i), 0n, sub.zero(l, i, K.nlt(i, l, hli)))
    case 1n++p WCon{+b, +t}:
      +hb = bool.eq.is(b, Nat.is_lt(i, l), K.and.l(Sd.Bool.is_eq(b, Nat.is_lt(i, l)), Matches(p, 1n+i, l, t), hm))
      +ht = K.and.r(Sd.Bool.is_eq(b, Nat.is_lt(i, l)), Matches(p, 1n+i, l, t), hm)
      +h2 = {(%K.add.succ(i, p) : K.Yes(Nat.is_le(l, _)); hlin) : K.Yes(Nat.is_le(l, Nat.add(1n+i, p)))}
      By.bool(b, b2 => @eb: {b2 == Nat.is_lt(i, l) : Bool} -> {B.Ones(1n+p, WCon{b2, t}) == Nat.sub(l, i) : Nat}, eb => (%sub.step(l, i, Equal.sym(Bool, True{}, Nat.is_lt(i, l), eb)) : {1n+B.Ones(p, t) == _ : Nat}; %matches.ones(p, 1n+i, l, t, ht, h2) : {1n+B.Ones(p, t) == 1n+_ : Nat}; {==}), eb => (+hf = Equal.sym(Bool, False{}, Nat.is_lt(i, l), eb); +h1 = K.le.trans(l, i, 1n+i, K.lt.not(i, l, hf), K.le.succ(i, i, K.le.refl(i))); (%Equal.sym(Nat, Nat.sub(l, i), 0n, sub.zero(l, i, hf)) : {B.Ones(p, t) == _ : Nat}; %sub.zero(l, 1n+i, K.nlt(1n+i, l, h1)) : {B.Ones(p, t) == _ : Nat}; matches.ones(p, 1n+i, l, t, ht, h2))))(hb)

def matches.pad(n: Nat, +i: Nat, +l: Nat, +u: U32, w: Word(n),
  +hc: K.Yes(CheckRun(32n, 0n, 32n, l, H.bits(u))),
  +hl32: K.Yes(Nat.is_le(l, 32n)),
  +hw: K.Yes(Matches.in(32n, H.bits(u), n, i, w))) ->
  K.Yes(Matches(n, i, l, w)):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      +t1 = Bit(32n, H.bits(u), i)
      +hb = bool.eq.is(b, t1, K.and.l(Sd.Bool.is_eq(b, t1), Matches.in(32n, H.bits(u), p, 1n+i, t), hw))
      +ht = K.and.r(Sd.Bool.is_eq(b, t1), Matches.in(32n, H.bits(u), p, 1n+i, t), hw)
      +eq = Equal.trans(Bool, b, t1, Nat.is_lt(i, l), hb, By.bool.of(Nat.is_lt(i, l), b2 => {t1 == b2 : Bool}, eb => (+h32 = K.le.trans(l, 32n, Nat.add(i, 32n), hl32, (%K.add.comm(32n, i) : K.Yes(Nat.is_le(32n, _)); K.le.add(32n, i))); at.lo(32n, l, u, i, hc, hl32, eb, h32)), eb => at.hi(32n, l, u, i, hc, K.lt.not(i, l, eb))))
      K.and.i(Sd.Bool.is_eq(b, Nat.is_lt(i, l)), Matches(p, 1n+i, l, t), (%Equal.sym(Bool, b, Nat.is_lt(i, l), eq) : K.Yes(Sd.Bool.is_eq(_, Nat.is_lt(i, l))); Bo.eq.same(Nat.is_lt(i, l))), matches.pad(p, 1n+i, l, u, t, hc, hl32, ht))

def matches.shr.pad(n: Nat, +i: Nat, +u: Word(32n), w: Word(n),
  +hw: K.Yes(Matches.in(32n, u, n, i, w)),
  hzero: K.No(Bit(32n, u, Nat.add(i, n)))) ->
  K.Yes(Matches.in(32n, u, 1n+n, i, Word.shr.pad(n, w))):
  match n w:
    case 0n WNil{}:
      +hz = {(%K.add.zero(i) : K.No(Bit(32n, u, _)); hzero) : K.No(Bit(32n, u, i))}
      %Equal.sym(Bool, Bit(32n, u, i), False{}, hz) : K.Yes(Sd.Bool.is_eq(False{}, _) && True{})
      {==}
    case 1n++p WCon{+b, +t}:
      +t1 = Sd.Bool.is_eq(b, Bit(32n, u, i))
      +hb = K.and.l(t1, Matches.in(32n, u, p, 1n+i, t), hw)
      +ht = K.and.r(t1, Matches.in(32n, u, p, 1n+i, t), hw)
      +hz = {(%K.add.succ(i, p) : K.No(Bit(32n, u, _)); hzero) : K.No(Bit(32n, u, Nat.add(1n+i, p)))}
      K.and.i(t1, Matches.in(32n, u, 1n+p, 1n+i, Word.shr.pad(p, t)), hb, matches.shr.pad(p, 1n+i, u, t, ht, hz))

def log.eq(+x: U32) -> {Me.Ones(O.Right(Smear(x), 1n)) == U32.from_nat(U32.log2(x)) : U32}:
  +u = Smear(x)
  +t1 = H.bits(O.Right(u, 1n))
  +l = B.Le32(x)
  +hl = B.len.le(32n, H.bits(x))
  +hc = {(+s1 = U32.or(x, O.Right(x, 1n)); +s2 = U32.or(s1, O.Right(s1, 2n)); +s4 = U32.or(s2, O.Right(s2, 4n)); +s8 = U32.or(s4, O.Right(s4, 8n)); +hl2 = B.len.le(32n, H.bits(x)); +r1 = init.run(32n, 0n, x, H.bits(x), matches.in.self(32n, H.bits(x))); +r2 = smear.step(1n, B.Le32(x), x, r1, hl2); +r4 = smear.step(2n, B.Le32(x), s1, r2, hl2); +r8 = smear.step(4n, B.Le32(x), s2, r4, hl2); +r16 = smear.step(8n, B.Le32(x), s4, r8, hl2); smear.step(16n, B.Le32(x), s8, r16, hl2)) : K.Yes(CheckRun(32n, 0n, 32n, B.Le32(x), H.bits(Smear(x))))}
  %Equal.sym(Nat, U32.log2(x), K.pred(l), B.log2.is(x)) : {Me.Ones(O.Right(u, 1n)) == U32.from_nat(_) : U32}
  %Equal.sym(U32, O.Right(u, 1n), U32{t1}, {\{U32: _ => {==}; \{}} : @u3: U32 -> {u3 == U32{H.bits(u3)} : U32}}(O.Right(u, 1n))) : {Me.Ones(_) == U32.from_nat(K.pred(l)) : U32}
  %By.nat(l, l2 => {Nat.sub(l2, 1n) == K.pred(l2) : Nat}, {==}, p => K.sub.zero(p)) : {Me.Ones(U32{t1}) == U32.from_nat(_) : U32}
  %matches.ones(32n, 1n, l, t1,
          matches.pad(32n, 1n, l, u, t1, hc, hl,
            {\{U32: \{WCon: +b => +t => (+hw = Equal.trans(Bool, Matches.in(32n, WCon{b, t}, 31n, 1n, t), Matches.in(31n, t, 31n, 0n, t), True{}, matches.in.shift(31n, b, t, 31n, 0n, t), matches.in.self(31n, t)); matches.shr.pad(31n, 1n, WCon{b, t}, t, hw, bit.ge(32n, WCon{b, t}, 32n, K.le.refl(32n)))); \{}}; \{}} : @u2: U32 -> K.Yes(Matches.in(32n, H.bits(u2), 32n, 1n, H.bits(O.Right(u2, 1n))))}(u)),
          K.le.trans(l, 32n, 33n, hl, {==})) : {Me.Ones(U32{t1}) == U32.from_nat(_) : U32}
  ones.from(t1)
