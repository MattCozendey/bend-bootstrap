import Base
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/num/int.bend as In
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/bits.bend as B
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/operand.bend as O
import ../../../../Shared/proofs/nums.bend as Nu

# Pure bit-count proofs matching Machine/proofs/results.{ones,zeros,log} to Nt.Count.get
# ======================================================================================

# Popcount (ones)
# ---------------

def ones.from(+w: Word(Nu.n32())) -> {Me.Ones(U32{w}) == U32.from_nat(B.Ones(Nu.n32(), w)) : U32}:
  %Equal.sym(U32, U32.from_nat(B.Ones(Nu.n32(), w)), U32{N.from(Nu.n32(), B.Ones(Nu.n32(), w))}, N.u32.from(B.Ones(Nu.n32(), w))) : {Me.Ones(U32{w}) == _ : U32}
  Equal.cong(Word(Nu.n32()), U32, v => U32{v}, In.Int.popcnt(Nu.n32(), w), N.from(Nu.n32(), B.Ones(Nu.n32(), w)), B.popcnt.is(Nu.n32(), w))

def ones.eq(x: U32) -> {Me.Ones(x) == U32.from_nat(U32.popcount(x)) : U32}:
  match x:
    case U32{+w}:
      %Equal.sym(Nat, U32.popcount(U32{w}), B.Ones(Nu.n32(), w), B.popcount.is_ones(U32{w})) : {Me.Ones(U32{w}) == U32.from_nat(_) : U32}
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

def sub1.dec(n: Nat, w: Word(1n+n)) -> {Word.sub(1n+n, w, WCon{True{}, Word.zero(n)}) == Dec(1n+n, w) : Word(1n+n)}:
  match w:
    case WCon{False{}, _}:
      {==}
    case WCon{True{}, _}:
      {==}

def ones.zero(n: Nat) -> {B.Ones(n, Word.zero(n)) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      ones.zero(p)

def dec.lowbit.ones(n: Nat, w: Word(n)) -> {B.Ones(n, Dec(n, LowBit(n, w))) == B.Tz(n, w) : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, B.Ones(p, Dec(p, LowBit(p, t))), B.Tz(p, t), dec.lowbit.ones(p, t))
    case 1n++p WCon{True{}, +t}:
      %Equal.sym(Word(p), Word.adc(p, Word.zero(p), t, True{}, False{}), Word.not(p, t), neg.not(p, t)) :
        {B.Ones(p, Word.adc(p, Word.and(p, t, _), Word.zero(p), True{}, True{})) == 0n : Nat}
      %Equal.sym(Word(p), Word.and(p, t, Word.not(p, t)), Word.zero(p), and.not(p, t)) :
        {B.Ones(p, Word.adc(p, _, Word.zero(p), True{}, True{})) == 0n : Nat}
      %Equal.sym(Word(p), Word.adc(p, Word.zero(p), Word.zero(p), True{}, True{}), Word.zero(p), W.sbc.zero(p, Word.zero(p))) :
        {B.Ones(p, _) == 0n : Nat}
      ones.zero(p)

def zeros.eq(x: U32) -> {Me.Ones(U32.sub(U32.and(x, U32.sub(0, x)), 1)) == U32.from_nat(U32.ctz(x)) : U32}:
  match x:
    case U32{+w}:
      +lb = LowBit(Nu.n32(), w)
      %Equal.sym(Nat, U32.ctz(U32{w}), B.Tz(Nu.n32(), w), B.ctz.is_tz(U32{w})) :
        {Me.Ones(U32{Word.sub(Nu.n32(), lb, N.from(Nu.n32(), 1n))}) == U32.from_nat(_) : U32}
      %Equal.sym(Word(Nu.n32()), Word.sub(Nu.n32(), lb, N.from(Nu.n32(), 1n)), Dec(Nu.n32(), lb), sub1.dec(Nu.n31(), lb)) :
        {Me.Ones(U32{_}) == U32.from_nat(B.Tz(Nu.n32(), w)) : U32}
      Equal.trans(U32, Me.Ones(U32{Dec(Nu.n32(), lb)}), U32.from_nat(B.Ones(Nu.n32(), Dec(Nu.n32(), lb))), U32.from_nat(B.Tz(Nu.n32(), w)),
        ones.from(Dec(Nu.n32(), lb)),
        Equal.cong(Nat, U32, k => U32.from_nat(k), B.Ones(Nu.n32(), Dec(Nu.n32(), lb)), B.Tz(Nu.n32(), w), dec.lowbit.ones(Nu.n32(), w)))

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
    case 1n++p WCon{+a, +tu} WCon{+b, +tv}:
      match i:
        case 0n:
          {==}
        case 1n++j:
          bit.or(p, tu, tv, j)

def bit.u32.or(u: U32, v: U32, +i: Nat) -> {Bit(Nu.n32(), H.bits(U32.or(u, v)), i) == Bool.or(Bit(Nu.n32(), H.bits(u), i), Bit(Nu.n32(), H.bits(v), i)) : Bool}:
  match u v:
    case U32{+wu} U32{+wv}:
      bit.or(Nu.n32(), wu, wv, i)

def bit.shr.pad(n: Nat, w: Word(n), i: Nat) -> {Bit(1n+n, Word.shr.pad(n, w), i) == Bit(n, w, i) : Bool}:
  match n w:
    case 0n WNil{}:
      match i:
        case 0n:
          {==}
        case 1n++_:
          {==}
    case 1n++p WCon{+b, +t}:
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

def bit.right(k: Nat, u: U32, +i: Nat) -> {Bit(Nu.n32(), H.bits(O.Right(u, k)), i) == Bit(Nu.n32(), H.bits(u), Nat.add(i, k)) : Bool}:
  match k u:
    case 0n U32{+w}:
      Equal.cong(Nat, Bool, j => Bit(Nu.n32(), w, j), i, Nat.add(i, 0n), Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)))
    case 1n++p U32{+w}:
      Equal.trans(Bool, Bit(Nu.n32(), H.bits(O.Right(U32{Word.shr(Nu.n32(), w)}, p)), i), Bit(Nu.n32(), Word.shr(Nu.n32(), w), Nat.add(i, p)), Bit(Nu.n32(), w, Nat.add(i, 1n+p)),
        bit.right(p, U32{Word.shr(Nu.n32(), w)}, i),
        Equal.trans(Bool, Bit(Nu.n32(), Word.shr(Nu.n32(), w), Nat.add(i, p)), Bit(Nu.n32(), w, 1n+Nat.add(i, p)), Bit(Nu.n32(), w, Nat.add(i, 1n+p)),
          bit.shr(Nu.n32(), w, Nat.add(i, p)),
          Equal.cong(Nat, Bool, j => Bit(Nu.n32(), w, j), 1n+Nat.add(i, p), Nat.add(i, 1n+p), Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), K.add.succ(i, p)))))

def bit.ge(n: Nat, w: Word(n), i: Nat, h: {Nat.is_le(n, i) == True{} : Bool}) -> {Bit(n, w, i) == False{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      match i:
        case 0n:
          K.ff({Bit(1n+p, WCon{b, t}, 0n) == False{} : Bool}, h)
        case 1n++j:
          bit.ge(p, t, j, h)

# Relating B.Len to Bit
def bit.len.hi.step(l: Nat, b: Bool, i: Nat, +p: Nat, +t: Word(p), +el: {B.Len(p, t) == l : Nat},
  ih: @+j: Nat -> {Nat.is_le(B.Len(p, t), j) == True{} : Bool} -> {Bit(p, t, j) == False{} : Bool},
  h: {Nat.is_le(B.Len.if(l, b), i) == True{} : Bool}) -> {Bit(1n+p, WCon{b, t}, i) == False{} : Bool}:
  match l b i:
    case 0n False{} 0n:
      {==}
    case 0n False{} 1n++j:
      ih(j)((%Equal.sym(Nat, B.Len(p, t), 0n, el) : {Nat.is_le(_, j) == True{} : Bool}; K.le.of_zero(j)))
    case 0n True{} 0n:
      K.ff({True{} == False{} : Bool}, h)
    case 0n True{} 1n++j:
      ih(j)((%Equal.sym(Nat, B.Len(p, t), 0n, el) : {Nat.is_le(_, j) == True{} : Bool}; K.le.of_zero(j)))
    case 1n++_ _ 0n:
      K.ff({Bit(1n+p, WCon{b, t}, 0n) == False{} : Bool}, h)
    case 1n++q _ 1n++j:
      ih(j)((%Equal.sym(Nat, B.Len(p, t), 1n+q, el) : {Nat.is_le(_, j) == True{} : Bool}; h))

def bit.len.hi(n: Nat, +i: Nat, w: Word(n), h: {Nat.is_le(B.Len(n, w), i) == True{} : Bool}) -> {Bit(n, w, i) == False{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      bit.len.hi.step(B.Len(p, t), b, i, p, t, {==}, +j => hj => bit.len.hi(p, j, t, hj), h)

def bit.len.top.step(l: Nat, b: Bool, k: Nat, +p: Nat, +t: Word(p), +el: {B.Len(p, t) == l : Nat},
  ih: @+j: Nat -> {B.Len(p, t) == 1n+j : Nat} -> {Bit(p, t, j) == True{} : Bool},
  e: {B.Len.if(l, b) == 1n+k : Nat}) -> {Bit(1n+p, WCon{b, t}, k) == True{} : Bool}:
  match l b k:
    case 0n False{} k0:
      K.zero.succ({Bit(1n+p, WCon{False{}, t}, k0) == True{} : Bool}, k0, e)
    case 0n True{} 0n:
      {==}
    case 0n True{} 1n++j:
      K.zero.succ({Bit(1n+p, WCon{True{}, t}, 1n+j) == True{} : Bool}, j, K.succ.inj(0n, 1n+j, e))
    case 1n++q _ 0n:
      K.zero.succ({Bit(1n+p, WCon{b, t}, 0n) == True{} : Bool}, q, Equal.sym(Nat, 1n+q, 0n, K.succ.inj(1n+q, 0n, e)))
    case 1n++q _ 1n++j:
      ih(j)(Equal.trans(Nat, B.Len(p, t), 1n+q, 1n+j, el, K.succ.inj(1n+q, 1n+j, e)))

def bit.len.top(n: Nat, +k: Nat, w: Word(n), e: {B.Len(n, w) == 1n+k : Nat}) -> {Bit(n, w, k) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      K.zero.succ({False{} == True{} : Bool}, k, e)
    case 1n++p WCon{+b, +t}:
      bit.len.top.step(B.Len(p, t), b, k, p, t, {==}, +j => ej => bit.len.top(p, j, t, ej), e)

# Boolean helpers
def bool.and.fst(a: Bool, +b: Bool, h: {a && b == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff({False{} == True{} : Bool}, h)

def bool.and.snd(a: Bool, +b: Bool, h: {a && b == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({b == True{} : Bool}, h)

def bool.and.mk(+a: Bool, +b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {a && b == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {_ && b == True{} : Bool}
  hb

def beq(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case _ _:
      False{}

def bool.eq.is(a: Bool, b: Bool, h: {beq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)

def bool.eq.refl(b: Bool) -> {beq(b, b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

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
  hc: {CheckRun(n, i, r, l, w) == True{} : Bool},
  hjn: {Nat.is_lt(j, n) == True{} : Bool}) ->
  {RunBit(Nat.add(i, j), r, l, Bit(n, w, j)) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      match j:
        case 0n:
          K.ff({RunBit(Nat.add(i, 0n), r, l, False{}) == True{} : Bool}, hjn)
        case 1n++q:
          K.ff({RunBit(Nat.add(i, 1n+q), r, l, False{}) == True{} : Bool}, hjn)
    case 1n++p WCon{+b, +t}:
      match j:
        case 0n:
          %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : {RunBit(_, r, l, b) == True{} : Bool}
          bool.and.fst(RunBit(i, r, l, b), CheckRun(p, 1n+i, r, l, t), hc)
        case 1n++q:
          +e = Equal.trans(Nat, Nat.add(i, 1n+q), 1n+Nat.add(i, q), Nat.add(1n+i, q), K.add.succ(i, q), {==})
          %Equal.sym(Nat, Nat.add(i, 1n+q), Nat.add(1n+i, q), e) : {RunBit(_, r, l, Bit(p, t, q)) == True{} : Bool}
          check.run.get(p, 1n+i, r, l, t, q, bool.and.snd(RunBit(i, r, l, b), CheckRun(p, 1n+i, r, l, t), hc), hjn)

def at.hi.case(b: Bool, +r: Nat, +l: Nat, +u: U32, +j: Nat,
  eb: {Nat.is_lt(j, Nu.n32()) == b : Bool},
  hc: {CheckRun(Nu.n32(), 0n, r, l, H.bits(u)) == True{} : Bool},
  hge: {Nat.is_le(l, j) == True{} : Bool}) -> {Bit(Nu.n32(), H.bits(u), j) == False{} : Bool}:
  match b:
    case True{}:
      +hr = check.run.get(Nu.n32(), 0n, r, l, H.bits(u), j, hc, eb)
      +hn = {(%hge : {Bool.pick(Bool, _, Bool.not(Bit(Nu.n32(), H.bits(u), j)), Bool.pick(Bool, Nat.is_le(l, Nat.add(j, r)), Bit(Nu.n32(), H.bits(u), j), True{})) == True{} : Bool}; hr) : {Bool.not(Bit(Nu.n32(), H.bits(u), j)) == True{} : Bool}}
      K.not.t(Bit(Nu.n32(), H.bits(u), j), hn)
    case False{}:
      bit.ge(Nu.n32(), H.bits(u), j, K.lt.not(j, Nu.n32(), eb))

def at.hi(+r: Nat, +l: Nat, +u: U32, +j: Nat, hc: {CheckRun(Nu.n32(), 0n, r, l, H.bits(u)) == True{} : Bool}, hge: {Nat.is_le(l, j) == True{} : Bool}) ->
  {Bit(Nu.n32(), H.bits(u), j) == False{} : Bool}:
  at.hi.case(Nat.is_lt(j, Nu.n32()), r, l, u, j, {==}, hc, hge)

def lt.not.le(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n:
      K.ff({True{} == False{} : Bool}, h)
    case 0n 1n++_:
      {==}
    case 1n++p 0n:
      K.ff({Nat.is_le(0n, 1n+p) == False{} : Bool}, h)
    case 1n++p 1n++q:
      lt.not.le(p, q, h)

def at.lo(+r: Nat, +l: Nat, +u: U32, +j: Nat,
  hc: {CheckRun(Nu.n32(), 0n, r, l, H.bits(u)) == True{} : Bool},
  hl32: {Nat.is_le(l, Nu.n32()) == True{} : Bool},
  +hlt: {Nat.is_lt(j, l) == True{} : Bool},
  hle: {Nat.is_le(l, Nat.add(j, r)) == True{} : Bool}) ->
  {Bit(Nu.n32(), H.bits(u), j) == True{} : Bool}:
  +hr = check.run.get(Nu.n32(), 0n, r, l, H.bits(u), j, hc, K.lt.le.lt(j, l, Nu.n32(), hlt, hl32))
  %hle : {Bool.pick(Bool, _, Bit(Nu.n32(), H.bits(u), j), True{}) == True{} : Bool}
  %lt.not.le(j, l, hlt) : {Bool.pick(Bool, _, Bool.not(Bit(Nu.n32(), H.bits(u), j)), Bool.pick(Bool, Nat.is_le(l, Nat.add(j, r)), Bit(Nu.n32(), H.bits(u), j), True{})) == True{} : Bool}
  hr

def le.add.r(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, Nat.add(b, c)) == True{} : Bool}:
  K.le.trans(a, b, Nat.add(b, c), h, K.le.add(b, c))

def le.false.lt(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> {Nat.is_lt(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.ft({False{} == True{} : Bool}, h)
    case 0n 1n++q:
      K.ft({Nat.is_lt(1n+q, 0n) == True{} : Bool}, h)
    case 1n++p 0n:
      {==}
    case 1n++p 1n++q:
      le.false.lt(p, q, h)

def lt.le.succ(a: Nat, b: Nat, h1: {Nat.is_lt(a, b) == True{} : Bool}, h2: {Nat.is_le(b, Nat.add(a, 1n)) == True{} : Bool}) -> {b == 1n+a : Nat}:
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
      Equal.cong(Nat, Nat, m => 1n+m, q, 1n+p, lt.le.succ(p, q, h1, h2))

# Tracking that a suffix w matches bits [i, i+n) of u
def Matches.in(+m: Nat, +u: Word(m), n: Nat, +i: Nat, w: Word(n)) -> Bool:
  match n w:
    case 0n WNil{}:
      True{}
    case 1n++p WCon{b, t}:
      beq(b, Bit(m, u, i)) && Matches.in(m, u, p, 1n+i, t)

def matches.in.shift(+m: Nat, +a: Bool, +u: Word(m), n: Nat, +i: Nat, w: Word(n)) ->
  {Matches.in(1n+m, WCon{a, u}, n, 1n+i, w) == Matches.in(m, u, n, i, w) : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      Equal.cong(Bool, Bool, r => beq(b, Bit(m, u, i)) && r,
        Matches.in(1n+m, WCon{a, u}, p, 2n+i, t), Matches.in(m, u, p, 1n+i, t),
        matches.in.shift(m, a, u, p, 1n+i, t))

def matches.in.self(m: Nat, u: Word(m)) -> {Matches.in(m, u, m, 0n, u) == True{} : Bool}:
  match m u:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      bool.and.mk(beq(b, b), Matches.in(1n+p, WCon{b, t}, p, 1n, t),
        bool.eq.refl(b),
        Equal.trans(Bool, Matches.in(1n+p, WCon{b, t}, p, 1n, t), Matches.in(p, t, p, 0n, t), True{},
          matches.in.shift(p, b, t, p, 0n, t),
          matches.in.self(p, t)))

def runbit.init.lo(c: Bool, +i: Nat, +u: U32,
  ec: {Nat.is_le(B.Le32(u), Nat.add(i, 1n)) == c : Bool},
  hlt: {Nat.is_lt(i, B.Le32(u)) == True{} : Bool}) ->
  {Bool.pick(Bool, c, Bit(Nu.n32(), H.bits(u), i), True{}) == True{} : Bool}:
  match c:
    case True{}:
      bit.len.top(Nu.n32(), i, H.bits(u), lt.le.succ(i, B.Le32(u), hlt, ec))
    case False{}:
      {==}

def runbit.init.case(b: Bool, +i: Nat, +u: U32, +eb: {Nat.is_le(B.Le32(u), i) == b : Bool}) ->
  {RunBit(i, 1n, B.Le32(u), Bit(Nu.n32(), H.bits(u), i)) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_le(B.Le32(u), i), True{}, eb) : {Bool.pick(Bool, _, Bool.not(Bit(Nu.n32(), H.bits(u), i)), Bool.pick(Bool, Nat.is_le(B.Le32(u), Nat.add(i, 1n)), Bit(Nu.n32(), H.bits(u), i), True{})) == True{} : Bool}
      %Equal.sym(Bool, Bit(Nu.n32(), H.bits(u), i), False{}, bit.len.hi(Nu.n32(), i, H.bits(u), eb)) : {Bool.not(_) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, Nat.is_le(B.Le32(u), i), False{}, eb) : {Bool.pick(Bool, _, Bool.not(Bit(Nu.n32(), H.bits(u), i)), Bool.pick(Bool, Nat.is_le(B.Le32(u), Nat.add(i, 1n)), Bit(Nu.n32(), H.bits(u), i), True{})) == True{} : Bool}
      runbit.init.lo(Nat.is_le(B.Le32(u), Nat.add(i, 1n)), i, u, {==}, le.false.lt(B.Le32(u), i, eb))

def init.run(n: Nat, +i: Nat, +u: U32, w: Word(n), +hm: {Matches.in(Nu.n32(), H.bits(u), n, i, w) == True{} : Bool}) ->
  {CheckRun(n, i, 1n, B.Le32(u), w) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      +hb = bool.eq.is(b, Bit(Nu.n32(), H.bits(u), i), bool.and.fst(beq(b, Bit(Nu.n32(), H.bits(u), i)), Matches.in(Nu.n32(), H.bits(u), p, 1n+i, t), hm))
      +ht = bool.and.snd(beq(b, Bit(Nu.n32(), H.bits(u), i)), Matches.in(Nu.n32(), H.bits(u), p, 1n+i, t), hm)
      bool.and.mk(RunBit(i, 1n, B.Le32(u), b), CheckRun(p, 1n+i, 1n, B.Le32(u), t),
        (%Equal.sym(Bool, b, Bit(Nu.n32(), H.bits(u), i), hb) : {RunBit(i, 1n, B.Le32(u), _) == True{} : Bool}; runbit.init.case(Nat.is_le(B.Le32(u), i), i, u, {==})),
        init.run(p, 1n+i, u, t, ht))

def smear.lo.branch(c: Bool, +r: Nat, +l: Nat, +u: U32, +i: Nat,
  ec: {Nat.is_le(l, Nat.add(i, r)) == c : Bool},
  +hc: {CheckRun(Nu.n32(), 0n, r, l, H.bits(u)) == True{} : Bool},
  +hl32: {Nat.is_le(l, Nu.n32()) == True{} : Bool},
  hlt: {Nat.is_lt(i, l) == True{} : Bool},
  hle: {Nat.is_le(l, Nat.add(i, Nat.add(r, r))) == True{} : Bool}) ->
  {Bool.or(Bit(Nu.n32(), H.bits(u), i), Bit(Nu.n32(), H.bits(u), Nat.add(i, r))) == True{} : Bool}:
  match c:
    case True{}:
      %Equal.sym(Bool, Bit(Nu.n32(), H.bits(u), i), True{}, at.lo(r, l, u, i, hc, hl32, hlt, ec)) :
        {Bool.or(_, Bit(Nu.n32(), H.bits(u), Nat.add(i, r))) == True{} : Bool}
      {==}
    case False{}:
      +h2 = {(%Equal.sym(Nat, Nat.add(Nat.add(i, r), r), Nat.add(i, Nat.add(r, r)), K.add.assoc(i, r, r)) : {Nat.is_le(l, _) == True{} : Bool}; hle) : {Nat.is_le(l, Nat.add(Nat.add(i, r), r)) == True{} : Bool}}
      %Equal.sym(Bool, Bit(Nu.n32(), H.bits(u), Nat.add(i, r)), True{}, at.lo(r, l, u, Nat.add(i, r), hc, hl32, le.false.lt(l, Nat.add(i, r), ec), h2)) :
        {Bool.or(Bit(Nu.n32(), H.bits(u), i), _) == True{} : Bool}
      K.or.t(Bit(Nu.n32(), H.bits(u), i))

def smear.bit.lo(c: Bool, +r: Nat, +l: Nat, +u: U32, +i: Nat,
  ec: {Nat.is_le(l, Nat.add(i, Nat.add(r, r))) == c : Bool},
  +hc: {CheckRun(Nu.n32(), 0n, r, l, H.bits(u)) == True{} : Bool},
  +hl32: {Nat.is_le(l, Nu.n32()) == True{} : Bool},
  hlt: {Nat.is_lt(i, l) == True{} : Bool}) ->
  {Bool.pick(Bool, c, Bit(Nu.n32(), H.bits(U32.or(u, O.Right(u, r))), i), True{}) == True{} : Bool}:
  match c:
    case True{}:
      %Equal.sym(Bool, Bit(Nu.n32(), H.bits(U32.or(u, O.Right(u, r))), i), Bool.or(Bit(Nu.n32(), H.bits(u), i), Bit(Nu.n32(), H.bits(O.Right(u, r)), i)),
        bit.u32.or(u, O.Right(u, r), i)) : {_ == True{} : Bool}
      %Equal.sym(Bool, Bit(Nu.n32(), H.bits(O.Right(u, r)), i), Bit(Nu.n32(), H.bits(u), Nat.add(i, r)),
        bit.right(r, u, i)) : {Bool.or(Bit(Nu.n32(), H.bits(u), i), _) == True{} : Bool}
      smear.lo.branch(Nat.is_le(l, Nat.add(i, r)), r, l, u, i, {==}, hc, hl32, hlt, ec)
    case False{}:
      {==}

def smear.bit.case(b: Bool, +r: Nat, +l: Nat, +u: U32, +i: Nat,
  +eb: {Nat.is_le(l, i) == b : Bool},
  +hc: {CheckRun(Nu.n32(), 0n, r, l, H.bits(u)) == True{} : Bool},
  +hl32: {Nat.is_le(l, Nu.n32()) == True{} : Bool}) ->
  {RunBit(i, Nat.add(r, r), l, Bit(Nu.n32(), H.bits(U32.or(u, O.Right(u, r))), i)) == True{} : Bool}:
  match b:
    case True{}:
      +v = U32.or(u, O.Right(u, r))
      %Equal.sym(Bool, Nat.is_le(l, i), True{}, eb) : {Bool.pick(Bool, _, Bool.not(Bit(Nu.n32(), H.bits(v), i)), Bool.pick(Bool, Nat.is_le(l, Nat.add(i, Nat.add(r, r))), Bit(Nu.n32(), H.bits(v), i), True{})) == True{} : Bool}
      %Equal.sym(Bool, Bit(Nu.n32(), H.bits(v), i), Bool.or(Bit(Nu.n32(), H.bits(u), i), Bit(Nu.n32(), H.bits(O.Right(u, r)), i)),
        bit.u32.or(u, O.Right(u, r), i)) : {Bool.not(_) == True{} : Bool}
      %Equal.sym(Bool, Bit(Nu.n32(), H.bits(O.Right(u, r)), i), Bit(Nu.n32(), H.bits(u), Nat.add(i, r)),
        bit.right(r, u, i)) : {Bool.not(Bool.or(Bit(Nu.n32(), H.bits(u), i), _)) == True{} : Bool}
      %Equal.sym(Bool, Bit(Nu.n32(), H.bits(u), i), False{}, at.hi(r, l, u, i, hc, eb)) : {Bool.not(Bool.or(_, Bit(Nu.n32(), H.bits(u), Nat.add(i, r)))) == True{} : Bool}
      %Equal.sym(Bool, Bit(Nu.n32(), H.bits(u), Nat.add(i, r)), False{}, at.hi(r, l, u, Nat.add(i, r), hc, le.add.r(l, i, r, eb))) : {Bool.not(_) == True{} : Bool}
      {==}
    case False{}:
      +v = U32.or(u, O.Right(u, r))
      %Equal.sym(Bool, Nat.is_le(l, i), False{}, eb) : {Bool.pick(Bool, _, Bool.not(Bit(Nu.n32(), H.bits(v), i)), Bool.pick(Bool, Nat.is_le(l, Nat.add(i, Nat.add(r, r))), Bit(Nu.n32(), H.bits(v), i), True{})) == True{} : Bool}
      smear.bit.lo(Nat.is_le(l, Nat.add(i, Nat.add(r, r))), r, l, u, i, {==}, hc, hl32, le.false.lt(l, i, eb))

def smear.step.go(n: Nat, +i: Nat, +r: Nat, +l: Nat, +u: U32, w: Word(n),
  +hc: {CheckRun(Nu.n32(), 0n, r, l, H.bits(u)) == True{} : Bool},
  +hl32: {Nat.is_le(l, Nu.n32()) == True{} : Bool},
  +hm: {Matches.in(Nu.n32(), H.bits(U32.or(u, O.Right(u, r))), n, i, w) == True{} : Bool}) ->
  {CheckRun(n, i, Nat.add(r, r), l, w) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      +v = U32.or(u, O.Right(u, r))
      +hb = bool.eq.is(b, Bit(Nu.n32(), H.bits(v), i), bool.and.fst(beq(b, Bit(Nu.n32(), H.bits(v), i)), Matches.in(Nu.n32(), H.bits(v), p, 1n+i, t), hm))
      +ht = bool.and.snd(beq(b, Bit(Nu.n32(), H.bits(v), i)), Matches.in(Nu.n32(), H.bits(v), p, 1n+i, t), hm)
      bool.and.mk(RunBit(i, Nat.add(r, r), l, b), CheckRun(p, 1n+i, Nat.add(r, r), l, t),
        (%Equal.sym(Bool, b, Bit(Nu.n32(), H.bits(v), i), hb) : {RunBit(i, Nat.add(r, r), l, _) == True{} : Bool}; smear.bit.case(Nat.is_le(l, i), r, l, u, i, {==}, hc, hl32)),
        smear.step.go(p, 1n+i, r, l, u, t, hc, hl32, ht))

def smear.step(+r: Nat, +l: Nat, +u: U32,
  +hc: {CheckRun(Nu.n32(), 0n, r, l, H.bits(u)) == True{} : Bool},
  +hl32: {Nat.is_le(l, Nu.n32()) == True{} : Bool}) ->
  {CheckRun(Nu.n32(), 0n, Nat.add(r, r), l, H.bits(U32.or(u, O.Right(u, r)))) == True{} : Bool}:
  +v = U32.or(u, O.Right(u, r))
  smear.step.go(Nu.n32(), 0n, r, l, u, H.bits(v), hc, hl32, matches.in.self(Nu.n32(), H.bits(v)))

def Smear(+x: U32) -> U32:
  +s1 = U32.or(x, O.Right(x, 1n))
  +s2 = U32.or(s1, O.Right(s1, 2n))
  +s4 = U32.or(s2, O.Right(s2, 4n))
  +s8 = U32.or(s4, O.Right(s4, 8n))
  U32.or(s8, O.Right(s8, Nu.n16()))

def smear.run32(+x: U32) -> {CheckRun(Nu.n32(), 0n, Nu.n32(), B.Le32(x), H.bits(Smear(x))) == True{} : Bool}:
  +s1 = U32.or(x, O.Right(x, 1n))
  +s2 = U32.or(s1, O.Right(s1, 2n))
  +s4 = U32.or(s2, O.Right(s2, 4n))
  +s8 = U32.or(s4, O.Right(s4, 8n))
  +hl = B.len.le(Nu.n32(), H.bits(x))
  +r1 = init.run(Nu.n32(), 0n, x, H.bits(x), matches.in.self(Nu.n32(), H.bits(x)))
  +r2 = smear.step(1n, B.Le32(x), x, r1, hl)
  +r4 = smear.step(2n, B.Le32(x), s1, r2, hl)
  +r8 = smear.step(4n, B.Le32(x), s2, r4, hl)
  +r16 = smear.step(8n, B.Le32(x), s4, r8, hl)
  smear.step(Nu.n16(), B.Le32(x), s8, r16, hl)

# Count ones of any word matching bits [i, i+n) of Smear(x)
def Matches(n: Nat, +i: Nat, +l: Nat, w: Word(n)) -> Bool:
  match n w:
    case 0n WNil{}:
      True{}
    case 1n++p WCon{b, t}:
      beq(b, Nat.is_lt(i, l)) && Matches(p, 1n+i, l, t)

def sub.step(l: Nat, i: Nat, h: {Nat.is_lt(i, l) == True{} : Bool}) -> {1n+Nat.sub(l, 1n+i) == Nat.sub(l, i) : Nat}:
  match l i:
    case 0n 0n:
      K.ff({1n == 0n : Nat}, h)
    case 0n 1n++q:
      K.ff({1n == 0n : Nat}, h)
    case 1n++p 0n:
      Equal.cong(Nat, Nat, m => 1n+m, Nat.sub(p, 0n), p, K.sub.zero(p))
    case 1n++p 1n++q:
      sub.step(p, q, h)

def sub.zero(l: Nat, i: Nat, h: {Nat.is_lt(i, l) == False{} : Bool}) -> {Nat.sub(l, i) == 0n : Nat}:
  match l i:
    case 0n 0n:
      {==}
    case 0n 1n++_:
      {==}
    case 1n++p 0n:
      K.ft({1n+p == 0n : Nat}, h)
    case 1n++p 1n++q:
      sub.zero(p, q, h)

def matches.ones.step(b: Bool, +p: Nat, +i: Nat, +l: Nat, +t: Word(p),
  eb: {b == Nat.is_lt(i, l) : Bool},
  ih: {B.Ones(p, t) == Nat.sub(l, 1n+i) : Nat}) ->
  {B.Ones(1n+p, WCon{b, t}) == Nat.sub(l, i) : Nat}:
  match b:
    case True{}:
      Equal.trans(Nat, 1n+B.Ones(p, t), 1n+Nat.sub(l, 1n+i), Nat.sub(l, i),
        Equal.cong(Nat, Nat, m => 1n+m, B.Ones(p, t), Nat.sub(l, 1n+i), ih),
        sub.step(l, i, Equal.sym(Bool, True{}, Nat.is_lt(i, l), eb)))
    case False{}:
      +hf = Equal.sym(Bool, False{}, Nat.is_lt(i, l), eb)
      +h1 = K.le.trans(l, i, 1n+i, K.lt.not(i, l, hf), K.le.succ(i, i, K.le.refl(i)))
      Equal.trans(Nat, B.Ones(p, t), Nat.sub(l, 1n+i), Nat.sub(l, i),
        ih,
        Equal.trans(Nat, Nat.sub(l, 1n+i), 0n, Nat.sub(l, i),
          sub.zero(l, 1n+i, Q.nle(l, 1n+i, h1)),
          Equal.sym(Nat, Nat.sub(l, i), 0n, sub.zero(l, i, hf))))

def matches.ones(n: Nat, +i: Nat, +l: Nat, w: Word(n),
  +hm: {Matches(n, i, l, w) == True{} : Bool},
  hlin: {Nat.is_le(l, Nat.add(i, n)) == True{} : Bool}) ->
  {B.Ones(n, w) == Nat.sub(l, i) : Nat}:
  match n w:
    case 0n WNil{}:
      +hli = {(%K.add.zero(i) : {Nat.is_le(l, _) == True{} : Bool}; hlin) : {Nat.is_le(l, i) == True{} : Bool}}
      Equal.sym(Nat, Nat.sub(l, i), 0n, sub.zero(l, i, Q.nle(l, i, hli)))
    case 1n++p WCon{+b, +t}:
      +hb = bool.eq.is(b, Nat.is_lt(i, l), bool.and.fst(beq(b, Nat.is_lt(i, l)), Matches(p, 1n+i, l, t), hm))
      +ht = bool.and.snd(beq(b, Nat.is_lt(i, l)), Matches(p, 1n+i, l, t), hm)
      +h2 = {(%K.add.succ(i, p) : {Nat.is_le(l, _) == True{} : Bool}; hlin) : {Nat.is_le(l, Nat.add(1n+i, p)) == True{} : Bool}}
      matches.ones.step(b, p, i, l, t, hb, matches.ones(p, 1n+i, l, t, ht, h2))

def bit.smear.is(b: Bool, +l: Nat, +j: Nat, +u: U32,
  eb: {Nat.is_lt(j, l) == b : Bool},
  +hc: {CheckRun(Nu.n32(), 0n, Nu.n32(), l, H.bits(u)) == True{} : Bool},
  +hl32: {Nat.is_le(l, Nu.n32()) == True{} : Bool}) ->
  {Bit(Nu.n32(), H.bits(u), j) == b : Bool}:
  match b:
    case True{}:
      +h32 = K.le.trans(l, Nu.n32(), Nat.add(j, Nu.n32()), hl32, (%K.add.comm(Nu.n32(), j) : {Nat.is_le(Nu.n32(), _) == True{} : Bool}; K.le.add(Nu.n32(), j)))
      at.lo(Nu.n32(), l, u, j, hc, hl32, eb, h32)
    case False{}:
      at.hi(Nu.n32(), l, u, j, hc, K.lt.not(j, l, eb))

def matches.pad(n: Nat, +i: Nat, +l: Nat, +u: U32, w: Word(n),
  +hc: {CheckRun(Nu.n32(), 0n, Nu.n32(), l, H.bits(u)) == True{} : Bool},
  +hl32: {Nat.is_le(l, Nu.n32()) == True{} : Bool},
  +hw: {Matches.in(Nu.n32(), H.bits(u), n, i, w) == True{} : Bool}) ->
  {Matches(n, i, l, w) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      +hb = bool.eq.is(b, Bit(Nu.n32(), H.bits(u), i), bool.and.fst(beq(b, Bit(Nu.n32(), H.bits(u), i)), Matches.in(Nu.n32(), H.bits(u), p, 1n+i, t), hw))
      +ht = bool.and.snd(beq(b, Bit(Nu.n32(), H.bits(u), i)), Matches.in(Nu.n32(), H.bits(u), p, 1n+i, t), hw)
      +eq = Equal.trans(Bool, b, Bit(Nu.n32(), H.bits(u), i), Nat.is_lt(i, l), hb, bit.smear.is(Nat.is_lt(i, l), l, i, u, {==}, hc, hl32))
      bool.and.mk(beq(b, Nat.is_lt(i, l)), Matches(p, 1n+i, l, t),
        (%Equal.sym(Bool, b, Nat.is_lt(i, l), eq) : {beq(_, Nat.is_lt(i, l)) == True{} : Bool}; bool.eq.refl(Nat.is_lt(i, l))),
        matches.pad(p, 1n+i, l, u, t, hc, hl32, ht))

def matches.shr.pad(n: Nat, +i: Nat, +u: Word(Nu.n32()), w: Word(n),
  +hw: {Matches.in(Nu.n32(), u, n, i, w) == True{} : Bool},
  hzero: {Bit(Nu.n32(), u, Nat.add(i, n)) == False{} : Bool}) ->
  {Matches.in(Nu.n32(), u, 1n+n, i, Word.shr.pad(n, w)) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      +hz = {(%K.add.zero(i) : {Bit(Nu.n32(), u, _) == False{} : Bool}; hzero) : {Bit(Nu.n32(), u, i) == False{} : Bool}}
      %Equal.sym(Bool, Bit(Nu.n32(), u, i), False{}, hz) : {beq(False{}, _) && True{} == True{} : Bool}
      {==}
    case 1n++p WCon{+b, +t}:
      +hb = bool.and.fst(beq(b, Bit(Nu.n32(), u, i)), Matches.in(Nu.n32(), u, p, 1n+i, t), hw)
      +ht = bool.and.snd(beq(b, Bit(Nu.n32(), u, i)), Matches.in(Nu.n32(), u, p, 1n+i, t), hw)
      +hz = {(%K.add.succ(i, p) : {Bit(Nu.n32(), u, _) == False{} : Bool}; hzero) : {Bit(Nu.n32(), u, Nat.add(1n+i, p)) == False{} : Bool}}
      bool.and.mk(beq(b, Bit(Nu.n32(), u, i)), Matches.in(Nu.n32(), u, 1n+p, 1n+i, Word.shr.pad(p, t)),
        hb, matches.shr.pad(p, 1n+i, u, t, ht, hz))

def matches.right1(u: U32) -> {Matches.in(Nu.n32(), H.bits(u), Nu.n32(), 1n, H.bits(O.Right(u, 1n))) == True{} : Bool}:
  match u:
    case U32{WCon{+b, +t}}:
      +hw = Equal.trans(Bool, Matches.in(Nu.n32(), WCon{b, t}, Nu.n31(), 1n, t), Matches.in(Nu.n31(), t, Nu.n31(), 0n, t), True{},
        matches.in.shift(Nu.n31(), b, t, Nu.n31(), 0n, t),
        matches.in.self(Nu.n31(), t))
      matches.shr.pad(Nu.n31(), 1n, WCon{b, t}, t, hw, bit.ge(Nu.n32(), WCon{b, t}, Nu.n32(), K.le.refl(Nu.n32())))

def sub.one.pred(l: Nat) -> {Nat.sub(l, 1n) == B.pred(l) : Nat}:
  match l:
    case 0n:
      {==}
    case 1n++p:
      K.sub.zero(p)

def u32.bits.eq(u: U32) -> {u == U32{H.bits(u)} : U32}:
  match u:
    case U32{_}:
      {==}

def log.eq(+x: U32) -> {Me.Ones(O.Right(Smear(x), 1n)) == U32.from_nat(U32.log2(x)) : U32}:
  +u = Smear(x)
  +l = B.Le32(x)
  +hl = B.len.le(Nu.n32(), H.bits(x))
  +hc = smear.run32(x)
  %Equal.sym(Nat, U32.log2(x), B.pred(l), B.log2.is(x)) : {Me.Ones(O.Right(u, 1n)) == U32.from_nat(_) : U32}
  %Equal.sym(U32, O.Right(u, 1n), U32{H.bits(O.Right(u, 1n))}, u32.bits.eq(O.Right(u, 1n))) : {Me.Ones(_) == U32.from_nat(B.pred(l)) : U32}
  Equal.trans(U32, Me.Ones(U32{H.bits(O.Right(u, 1n))}), U32.from_nat(B.Ones(Nu.n32(), H.bits(O.Right(u, 1n)))), U32.from_nat(B.pred(l)),
    ones.from(H.bits(O.Right(u, 1n))),
    Equal.cong(Nat, U32, k => U32.from_nat(k), B.Ones(Nu.n32(), H.bits(O.Right(u, 1n))), B.pred(l),
      Equal.trans(Nat, B.Ones(Nu.n32(), H.bits(O.Right(u, 1n))), Nat.sub(l, 1n), B.pred(l),
        matches.ones(Nu.n32(), 1n, l, H.bits(O.Right(u, 1n)),
          matches.pad(Nu.n32(), 1n, l, u, H.bits(O.Right(u, 1n)), hc, hl,
            matches.right1(u)),
          K.le.trans(l, Nu.n32(), Nu.n33(), hl, {==})),
        sub.one.pred(l))))
