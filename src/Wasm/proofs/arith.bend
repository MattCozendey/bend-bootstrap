import Base
import ../../Shared/shared.bend as Sd
import ./facts.bend as F

# Arithmetic
# ==========
#
# U32 additions that do not wrap, and comparisons, as Nat ones: the locals
# of a function, which the old decoder sums at most to 50000 (Wasm/i32/impl.bend) and
# the decoder checks for wraps (decode.bend).

# Nat
# ---

def B(c: Bool) -> Nat:
  match c:
    case True{}:
      1n
    case False{}:
      0n

def add.zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      %Equal.sym(Nat, Nat.add(ap, 0n), ap, add.zero(ap)) :
        {1n+_ == 1n+ap : Nat}
      {==}

def add.succ(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      %Equal.sym(Nat, Nat.add(ap, 1n+b), 1n+Nat.add(ap, b), add.succ(ap, b)) :
        {1n+_ == 1n+Nat.add(1n+ap, b) : Nat}
      {==}

def add.assoc(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      %Equal.sym(Nat, Nat.add(Nat.add(ap, b), c), Nat.add(ap, Nat.add(b, c)), add.assoc(ap, b, c)) :
        {1n+_ == Nat.add(1n+ap, Nat.add(b, c)) : Nat}
      {==}

def double.add(a: Nat, +b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      %Equal.sym(Nat, Nat.double(Nat.add(ap, b)), Nat.add(Nat.double(ap), Nat.double(b)), double.add(ap, b)) :
        {2n+_ == Nat.add(Nat.double(1n+ap), Nat.double(b)) : Nat}
      {==}

def ge.add.g1(
  +a: Nat,
  +b: Nat) ->
  Pair({Nat.is_ge(Nat.add(a, b), a) == True{} : Bool}, {Cmp.is_ge(Nat.cmp(1n+Nat.add(a, b), a)) == True{} : Bool}):
  match a:
    case 0n:
      match b:
        case 0n:
          Tuple{{==}, {==}}
        case 1n+bp:
          Tuple{{==}, {==}}
    case 1n+ap:
      Tuple{Pair.fst({Nat.is_ge(Nat.add(ap, b), ap) == True{} : Bool}, {Cmp.is_ge(Nat.cmp(1n+Nat.add(ap, b), ap)) == True{} : Bool}, ge.add.g1(ap, b)), Pair.snd({Nat.is_ge(Nat.add(ap, b), ap) == True{} : Bool}, {Cmp.is_ge(Nat.cmp(1n+Nat.add(ap, b), ap)) == True{} : Bool}, ge.add.g1(ap, b))}

def ge.add(a: Nat, b: Nat) -> {Nat.is_ge(Nat.add(a, b), a) == True{} : Bool}:
  Pair.fst({Nat.is_ge(Nat.add(a, b), a) == True{} : Bool}, {Cmp.is_ge(Nat.cmp(1n+Nat.add(a, b), a)) == True{} : Bool}, ge.add.g1(a, b))

def add.comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match b:
    case 0n:
      add.zero(a)
    case 1n+bp:
      +a = a
      %add.comm(a, bp) :
        {Nat.add(a, 1n+bp) == 1n+_ : Nat}
      add.succ(a, bp)

# Words
# -----

# the bit of a full adder, and its carry
def sum(x: Bool, +y: Bool, +c: Bool) -> Bool:
  match x:
    case False{}:
      Bool.xor(y, c)
    case True{}:
      Bool.not(Bool.xor(y, c))

def carry(x: Bool, +y: Bool, +c: Bool) -> Bool:
  match x:
    case False{}:
      Bool.and(y, c)
    case True{}:
      Bool.or(y, c)

# the carry out of the n bits of a plus b plus c
def cout(n: Nat, a: Word(n), b: Word(n), c: Bool) -> Bool:
  match n:
    case 0n:
      c
    case 1n+p:
      match a b:
        case WCon{x, at} WCon{+y, bt}:
          cout(p, at, bt, carry(x, y, c))

# the number of the bit b, then the bits of the number n
def tn(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      1n+Nat.double(n)
    case False{}:
      Nat.double(n)

def tn.eq(-p: Nat, b: Bool, t: Word(p)) -> {Word.to_nat(1n+p, WCon{b, t}) == tn(b, Word.to_nat(p, t)) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def adc.eq(-p: Nat, x: Bool, +y: Bool, +c: Bool, +at: Word(p), +bt: Word(p)) ->
  {Word.adc(1n+p, WCon{x, at}, WCon{y, bt}, False{}, c) == WCon{sum(x, y, c), Word.adc(p, at, bt, False{}, carry(x, y, c))} : Word(1n+p)}:
  match x y c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

# a full adder
def fa(x: Bool, y: Bool, c: Bool, +A: Nat, +D: Nat) ->
  {tn(sum(x, y, c), Nat.add(B(carry(x, y, c)), Nat.add(A, D))) == Nat.add(B(c), Nat.add(tn(x, A), tn(y, D))) : Nat}:
  match x y c:
    case False{} False{} False{}:
      double.add(A, D)
    case False{} False{} True{}:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.double(Nat.add(A, D)), Nat.add(Nat.double(A), Nat.double(D)), double.add(A, D))
    case False{} True{} False{}:
      %Equal.sym(Nat, Nat.add(Nat.double(A), 1n+Nat.double(D)), 1n+Nat.add(Nat.double(A), Nat.double(D)), add.succ(Nat.double(A), Nat.double(D))) :
        {1n+Nat.double(Nat.add(A, D)) == _ : Nat}
      Equal.cong(Nat, Nat, n => 1n+n, Nat.double(Nat.add(A, D)), Nat.add(Nat.double(A), Nat.double(D)), double.add(A, D))
    case False{} True{} True{}:
      %Equal.sym(Nat, Nat.add(Nat.double(A), 1n+Nat.double(D)), 1n+Nat.add(Nat.double(A), Nat.double(D)), add.succ(Nat.double(A), Nat.double(D))) :
        {2n+Nat.double(Nat.add(A, D)) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, n => 2n+n, Nat.double(Nat.add(A, D)), Nat.add(Nat.double(A), Nat.double(D)), double.add(A, D))
    case True{} False{} False{}:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.double(Nat.add(A, D)), Nat.add(Nat.double(A), Nat.double(D)), double.add(A, D))
    case True{} False{} True{}:
      Equal.cong(Nat, Nat, n => 2n+n, Nat.double(Nat.add(A, D)), Nat.add(Nat.double(A), Nat.double(D)), double.add(A, D))
    case True{} True{} False{}:
      %Equal.sym(Nat, Nat.add(Nat.double(A), 1n+Nat.double(D)), 1n+Nat.add(Nat.double(A), Nat.double(D)), add.succ(Nat.double(A), Nat.double(D))) :
        {2n+Nat.double(Nat.add(A, D)) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, n => 2n+n, Nat.double(Nat.add(A, D)), Nat.add(Nat.double(A), Nat.double(D)), double.add(A, D))
    case True{} True{} True{}:
      %Equal.sym(Nat, Nat.add(Nat.double(A), 1n+Nat.double(D)), 1n+Nat.add(Nat.double(A), Nat.double(D)), add.succ(Nat.double(A), Nat.double(D))) :
        {3n+Nat.double(Nat.add(A, D)) == 2n+_ : Nat}
      Equal.cong(Nat, Nat, n => 3n+n, Nat.double(Nat.add(A, D)), Nat.add(Nat.double(A), Nat.double(D)), double.add(A, D))

# a + b + c, of n bits, that does not carry out
def nc(n: Nat, a: Word(n), b: Word(n), +c: Bool, h: {cout(n, a, b, c) == False{} : Bool}) ->
  {Word.to_nat(n, Word.adc(n, a, b, False{}, c)) == Nat.add(B(c), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))) : Nat}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          %Equal.sym(Bool, c, False{}, h) : {0n == Nat.add(B(_), 0n) : Nat}
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          +s = sum(x, y, c)
          +k = carry(x, y, c)
          +R = Word.adc(p, at, bt, False{}, k)
          +A = Word.to_nat(p, at)
          +D = Word.to_nat(p, bt)
          %Equal.sym(Word(1n+p), Word.adc(1n+p, WCon{x, at}, WCon{y, bt}, False{}, c), WCon{s, R}, adc.eq(p, x, y, c, at, bt)) :
            {Word.to_nat(1n+p, _) == Nat.add(B(c), Nat.add(Word.to_nat(1n+p, WCon{x, at}), Word.to_nat(1n+p, WCon{y, bt}))) : Nat}
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{s, R}), tn(s, Word.to_nat(p, R)), tn.eq(p, s, R)) :
            {_ == Nat.add(B(c), Nat.add(Word.to_nat(1n+p, WCon{x, at}), Word.to_nat(1n+p, WCon{y, bt}))) : Nat}
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{x, at}), tn(x, A), tn.eq(p, x, at)) :
            {tn(s, Word.to_nat(p, R)) == Nat.add(B(c), Nat.add(_, Word.to_nat(1n+p, WCon{y, bt}))) : Nat}
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{y, bt}), tn(y, D), tn.eq(p, y, bt)) :
            {tn(s, Word.to_nat(p, R)) == Nat.add(B(c), Nat.add(tn(x, A), _)) : Nat}
          %Equal.sym(Nat, Word.to_nat(p, R), Nat.add(B(k), Nat.add(A, D)), nc(p, at, bt, k, h)) :
            {tn(s, _) == Nat.add(B(c), Nat.add(tn(x, A), tn(y, D))) : Nat}
          fa(x, y, c, A, D)

# Comparisons
# -----------

def cmp.tn(x: Bool, y: Bool, A: Nat, D: Nat) -> {Nat.cmp(tn(x, A), tn(y, D)) == Word.cmp.fin(x, y, Nat.cmp(A, D)) : Cmp}:
  match x y A D:
    case True{} True{} 0n 0n:
      {==}
    case True{} True{} 0n 1n+d:
      {==}
    case True{} True{} 1n+a 0n:
      {==}
    case True{} True{} 1n+(+a) 1n+(+d):
      cmp.tn(True{}, True{}, a, d)
    case True{} False{} 0n 0n:
      {==}
    case True{} False{} 0n 1n+d:
      {==}
    case True{} False{} 1n+a 0n:
      {==}
    case True{} False{} 1n+(+a) 1n+(+d):
      cmp.tn(True{}, False{}, a, d)
    case False{} True{} 0n 0n:
      {==}
    case False{} True{} 0n 1n+d:
      {==}
    case False{} True{} 1n+a 0n:
      {==}
    case False{} True{} 1n+(+a) 1n+(+d):
      cmp.tn(False{}, True{}, a, d)
    case False{} False{} 0n 0n:
      {==}
    case False{} False{} 0n 1n+d:
      {==}
    case False{} False{} 1n+a 0n:
      {==}
    case False{} False{} 1n+(+a) 1n+(+d):
      cmp.tn(False{}, False{}, a, d)

# words compare as their numbers
def cmp.nat(n: Nat, a: Word(n), b: Word(n)) -> {Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, b)) == Word.cmp(n, a, b) : Cmp}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{x, at}), tn(x, Word.to_nat(p, at)), tn.eq(p, x, at)) :
            {Nat.cmp(_, Word.to_nat(1n+p, WCon{y, bt})) == Word.cmp.fin(x, y, Word.cmp(p, at, bt)) : Cmp}
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{y, bt}), tn(y, Word.to_nat(p, bt)), tn.eq(p, y, bt)) :
            {Nat.cmp(tn(x, Word.to_nat(p, at)), _) == Word.cmp.fin(x, y, Word.cmp(p, at, bt)) : Cmp}
          %cmp.nat(p, at, bt) : {Nat.cmp(tn(x, Word.to_nat(p, at)), tn(y, Word.to_nat(p, bt))) == Word.cmp.fin(x, y, _) : Cmp}
          cmp.tn(x, y, Word.to_nat(p, at), Word.to_nat(p, bt))

def nlt.fin(c: Cmp, x: Bool, h: {Cmp.is_lt(c) == False{} : Bool}) -> {Cmp.is_lt(Word.cmp.fin(x, False{}, c)) == False{} : Bool}:
  match c:
    case LT{}:
      F.tf({Cmp.is_lt(Word.cmp.fin(x, False{}, LT{})) == False{} : Bool}, h)
    case EQ{}:
      match x:
        case True{}:
          {==}
        case False{}:
          {==}
    case GT{}:
      {==}

def nlt.zero(q: Nat, t: Word(q)) -> {Cmp.is_lt(Word.cmp(q, t, Word.zero(q))) == False{} : Bool}:
  match q:
    case 0n:
      match t:
        case WNil{}:
          {==}
    case 1n+(+p):
      match t:
        case WCon{x, +t2}:
          nlt.fin(Word.cmp(p, t2, Word.zero(p)), x, nlt.zero(p, t2))

def fin.le(x: Bool, y: Bool, c: Cmp, h: {Cmp.is_le(Word.cmp.fin(x, y, c)) == True{} : Bool}) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      h

def le.zero.fin(c: Cmp, x: Bool, hnl: {Cmp.is_lt(c) == False{} : Bool}, h: {Cmp.is_le(Word.cmp.fin(x, False{}, c)) == True{} : Bool}) -> {x == False{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({x == False{} : Bool}, {(%hnl : {\{False: Empty; \{True: Unit; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
    case EQ{}:
      match x:
        case False{}:
          {==}
        case True{}:
          Equal.sym(Bool, False{}, True{}, h)
    case GT{}:
      Empty.absurd({x == False{} : Bool}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})

def le.zero.w(m: Nat, w: Word(m), +h: {Cmp.is_le(Word.cmp(m, w, Word.zero(m))) == True{} : Bool}) -> {w == Word.zero(m) : Word(m)}:
  match m:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+q):
      match w:
        case WCon{+x, +t}:
          +hnl = nlt.zero(q, t)
          %Equal.sym(Bool, x, False{}, le.zero.fin(Word.cmp(q, t, Word.zero(q)), x, hnl, h)) : {WCon{_, t} == Word.zero(1n+q) : Word(1n+q)}
          %Equal.sym(Word(q), t, Word.zero(q), le.zero.w(q, t, fin.le(x, False{}, Word.cmp(q, t, Word.zero(q)), h))) : {WCon{False{}, _} == Word.zero(1n+q) : Word(1n+q)}
          {==}

# a word at most a number of k bits has its bits from k up 0
def hz(k: Nat, +m: Nat, w: Word(Nat.add(k, m)), c: Word(k), h: {Cmp.is_le(Word.cmp(Nat.add(k, m), w, Sd.Word.pad(k, m, c))) == True{} : Bool}) ->
  {w == Sd.Word.pad(k, m, Sd.Word.low(k, m, w)) : Word(Nat.add(k, m))}:
  match k:
    case 0n:
      le.zero.w(m, w, h)
    case 1n+(+q):
      match w c:
        case WCon{+x, +t} WCon{+c0, +c1}:
          %Equal.sym(Word(Nat.add(q, m)), t, Sd.Word.pad(q, m, Sd.Word.low(q, m, t)), hz(q, m, t, c1, fin.le(x, c0, Word.cmp(Nat.add(q, m), t, Sd.Word.pad(q, m, c1)), h))) :
            {WCon{x, _} == WCon{x, Sd.Word.pad(q, m, Sd.Word.low(q, m, t))} : Word(1n+Nat.add(q, m))}
          {==}

def cout.zero(m: Nat) -> {cout(m, Word.zero(m), Word.zero(m), False{}) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+mp:
      cout.zero(mp)

# numbers of k bits, as words of k + 1 + m bits, do not carry out
def cout.pad(k: Nat, +m: Nat, a: Word(k), b: Word(k), c: Bool) -> {cout(Nat.add(k, 1n+m), Sd.Word.pad(k, 1n+m, a), Sd.Word.pad(k, 1n+m, b), c) == False{} : Bool}:
  match k:
    case 0n:
      match c:
        case True{}:
          cout.zero(m)
        case False{}:
          cout.zero(m)
    case 1n+(+q):
      match a b:
        case WCon{x, at} WCon{+y, bt}:
          cout.pad(q, m, at, bt, carry(x, y, c))

# U32 numbers up to 50000
# -----------------------

def bits(u: U32) -> Word(32n):
  match u:
    case U32{w}:
      w

# a U32 at most 50000 has its bits from 16 up 0
def small(+w: Word(32n), h: {U32.is_le(U32{w}, 50000) == True{} : Bool}) -> {w == Sd.Word.pad(16n, 16n, Sd.Word.low(16n, 16n, w)) : Word(32n)}:
  hz(16n, 16n, w, Sd.Word.low(16n, 16n, bits(50000)), h)

def small.cout(+aw: Word(32n), +nw: Word(32n), ha: {U32.is_le(U32{aw}, 50000) == True{} : Bool}, hn: {U32.is_le(U32{nw}, 50000) == True{} : Bool}) ->
  {cout(32n, aw, nw, False{}) == False{} : Bool}:
  %Equal.sym(Word(32n), aw, Sd.Word.pad(16n, 16n, Sd.Word.low(16n, 16n, aw)), small(aw, ha)) : {cout(32n, _, nw, False{}) == False{} : Bool}
  %Equal.sym(Word(32n), nw, Sd.Word.pad(16n, 16n, Sd.Word.low(16n, 16n, nw)), small(nw, hn)) :
    {cout(32n, Sd.Word.pad(16n, 16n, Sd.Word.low(16n, 16n, aw)), _, False{}) == False{} : Bool}
  cout.pad(16n, 15n, Sd.Word.low(16n, 16n, aw), Sd.Word.low(16n, 16n, nw), False{})

# the sum of two U32 at most 50000 does not wrap
def add.small(+a: U32, +n: U32, ha: {U32.is_le(a, 50000) == True{} : Bool}, hn: {U32.is_le(n, 50000) == True{} : Bool}) ->
  {U32.to_nat(U32.add(a, n)) == Nat.add(U32.to_nat(a), U32.to_nat(n)) : Nat}:
  match a n:
    case U32{+aw} U32{+nw}:
      nc(32n, aw, nw, False{}, small.cout(aw, nw, ha, hn))

def ge.small(+a: U32, +n: U32, +ha: {U32.is_le(a, 50000) == True{} : Bool}, +hn: {U32.is_le(n, 50000) == True{} : Bool}) ->
  {U32.is_ge(U32.add(a, n), a) == True{} : Bool}:
  match a n:
    case U32{+aw} U32{+nw}:
      +s = Word.adc(32n, aw, nw, False{}, False{})
      %cmp.nat(32n, s, aw) : {Cmp.is_ge(_) == True{} : Bool}
      %Equal.sym(Nat, Word.to_nat(32n, s), Nat.add(Word.to_nat(32n, aw), Word.to_nat(32n, nw)), add.small(U32{aw}, U32{nw}, ha, hn)) :
        {Cmp.is_ge(Nat.cmp(_, Word.to_nat(32n, aw))) == True{} : Bool}
      ge.add(Word.to_nat(32n, aw), Word.to_nat(32n, nw))
