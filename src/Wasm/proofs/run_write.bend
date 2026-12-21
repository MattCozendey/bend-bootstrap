import Base
import ../../Shared/shared.bend as Sd
import ../shared/shared/memory.bend as Mm
import ../shared/exec.bend as Ex
import ../i32/impl.bend as Old
import ./facts.bend as F
import ./arith.bend as A
import ./decode_shrink.bend as S
import ./run_rel.bend as R
import ./run_nat.bend as Nt
import ./valid_word.bend as Vw
import ./run_inst.bend as In

# Run: the data segment's write
# =============================
#
# The model writes an active data segment (memory.bend: Wasm.Mem.write) as
# the old model does (Wasm/i32/impl.bend: Wasm.memory.init), when the segment has at
# most 2^32 - 1 bytes (In.data.write.T). Both write when offset + length, as
# numbers, is at most the memory's size in bytes; the model counts in 80-bit
# words, the old one in U32 with its wrap. Proofs keep 2^32 (dn(32n, 1n)) a
# variable: the checker would count to it in unary.

# Nat
# ---

# x * 2^k
def dn(k: Nat, x: Nat) -> Nat:
  match k:
    case 0n:
      x
    case 1n+p:
      Nat.double(dn(p, x))

# x / 2, rounded down
def half(x: Nat) -> Nat:
  match x:
    case 0n:
      0n
    case 1n+p:
      match p:
        case 0n:
          0n
        case 1n+q:
          1n+half(q)

# x / 2^k, rounded down
def hn(k: Nat, x: Nat) -> Nat:
  match k:
    case 0n:
      x
    case 1n+p:
      half(hn(p, x))

def cmp.refl(x: Nat) -> {Nat.cmp(x, x) == EQ{} : Cmp}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      cmp.refl(p)

def lt.le1(a: Nat, b: Nat) -> {Nat.is_lt(a, b) == Nat.is_le(1n+a, b) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      match q:
        case 0n:
          {==}
        case 1n+r:
          {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      lt.le1(p, q)

def lt.half(x: Nat, y: Nat) -> {Nat.is_lt(half(x), y) == Nat.is_lt(x, Nat.double(y)) : Bool}:
  match x:
    case 0n:
      match y:
        case 0n:
          {==}
        case 1n+q:
          {==}
    case 1n+p:
      match p:
        case 0n:
          match y:
            case 0n:
              {==}
            case 1n+q:
              {==}
        case 1n+r:
          match y:
            case 0n:
              {==}
            case 1n+q:
              lt.half(r, q)

def half.d(x: Nat) -> {half(Nat.double(x)) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, half(Nat.double(p)), p, half.d(p))

def half.d1(x: Nat) -> {half(1n+Nat.double(x)) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, half(1n+Nat.double(p)), p, half.d1(p))

def half.tn(b: Bool, x: Nat) -> {half(A.tn(b, x)) == x : Nat}:
  match b:
    case True{}:
      half.d1(x)
    case False{}:
      half.d(x)

def add.le(k: Nat, x: Nat, y: Nat) -> {Nat.is_le(Nat.add(k, x), Nat.add(k, y)) == Nat.is_le(x, y) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      add.le(p, x, y)

def lt.tn(b: Bool, x: Nat, y: Nat, h: {Nat.is_lt(x, y) == True{} : Bool}) -> {Nat.is_lt(A.tn(b, x), Nat.double(y)) == True{} : Bool}:
  match b x y:
    case _ _ 0n:
      F.ft({Nat.is_lt(A.tn(b, x), 0n) == True{} : Bool}, h)
    case True{} 0n 1n+q:
      {==}
    case False{} 0n 1n+q:
      {==}
    case True{} 1n+p 1n+q:
      lt.tn(True{}, p, q, h)
    case False{} 1n+p 1n+q:
      lt.tn(False{}, p, q, h)

def tn.add(s: Bool, x: Nat, y: Nat) -> {Nat.add(A.tn(s, x), Nat.double(y)) == A.tn(s, Nat.add(x, y)) : Nat}:
  match s:
    case True{}:
      Equal.sym(Nat, 1n+Nat.double(Nat.add(x, y)), 1n+Nat.add(Nat.double(x), Nat.double(y)),
        Equal.cong(Nat, Nat, n => 1n+n, Nat.double(Nat.add(x, y)), Nat.add(Nat.double(x), Nat.double(y)), A.double.add(x, y)))
    case False{}:
      Equal.sym(Nat, Nat.double(Nat.add(x, y)), Nat.add(Nat.double(x), Nat.double(y)), A.double.add(x, y))

def dn.add0(a: Nat, b: Nat, x: Nat) -> {dn(a, dn(b, x)) == dn(Nat.add(a, b), x) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => Nat.double(z), dn(p, dn(b, x)), dn(Nat.add(p, b), x), dn.add0(p, b, x))

def dn.add(a: Nat, b: Nat, c: Nat, x: Nat, e: {Nat.add(a, b) == c : Nat}) -> {dn(a, dn(b, x)) == dn(c, x) : Nat}:
  %e : {dn(a, dn(b, x)) == dn(_, x) : Nat}
  dn.add0(a, b, x)

def dn.double(k: Nat, y: Nat) -> {dn(k, Nat.double(y)) == Nat.double(dn(k, y)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => Nat.double(z), dn(p, Nat.double(y)), Nat.double(dn(p, y)), dn.double(p, y))

def dn.zero(k: Nat) -> {dn(k, 0n) == 0n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => Nat.double(z), dn(p, 0n), 0n, dn.zero(p))

def lt.double(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case _ 0n:
      F.ft({Nat.is_lt(Nat.double(a), 0n) == True{} : Bool}, h)
    case 0n 1n+q:
      {==}
    case 1n+p 1n+q:
      lt.double(p, q, h)

def dn.lt(k: Nat, +a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(dn(k, a), dn(k, b)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      lt.double(dn(p, a), dn(p, b), dn.lt(p, a, b, h))

def hn.lt(k: Nat, +x: Nat, +y: Nat) -> {Nat.is_lt(hn(k, x), y) == Nat.is_lt(x, dn(k, y)) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Bool, Nat.is_lt(half(hn(p, x)), y), Nat.is_lt(hn(p, x), Nat.double(y)), Nat.is_lt(x, Nat.double(dn(p, y))),
        lt.half(hn(p, x), y),
        Equal.trans(Bool, Nat.is_lt(hn(p, x), Nat.double(y)), Nat.is_lt(x, dn(p, Nat.double(y))), Nat.is_lt(x, Nat.double(dn(p, y))),
          hn.lt(p, x, Nat.double(y)),
          Equal.cong(Nat, Bool, z => Nat.is_lt(x, z), dn(p, Nat.double(y)), Nat.double(dn(p, y)), dn.double(p, y))))

def le.add.f(k: Nat, +l: Nat, s: Nat, h: {Nat.is_le(k, s) == False{} : Bool}) -> {Nat.is_le(Nat.add(k, l), s) == False{} : Bool}:
  match k s:
    case 0n 0n:
      F.tf({Nat.is_le(l, 0n) == False{} : Bool}, h)
    case 0n 1n+q:
      F.tf({Nat.is_le(l, 1n+q) == False{} : Bool}, h)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      le.add.f(p, l, q, h)

def lt.add.f(k: Nat, +n: Nat) -> {Nat.is_lt(Nat.add(k, n), k) == False{} : Bool}:
  match k:
    case 0n:
      match n:
        case 0n:
          {==}
        case 1n+q:
          {==}
    case 1n+p:
      lt.add.f(p, n)

def add.lt(k: Nat, x: Nat, y: Nat) -> {Nat.is_lt(Nat.add(k, x), Nat.add(k, y)) == Nat.is_lt(x, y) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      add.lt(p, x, y)

def eq0(x: Nat, h: {Nat.is_eq(x, 0n) == True{} : Bool}) -> {x == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      F.ft({1n+p == 0n : Nat}, h)

def nle.lt(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> {Nat.is_lt(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      F.tf({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 0n 1n+q:
      F.tf({Nat.is_lt(1n+q, 0n) == True{} : Bool}, h)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      nle.lt(p, q, h)

def le.antisym(a: Nat, b: Nat, h1: {Nat.is_le(a, b) == True{} : Bool}, h2: {Nat.is_le(b, a) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      F.ft({0n == 1n+q : Nat}, h2)
    case 1n+p 0n:
      F.ft({1n+p == 0n : Nat}, h1)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, p, q, le.antisym(p, q, h1, h2))

def le.succ.add(+e: Nat, t: Nat) -> {Nat.is_le(1n+Nat.add(e, t), t) == False{} : Bool}:
  match t:
    case 0n:
      {==}
    case 1n+(+q):
      %Equal.sym(Nat, Nat.add(e, 1n+q), 1n+Nat.add(e, q), A.add.succ(e, q)) : {Nat.is_le(_, q) == False{} : Bool}
      le.succ.add(e, q)

def lt.nle(q: Nat, t: Nat, h: {Nat.is_lt(q, t) == True{} : Bool}) -> {Nat.is_le(t, q) == False{} : Bool}:
  match q t:
    case _ 0n:
      F.ft({Nat.is_le(0n, q) == False{} : Bool}, h)
    case 0n 1n+t2:
      {==}
    case 1n+q2 1n+t2:
      lt.nle(q2, t2, h)

def le.f.succ(x: Nat, q: Nat, h: {Nat.is_le(x, q) == False{} : Bool}) -> {Nat.is_le(1n+x, q) == False{} : Bool}:
  match x q:
    case 0n 0n:
      F.tf({Nat.is_le(1n, 0n) == False{} : Bool}, h)
    case 0n 1n+q2:
      F.tf({Nat.is_le(1n, 1n+q2) == False{} : Bool}, h)
    case 1n+x2 0n:
      {==}
    case 1n+x2 1n+q2:
      le.f.succ(x2, q2, h)

# q < t gives e + t > q
def lt.le.add.f(+q: Nat, +t: Nat, e: Nat, h: {Nat.is_lt(q, t) == True{} : Bool}) -> {Nat.is_le(Nat.add(e, t), q) == False{} : Bool}:
  match e:
    case 0n:
      lt.nle(q, t, h)
    case 1n+(+p):
      le.f.succ(Nat.add(p, t), q, lt.le.add.f(q, t, p, h))

# Words as numbers
# ----------------

# a + b + c, of n bits, and its carry out, which counts 2^n
def adc.nat(n: Nat, a: Word(n), b: Word(n), +c: Bool) ->
  {Nat.add(Word.to_nat(n, Word.adc(n, a, b, False{}, c)), dn(n, A.B(A.cout(n, a, b, c)))) == Nat.add(A.B(c), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))) : Nat}:
  match n:
    case 0n:
      match a b c:
        case WNil{} WNil{} True{}:
          {==}
        case WNil{} WNil{} False{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          +s = A.sum(x, y, c)
          +k = A.carry(x, y, c)
          +R = Word.adc(p, at, bt, False{}, k)
          +Ap = Word.to_nat(p, at)
          +Dp = Word.to_nat(p, bt)
          +Cp = dn(p, A.B(A.cout(p, at, bt, k)))
          %Equal.sym(Word(1n+p), Word.adc(1n+p, WCon{x, at}, WCon{y, bt}, False{}, c), WCon{s, R}, A.adc.eq(p, x, y, c, at, bt)) :
            {Nat.add(Word.to_nat(1n+p, _), Nat.double(Cp)) == Nat.add(A.B(c), Nat.add(Word.to_nat(1n+p, WCon{x, at}), Word.to_nat(1n+p, WCon{y, bt}))) : Nat}
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{s, R}), A.tn(s, Word.to_nat(p, R)), A.tn.eq(p, s, R)) :
            {Nat.add(_, Nat.double(Cp)) == Nat.add(A.B(c), Nat.add(Word.to_nat(1n+p, WCon{x, at}), Word.to_nat(1n+p, WCon{y, bt}))) : Nat}
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{x, at}), A.tn(x, Ap), A.tn.eq(p, x, at)) :
            {Nat.add(A.tn(s, Word.to_nat(p, R)), Nat.double(Cp)) == Nat.add(A.B(c), Nat.add(_, Word.to_nat(1n+p, WCon{y, bt}))) : Nat}
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{y, bt}), A.tn(y, Dp), A.tn.eq(p, y, bt)) :
            {Nat.add(A.tn(s, Word.to_nat(p, R)), Nat.double(Cp)) == Nat.add(A.B(c), Nat.add(A.tn(x, Ap), _)) : Nat}
          Equal.trans(Nat, Nat.add(A.tn(s, Word.to_nat(p, R)), Nat.double(Cp)), A.tn(s, Nat.add(Word.to_nat(p, R), Cp)), Nat.add(A.B(c), Nat.add(A.tn(x, Ap), A.tn(y, Dp))),
            tn.add(s, Word.to_nat(p, R), Cp),
            Equal.trans(Nat, A.tn(s, Nat.add(Word.to_nat(p, R), Cp)), A.tn(s, Nat.add(A.B(k), Nat.add(Ap, Dp))), Nat.add(A.B(c), Nat.add(A.tn(x, Ap), A.tn(y, Dp))),
              Equal.cong(Nat, Nat, z => A.tn(s, z), Nat.add(Word.to_nat(p, R), Cp), Nat.add(A.B(k), Nat.add(Ap, Dp)), adc.nat(p, at, bt, k)),
              A.fa(x, y, c, Ap, Dp)))

# a + b + c, of n bits, that carries out
def adc.carry(+n: Nat, +a: Word(n), +b: Word(n), +c: Bool, h: {A.cout(n, a, b, c) == True{} : Bool}) ->
  {Nat.add(Word.to_nat(n, Word.adc(n, a, b, False{}, c)), dn(n, 1n)) == Nat.add(A.B(c), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))) : Nat}:
  %h :
    {Nat.add(Word.to_nat(n, Word.adc(n, a, b, False{}, c)), dn(n, A.B(_))) == Nat.add(A.B(c), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))) : Nat}
  adc.nat(n, a, b, c)

# a word of n bits is below 2^n
def lt.dn(n: Nat, w: Word(n)) -> {Nat.is_lt(Word.to_nat(n, w), dn(n, 1n)) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+b, +t}:
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{b, t}), A.tn(b, Word.to_nat(p, t)), A.tn.eq(p, b, t)) :
            {Nat.is_lt(_, Nat.double(dn(p, 1n))) == True{} : Bool}
          lt.tn(b, Word.to_nat(p, t), dn(p, 1n), lt.dn(p, t))

# a word and its complement sum to 2^n - 1
def not.nat(n: Nat, b: Word(n)) -> {1n+Nat.add(Word.to_nat(n, Word.not(n, b)), Word.to_nat(n, b)) == dn(n, 1n) : Nat}:
  match n:
    case 0n:
      match b:
        case WNil{}:
          {==}
    case 1n+(+p):
      match b:
        case WCon{x, +t}:
          match x:
            case True{}:
              +X = Word.to_nat(p, Word.not(p, t))
              +Y = Word.to_nat(p, t)
              %not.nat(p, t) : {1n+Nat.add(Nat.double(X), 1n+Nat.double(Y)) == Nat.double(_) : Nat}
              Equal.trans(Nat, 1n+Nat.add(Nat.double(X), 1n+Nat.double(Y)), 2n+Nat.add(Nat.double(X), Nat.double(Y)), 2n+Nat.double(Nat.add(X, Y)),
                Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.double(X), 1n+Nat.double(Y)), 1n+Nat.add(Nat.double(X), Nat.double(Y)), A.add.succ(Nat.double(X), Nat.double(Y))),
                Equal.cong(Nat, Nat, z => 2n+z, Nat.add(Nat.double(X), Nat.double(Y)), Nat.double(Nat.add(X, Y)),
                  Equal.sym(Nat, Nat.double(Nat.add(X, Y)), Nat.add(Nat.double(X), Nat.double(Y)), A.double.add(X, Y))))
            case False{}:
              +X = Word.to_nat(p, Word.not(p, t))
              +Y = Word.to_nat(p, t)
              %not.nat(p, t) : {2n+Nat.add(Nat.double(X), Nat.double(Y)) == Nat.double(_) : Nat}
              Equal.cong(Nat, Nat, z => 2n+z, Nat.add(Nat.double(X), Nat.double(Y)), Nat.double(Nat.add(X, Y)),
                Equal.sym(Nat, Nat.double(Nat.add(X, Y)), Nat.add(Nat.double(X), Nat.double(Y)), A.double.add(X, Y)))

def adc.not.con(+p: Nat, +at: Word(p), +bt: Word(p), sk: Bool & Bool,
  ih: @k: Bool -> {Word.adc(p, at, bt, True{}, k) == Word.adc(p, at, Word.not(p, bt), False{}, k) : Word(p)}) ->
  {Word.adc.con(p, at, bt, True{}, sk) == Word.adc.con(p, at, Word.not(p, bt), False{}, sk) : Word(1n+p)}:
  match sk:
    case (+s, +k):
      Equal.cong(Word(p), Word(1n+p), w => WCon{s, w}, Word.adc(p, at, bt, True{}, k), Word.adc(p, at, Word.not(p, bt), False{}, k), ih(k))

# a - b - borrow is a + (not b) + carry
def adc.not(n: Nat, a: Word(n), b: Word(n), +c: Bool) -> {Word.adc(n, a, b, True{}, c) == Word.adc(n, a, Word.not(n, b), False{}, c) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          adc.not.con(p, at, bt, Bool.full_add(x, Bool.not(y), c), k => adc.not(p, at, bt, k))

def pre(x: Nat) -> Nat:
  match x:
    case 0n:
      0n
    case 1n+p:
      p

def add.cancel(c: Nat, +x: Nat, +y: Nat, h: {Nat.add(c, x) == Nat.add(c, y) : Nat}) -> {x == y : Nat}:
  match c:
    case 0n:
      h
    case 1n+p:
      add.cancel(p, x, y, Equal.cong(Nat, Nat, z => pre(z), 1n+Nat.add(p, x), 1n+Nat.add(p, y), h))

def lt.le.absurd(a: Nat, b: Nat, h1: {Nat.is_lt(a, b) == True{} : Bool}, h2: {Nat.is_le(b, a) == True{} : Bool}) -> Empty:
  match a b:
    case _ 0n:
      F.ft(Empty, h1)
    case 0n 1n+q:
      F.ft(Empty, h2)
    case 1n+p 1n+q:
      lt.le.absurd(p, q, h1, h2)

# r + 2^n = 1 + a + nb and 1 + nb + b = 2^n give r + b = a
def sub.t(+R: Nat, +Av: Nat, +NB: Nat, +Bv: Nat, +T: Nat,
  h1: {Nat.add(R, T) == Nat.add(A.B(True{}), Nat.add(Av, NB)) : Nat}, h2: {1n+Nat.add(NB, Bv) == T : Nat}
) -> {Nat.add(R, Bv) == Av : Nat}:
  +h1b : {Nat.add(R, 1n+Nat.add(NB, Bv)) == 1n+Nat.add(Av, NB) : Nat} =
    (%Equal.sym(Nat, 1n+Nat.add(NB, Bv), T, h2) : {Nat.add(R, _) == 1n+Nat.add(Av, NB) : Nat}
     h1)
  +hc : {1n+Nat.add(NB, Nat.add(R, Bv)) == 1n+Nat.add(NB, Av) : Nat} =
    (%A.add.comm(Av, NB) : {1n+Nat.add(NB, Nat.add(R, Bv)) == 1n+_ : Nat}
     %A.add.assoc(NB, R, Bv) : {1n+_ == 1n+Nat.add(Av, NB) : Nat}
     %A.add.comm(R, NB) : {1n+Nat.add(_, Bv) == 1n+Nat.add(Av, NB) : Nat}
     %Equal.sym(Nat, Nat.add(Nat.add(R, NB), Bv), Nat.add(R, Nat.add(NB, Bv)), A.add.assoc(R, NB, Bv)) : {1n+_ == 1n+Nat.add(Av, NB) : Nat}
     %A.add.succ(R, Nat.add(NB, Bv)) : {_ == 1n+Nat.add(Av, NB) : Nat}
     h1b)
  add.cancel(1n+NB, Nat.add(R, Bv), Av, hc)

# r = 1 + a + nb below 2^n = 1 + nb + b gives a < b
def sub.f(+R: Nat, +Av: Nat, +NB: Nat, +Bv: Nat, +T: Nat,
  h1: {Nat.add(R, 0n) == Nat.add(A.B(True{}), Nat.add(Av, NB)) : Nat}, h2: {1n+Nat.add(NB, Bv) == T : Nat},
  hlt: {Nat.is_lt(R, T) == True{} : Bool}, hle: {Nat.is_le(Bv, Av) == True{} : Bool}
) -> Empty:
  +hr : {R == 1n+Nat.add(Av, NB) : Nat} = Equal.trans(Nat, R, Nat.add(R, 0n), 1n+Nat.add(Av, NB), Equal.sym(Nat, Nat.add(R, 0n), R, A.add.zero(R)), h1)
  +hx : {Nat.is_lt(Nat.add(NB, Av), Nat.add(NB, Bv)) == True{} : Bool} =
    (%A.add.comm(Av, NB) : {Nat.is_lt(_, Nat.add(NB, Bv)) == True{} : Bool}
     %hr : {Nat.is_lt(_, 1n+Nat.add(NB, Bv)) == True{} : Bool}
     %Equal.sym(Nat, 1n+Nat.add(NB, Bv), T, h2) : {Nat.is_lt(R, _) == True{} : Bool}
     hlt)
  lt.le.absurd(Av, Bv, Equal.trans(Bool, Nat.is_lt(Av, Bv), Nat.is_lt(Nat.add(NB, Av), Nat.add(NB, Bv)), True{},
    Equal.sym(Bool, Nat.is_lt(Nat.add(NB, Av), Nat.add(NB, Bv)), Nat.is_lt(Av, Bv), add.lt(NB, Av, Bv)), hx), hle)

def sub.co(+n: Nat, +a: Word(n), +b: Word(n), co: Bool,
  eco: {A.cout(n, a, Word.not(n, b), True{}) == co : Bool},
  h: {Nat.is_le(Word.to_nat(n, b), Word.to_nat(n, a)) == True{} : Bool}
) -> {Nat.add(Word.to_nat(n, Word.adc(n, a, Word.not(n, b), False{}, True{})), Word.to_nat(n, b)) == Word.to_nat(n, a) : Nat}:
  match co:
    case True{}:
      +R = Word.to_nat(n, Word.adc(n, a, Word.not(n, b), False{}, True{}))
      +NB = Word.to_nat(n, Word.not(n, b))
      +Av = Word.to_nat(n, a)
      +Bv = Word.to_nat(n, b)
      sub.t(R, Av, NB, Bv, dn(n, 1n),
        (%eco : {Nat.add(R, dn(n, A.B(_))) == Nat.add(A.B(True{}), Nat.add(Av, NB)) : Nat}
         adc.nat(n, a, Word.not(n, b), True{})),
        not.nat(n, b))
    case False{}:
      +R = Word.to_nat(n, Word.adc(n, a, Word.not(n, b), False{}, True{}))
      +NB = Word.to_nat(n, Word.not(n, b))
      +Av = Word.to_nat(n, a)
      +Bv = Word.to_nat(n, b)
      Empty.absurd({Nat.add(R, Bv) == Av : Nat}, sub.f(R, Av, NB, Bv, dn(n, 1n),
        (%dn.zero(n) : {Nat.add(R, _) == Nat.add(A.B(True{}), Nat.add(Av, NB)) : Nat}
         %eco : {Nat.add(R, dn(n, A.B(_))) == Nat.add(A.B(True{}), Nat.add(Av, NB)) : Nat}
         adc.nat(n, a, Word.not(n, b), True{})),
        not.nat(n, b), lt.dn(n, Word.adc(n, a, Word.not(n, b), False{}, True{})), h))

# a - b, when b is at most a
def sub.nat(+n: Nat, +a: Word(n), +b: Word(n), h: {Nat.is_le(Word.to_nat(n, b), Word.to_nat(n, a)) == True{} : Bool}) ->
  {Nat.add(Word.to_nat(n, Word.sub(n, a, b)), Word.to_nat(n, b)) == Word.to_nat(n, a) : Nat}:
  %Equal.sym(Word(n), Word.adc(n, a, b, True{}, True{}), Word.adc(n, a, Word.not(n, b), False{}, True{}), adc.not(n, a, b, True{})) :
    {Nat.add(Word.to_nat(n, _), Word.to_nat(n, b)) == Word.to_nat(n, a) : Nat}
  sub.co(n, a, b, A.cout(n, a, Word.not(n, b), True{}), {==}, h)

def some.inj(-A: Data, -a: A, -b: A, e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, z => Maybe.default(&2, A, z, a), Some{a}, Some{b}, e)

# the word of n bits 1
def ones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, ones(p)}

def fin.tt(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, True{}, c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def fin.le1(x: Bool, c: Cmp, h: {Cmp.is_le(c) == True{} : Bool}) -> {Cmp.is_le(Word.cmp.fin(x, True{}, c)) == True{} : Bool}:
  match x c:
    case _ LT{}:
      {==}
    case True{} EQ{}:
      {==}
    case False{} EQ{}:
      {==}
    case _ GT{}:
      F.ft({Cmp.is_le(Word.cmp.fin(x, True{}, GT{})) == True{} : Bool}, h)

# w + 1 is one more than w, when w is not all 1
def inc.nat(n: Nat, w: Word(n), h: {Cmp.is_eq(Word.cmp(n, w, ones(n))) == False{} : Bool}) -> {Word.to_nat(n, Word.inc(n, w)) == 1n+Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          F.tf({Word.to_nat(0n, Word.inc(0n, WNil{})) == 1n+Word.to_nat(0n, WNil{}) : Nat}, h)
    case 1n+(+p):
      match w:
        case WCon{b, +t}:
          match b:
            case False{}:
              {==}
            case True{}:
              Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(p, Word.inc(p, t)), 1n+Word.to_nat(p, t),
                inc.nat(p, t, Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, t, ones(p))), Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, t, ones(p)))), False{},
                  Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, t, ones(p)))), Cmp.is_eq(Word.cmp(p, t, ones(p))), fin.tt(Word.cmp(p, t, ones(p)))), h)))

def le.ones0(n: Nat, b: Word(n)) -> {Cmp.is_le(Word.cmp(n, b, ones(n))) == True{} : Bool}:
  match n:
    case 0n:
      match b:
        case WNil{}:
          {==}
    case 1n+(+p):
      match b:
        case WCon{x, +t}:
          fin.le1(x, Word.cmp(p, t, ones(p)), le.ones0(p, t))

# every word is at most the word of all 1
def le.ones(+n: Nat, +a: Word(n), +b: Word(n), h: {Cmp.is_eq(Word.cmp(n, a, ones(n))) == True{} : Bool}) -> {Cmp.is_le(Word.cmp(n, b, a)) == True{} : Bool}:
  %Equal.sym(Word(n), a, ones(n), F.Word.cmp_eq(n, a, ones(n), h)) : {Cmp.is_le(Word.cmp(n, b, _)) == True{} : Bool}
  le.ones0(n, b)

def pn.of(p: Nat, +t: Word(p), m: Maybe<&2, Word(p)>, +em: {Mm.Word.pred(p, t) == m : Maybe<&2, Word(p)>},
  e: {Mm.Word.pred.of(p, m) == None{} : Maybe<&2, Word(1n+p)>},
  ih: {Mm.Word.pred(p, t) == None{} : Maybe<&2, Word(p)>} -> {Word.to_nat(p, t) == 0n : Nat}
) -> {Nat.double(Word.to_nat(p, t)) == 0n : Nat}:
  match m:
    case None{}:
      Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(p, t), 0n, ih(em))
    case Some{v}:
      F.none.some(Word(1n+p), {Nat.double(Word.to_nat(p, t)) == 0n : Nat}, WCon{True{}, v}, Equal.sym(Maybe<&2, Word(1n+p)>, Some{WCon{True{}, v}}, None{}, e))

# a word whose predecessor is None is 0
def pred.none(n: Nat, w: Word(n), e: {Mm.Word.pred(n, w) == None{} : Maybe<&2, Word(n)>}) -> {Word.to_nat(n, w) == 0n : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{b, +t}:
          match b:
            case True{}:
              F.none.some(Word(1n+p), {Word.to_nat(1n+p, WCon{True{}, t}) == 0n : Nat}, WCon{False{}, t},
                Equal.sym(Maybe<&2, Word(1n+p)>, Some{WCon{False{}, t}}, None{}, e))
            case False{}:
              pn.of(p, t, Mm.Word.pred(p, t), {==}, e, e2 => pred.none(p, t, e2))

def ps.of(+p: Nat, +t: Word(p), +v: Word(1n+p), m: Maybe<&2, Word(p)>, +em: {Mm.Word.pred(p, t) == m : Maybe<&2, Word(p)>},
  e: {Mm.Word.pred.of(p, m) == Some{v} : Maybe<&2, Word(1n+p)>},
  ih: @u: Word(p) -> {Mm.Word.pred(p, t) == Some{u} : Maybe<&2, Word(p)>} -> {Word.to_nat(p, t) == 1n+Word.to_nat(p, u) : Nat}
) -> {Nat.double(Word.to_nat(p, t)) == 1n+Word.to_nat(1n+p, v) : Nat}:
  match m:
    case None{}:
      F.none.some(Word(1n+p), {Nat.double(Word.to_nat(p, t)) == 1n+Word.to_nat(1n+p, v) : Nat}, v, e)
    case Some{+u}:
      %some.inj(Word(1n+p), WCon{True{}, u}, v, e) : {Nat.double(Word.to_nat(p, t)) == 1n+Word.to_nat(1n+p, _) : Nat}
      Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(p, t), 1n+Word.to_nat(p, u), ih(u, em))

# a word whose predecessor is v is one more than v
def pred.some(n: Nat, w: Word(n), +v: Word(n), e: {Mm.Word.pred(n, w) == Some{v} : Maybe<&2, Word(n)>}) -> {Word.to_nat(n, w) == 1n+Word.to_nat(n, v) : Nat}:
  match n:
    case 0n:
      F.none.some(Word(0n), {Word.to_nat(0n, w) == 1n+Word.to_nat(0n, v) : Nat}, v, e)
    case 1n+(+p):
      match w:
        case WCon{b, +t}:
          match b:
            case True{}:
              %some.inj(Word(1n+p), WCon{False{}, t}, v, e) : {Word.to_nat(1n+p, WCon{True{}, t}) == 1n+Word.to_nat(1n+p, _) : Nat}
              {==}
            case False{}:
              ps.of(p, t, v, Mm.Word.pred(p, t), {==}, e, u => e2 => pred.some(p, t, u, e2))

# the low bits of w + 1 are the low bits of w, plus 1
def low.inc(n: Nat, +m: Nat, w: Word(Nat.add(n, m))) -> {Word.inc(n, Sd.Word.low(n, m, w)) == Sd.Word.low(n, m, Word.inc(Nat.add(n, m), w)) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      match w:
        case WCon{b, +t}:
          match b:
            case False{}:
              {==}
            case True{}:
              Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.inc(p, Sd.Word.low(p, m, t)), Sd.Word.low(p, m, Word.inc(Nat.add(p, m), t)), low.inc(p, m, t))

# the model's byte write, at the low d bits of w, is the old one's
def setgo.old(d: Nat, +k: Nat, w: Word(Nat.add(d, k)), m: Mm.Wasm.Bytes, +b: Word(8n)) ->
  {R.old.bytes(Mm.Wasm.Bytes.set.go(d, k, w, m, b)) == Old.Wasm.Bytes.set(d, Sd.Word.low(d, k, w), R.old.bytes(m), b) : Old.Wasm.Bytes}:
  match d:
    case 0n:
      {==}
    case 1n+(+p):
      match w:
        case WCon{bit, +t}:
          match bit m:
            case False{} Mm.Wasm.Bytes.node{+lo, +hi}:
              %setgo.old(p, k, t, lo, b) :
                {Old.Wasm.Bytes.node{R.old.bytes(Mm.Wasm.Bytes.set.go(p, k, t, lo, b)), R.old.bytes(hi)} == Old.Wasm.Bytes.node{_, R.old.bytes(hi)} : Old.Wasm.Bytes}
              {==}
            case False{} Mm.Wasm.Bytes.zero{}:
              %setgo.old(p, k, t, Mm.Wasm.Bytes.zero{}, b) :
                {Old.Wasm.Bytes.node{R.old.bytes(Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b)), Old.Wasm.Bytes.zero{}} == Old.Wasm.Bytes.node{_, Old.Wasm.Bytes.zero{}} : Old.Wasm.Bytes}
              {==}
            case False{} Mm.Wasm.Bytes.byte{x}:
              %setgo.old(p, k, t, Mm.Wasm.Bytes.zero{}, b) :
                {Old.Wasm.Bytes.node{R.old.bytes(Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b)), Old.Wasm.Bytes.zero{}} == Old.Wasm.Bytes.node{_, Old.Wasm.Bytes.zero{}} : Old.Wasm.Bytes}
              {==}
            case True{} Mm.Wasm.Bytes.node{+lo, +hi}:
              %setgo.old(p, k, t, hi, b) :
                {Old.Wasm.Bytes.node{R.old.bytes(lo), R.old.bytes(Mm.Wasm.Bytes.set.go(p, k, t, hi, b))} == Old.Wasm.Bytes.node{R.old.bytes(lo), _} : Old.Wasm.Bytes}
              {==}
            case True{} Mm.Wasm.Bytes.zero{}:
              %setgo.old(p, k, t, Mm.Wasm.Bytes.zero{}, b) :
                {Old.Wasm.Bytes.node{Old.Wasm.Bytes.zero{}, R.old.bytes(Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b))} == Old.Wasm.Bytes.node{Old.Wasm.Bytes.zero{}, _} : Old.Wasm.Bytes}
              {==}
            case True{} Mm.Wasm.Bytes.byte{x}:
              %setgo.old(p, k, t, Mm.Wasm.Bytes.zero{}, b) :
                {Old.Wasm.Bytes.node{Old.Wasm.Bytes.zero{}, R.old.bytes(Mm.Wasm.Bytes.set.go(p, k, t, Mm.Wasm.Bytes.zero{}, b))} == Old.Wasm.Bytes.node{Old.Wasm.Bytes.zero{}, _} : Old.Wasm.Bytes}
              {==}

# a 0 bit on top adds nothing
def shrpad.nat(n: Nat, w: Word(n)) -> {Word.to_nat(1n+n, Word.shr.pad(n, w)) == Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{b, +t}:
          match b:
            case True{}:
              %shrpad.nat(p, t) : {1n+Nat.double(Word.to_nat(1n+p, Word.shr.pad(p, t))) == 1n+Nat.double(_) : Nat}
              {==}
            case False{}:
              %shrpad.nat(p, t) : {Nat.double(Word.to_nat(1n+p, Word.shr.pad(p, t))) == Nat.double(_) : Nat}
              {==}

def u32.shr(x: U32) -> {U32.to_nat(U32.shr(x)) == half(U32.to_nat(x)) : Nat}:
  match x:
    case U32{w}:
      match w:
        case WCon{+b, +t}:
          %Equal.sym(Nat, Word.to_nat(32n, WCon{b, t}), A.tn(b, Word.to_nat(31n, t)), A.tn.eq(31n, b, t)) :
            {Word.to_nat(32n, Word.shr.pad(31n, t)) == half(_) : Nat}
          Equal.trans(Nat, Word.to_nat(32n, Word.shr.pad(31n, t)), Word.to_nat(31n, t), half(A.tn(b, Word.to_nat(31n, t))),
            shrpad.nat(31n, t), Equal.sym(Nat, half(A.tn(b, Word.to_nat(31n, t))), Word.to_nat(31n, t), half.tn(b, Word.to_nat(31n, t))))

def u32.shrn(+x: U32, k: Nat) -> {U32.to_nat(U32.shrn(x, k)) == hn(k, U32.to_nat(x)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, U32.to_nat(U32.shr(U32.shrn(x, p))), half(U32.to_nat(U32.shrn(x, p))), half(hn(p, U32.to_nat(x))),
        u32.shr(U32.shrn(x, p)), Equal.cong(Nat, Nat, z => half(z), U32.to_nat(U32.shrn(x, p)), hn(p, U32.to_nat(x)), u32.shrn(x, p)))

# the size in bytes of min pages is min * 2^16
def size.nat(min: Word(64n)) -> {Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(min)) == dn(16n, Word.to_nat(64n, min)) : Nat}:
  {==}

# U32 compare as their numbers
def u32.lt(a: U32, b: U32) -> {U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %A.cmp.nat(32n, x, y) : {Cmp.is_lt(_) == Nat.is_lt(Word.to_nat(32n, x), Word.to_nat(32n, y)) : Bool}
      {==}

def u32.le(a: U32, b: U32) -> {U32.is_le(a, b) == Nat.is_le(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %A.cmp.nat(32n, x, y) : {Cmp.is_le(_) == Nat.is_le(Word.to_nat(32n, x), Word.to_nat(32n, y)) : Bool}
      {==}

def u32.zero(a: U32) -> {U32.is_zero(a) == Nat.is_eq(U32.to_nat(a), 0n) : Bool}:
  match a:
    case U32{+x}:
      %A.cmp.nat(32n, x, Nt.u32.bits(0)) : {Cmp.is_eq(_) == Nat.is_eq(Word.to_nat(32n, x), 0n) : Bool}
      {==}

def u32.eq.nat(a: U32, b: U32) -> {U32.is_eq(a, b) == Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %A.cmp.nat(32n, x, y) : {Cmp.is_eq(_) == Nat.is_eq(Word.to_nat(32n, x), Word.to_nat(32n, y)) : Bool}
      {==}

# U32 of the same number are equal
def u32.of.nat(+a: U32, +b: U32, h: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  F.u32.eq(a, b, (%Equal.sym(Bool, U32.is_eq(a, b), Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), u32.eq.nat(a, b)) : {_ == True{} : Bool}
    %h : {Nat.is_eq(U32.to_nat(a), _) == True{} : Bool}
    %Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(a)), EQ{}, cmp.refl(U32.to_nat(a))) : {Cmp.is_eq(_) == True{} : Bool}
    {==}))

# The old length
# --------------

def le.add1.f(a: Nat, +l: Nat) -> {Nat.is_le(Nat.add(a, 1n+l), a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      le.add1.f(p, l)

def len32.if(a: U32, b: U32, +rest: List<&2, Word(8n)>, z: Bool, ez: {U32.is_eq(a, 4294967295) == z : Bool},
  h: {Nat.add(U32.to_nat(a), 1n+F.len(rest)) == U32.to_nat(b) : Nat},
  ih: @c: U32 -> {Nat.add(U32.to_nat(c), F.len(rest)) == U32.to_nat(b) : Nat} -> {Old.Wasm.length32.go(rest, c) == Some{b} : Maybe<&2, U32>}
) -> {Old.Wasm.length32.if(z, u => Old.Wasm.length32.go(rest, U32.inc(a))) == Some{b} : Maybe<&2, U32>}:
  match a b:
    case U32{+aw} U32{+bw}:
      match z:
        case True{}:
          +A = Word.to_nat(32n, aw)
          +L = F.len(rest)
          +hle : {Nat.is_le(Word.to_nat(32n, bw), A) == True{} : Bool} =
            (%Equal.sym(Cmp, Nat.cmp(Word.to_nat(32n, bw), A), Word.cmp(32n, bw, aw), A.cmp.nat(32n, bw, aw)) : {Cmp.is_le(_) == True{} : Bool}
             le.ones(32n, aw, bw, ez))
          +hle2 : {Nat.is_le(Nat.add(A, 1n+L), A) == True{} : Bool} =
            (%Equal.sym(Nat, Nat.add(A, 1n+L), Word.to_nat(32n, bw), h) : {Nat.is_le(_, A) == True{} : Bool}
             hle)
          F.ft({Old.Wasm.length32.if(True{}, u => Old.Wasm.length32.go(rest, U32.inc(U32{aw}))) == Some{U32{bw}} : Maybe<&2, U32>},
            Equal.trans(Bool, False{}, Nat.is_le(Nat.add(A, 1n+L), A), True{}, Equal.sym(Bool, Nat.is_le(Nat.add(A, 1n+L), A), False{}, le.add1.f(A, L)), hle2))
        case False{}:
          +A = Word.to_nat(32n, aw)
          +L = F.len(rest)
          +B = Word.to_nat(32n, bw)
          ih(U32.inc(U32{aw}),
            (%Equal.sym(Nat, Word.to_nat(32n, Word.inc(32n, aw)), 1n+A, inc.nat(32n, aw, ez)) : {Nat.add(_, L) == B : Nat}
             Equal.trans(Nat, 1n+Nat.add(A, L), Nat.add(A, 1n+L), B, Equal.sym(Nat, Nat.add(A, 1n+L), 1n+Nat.add(A, L), A.add.succ(A, L)), h)))

def len32.go(xs: List<&2, Word(8n)>, +a: U32, +b: U32, h: {Nat.add(U32.to_nat(a), F.len(xs)) == U32.to_nat(b) : Nat}) ->
  {Old.Wasm.length32.go(xs, a) == Some{b} : Maybe<&2, U32>}:
  match xs:
    case Nil{}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, a, b,
        u32.of.nat(a, b, Equal.trans(Nat, U32.to_nat(a), Nat.add(U32.to_nat(a), 0n), U32.to_nat(b), Equal.sym(Nat, Nat.add(U32.to_nat(a), 0n), U32.to_nat(a), A.add.zero(U32.to_nat(a))), h)))
    case Con{x, +rest}:
      len32.if(a, b, rest, U32.is_eq(a, 4294967295), {==}, h, c => hc => len32.go(rest, c, b, hc))

# bytes as many as a U32 counts: length32 counts them
def len32(bs: List<&2, Word(8n)>, +n: U32, hn: {List.length(&2, Word(8n), bs) == U32.to_nat(n) : Nat}) -> {Old.Wasm.length32(bs) == Some{n} : Maybe<&2, U32>}:
  len32.go(bs, 0, n, hn)

# The model's write
# -----------------

def go.none(xs: List<&2, Word(8n)>, +a: Word(64n), +m: Mm.Wasm.Bytes) -> {Mm.Wasm.Mem.write.go(xs, None{}, False{}, a, m) == None{} : Maybe<&2, Mm.Wasm.Bytes>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      {==}

def go.step(+rest: List<&2, Word(8n)>, +x: Word(8n), +r: Word(80n), pr: Maybe<&2, Word(80n)>, +a: Word(64n), +m: Mm.Wasm.Bytes,
  +p: U32, +lim: U32, +gs: List<&2, Bool>, epr: {Mm.Word.pred(80n, r) == pr : Maybe<&2, Word(80n)>},
  ih: @r2: Word(80n) -> {Maybe.map(&2, Mm.Wasm.Bytes, Old.Wasm.Memory, b => Old.Wasm.Memory{p, lim, gs, R.old.bytes(b)},
      Mm.Wasm.Mem.write.go(rest, Some{r2}, False{}, Word.inc(64n, a), Mm.Wasm.Bytes.set(False{}, a, m, x))) ==
    Old.Wasm.memory.init.if(Nat.is_le(F.len(rest), Word.to_nat(80n, r2)), p, lim, gs,
      Old.Wasm.write.bytes(rest, U32{Sd.Word.low(32n, 32n, Word.inc(64n, a))}, R.old.bytes(Mm.Wasm.Bytes.set(False{}, a, m, x)))) : Maybe<&2, Old.Wasm.Memory>}
) -> {Maybe.map(&2, Mm.Wasm.Bytes, Old.Wasm.Memory, b => Old.Wasm.Memory{p, lim, gs, R.old.bytes(b)},
      Mm.Wasm.Mem.write.go(rest, pr, False{}, Word.inc(64n, a), Mm.Wasm.Bytes.set(False{}, a, m, x))) ==
    Old.Wasm.memory.init.if(Nat.is_le(1n+F.len(rest), Word.to_nat(80n, r)), p, lim, gs,
      Old.Wasm.write.bytes(rest, U32.inc(U32{Sd.Word.low(32n, 32n, a)}), Old.Wasm.write8(R.old.bytes(m), U32{Sd.Word.low(32n, 32n, a)}, x))) : Maybe<&2, Old.Wasm.Memory>}:
  match pr:
    case None{}:
      %Equal.sym(Maybe<&2, Mm.Wasm.Bytes>, Mm.Wasm.Mem.write.go(rest, None{}, False{}, Word.inc(64n, a), Mm.Wasm.Bytes.set(False{}, a, m, x)), None{},
        go.none(rest, Word.inc(64n, a), Mm.Wasm.Bytes.set(False{}, a, m, x))) :
        {Maybe.map(&2, Mm.Wasm.Bytes, Old.Wasm.Memory, b => Old.Wasm.Memory{p, lim, gs, R.old.bytes(b)}, _) ==
          Old.Wasm.memory.init.if(Nat.is_le(1n+F.len(rest), Word.to_nat(80n, r)), p, lim, gs,
            Old.Wasm.write.bytes(rest, U32.inc(U32{Sd.Word.low(32n, 32n, a)}), Old.Wasm.write8(R.old.bytes(m), U32{Sd.Word.low(32n, 32n, a)}, x))) : Maybe<&2, Old.Wasm.Memory>}
      %Equal.sym(Nat, Word.to_nat(80n, r), 0n, pred.none(80n, r, epr)) :
        {None{} == Old.Wasm.memory.init.if(Nat.is_le(1n+F.len(rest), _), p, lim, gs,
            Old.Wasm.write.bytes(rest, U32.inc(U32{Sd.Word.low(32n, 32n, a)}), Old.Wasm.write8(R.old.bytes(m), U32{Sd.Word.low(32n, 32n, a)}, x))) : Maybe<&2, Old.Wasm.Memory>}
      {==}
    case Some{+r2}:
      %Equal.sym(Nat, Word.to_nat(80n, r), 1n+Word.to_nat(80n, r2), pred.some(80n, r, r2, epr)) :
        {Maybe.map(&2, Mm.Wasm.Bytes, Old.Wasm.Memory, b => Old.Wasm.Memory{p, lim, gs, R.old.bytes(b)},
            Mm.Wasm.Mem.write.go(rest, Some{r2}, False{}, Word.inc(64n, a), Mm.Wasm.Bytes.set(False{}, a, m, x))) ==
          Old.Wasm.memory.init.if(Nat.is_le(1n+F.len(rest), _), p, lim, gs,
            Old.Wasm.write.bytes(rest, U32.inc(U32{Sd.Word.low(32n, 32n, a)}), Old.Wasm.write8(R.old.bytes(m), U32{Sd.Word.low(32n, 32n, a)}, x))) : Maybe<&2, Old.Wasm.Memory>}
      %Equal.sym(Word(32n), Word.inc(32n, Sd.Word.low(32n, 32n, a)), Sd.Word.low(32n, 32n, Word.inc(64n, a)), low.inc(32n, 32n, a)) :
        {Maybe.map(&2, Mm.Wasm.Bytes, Old.Wasm.Memory, b => Old.Wasm.Memory{p, lim, gs, R.old.bytes(b)},
            Mm.Wasm.Mem.write.go(rest, Some{r2}, False{}, Word.inc(64n, a), Mm.Wasm.Bytes.set(False{}, a, m, x))) ==
          Old.Wasm.memory.init.if(Nat.is_le(F.len(rest), Word.to_nat(80n, r2)), p, lim, gs,
            Old.Wasm.write.bytes(rest, U32{_}, Old.Wasm.write8(R.old.bytes(m), U32{Sd.Word.low(32n, 32n, a)}, x))) : Maybe<&2, Old.Wasm.Memory>}
      %setgo.old(32n, 32n, a, m, x) :
        {Maybe.map(&2, Mm.Wasm.Bytes, Old.Wasm.Memory, b => Old.Wasm.Memory{p, lim, gs, R.old.bytes(b)},
            Mm.Wasm.Mem.write.go(rest, Some{r2}, False{}, Word.inc(64n, a), Mm.Wasm.Bytes.set(False{}, a, m, x))) ==
          Old.Wasm.memory.init.if(Nat.is_le(F.len(rest), Word.to_nat(80n, r2)), p, lim, gs,
            Old.Wasm.write.bytes(rest, U32{Sd.Word.low(32n, 32n, Word.inc(64n, a))}, _)) : Maybe<&2, Old.Wasm.Memory>}
      ih(r2)

# the model writes xs from a in room r when they fit in it, as the old one
# writes them from the low 32 bits of a
def go(xs: List<&2, Word(8n)>, +r: Word(80n), +a: Word(64n), +m: Mm.Wasm.Bytes, +p: U32, +lim: U32, +gs: List<&2, Bool>) ->
  {Maybe.map(&2, Mm.Wasm.Bytes, Old.Wasm.Memory, b => Old.Wasm.Memory{p, lim, gs, R.old.bytes(b)}, Mm.Wasm.Mem.write.go(xs, Some{r}, False{}, a, m)) ==
    Old.Wasm.memory.init.if(Nat.is_le(F.len(xs), Word.to_nat(80n, r)), p, lim, gs,
      Old.Wasm.write.bytes(xs, U32{Sd.Word.low(32n, 32n, a)}, R.old.bytes(m))) : Maybe<&2, Old.Wasm.Memory>}:
  match xs:
    case Nil{}:
      %Equal.sym(Bool, Nat.is_le(0n, Word.to_nat(80n, r)), True{}, S.le.zero(Word.to_nat(80n, r))) :
        {Some{Old.Wasm.Memory{p, lim, gs, R.old.bytes(m)}} == Old.Wasm.memory.init.if(_, p, lim, gs, R.old.bytes(m)) : Maybe<&2, Old.Wasm.Memory>}
      {==}
    case Con{+x, +rest}:
      go.step(rest, x, r, Mm.Word.pred(80n, r), a, m, p, lim, gs, {==}, r2 => go(rest, r2, Word.inc(64n, a), Mm.Wasm.Bytes.set(False{}, a, m, x), p, lim, gs))

def eqb(+L: Nat, +Rr: Nat, +K80: Nat, +K: Nat, +S: Nat, hK: {K80 == K : Nat}, hs: {Nat.add(Rr, K80) == S : Nat}) ->
  {Nat.is_le(L, Rr) == Nat.is_le(Nat.add(K, L), S) : Bool}:
  %hK : {Nat.is_le(L, Rr) == Nat.is_le(Nat.add(_, L), S) : Bool}
  %hs : {Nat.is_le(L, Rr) == Nat.is_le(Nat.add(K80, L), _) : Bool}
  %A.add.comm(K80, Rr) : {Nat.is_le(L, Rr) == Nat.is_le(Nat.add(K80, L), _) : Bool}
  Equal.sym(Bool, Nat.is_le(Nat.add(K80, L), Nat.add(K80, Rr)), Nat.is_le(L, Rr), add.le(K80, L, Rr))

# the offset k, as an 80-bit number, is k
def wide.nat(+kw: Word(32n)) -> {Word.to_nat(80n, Mm.Wasm.Mem.wide(Ex.Wasm.w64(U32{kw}))) == Word.to_nat(32n, kw) : Nat}:
  Equal.trans(Nat, Word.to_nat(80n, Mm.Wasm.Mem.wide(Ex.Wasm.w64(U32{kw}))), Word.to_nat(64n, Ex.Wasm.w64(U32{kw})), Word.to_nat(32n, kw),
    Nt.tn.pad(64n, 16n, Ex.Wasm.w64(U32{kw})), Nt.tn.pad(32n, 32n, kw))

def new.c(c: Bool, +bs: List<&2, Word(8n)>, +min: Word(64n), +kw: Word(32n), +p: U32, +lim: U32, +gs: List<&2, Bool>,
  ec: {Cmp.is_le(Word.cmp(80n, Mm.Wasm.Mem.wide(Ex.Wasm.w64(U32{kw})), Mm.Wasm.Mem.size_bytes(min))) == c : Bool}
) -> {Maybe.map(&2, Mm.Wasm.Bytes, Old.Wasm.Memory, b => Old.Wasm.Memory{p, lim, gs, R.old.bytes(b)},
      Mm.Wasm.Mem.write.go(bs, Mm.Wasm.Mem.write.room(c, Mm.Wasm.Mem.size_bytes(min), Mm.Wasm.Mem.wide(Ex.Wasm.w64(U32{kw}))), False{}, Ex.Wasm.w64(U32{kw}), Mm.Wasm.Bytes.zero{})) ==
    Old.Wasm.memory.init.if(Nat.is_le(Nat.add(Word.to_nat(32n, kw), F.len(bs)), Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(min))), p, lim, gs,
      Old.Wasm.write.bytes(bs, U32{kw}, Old.Wasm.Bytes.zero{})) : Maybe<&2, Old.Wasm.Memory>}:
  match c:
    case True{}:
      +SZ = Mm.Wasm.Mem.size_bytes(min)
      +WA = Mm.Wasm.Mem.wide(Ex.Wasm.w64(U32{kw}))
      +S = Word.to_nat(80n, SZ)
      +K80 = Word.to_nat(80n, WA)
      +Rr = Word.to_nat(80n, Word.sub(80n, SZ, WA))
      +L = F.len(bs)
      +K = Word.to_nat(32n, kw)
      +hle : {Nat.is_le(K80, S) == True{} : Bool} =
        (%Equal.sym(Cmp, Nat.cmp(K80, S), Word.cmp(80n, WA, SZ), A.cmp.nat(80n, WA, SZ)) : {Cmp.is_le(_) == True{} : Bool}
         ec)
      +hs : {Nat.add(Rr, K80) == S : Nat} = sub.nat(80n, SZ, WA, hle)
      %F.low_pad(32n, 32n, kw) :
        {Maybe.map(&2, Mm.Wasm.Bytes, Old.Wasm.Memory, b => Old.Wasm.Memory{p, lim, gs, R.old.bytes(b)},
            Mm.Wasm.Mem.write.go(bs, Some{Word.sub(80n, SZ, WA)}, False{}, Ex.Wasm.w64(U32{kw}), Mm.Wasm.Bytes.zero{})) ==
          Old.Wasm.memory.init.if(Nat.is_le(Nat.add(K, L), S), p, lim, gs, Old.Wasm.write.bytes(bs, U32{_}, Old.Wasm.Bytes.zero{})) : Maybe<&2, Old.Wasm.Memory>}
      %eqb(L, Rr, K80, K, S, wide.nat(kw), hs) :
        {Maybe.map(&2, Mm.Wasm.Bytes, Old.Wasm.Memory, b => Old.Wasm.Memory{p, lim, gs, R.old.bytes(b)},
            Mm.Wasm.Mem.write.go(bs, Some{Word.sub(80n, SZ, WA)}, False{}, Ex.Wasm.w64(U32{kw}), Mm.Wasm.Bytes.zero{})) ==
          Old.Wasm.memory.init.if(_, p, lim, gs, Old.Wasm.write.bytes(bs, U32{Sd.Word.low(32n, 32n, Sd.Word.pad(32n, 32n, kw))}, Old.Wasm.Bytes.zero{})) : Maybe<&2, Old.Wasm.Memory>}
      go(bs, Word.sub(80n, SZ, WA), Ex.Wasm.w64(U32{kw}), Mm.Wasm.Bytes.zero{}, p, lim, gs)
    case False{}:
      +SZ = Mm.Wasm.Mem.size_bytes(min)
      +WA = Mm.Wasm.Mem.wide(Ex.Wasm.w64(U32{kw}))
      +S = Word.to_nat(80n, SZ)
      +K80 = Word.to_nat(80n, WA)
      +L = F.len(bs)
      +K = Word.to_nat(32n, kw)
      +hkf : {Nat.is_le(K, S) == False{} : Bool} =
        (%wide.nat(kw) : {Nat.is_le(_, S) == False{} : Bool}
         %Equal.sym(Cmp, Nat.cmp(K80, S), Word.cmp(80n, WA, SZ), A.cmp.nat(80n, WA, SZ)) : {Cmp.is_le(_) == False{} : Bool}
         ec)
      %Equal.sym(Maybe<&2, Mm.Wasm.Bytes>, Mm.Wasm.Mem.write.go(bs, None{}, False{}, Ex.Wasm.w64(U32{kw}), Mm.Wasm.Bytes.zero{}), None{},
        go.none(bs, Ex.Wasm.w64(U32{kw}), Mm.Wasm.Bytes.zero{})) :
        {Maybe.map(&2, Mm.Wasm.Bytes, Old.Wasm.Memory, b => Old.Wasm.Memory{p, lim, gs, R.old.bytes(b)}, _) ==
          Old.Wasm.memory.init.if(Nat.is_le(Nat.add(K, L), S), p, lim, gs, Old.Wasm.write.bytes(bs, U32{kw}, Old.Wasm.Bytes.zero{})) : Maybe<&2, Old.Wasm.Memory>}
      %Equal.sym(Bool, Nat.is_le(Nat.add(K, L), S), False{}, le.add.f(K, L, S, hkf)) :
        {None{} == Old.Wasm.memory.init.if(_, p, lim, gs, Old.Wasm.write.bytes(bs, U32{kw}, Old.Wasm.Bytes.zero{})) : Maybe<&2, Old.Wasm.Memory>}
      {==}

# the model's write of the data segment bs at k, by the numbers
def new.nat(+min: Word(64n), +kw: Word(32n), +bs: List<&2, Word(8n)>, +p: U32, +lim: U32, +gs: List<&2, Bool>) ->
  {Maybe.map(&2, Mm.Wasm.Bytes, Old.Wasm.Memory, b => Old.Wasm.Memory{p, lim, gs, R.old.bytes(b)}, In.new.write(min, U32{kw}, bs)) ==
    Old.Wasm.memory.init.if(Nat.is_le(Nat.add(Word.to_nat(32n, kw), F.len(bs)), Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(min))), p, lim, gs,
      Old.Wasm.write.bytes(bs, U32{kw}, Old.Wasm.Bytes.zero{})) : Maybe<&2, Old.Wasm.Memory>}:
  new.c(Cmp.is_le(Word.cmp(80n, Mm.Wasm.Mem.wide(Ex.Wasm.w64(U32{kw})), Mm.Wasm.Mem.size_bytes(min))), bs, min, kw, p, lim, gs, {==})

# The old check
# -------------

# e + 2^32 = k + n, of n below 2^32, gives e below k: the sum wraps
def wrap.lt(+E: Nat, +K: Nat, +N: Nat, +T: Nat, ha: {Nat.add(E, T) == Nat.add(A.B(False{}), Nat.add(K, N)) : Nat}, hb: {Nat.is_lt(N, T) == True{} : Bool}) ->
  {Nat.is_lt(E, K) == True{} : Bool}:
  %add.lt(T, E, K) : {_ == True{} : Bool}
  %A.add.comm(E, T) : {Nat.is_lt(_, Nat.add(T, K)) == True{} : Bool}
  %A.add.comm(K, T) : {Nat.is_lt(Nat.add(E, T), _) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(E, T), Nat.add(A.B(False{}), Nat.add(K, N)), ha) : {Nat.is_lt(_, Nat.add(K, T)) == True{} : Bool}
  Equal.trans(Bool, Nat.is_lt(Nat.add(K, N), Nat.add(K, T)), Nat.is_lt(N, T), True{}, add.lt(K, N, T), hb)

def wrap.f(e: Nat) -> {Bool.and(Nat.is_eq(e, 0n), False{}) == False{} : Bool}:
  match e:
    case 0n:
      {==}
    case 1n+p:
      {==}

def wrap.t(e: Nat, +T: Nat) -> {Bool.and(Nat.is_eq(e, 0n), True{}) == Nat.is_le(Nat.add(e, T), T) : Bool}:
  match e:
    case 0n:
      Equal.sym(Bool, Nat.is_le(T, T), True{}, F.le.refl(T))
    case 1n+p:
      Equal.sym(Bool, Nat.is_le(1n+Nat.add(p, T), T), False{}, le.succ.add(p, T))

def wrap.q(+E: Nat, +T: Nat, +P: Nat, +G: Nat, qv: Bool, eq: {Nat.is_le(G, P) == qv : Bool}, hP: {Nat.is_le(P, G) == True{} : Bool},
  hT: {dn(16n, G) == T : Nat}
) -> {Bool.and(Nat.is_eq(E, 0n), qv) == Nat.is_le(Nat.add(E, T), dn(16n, P)) : Bool}:
  match qv:
    case False{}:
      +hd : {Nat.is_lt(dn(16n, P), T) == True{} : Bool} =
        (%hT : {Nat.is_lt(dn(16n, P), _) == True{} : Bool}
         dn.lt(16n, P, G, nle.lt(G, P, eq)))
      %Equal.sym(Bool, Nat.is_le(Nat.add(E, T), dn(16n, P)), False{}, lt.le.add.f(dn(16n, P), T, E, hd)) :
        {Bool.and(Nat.is_eq(E, 0n), False{}) == _ : Bool}
      wrap.f(E)
    case True{}:
      +hPT : {dn(16n, P) == T : Nat} =
        Equal.trans(Nat, dn(16n, P), dn(16n, G), T, Equal.cong(Nat, Nat, z => dn(16n, z), P, G, le.antisym(P, G, hP, eq)), hT)
      %Equal.sym(Nat, dn(16n, P), T, hPT) : {Bool.and(Nat.is_eq(E, 0n), True{}) == Nat.is_le(Nat.add(E, T), _) : Bool}
      wrap.t(E, T)

# the old check of a sum that wraps (e + 2^32 = k + n): only a sum of
# exactly 2^32 fits, in 2^16 pages
def wrap(+E: Nat, +K: Nat, +N: Nat, +T: Nat, +P: Nat, +G: Nat, +z: Bool, +q: Bool,
  ha: {Nat.add(E, T) == Nat.add(A.B(False{}), Nat.add(K, N)) : Nat}, hz: {z == Nat.is_eq(E, 0n) : Bool}, hq: {q == Nat.is_le(G, P) : Bool},
  hP: {Nat.is_le(P, G) == True{} : Bool}, hT: {dn(16n, G) == T : Nat}
) -> {Bool.and(z, q) == Nat.is_le(Nat.add(K, N), dn(16n, P)) : Bool}:
  %ha : {Bool.and(z, q) == Nat.is_le(_, dn(16n, P)) : Bool}
  %Equal.sym(Bool, z, Nat.is_eq(E, 0n), hz) : {Bool.and(_, q) == Nat.is_le(Nat.add(E, T), dn(16n, P)) : Bool}
  %Equal.sym(Bool, q, Nat.is_le(G, P), hq) : {Bool.and(Nat.is_eq(E, 0n), _) == Nat.is_le(Nat.add(E, T), dn(16n, P)) : Bool}
  wrap.q(E, T, P, G, Nat.is_le(G, P), {==}, hP, hT)

# the old check of a sum that does not wrap
def nowrap.z(z: Bool, +p: U32, +ew: Word(32n), +K: Nat, +N: Nat, ez: {U32.is_zero(U32{ew}) == z : Bool}, hE: {Word.to_nat(32n, ew) == Nat.add(K, N) : Nat}) ->
  {Bool.or(z, U32.is_lt(U32.shrn(U32.sub(U32{ew}, 1), 16n), p)) == Nat.is_le(Nat.add(K, N), dn(16n, U32.to_nat(p))) : Bool}:
  match z:
    case True{}:
      +E = Word.to_nat(32n, ew)
      +hz0 : {Nat.is_eq(E, 0n) == True{} : Bool} =
        Equal.trans(Bool, Nat.is_eq(E, 0n), U32.is_zero(U32{ew}), True{}, Equal.sym(Bool, U32.is_zero(U32{ew}), Nat.is_eq(E, 0n), u32.zero(U32{ew})), ez)
      +h0 : {Nat.add(K, N) == 0n : Nat} = Equal.trans(Nat, Nat.add(K, N), E, 0n, Equal.sym(Nat, E, Nat.add(K, N), hE), eq0(E, hz0))
      %Equal.sym(Nat, Nat.add(K, N), 0n, h0) : {True{} == Nat.is_le(_, dn(16n, U32.to_nat(p))) : Bool}
      Equal.sym(Bool, Nat.is_le(0n, dn(16n, U32.to_nat(p))), True{}, S.le.zero(dn(16n, U32.to_nat(p))))
    case False{}:
      +E = Word.to_nat(32n, ew)
      +P = U32.to_nat(p)
      +Q = dn(16n, P)
      +sh = U32.shrn(U32.sub(U32{ew}, 1), 16n)
      +X = U32.to_nat(U32.sub(U32{ew}, 1))
      %Equal.sym(Bool, U32.is_lt(sh, p), Nat.is_lt(U32.to_nat(sh), P), u32.lt(sh, p)) : {_ == Nat.is_le(Nat.add(K, N), Q) : Bool}
      %Equal.sym(Nat, U32.to_nat(sh), hn(16n, X), u32.shrn(U32.sub(U32{ew}, 1), 16n)) : {Nat.is_lt(_, P) == Nat.is_le(Nat.add(K, N), Q) : Bool}
      %Equal.sym(Bool, Nat.is_lt(hn(16n, X), P), Nat.is_lt(X, Q), hn.lt(16n, X, P)) : {_ == Nat.is_le(Nat.add(K, N), Q) : Bool}
      %Equal.sym(Bool, Nat.is_lt(X, Q), Nat.is_le(1n+X, Q), lt.le1(X, Q)) : {_ == Nat.is_le(Nat.add(K, N), Q) : Bool}
      %Equal.sym(Nat, 1n+X, E, Vw.dec_u32(U32{ew}, ez)) : {Nat.is_le(_, Q) == Nat.is_le(Nat.add(K, N), Q) : Bool}
      %Equal.sym(Nat, E, Nat.add(K, N), hE) : {Nat.is_le(_, Q) == Nat.is_le(Nat.add(K, N), Q) : Bool}
      {==}

def g16() -> {U32.to_nat(65536) == dn(16n, 1n) : Nat}:
  {==}

# 2^16 pages of 2^16 bytes are 2^32 bytes
def pages.max() -> {dn(16n, U32.to_nat(65536)) == dn(32n, 1n) : Nat}:
  %Equal.sym(Nat, U32.to_nat(65536), dn(16n, 1n), g16()) : {dn(16n, _) == dn(32n, 1n) : Nat}
  dn.add(16n, 16n, 32n, 1n, {==})

def fits.co(co: Bool, +p: U32, +kw: Word(32n), +nw: Word(32n), eco: {A.cout(32n, kw, nw, False{}) == co : Bool},
  h2: {U32.is_le(p, 65536) == True{} : Bool}
) -> {Old.Wasm.fits(p, U32{kw}, U32{nw}) == Nat.is_le(Nat.add(Word.to_nat(32n, kw), Word.to_nat(32n, nw)), dn(16n, U32.to_nat(p))) : Bool}:
  match co:
    case False{}:
      +ew = Word.adc(32n, kw, nw, False{}, False{})
      +E = Word.to_nat(32n, ew)
      +K = Word.to_nat(32n, kw)
      +N = Word.to_nat(32n, nw)
      +hE : {E == Nat.add(K, N) : Nat} = A.nc(32n, kw, nw, False{}, eco)
      +hlt : {U32.is_lt(U32{ew}, U32{kw}) == False{} : Bool} =
        (%Equal.sym(Bool, U32.is_lt(U32{ew}, U32{kw}), Nat.is_lt(E, K), u32.lt(U32{ew}, U32{kw})) : {_ == False{} : Bool}
         %Equal.sym(Nat, E, Nat.add(K, N), hE) : {Nat.is_lt(_, K) == False{} : Bool}
         lt.add.f(K, N))
      %Equal.sym(Bool, U32.is_lt(U32{ew}, U32{kw}), False{}, hlt) :
        {Old.Wasm.fits.end(_, p, U32{ew}) == Nat.is_le(Nat.add(K, N), dn(16n, U32.to_nat(p))) : Bool}
      nowrap.z(U32.is_zero(U32{ew}), p, ew, K, N, {==}, hE)
    case True{}:
      +ew = Word.adc(32n, kw, nw, False{}, False{})
      +E = Word.to_nat(32n, ew)
      +K = Word.to_nat(32n, kw)
      +N = Word.to_nat(32n, nw)
      +P = U32.to_nat(p)
      +ha : {Nat.add(E, dn(32n, 1n)) == Nat.add(A.B(False{}), Nat.add(K, N)) : Nat} = adc.carry(32n, kw, nw, False{}, eco)
      +hlt : {U32.is_lt(U32{ew}, U32{kw}) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_lt(U32{ew}, U32{kw}), Nat.is_lt(E, K), u32.lt(U32{ew}, U32{kw})) : {_ == True{} : Bool}
         wrap.lt(E, K, N, dn(32n, 1n), ha, lt.dn(32n, nw)))
      +hP : {Nat.is_le(P, U32.to_nat(65536)) == True{} : Bool} =
        (%u32.le(p, 65536) : {_ == True{} : Bool}
         h2)
      %Equal.sym(Bool, U32.is_lt(U32{ew}, U32{kw}), True{}, hlt) :
        {Old.Wasm.fits.end(_, p, U32{ew}) == Nat.is_le(Nat.add(K, N), dn(16n, P)) : Bool}
      wrap(E, K, N, dn(32n, 1n), P, U32.to_nat(65536), U32.is_zero(U32{ew}), U32.is_le(65536, p), ha, u32.zero(U32{ew}), u32.le(65536, p), hP, pages.max())

# the old check that the data segment fits, by the numbers: k + n is at most
# the size in bytes
def fits.nat(+min: Word(64n), +kw: Word(32n), n: U32, +h1: {Ex.Wasm.w64(Ex.Wasm.u32(min)) == min : Word(64n)},
  +h2: {U32.is_le(Ex.Wasm.u32(min), 65536) == True{} : Bool}
) -> {Old.Wasm.fits(Ex.Wasm.u32(min), U32{kw}, n) == Nat.is_le(Nat.add(Word.to_nat(32n, kw), U32.to_nat(n)), Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(min))) : Bool}:
  match n:
    case U32{+nw}:
      +P = U32.to_nat(Ex.Wasm.u32(min))
      +S = Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(min))
      +hmin : {Word.to_nat(64n, min) == P : Nat} =
        (%h1 : {Word.to_nat(64n, _) == P : Nat}
         Nt.tn.pad(32n, 32n, Sd.Word.low(32n, 32n, min)))
      +hS : {S == dn(16n, P) : Nat} =
        Equal.trans(Nat, S, dn(16n, Word.to_nat(64n, min)), dn(16n, P), size.nat(min), Equal.cong(Nat, Nat, z => dn(16n, z), Word.to_nat(64n, min), P, hmin))
      %Equal.sym(Nat, S, dn(16n, P), hS) :
        {Old.Wasm.fits(Ex.Wasm.u32(min), U32{kw}, U32{nw}) == Nat.is_le(Nat.add(Word.to_nat(32n, kw), Word.to_nat(32n, nw)), _) : Bool}
      fits.co(A.cout(32n, kw, nw, False{}), Ex.Wasm.u32(min), kw, nw, {==}, h2)

# The write
# ---------

# CLAIM (In.data.write.T): the model's write of an active data segment of
# at most 2^32 - 1 bytes is the old one's
def data.write(+min: Word(64n), k: U32, +bs: List<&2, Word(8n)>, +lim: U32, +gs: List<&2, Bool>,
  +h1: {Ex.Wasm.w64(Ex.Wasm.u32(min)) == min : Word(64n)}, +h2: {U32.is_le(Ex.Wasm.u32(min), 65536) == True{} : Bool},
  +n: U32, +hn: {List.length(&2, Word(8n), bs) == U32.to_nat(n) : Nat}
) -> {Maybe.map(&2, Mm.Wasm.Bytes, Old.Wasm.Memory, b => Old.Wasm.Memory{Ex.Wasm.u32(min), lim, gs, R.old.bytes(b)}, In.new.write(min, k, bs)) ==
    Old.Wasm.memory.init(Some{Old.Wasm.Segment{k, bs}}, Old.Wasm.Memory{Ex.Wasm.u32(min), lim, gs, Old.Wasm.Bytes.zero{}}) : Maybe<&2, Old.Wasm.Memory>}:
  match k:
    case U32{+kw}:
      +p = Ex.Wasm.u32(min)
      %Equal.sym(Maybe<&2, U32>, Old.Wasm.length32(bs), Some{n}, len32(bs, n, hn)) :
        {Maybe.map(&2, Mm.Wasm.Bytes, Old.Wasm.Memory, b => Old.Wasm.Memory{p, lim, gs, R.old.bytes(b)}, In.new.write(min, U32{kw}, bs)) ==
          Old.Wasm.memory.init.if(Old.Wasm.fits.len(p, U32{kw}, _), p, lim, gs, Old.Wasm.write.bytes(bs, U32{kw}, Old.Wasm.Bytes.zero{})) : Maybe<&2, Old.Wasm.Memory>}
      %Equal.sym(Bool, Old.Wasm.fits(p, U32{kw}, n), Nat.is_le(Nat.add(Word.to_nat(32n, kw), U32.to_nat(n)), Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(min))),
        fits.nat(min, kw, n, h1, h2)) :
        {Maybe.map(&2, Mm.Wasm.Bytes, Old.Wasm.Memory, b => Old.Wasm.Memory{p, lim, gs, R.old.bytes(b)}, In.new.write(min, U32{kw}, bs)) ==
          Old.Wasm.memory.init.if(_, p, lim, gs, Old.Wasm.write.bytes(bs, U32{kw}, Old.Wasm.Bytes.zero{})) : Maybe<&2, Old.Wasm.Memory>}
      %hn :
        {Maybe.map(&2, Mm.Wasm.Bytes, Old.Wasm.Memory, b => Old.Wasm.Memory{p, lim, gs, R.old.bytes(b)}, In.new.write(min, U32{kw}, bs)) ==
          Old.Wasm.memory.init.if(Nat.is_le(Nat.add(Word.to_nat(32n, kw), _), Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(min))), p, lim, gs,
            Old.Wasm.write.bytes(bs, U32{kw}, Old.Wasm.Bytes.zero{})) : Maybe<&2, Old.Wasm.Memory>}
      new.nat(min, kw, bs, p, lim, gs)
