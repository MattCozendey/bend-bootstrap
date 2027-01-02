import Base

# Booleans
# ========

# a and b, where b is run only when a holds
def Bool.then(a: Bool, b: Unit -> Bool) -> Bool:
  match a:
    case True{}:
      b(Unit{})
    case False{}:
      a

# Words
# =====
#
# A word's bits come lowest first (README 1.3): its top bit is its last.

# the word w of n bits, then the bit c on top
def Word.push(n: Nat, c: Bool, w: Word(n)) -> Word(1n+n):
  match n:
    case 0n:
      WCon{c, WNil{}}
    case 1n+p:
      match w:
        case WCon{b, t}:
          WCon{b, Word.push(p, c, t)}

# n bits, each c
def Word.fill(n: Nat, +c: Bool) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{c, Word.fill(p, c)}

# 2^(n-1), the top bit alone
def Word.top(+n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      Word.push(p, True{}, Word.zero(p))

def Word.msb.go(p: Nat, b: Bool, t: Word(p)) -> Bool:
  match p t:
    case 0n WNil{}:
      b
    case 1n+q WCon{c, u}:
      Word.msb.go(q, c, u)

# the top bit of w; False for no bits
def Word.msb(n: Nat, w: Word(n)) -> Bool:
  match n w:
    case 0n WNil{}:
      False{}
    case 1n+p WCon{b, t}:
      Word.msb.go(p, b, t)

# each bit of w is 0
def Word.is_zero(+n: Nat, w: Word(n)) -> Bool:
  Cmp.is_eq(Word.cmp(n, w, Word.zero(n)))

# each bit of w is 1
def Word.is_ones(+n: Nat, w: Word(n)) -> Bool:
  Cmp.is_eq(Word.cmp(n, w, Word.not(n, Word.zero(n))))

# the k bits lo, then the n bits hi
def Word.cat(k: Nat, -n: Nat, lo: Word(k), hi: Word(n)) -> Word(Nat.add(k, n)):
  match k lo:
    case 0n WNil{}:
      hi
    case 1n+p WCon{b, t}:
      WCon{b, Word.cat(p, n, t, hi)}

# the low n bits of a word of n + m bits
def Word.low(n: Nat, m: Nat, w: Word(Nat.add(n, m))) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match w:
        case WCon{b, t}:
          WCon{b, Word.low(p, m, t)}

# the word w of n bits, then m bits 0
def Word.pad(n: Nat, m: Nat, w: Word(n)) -> Word(Nat.add(n, m)):
  match n:
    case 0n:
      Word.zero(m)
    case 1n+p:
      match w:
        case WCon{b, t}:
          WCon{b, Word.pad(p, m, t)}

# the high m bits of a word of n + m bits
def Word.high(n: Nat, m: Nat, w: Word(Nat.add(n, m))) -> Word(m):
  match n:
    case 0n:
      w
    case 1n+p:
      match w:
        case WCon{_, t}:
          Word.high(p, m, t)

# the low n bits of w, and the m bits above them
def Word.split(+n: Nat, +m: Nat, +w: Word(Nat.add(n, m))) -> Word(n) & Word(m):
  (Word.low(n, m, w), Word.high(n, m, w))

# the low m bits of w, with 0 bits above its n bits
def Word.resize(n: Nat, m: Nat, w: Word(n)) -> Word(m):
  match n m:
    case _ 0n:
      WNil{}
    case 0n 1n+q:
      Word.zero(1n+q)
    case 1n+p 1n+q:
      match w:
        case WCon{b, t}:
          WCon{b, Word.resize(p, q, t)}

# the n bits w, then k copies of its top bit when s (extend_s, spec
# 4.3.4), else k 0 bits (extend_u)
def Word.extend(+n: Nat, k: Nat, s: Bool, +w: Word(n)) -> Word(Nat.add(n, k)):
  match s:
    case True{}:
      Word.cat(n, k, w, Word.fill(k, Word.msb(n, w)))
    case False{}:
      Word.pad(n, k, w)

# w shifted left k bits
def Word.shl_by(+n: Nat, k: Nat, w: Word(n)) -> Word(n):
  match k:
    case 0n:
      w
    case 1n+p:
      Word.shl_by(n, p, Word.shl(n, w))

# w shifted right k bits, with 0 bits
def Word.shr_by(+n: Nat, k: Nat, w: Word(n)) -> Word(n):
  match k:
    case 0n:
      w
    case 1n+p:
      Word.shr_by(n, p, Word.shr(n, w))

def Word.divmod.fin(-p: Nat, +n: Nat, q: Word(p), s: Word(n), b: Word(n), g: Bool) ->
  Word(1n+p) & Word(n):
  match g:
    case True{}:
      (WCon{True{}, q}, Word.sub(n, s, b))
    case False{}:
      (WCon{False{}, q}, s)

def Word.divmod.shl(-p: Nat, +n: Nat, q: Word(p), +b: Word(n), ts: Bool & Word(n)) ->
  Word(1n+p) & Word(n):
  (t, s) = ts
  +s2 = {s : Word(n)}
  Word.divmod.fin(p, n, q, s2, b, Bool.or(t, Cmp.is_ge(Word.cmp(n, s2, b))))

def Word.divmod.rec(-p: Nat, +n: Nat, a0: Bool, +b: Word(n), qr: Word(p) & Word(n)) ->
  Word(1n+p) & Word(n):
  (q, r) = qr
  Word.divmod.shl(p, n, q, b, Word.shl.out(n, a0, r))

# the quotient and the remainder of a by b != 0, unsigned, as U32.divmod.go:
# the bits of a from the top, each shifted into the remainder, which takes b
# away when it is b or more and sets the quotient's bit
def Word.divmod(+n: Nat, m: Nat, a: Word(m), +b: Word(n)) -> Word(m) & Word(n):
  match m a:
    case 0n WNil{}:
      (WNil{}, Word.zero(n))
    case 1n+p WCon{a0, hi}:
      Word.divmod.rec(p, n, a0, b, Word.divmod(n, p, hi, b))

# the number k in n bits
def Word.from_nat(+n: Nat, k: Nat) -> Word(n):
  match k:
    case 0n:
      Word.zero(n)
    case 1n+p:
      Word.inc(n, Word.from_nat(n, p))

def Word.times.bit(~S: Data, ~f: S -> Maybe<&2, S>, b: Bool, s: S) -> Maybe<&2, S>:
  match b:
    case True{}:
      f(s)
    case False{}:
      Some{s}

# Word.times, with z: n is 0
def Word.times.go(~S: Data, ~f: S -> Maybe<&2, S>, +q: Nat, n: Word(q), z: Bool, s: Maybe<&2, S>) -> Maybe<&2, S>:
  match q:
    case 0n:
      s
    case 1n+p:
      match n:
        case WCon{b, +t}:
          match z:
            case True{}:
              s
            case False{}:
              match s:
                case None{}:
                  s
                case Some{x}:
                  +zt = Word.is_zero(p, t)
                  Word.times.go(~S, ~f, p, t, zt, Word.times.go(~S, ~f, p, t, zt, Word.times.bit(~S, ~f, b, x)))

# s after n steps of f, the n of the q bits n; a step that gives None ends
# them. The steps of n = b + 2t are b steps, then t steps twice, so that a
# count of up to 2^q needs no unary Nat
def Word.times(~S: Data, ~f: S -> Maybe<&2, S>, +q: Nat, +n: Word(q), s: Maybe<&2, S>) -> Maybe<&2, S>:
  Word.times.go(~S, ~f, q, n, Word.is_zero(q, n), s)

# Bytes
# =====
#
# A byte is a Word(8n). Where the WASM spec reads a byte as a number, the
# version of WASM takes its value (Byte.to_u32); where it writes a number
# as a byte, its low byte (Byte.from_u32), as load8_u and store8 do (spec
# 4.4.7).

# the low byte of x
def Byte.from_u32(x: U32) -> Word(8n):
  match x:
    case U32{w}:
      Word.low(8n, 24n, w)

# the value of the byte b
def Byte.to_u32(b: Word(8n)) -> U32:
  U32{Word.pad(8n, 24n, b)}

# the low byte of x, then r
def Byte.put(x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Byte.from_u32(x), r}

# the 4 bytes of x, the lowest first, then r
def Byte.put4(+x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Byte.put(x, Byte.put(U32.shrn(x, 8n), Byte.put(U32.shrn(x, 16n), Byte.put(U32.shrn(x, 24n), r))))

def Byte.is_eq(a: Word(8n), b: Word(8n)) -> Bool:
  Cmp.is_eq(Word.cmp(8n, a, b))

def Name.is_eq(a: List<&2, Word(8n)>, b: List<&2, Word(8n)>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, xs} Con{y, ys}:
      Byte.is_eq(x, y) && Name.is_eq(xs, ys)
    case _ _:
      False{}

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Name.len(a: List<&2, Word(8n)>) -> Nat:
  List.length(&2, Word(8n), a)

def Names.has(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{j, rest}:
      Name.is_eq(j, k) || Names.has(rest, k)

# each of ks is in js
def Names.within(ks: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{k, rest}:
      Names.has(js, k) && Names.within(rest, js)

# k before ks if b
def Names.put_if(b: Bool, k: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match b:
    case True{}:
      Con{k, ks}
    case False{}:
      ks

def Names.len(ks: List<&2, List<&2, Word(8n)>>) -> Nat:
  List.length(&2, List<&2, Word(8n)>, ks)

# a turned round, before acc
def Name.rev(a: List<&2, Word(8n)>, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match a:
    case Nil{}:
      acc
    case Con{x, r}:
      Name.rev(r, Con{x, acc})

def Name.tail(a: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match a:
    case Nil{}:
      a
    case Con{_, r}:
      r

# Choices
# =======

# b is read only if a does not hold
def Bool.or_else(a: Bool, b: Unit -> Bool) -> Bool:
  match a:
    case True{}:
      True{}
    case False{}:
      b(Unit{})

def Bool.is_eq(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      a
    case False{} False{}:
      True{}
    case _ _:
      False{}

def U32.or_else(a: Bool, i: U32, rest: Unit -> U32) -> U32:
  match a:
    case True{}:
      i
    case False{}:
      rest(Unit{})

# one more than n if b
def Nat.inc_if(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      1n+n
    case False{}:
      n

def Nat.if(b: Bool, x: Nat, y: Nat) -> Nat:
  match b:
    case True{}:
      x
    case False{}:
      y

# n if b, or 0
def Nat.only_if(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      n
    case False{}:
      0n

def Nat.is_zero(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+_:
      False{}

def Maybe.nat(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case Some{n}:
      n
    case None{}:
      0n

def Maybe.holds(m: Maybe<&2, Bool>) -> Bool:
  match m:
    case Some{b}:
      b
    case None{}:
      False{}

def Bools() -> Data:
  List<&2, Bool>

# Lists of numbers
# ================

def U32s.has(xs: List<&2, U32>, +x: U32) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{y, r}:
      Bool.or(U32.is_eq(y, x), U32s.has(r, x))

def U32s.any_in(xs: List<&2, U32>, +ys: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, r}:
      Bool.or(U32s.has(ys, x), U32s.any_in(r, ys))

def U32s.is_eq(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{x, r} Con{y, s}:
      Bool.and(U32.is_eq(x, y), U32s.is_eq(r, s))
    case _ _:
      False{}
