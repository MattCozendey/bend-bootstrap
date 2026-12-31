# Order and shifts of fixed-width numbers
# =======================================
#
# from(w, n) of num.bend under comparisons and shifts, and a 32-bit number
# as the low half of 64 (half.bend).

import Base
import ../ctrl.bend as Ct
import ../shared.bend as Sd
import ../num/int.bend as In
import ./kit.bend as K
import ./word.bend as W
import ./half.bend as H
import ./num.bend as N
import ./nums.bend as Nu

# Order
# -----

# b, then the bits of n
def bit(b: Bool, n: Nat) -> Nat:
  match b:
    case False{}:
      Nat.double(n)
    case True{}:
      1n+Nat.double(n)

def to.bit(-p: Nat, b: Bool, -t: Word(p)) -> {N.to(1n+p, WCon{b, t}) == bit(b, N.to(p, t)) : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def cmp.even(a: Nat, b: Nat) -> {Nat.cmp(Nat.double(a), Nat.double(b)) == Nat.cmp(a, b) : Cmp}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      cmp.even(p, q)

def cmp.less(a: Nat, b: Nat) -> {Nat.cmp(Nat.double(a), 1n+Nat.double(b)) == Word.cmp.fin(False{}, True{}, Nat.cmp(a, b)) : Cmp}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      cmp.less(p, q)

def cmp.more(a: Nat, b: Nat) -> {Nat.cmp(1n+Nat.double(a), Nat.double(b)) == Word.cmp.fin(True{}, False{}, Nat.cmp(a, b)) : Cmp}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      cmp.more(p, q)

def fin.same(x: Bool, c: Cmp) -> {Word.cmp.fin(x, x, c) == c : Cmp}:
  match x c:
    case _ LT{}:
      {==}
    case _ GT{}:
      {==}
    case False{} EQ{}:
      {==}
    case True{} EQ{}:
      {==}

def cmp.bit(x: Bool, y: Bool, +a: Nat, +b: Nat) -> {Word.cmp.fin(x, y, Nat.cmp(a, b)) == Nat.cmp(bit(x, a), bit(y, b)) : Cmp}:
  match x y:
    case False{} False{}:
      Equal.trans(Cmp, Word.cmp.fin(False{}, False{}, Nat.cmp(a, b)), Nat.cmp(a, b), Nat.cmp(Nat.double(a), Nat.double(b)),
        fin.same(False{}, Nat.cmp(a, b)), Equal.sym(Cmp, Nat.cmp(Nat.double(a), Nat.double(b)), Nat.cmp(a, b), cmp.even(a, b)))
    case False{} True{}:
      Equal.sym(Cmp, Nat.cmp(Nat.double(a), 1n+Nat.double(b)), Word.cmp.fin(False{}, True{}, Nat.cmp(a, b)), cmp.less(a, b))
    case True{} False{}:
      Equal.sym(Cmp, Nat.cmp(1n+Nat.double(a), Nat.double(b)), Word.cmp.fin(True{}, False{}, Nat.cmp(a, b)), cmp.more(a, b))
    case True{} True{}:
      Equal.trans(Cmp, Word.cmp.fin(True{}, True{}, Nat.cmp(a, b)), Nat.cmp(a, b), Nat.cmp(Nat.double(a), Nat.double(b)),
        fin.same(True{}, Nat.cmp(a, b)), Equal.sym(Cmp, Nat.cmp(Nat.double(a), Nat.double(b)), Nat.cmp(a, b), cmp.even(a, b)))

# words have the order of their numbers
def cmp.to(w: Nat, a: Word(w), b: Word(w)) -> {Word.cmp(w, a, b) == Nat.cmp(N.to(w, a), N.to(w, b)) : Cmp}:
  match w a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      %Equal.sym(Nat, N.to(1n+p, WCon{x, t}), bit(x, N.to(p, t)), to.bit(p, x, t)) : {Word.cmp.fin(x, y, Word.cmp(p, t, u)) == Nat.cmp(_, N.to(1n+p, WCon{y, u})) : Cmp}
      %Equal.sym(Nat, N.to(1n+p, WCon{y, u}), bit(y, N.to(p, u)), to.bit(p, y, u)) : {Word.cmp.fin(x, y, Word.cmp(p, t, u)) == Nat.cmp(bit(x, N.to(p, t)), _) : Cmp}
      %cmp.bit(x, y, N.to(p, t), N.to(p, u)) : {Word.cmp.fin(x, y, Word.cmp(p, t, u)) == _ : Cmp}
      Equal.cong(Cmp, Cmp, c => Word.cmp.fin(x, y, c), Word.cmp(p, t, u), Nat.cmp(N.to(p, t), N.to(p, u)), cmp.to(p, t, u))

# numbers that fit have their own order
def cmp(+w: Nat, +a: Nat, +b: Nat, ha: {N.fits(w, a) == True{} : Bool}, hb: {N.fits(w, b) == True{} : Bool}) ->
  {Word.cmp(w, N.from(w, a), N.from(w, b)) == Nat.cmp(a, b) : Cmp}:
  Equal.trans(Cmp, Word.cmp(w, N.from(w, a), N.from(w, b)), Nat.cmp(N.to(w, N.from(w, a)), N.to(w, N.from(w, b))), Nat.cmp(a, b),
    cmp.to(w, N.from(w, a), N.from(w, b)),
    (%Equal.sym(Nat, N.to(w, N.from(w, a)), a, N.fits.eq(w, a, ha)) : {Nat.cmp(_, N.to(w, N.from(w, b))) == Nat.cmp(a, b) : Cmp};
     Equal.cong(Nat, Cmp, n => Nat.cmp(a, n), N.to(w, N.from(w, b)), b, N.fits.eq(w, b, hb))
     : {Nat.cmp(N.to(w, N.from(w, a)), N.to(w, N.from(w, b))) == Nat.cmp(a, b) : Cmp}))

def eq.of(a: U32, b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, W.eq.word(32n, x, y, W.is_eq.cmp(Word.cmp(32n, x, y), h)))

def eq.same(a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{+x}:
      %Equal.sym(Cmp, Word.cmp(Nu.n32(), x, x), EQ{}, W.cmp.same(Nu.n32(), x)) : {Cmp.is_eq(_) == True{} : Bool}
      {==}

def nle(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n++p 0n:
      K.ff({Nat.is_lt(0n, 1n+p) == False{} : Bool}, h)
    case 1n+p 1n+q:
      nle(p, q, h)

def neq.sym(a: Nat, b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      neq.sym(p, q)

# the order of numbers of 32 bits
def lt.trans(a: U32, b: U32, c: U32, h: {U32.is_lt(a, b) == True{} : Bool}, g: {U32.is_lt(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      %Equal.sym(Cmp, Word.cmp(Nu.n32(), x, z), Nat.cmp(N.to(Nu.n32(), x), N.to(Nu.n32(), z)), cmp.to(Nu.n32(), x, z)) : {Cmp.is_lt(_) == True{} : Bool}
      K.lt.le.lt(N.to(Nu.n32(), x), N.to(Nu.n32(), y), N.to(Nu.n32(), z), (%cmp.to(Nu.n32(), x, y) : {Cmp.is_lt(_) == True{} : Bool}; h : {Nat.is_lt(N.to(Nu.n32(), x), N.to(Nu.n32(), y)) == True{} : Bool}),
        K.lt.weak(N.to(Nu.n32(), y), N.to(Nu.n32(), z), (%cmp.to(Nu.n32(), y, z) : {Cmp.is_lt(_) == True{} : Bool}; g : {Nat.is_lt(N.to(Nu.n32(), y), N.to(Nu.n32(), z)) == True{} : Bool})))

def le.lt.trans(a: U32, b: U32, c: U32, h: {U32.is_le(a, b) == True{} : Bool}, g: {U32.is_lt(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      %Equal.sym(Cmp, Word.cmp(Nu.n32(), x, z), Nat.cmp(N.to(Nu.n32(), x), N.to(Nu.n32(), z)), cmp.to(Nu.n32(), x, z)) : {Cmp.is_lt(_) == True{} : Bool}
      K.le.lt(N.to(Nu.n32(), x), N.to(Nu.n32(), z), K.le.trans(1n+N.to(Nu.n32(), x), 1n+N.to(Nu.n32(), y), N.to(Nu.n32(), z), (%cmp.to(Nu.n32(), x, y) : {Cmp.is_le(_) == True{} : Bool}; h : {Nat.is_le(N.to(Nu.n32(), x), N.to(Nu.n32(), y)) == True{} : Bool}),
        K.lt.le(N.to(Nu.n32(), y), N.to(Nu.n32(), z), (%cmp.to(Nu.n32(), y, z) : {Cmp.is_lt(_) == True{} : Bool}; g : {Nat.is_lt(N.to(Nu.n32(), y), N.to(Nu.n32(), z)) == True{} : Bool}))))

def lt.le.trans(a: U32, b: U32, c: U32, h: {U32.is_lt(a, b) == True{} : Bool}, g: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case U32{+x} U32{+y} U32{+z}:
      %Equal.sym(Cmp, Word.cmp(Nu.n32(), x, z), Nat.cmp(N.to(Nu.n32(), x), N.to(Nu.n32(), z)), cmp.to(Nu.n32(), x, z)) : {Cmp.is_lt(_) == True{} : Bool}
      K.lt.le.lt(N.to(Nu.n32(), x), N.to(Nu.n32(), y), N.to(Nu.n32(), z), (%cmp.to(Nu.n32(), x, y) : {Cmp.is_lt(_) == True{} : Bool}; h : {Nat.is_lt(N.to(Nu.n32(), x), N.to(Nu.n32(), y)) == True{} : Bool}),
        (%cmp.to(Nu.n32(), y, z) : {Cmp.is_le(_) == True{} : Bool}; g : {Nat.is_le(N.to(Nu.n32(), y), N.to(Nu.n32(), z)) == True{} : Bool}))

def le.nat(a: U32, b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %cmp.to(Nu.n32(), x, y) : {Cmp.is_le(_) == True{} : Bool}
      h

def lt.nat(a: U32, b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %cmp.to(Nu.n32(), x, y) : {Cmp.is_lt(_) == True{} : Bool}
      h

# one is not less than the other
def lt.not(a: U32, b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_lt(b, a) == False{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(Nu.n32(), y, x), Nat.cmp(N.to(Nu.n32(), y), N.to(Nu.n32(), x)), cmp.to(Nu.n32(), y, x)) : {Cmp.is_lt(_) == False{} : Bool}
      nle(N.to(Nu.n32(), x), N.to(Nu.n32(), y), K.lt.weak(N.to(Nu.n32(), x), N.to(Nu.n32(), y), (%cmp.to(Nu.n32(), x, y) : {Cmp.is_lt(_) == True{} : Bool}; h : {Nat.is_lt(N.to(Nu.n32(), x), N.to(Nu.n32(), y)) == True{} : Bool})))

def le.not(a: U32, b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> {U32.is_lt(b, a) == False{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(Nu.n32(), y, x), Nat.cmp(N.to(Nu.n32(), y), N.to(Nu.n32(), x)), cmp.to(Nu.n32(), y, x)) : {Cmp.is_lt(_) == False{} : Bool}
      nle(N.to(Nu.n32(), x), N.to(Nu.n32(), y), (%cmp.to(Nu.n32(), x, y) : {Cmp.is_le(_) == True{} : Bool}; h : {Nat.is_le(N.to(Nu.n32(), x), N.to(Nu.n32(), y)) == True{} : Bool}))

def lt.ne(a: U32, b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(Nu.n32(), x, y), Nat.cmp(N.to(Nu.n32(), x), N.to(Nu.n32(), y)), cmp.to(Nu.n32(), x, y)) : {Cmp.is_eq(_) == False{} : Bool}
      K.lt.ne(N.to(Nu.n32(), x), N.to(Nu.n32(), y), (%cmp.to(Nu.n32(), x, y) : {Cmp.is_lt(_) == True{} : Bool}; h : {Nat.is_lt(N.to(Nu.n32(), x), N.to(Nu.n32(), y)) == True{} : Bool}))

def eq.sym(a: U32, b: U32, c: Bool, h: {U32.is_eq(a, b) == c : Bool}) -> {U32.is_eq(b, a) == c : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(Nu.n32(), y, x), Nat.cmp(N.to(Nu.n32(), y), N.to(Nu.n32(), x)), cmp.to(Nu.n32(), y, x)) : {Cmp.is_eq(_) == c : Bool}
      %Equal.sym(Bool, Nat.is_eq(N.to(Nu.n32(), y), N.to(Nu.n32(), x)), Nat.is_eq(N.to(Nu.n32(), x), N.to(Nu.n32(), y)), neq.sym(N.to(Nu.n32(), y), N.to(Nu.n32(), x))) : {_ == c : Bool}
      (%cmp.to(Nu.n32(), x, y) : {Cmp.is_eq(_) == c : Bool}; h : {Nat.is_eq(N.to(Nu.n32(), x), N.to(Nu.n32(), y)) == c : Bool})

# the bits of a double
def from.double(n: Nat, +w: Nat) -> {N.from(1n+w, Nat.double(n)) == WCon{False{}, N.from(w, n)} : Word(1n+w)}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Word(1n+w), Word(1n+w), x => Word.inc(1n+w, Word.inc(1n+w, x)), N.from(1n+w, Nat.double(p)), WCon{False{}, N.from(w, p)}, from.double(p, w))

def inc.to(w: Nat, x: Word(w)) -> {N.from(w, N.to(w, x)) == x : Word(w)}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      Equal.trans(Word(1n+p), N.from(1n+p, Nat.double(N.to(p, t))), WCon{False{}, N.from(p, N.to(p, t))}, WCon{False{}, t},
        from.double(N.to(p, t), p), W.con.eq(p, False{}, N.from(p, N.to(p, t)), t, inc.to(p, t)))
    case 1n++p WCon{True{}, +t}:
      Equal.cong(Word(1n+p), Word(1n+p), y => Word.inc(1n+p, y), N.from(1n+p, Nat.double(N.to(p, t))), WCon{False{}, t},
        Equal.trans(Word(1n+p), N.from(1n+p, Nat.double(N.to(p, t))), WCon{False{}, N.from(p, N.to(p, t))}, WCon{False{}, t},
          from.double(N.to(p, t), p), W.con.eq(p, False{}, N.from(p, N.to(p, t)), t, inc.to(p, t))))

# Doubles
# -------

def twice(n: Nat) -> {Nat.double(n) == Nat.add(n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p)) : {2n+Nat.double(p) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, m => 2n+m, Nat.double(p), Nat.add(p, p), twice(p))

# n doubled k times
def times2(k: Nat, n: Nat) -> Nat:
  match k:
    case 0n:
      n
    case 1n+p:
      times2(p, Nat.double(n))

def times2.out(k: Nat, +n: Nat) -> {Nat.double(times2(k, n)) == times2(1n+k, n) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      times2.out(p, Nat.double(n))

def same.add(w: Nat, x: Word(w), c: Bool) -> {Word.shl.put(w, c, x) == Word.adc(w, x, x, False{}, c) : Word(w)}:
  match w x c:
    case 0n WNil{} _:
      {==}
    case 1n++p WCon{False{}, +t} False{}:
      W.con.eq(p, False{}, Word.shl.put(p, False{}, t), Word.adc(p, t, t, False{}, False{}), same.add(p, t, False{}))
    case 1n++p WCon{False{}, +t} True{}:
      W.con.eq(p, True{}, Word.shl.put(p, False{}, t), Word.adc(p, t, t, False{}, False{}), same.add(p, t, False{}))
    case 1n++p WCon{True{}, +t} False{}:
      W.con.eq(p, False{}, Word.shl.put(p, True{}, t), Word.adc(p, t, t, False{}, True{}), same.add(p, t, True{}))
    case 1n++p WCon{True{}, +t} True{}:
      W.con.eq(p, True{}, Word.shl.put(p, True{}, t), Word.adc(p, t, t, False{}, True{}), same.add(p, t, True{}))

def shl.put(w: Nat, x: Word(w)) -> {Word.shl(w, x) == Word.shl.put(w, False{}, x) : Word(w)}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n+_ WCon{_, _}:
      {==}

# a shift by one bit doubles a number
def shl.one(+w: Nat, +n: Nat) -> {Word.shl(w, N.from(w, n)) == N.from(w, Nat.double(n)) : Word(w)}:
  %Equal.sym(Nat, Nat.double(n), Nat.add(n, n), twice(n)) : {Word.shl(w, N.from(w, n)) == N.from(w, _) : Word(w)}
  %N.add(n, n, w) : {Word.shl(w, N.from(w, n)) == _ : Word(w)}
  Equal.trans(Word(w), Word.shl(w, N.from(w, n)), Word.shl.put(w, False{}, N.from(w, n)), Word.add(w, N.from(w, n), N.from(w, n)),
    shl.put(w, N.from(w, n)), same.add(w, N.from(w, n), False{}))

def shl(k: Nat, +w: Nat, +n: Nat) -> {Sd.Word.shl_by(w, k, N.from(w, n)) == N.from(w, times2(k, n)) : Word(w)}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Word(w), Word.shl(w, N.from(w, n)), N.from(w, Nat.double(n)), shl.one(w, n)) : {Sd.Word.shl_by(w, p, _) == N.from(w, times2(p, Nat.double(n))) : Word(w)}
      shl(p, w, Nat.double(n))

def u32.shl(k: Nat, +n: Nat) -> {U32.shln(U32.from_nat(n), k) == U32.from_nat(times2(k, n)) : U32}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %times2.out(p, n) : {U32.shln(U32.from_nat(n), 1n+p) == U32.from_nat(_) : U32}
      %Equal.sym(U32, U32.from_nat(Nat.double(times2(p, n))), U32{N.from(Nu.n32(), Nat.double(times2(p, n)))}, N.u32.from(Nat.double(times2(p, n)))) : {U32.shl(U32.shln(U32.from_nat(n), p)) == _ : U32}
      %shl.one(Nu.n32(), times2(p, n)) : {U32.shl(U32.shln(U32.from_nat(n), p)) == U32{_} : U32}
      Equal.cong(U32, U32, u => U32.shl(u), U32.shln(U32.from_nat(n), p), U32{N.from(Nu.n32(), times2(p, n))},
        Equal.trans(U32, U32.shln(U32.from_nat(n), p), U32.from_nat(times2(p, n)), U32{N.from(Nu.n32(), times2(p, n))}, u32.shl(p, n), N.u32.from(times2(p, n))))

# Halves
# ------

def half(n: Nat) -> Nat:
  match n:
    case 2n+m:
      1n+half(m)
    case _:
      0n

def odd(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n:
      True{}
    case 2n+m:
      odd(m)

def bit.more(b: Bool, -n: Nat) -> {bit(b, 1n+n) == 2n+bit(b, n) : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# a number is twice its half, and the bit that is left
def halves(n: Nat) -> {bit(odd(n), half(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n++m:
      Equal.trans(Nat, bit(odd(m), 1n+half(m)), 2n+bit(odd(m), half(m)), 2n+m, bit.more(odd(m), half(m)),
        Equal.cong(Nat, Nat, k => 2n+k, bit(odd(m), half(m)), m, halves(m)))

def from.bit(b: Bool, +n: Nat, +w: Nat) -> {N.from(1n+w, bit(b, n)) == WCon{b, N.from(w, n)} : Word(1n+w)}:
  match b:
    case False{}:
      from.double(n, w)
    case True{}:
      Equal.cong(Word(1n+w), Word(1n+w), x => Word.inc(1n+w, x), N.from(1n+w, Nat.double(n)), WCon{False{}, N.from(w, n)}, from.double(n, w))

# the first bit of a number, and the others
def from.half(+n: Nat, +w: Nat) -> {N.from(1n+w, n) == WCon{odd(n), N.from(w, half(n))} : Word(1n+w)}:
  %from.bit(odd(n), half(n), w) : {N.from(1n+w, n) == _ : Word(1n+w)}
  Equal.cong(Nat, Word(1n+w), k => N.from(1n+w, k), n, bit(odd(n), half(n)), Equal.sym(Nat, bit(odd(n), half(n)), n, halves(n)))

def bit.half(b: Bool, n: Nat) -> {half(bit(b, n)) == n : Nat}:
  match b n:
    case False{} 0n:
      {==}
    case True{} 0n:
      {==}
    case False{} 1n++p:
      Equal.cong(Nat, Nat, k => 1n+k, half(Nat.double(p)), p, bit.half(False{}, p))
    case True{} 1n++p:
      Equal.cong(Nat, Nat, k => 1n+k, half(1n+Nat.double(p)), p, bit.half(True{}, p))

def bit.inj(+b: Bool, +m: Nat, +n: Nat, h: {bit(b, m) == bit(b, n) : Nat}) -> {m == n : Nat}:
  %bit.half(b, m) : {_ == n : Nat}
  %bit.half(b, n) : {half(bit(b, m)) == _ : Nat}
  Equal.cong(Nat, Nat, k => half(k), bit(b, m), bit(b, n), h)

# a double fits in one bit more, and its half in one less
def fits.bit(+b: Bool, +n: Nat, +w: Nat, h: {N.fits(w, n) == True{} : Bool}) -> {N.fits(1n+w, bit(b, n)) == True{} : Bool}:
  N.eq.fits(1n+w, bit(b, n),
    (%Equal.sym(Word(1n+w), N.from(1n+w, bit(b, n)), WCon{b, N.from(w, n)}, from.bit(b, n, w)) : {N.to(1n+w, _) == bit(b, n) : Nat};
     Equal.trans(Nat, N.to(1n+w, WCon{b, N.from(w, n)}), bit(b, N.to(w, N.from(w, n))), bit(b, n), to.bit(w, b, N.from(w, n)),
       Equal.cong(Nat, Nat, k => bit(b, k), N.to(w, N.from(w, n)), n, N.fits.eq(w, n, h)))
     : {N.to(1n+w, N.from(1n+w, bit(b, n))) == bit(b, n) : Nat}))

def fits.unbit(+b: Bool, +n: Nat, +w: Nat, h: {N.fits(1n+w, bit(b, n)) == True{} : Bool}) -> {N.fits(w, n) == True{} : Bool}:
  N.eq.fits(w, n, bit.inj(b, N.to(w, N.from(w, n)), n,
    (%to.bit(w, b, N.from(w, n)) : {_ == bit(b, n) : Nat};
     %from.bit(b, n, w) : {N.to(1n+w, _) == bit(b, n) : Nat};
     N.fits.eq(1n+w, bit(b, n), h)
     : {bit(b, N.to(w, N.from(w, n))) == bit(b, n) : Nat})))

def fits.double(+n: Nat, +w: Nat, h: {N.fits(w, n) == True{} : Bool}) -> {N.fits(1n+w, Nat.double(n)) == True{} : Bool}:
  fits.bit(False{}, n, w, h)

def fits.half(+n: Nat, +w: Nat, h: {N.fits(1n+w, n) == True{} : Bool}) -> {N.fits(w, half(n)) == True{} : Bool}:
  fits.unbit(odd(n), half(n), w, (%Equal.sym(Nat, bit(odd(n), half(n)), n, halves(n)) : {N.fits(1n+w, _) == True{} : Bool}; h : {N.fits(1n+w, bit(odd(n), half(n))) == True{} : Bool}))

def pad1.inc(w: Nat, x: Word(w), h: {N.full(w, x) == False{} : Bool}) -> {Word.shr.pad(w, Word.inc(w, x)) == Word.inc(1n+w, Word.shr.pad(w, x)) : Word(1n+w)}:
  match w x:
    case 0n WNil{}:
      K.ft({Word.shr.pad(0n, WNil{}) == Word.inc(1n, Word.shr.pad(0n, WNil{})) : Word(1n)}, h)
    case 1n+_ WCon{False{}, _}:
      {==}
    case 1n++p WCon{True{}, +t}:
      W.con.eq(1n+p, False{}, Word.shr.pad(p, Word.inc(p, t)), Word.inc(1n+p, Word.shr.pad(p, t)), pad1.inc(p, t, h))

def pad1.zero(w: Nat) -> {Word.shr.pad(w, Word.zero(w)) == Word.zero(1n+w) : Word(1n+w)}:
  match w:
    case 0n:
      {==}
    case 1n++p:
      W.con.eq(1n+p, False{}, Word.shr.pad(p, Word.zero(p)), Word.zero(1n+p), pad1.zero(p))

def pad1(n: Nat, +w: Nat, +h: {N.fits(w, n) == True{} : Bool}) -> {Word.shr.pad(w, N.from(w, n)) == N.from(1n+w, n) : Word(1n+w)}:
  match n:
    case 0n:
      pad1.zero(w)
    case 1n++p:
      Equal.trans(Word(1n+w), Word.shr.pad(w, Word.inc(w, N.from(w, p))), Word.inc(1n+w, Word.shr.pad(w, N.from(w, p))), Word.inc(1n+w, N.from(1n+w, p)),
        pad1.inc(w, N.from(w, p), K.p2.fst({N.full(w, N.from(w, p)) == False{} : Bool}, {N.to(w, N.from(w, p)) == p : Nat}, N.fits.prev(w, p, h))),
        Equal.cong(Word(1n+w), Word(1n+w), x => Word.inc(1n+w, x), Word.shr.pad(w, N.from(w, p)), N.from(1n+w, p), pad1(p, w, N.fits.pred(w, p, h))))

def half.le(n: Nat) -> {Nat.is_le(half(n), n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n++m:
      K.le.succ(half(m), m, half.le(m))

def half.fits(+n: Nat, +w: Nat, h: {N.fits(1n+w, n) == True{} : Bool}) -> {N.fits(1n+w, half(n)) == True{} : Bool}:
  N.fits.le(1n+w, half(n), n, half.le(n), h)

# a shift right by one bit halves a number
def shr.one(+n: Nat, +w: Nat, +h: {N.fits(1n+w, n) == True{} : Bool}) -> {Word.shr(1n+w, N.from(1n+w, n)) == N.from(1n+w, half(n)) : Word(1n+w)}:
  %Equal.sym(Word(1n+w), N.from(1n+w, n), WCon{odd(n), N.from(w, half(n))}, from.half(n, w)) : {Word.shr(1n+w, _) == N.from(1n+w, half(n)) : Word(1n+w)}
  pad1(half(n), w, fits.half(n, w, h))

# n halved k times
def halved(k: Nat, n: Nat) -> Nat:
  match k:
    case 0n:
      n
    case 1n+p:
      halved(p, half(n))

def shr(k: Nat, +n: Nat, +w: Nat, +h: {N.fits(1n+w, n) == True{} : Bool}) -> {Sd.Word.shr_by(1n+w, k, N.from(1n+w, n)) == N.from(1n+w, halved(k, n)) : Word(1n+w)}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Word(1n+w), Word.shr(1n+w, N.from(1n+w, n)), N.from(1n+w, half(n)), shr.one(n, w, h)) : {Sd.Word.shr_by(1n+w, p, _) == N.from(1n+w, halved(p, half(n))) : Word(1n+w)}
      shr(p, half(n), w, half.fits(n, w, h))

# 32 bits in 64
# -------------

# a number of 32 bits, in the low half
def wide(+n: Nat, +h: {N.fits(32n, n) == True{} : Bool}) -> {H.W64(0, U32.from_nat(n)) == N.from(64n, n) : Word(64n)}:
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)) : {H.W64(0, _) == N.from(64n, n) : Word(64n)}
  %N.pad(n, 32n, 32n, h) : {H.W64(0, U32{N.from(32n, n)}) == _ : Word(64n)}
  Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, N.from(32n, n)), H.W64(0, U32{N.from(32n, n)}), H.extend_u(U32{N.from(32n, n)}))

# the low half of a number
def wide.lo(+n: Nat) -> {H.lo(N.from(Nu.n64(), n)) == U32.from_nat(n) : U32}:
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(Nu.n32(), n)}, N.u32.from(n)) : {H.lo(N.from(Nu.n64(), n)) == _ : U32}
  Equal.cong(Word(Nu.n32()), U32, x => U32{x}, Sd.Word.low(Nu.n32(), Nu.n32(), N.from(Nu.n64(), n)), N.from(Nu.n32(), n), N.low(n, Nu.n32(), Nu.n32()))

# The amount of a shift
# ---------------------

def lt.half(a: Nat, n: Nat, h: {Nat.is_lt(Nat.double(a), n) == True{} : Bool}) -> {Nat.is_lt(a, n) == True{} : Bool}:
  match a n:
    case 0n _:
      h
    case 1n++p 0n:
      h
    case 1n++p 1n:
      K.ff({Nat.is_lt(1n+p, 1n) == True{} : Bool}, h)
    case 1n+p 2n++q:
      K.lt.succ(p, q, lt.half(p, q, h))

def nge(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_ge(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      K.ff({True{} == False{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      K.ff({True{} == False{} : Bool}, h)
    case 1n+p 1n+q:
      nge(p, q, h)

def amount.step(+n: Nat, +v: Nat, h: {Nat.is_lt(v, n) == True{} : Bool}) -> {In.Int.mod_width.step(n, v) == v : Nat}:
  %Equal.sym(Bool, Nat.is_ge(v, n), False{}, nge(v, n, h)) : {Ct.If(~Nat, _, u => Nat.sub(v, n), u => v) == v : Nat}
  {==}

def amount.go(m: Nat, w: Word(m), +n: Nat, +h: {Nat.is_lt(N.to(m, w), n) == True{} : Bool}) -> {In.Int.mod_width.go(n, m, w) == N.to(m, w) : Nat}:
  match m w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      %Equal.sym(Nat, In.Int.mod_width.go(n, p, t), N.to(p, t), amount.go(p, t, n, lt.half(N.to(p, t), n, h))) : {In.Int.mod_width.step(n, Nat.double(_)) == Nat.double(N.to(p, t)) : Nat}
      amount.step(n, Nat.double(N.to(p, t)), h)
    case 1n++p WCon{True{}, +t}:
      %Equal.sym(Nat, In.Int.mod_width.go(n, p, t), N.to(p, t), amount.go(p, t, n, lt.half(N.to(p, t), n, K.lt.pred(Nat.double(N.to(p, t)), n, h)))) : {In.Int.mod_width.step(n, 1n+Nat.double(_)) == 1n+Nat.double(N.to(p, t)) : Nat}
      amount.step(n, 1n+Nat.double(N.to(p, t)), h)

# a shift by a number k < 64
def amount(+k: Nat, +h: {Nat.is_lt(k, Nu.n64()) == True{} : Bool}, +f: {N.fits(Nu.n64(), k) == True{} : Bool}) -> {In.Int.mod_width(Nu.n64(), N.from(Nu.n64(), k)) == k : Nat}:
  Equal.trans(Nat, In.Int.mod_width(Nu.n64(), N.from(Nu.n64(), k)), N.to(Nu.n64(), N.from(Nu.n64(), k)), k,
    amount.go(Nu.n64(), N.from(Nu.n64(), k), Nu.n64(), (%Equal.sym(Nat, N.to(Nu.n64(), N.from(Nu.n64(), k)), k, N.fits.eq(Nu.n64(), k, f)) : {Nat.is_lt(_, Nu.n64()) == True{} : Bool}; h : {Nat.is_lt(N.to(Nu.n64(), N.from(Nu.n64(), k)), Nu.n64()) == True{} : Bool})),
    N.fits.eq(Nu.n64(), k, f))

# Differences
# -----------

def sub.zero.eq(a: U32, b: U32, h: {U32.sub(a, b) == 0 : U32}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      +d = Word.sub(Nu.n32(), x, y)
      Equal.cong(Word(Nu.n32()), U32, w => U32{w}, x, y, Equal.trans(Word(Nu.n32()), x, Word.adc(Nu.n32(), d, y, False{}, False{}), y, Equal.sym(Word(Nu.n32()), Word.adc(Nu.n32(), d, y, False{}, False{}), x, N.sub.add(Nu.n32(), x, y, True{})),
        (%Equal.sym(Word(Nu.n32()), d, Word.zero(Nu.n32()), Equal.cong(U32, Word(Nu.n32()), u => H.bits(u), U32{d}, 0, h)) : {Word.adc(Nu.n32(), _, y, False{}, False{}) == y : Word(Nu.n32())}; N.zero.add(Nu.n32(), y) : {Word.adc(Nu.n32(), d, y, False{}, False{}) == y : Word(Nu.n32())})))

def sub.ne.of(b: Bool, +x: U32, +y: U32, +h: {U32.is_eq(x, y) == False{} : Bool}, e: {U32.is_eq(U32.sub(x, y), 0) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      %h : {True{} == _ : Bool}
      %sub.zero.eq(x, y, eq.of(U32.sub(x, y), 0, e)) : {True{} == U32.is_eq(x, _) : Bool}
      Equal.sym(Bool, U32.is_eq(x, x), True{}, eq.same(x))

# numbers that are not the same differ
def sub.ne(+x: U32, +y: U32, h: {U32.is_eq(x, y) == False{} : Bool}) -> {U32.is_eq(U32.sub(x, y), 0) == False{} : Bool}:
  sub.ne.of(U32.is_eq(U32.sub(x, y), 0), x, y, h, {==})

# a less b and one more is 0 when a is the next one
def minus.eq(a: U32, b: U32, h: {H.minus(a, b, False{}) == 0 : U32}) -> {a == U32.inc(b) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      +d = Word.adc(Nu.n32(), x, y, True{}, False{})
      Equal.cong(Word(Nu.n32()), U32, w => U32{w}, x, Word.inc(Nu.n32(), y), Equal.trans(Word(Nu.n32()), x, Word.adc(Nu.n32(), d, y, False{}, True{}), Word.inc(Nu.n32(), y), Equal.sym(Word(Nu.n32()), Word.adc(Nu.n32(), d, y, False{}, True{}), x, N.sub.add(Nu.n32(), x, y, False{})),
        (%Equal.sym(Word(Nu.n32()), d, Word.zero(Nu.n32()), Equal.cong(U32, Word(Nu.n32()), u => H.bits(u), U32{d}, 0, h)) : {Word.adc(Nu.n32(), _, y, False{}, True{}) == Word.inc(Nu.n32(), y) : Word(Nu.n32())};
         %Equal.sym(Word(Nu.n32()), Word.adc(Nu.n32(), Word.zero(Nu.n32()), y, False{}, True{}), Word.inc(Nu.n32(), Word.adc(Nu.n32(), Word.zero(Nu.n32()), y, False{}, False{})), N.adc.inc(Nu.n32(), Word.zero(Nu.n32()), y)) : {_ == Word.inc(Nu.n32(), y) : Word(Nu.n32())};
         Equal.cong(Word(Nu.n32()), Word(Nu.n32()), w => Word.inc(Nu.n32(), w), Word.adc(Nu.n32(), Word.zero(Nu.n32()), y, False{}, False{}), y, N.zero.add(Nu.n32(), y))
         : {Word.adc(Nu.n32(), d, y, False{}, True{}) == Word.inc(Nu.n32(), y) : Word(Nu.n32())})))

def minus.ne.of(b: Bool, +x: U32, +y: U32, +h: {U32.is_eq(x, U32.inc(y)) == False{} : Bool}, e: {U32.is_eq(H.minus(x, y, False{}), 0) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      %h : {True{} == _ : Bool}
      %minus.eq(x, y, eq.of(H.minus(x, y, False{}), 0, e)) : {True{} == U32.is_eq(x, _) : Bool}
      Equal.sym(Bool, U32.is_eq(x, x), True{}, eq.same(x))

def minus.ne(+x: U32, +y: U32, h: {U32.is_eq(x, U32.inc(y)) == False{} : Bool}) -> {U32.is_eq(H.minus(x, y, False{}), 0) == False{} : Bool}:
  minus.ne.of(U32.is_eq(H.minus(x, y, False{}), 0), x, y, h, {==})

# The largest number
# ------------------

def fin.lt(b: Bool) -> {Word.cmp.fin(False{}, True{}, Bool.pick(Cmp, b, EQ{}, LT{})) == LT{} : Cmp}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def lt.ones(n: Nat, w: Word(n)) -> {Word.cmp(n, w, W.ones(n)) == Bool.pick(Cmp, N.full(n, w), EQ{}, LT{}) : Cmp}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      %Equal.sym(Cmp, Word.cmp(p, t, W.ones(p)), Bool.pick(Cmp, N.full(p, t), EQ{}, LT{}), lt.ones(p, t)) : {Word.cmp.fin(False{}, True{}, _) == LT{} : Cmp}
      fin.lt(N.full(p, t))
    case 1n++p WCon{True{}, +t}:
      %Equal.sym(Cmp, Word.cmp(p, t, W.ones(p)), Bool.pick(Cmp, N.full(p, t), EQ{}, LT{}), lt.ones(p, t)) : {Word.cmp.fin(True{}, True{}, _) == Bool.pick(Cmp, N.full(p, t), EQ{}, LT{}) : Cmp}
      fin.same(True{}, Bool.pick(Cmp, N.full(p, t), EQ{}, LT{}))

def full.not(b: Bool) -> {Cmp.is_lt(Bool.pick(Cmp, b, EQ{}, LT{})) == Bool.not(b) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def full.next(b: Bool, +n: Nat, +w: Nat, +h: {N.fits(w, n) == True{} : Bool}, +e: {N.full(w, N.from(w, n)) == b : Bool}) -> {Bool.not(b) == N.fits(w, 1n+n) : Bool}:
  match b:
    case True{}:
      %Equal.sym(Nat, N.to(w, Word.inc(w, N.from(w, n))), N.bump(N.full(w, N.from(w, n)), N.to(w, N.from(w, n))), N.inc.nat(w, N.from(w, n))) : {False{} == Nat.is_eq(_, 1n+n) : Bool}
      %Equal.sym(Bool, N.full(w, N.from(w, n)), True{}, e) : {False{} == Nat.is_eq(N.bump(_, N.to(w, N.from(w, n))), 1n+n) : Bool}
      {==}
    case False{}:
      %Equal.sym(Nat, N.to(w, Word.inc(w, N.from(w, n))), N.bump(N.full(w, N.from(w, n)), N.to(w, N.from(w, n))), N.inc.nat(w, N.from(w, n))) : {True{} == Nat.is_eq(_, 1n+n) : Bool}
      %Equal.sym(Bool, N.full(w, N.from(w, n)), False{}, e) : {True{} == Nat.is_eq(N.bump(_, N.to(w, N.from(w, n))), 1n+n) : Bool}
      Equal.sym(Bool, Nat.is_eq(N.to(w, N.from(w, n)), n), True{}, h)

# a number is below the largest one when the next one fits too
def below.top(+n: Nat, +h: {N.fits(Nu.n32(), n) == True{} : Bool}) -> {U32.is_lt(U32.from_nat(n), 4294967295) == N.fits(Nu.n32(), 1n+n) : Bool}:
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(Nu.n32(), n)}, N.u32.from(n)) : {U32.is_lt(_, 4294967295) == N.fits(Nu.n32(), 1n+n) : Bool}
  +f = N.full(Nu.n32(), N.from(Nu.n32(), n))
  %Equal.sym(Cmp, Word.cmp(Nu.n32(), N.from(Nu.n32(), n), W.ones(Nu.n32())), Bool.pick(Cmp, f, EQ{}, LT{}), lt.ones(Nu.n32(), N.from(Nu.n32(), n))) : {Cmp.is_lt(_) == N.fits(Nu.n32(), 1n+n) : Bool}
  Equal.trans(Bool, Cmp.is_lt(Bool.pick(Cmp, f, EQ{}, LT{})), Bool.not(f), N.fits(Nu.n32(), 1n+n), full.not(f), full.next(f, n, Nu.n32(), h, {==}))

# More bits
# ---------

def resize(n: Nat, m: Nat, w: Word(n), h: {Nat.is_le(n, m) == True{} : Bool}) -> {N.to(m, Sd.Word.resize(n, m, w)) == N.to(n, w) : Nat}:
  match n m w:
    case 0n 0n WNil{}:
      {==}
    case 0n 1n+q WNil{}:
      N.to.zero(1n+q)
    case 1n+p 0n +w0:
      K.ff({N.to(0n, Sd.Word.resize(1n+p, 0n, w0)) == N.to(1n+p, w0) : Nat}, h)
    case 1n++p 1n++q WCon{+b, +t}:
      %Equal.sym(Nat, N.to(1n+q, WCon{b, Sd.Word.resize(p, q, t)}), bit(b, N.to(q, Sd.Word.resize(p, q, t))), to.bit(q, b, Sd.Word.resize(p, q, t))) : {_ == N.to(1n+p, WCon{b, t}) : Nat}
      %Equal.sym(Nat, N.to(1n+p, WCon{b, t}), bit(b, N.to(p, t)), to.bit(p, b, t)) : {bit(b, N.to(q, Sd.Word.resize(p, q, t))) == _ : Nat}
      Equal.cong(Nat, Nat, x => bit(b, x), N.to(q, Sd.Word.resize(p, q, t)), N.to(p, t), resize(p, q, t, h))
