# The bits of the mask of a cut
# =============================
#
# FACT bit: the machine sees the bit i of the mask (main.bend: Fun.levels) just when F is no site without its level i (cut.bend: Mask.of).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../cut.bend as Cu
import ./name_bits.bend as Nb

def T(b: Bool) -> Data:
  {b == True{} : Bool}

# the test of Fun.levels: the level i goes over
def Goes(+m: U32, +i: Nat) -> Bool:
  Bool.not(U32.is_eq(U32.and(U32.shrn(m, i), 1), 0))

def Bit(m: U32, +i: Nat) -> Bool:
  match m:
    case U32{w}:
      Nb.At(32n, w, i)

# Shifts
# ------

def pad.at(n: Nat, w: Word(n), i: Nat) -> {Nb.At(1n+n, Word.shr.pad(n, w), i) == Nb.At(n, w, i) : Bool}:
  match n w i:
    case 0n WNil{} 0n:
      {==}
    case 0n WNil{} 1n+_:
      {==}
    case 1n+(+p) WCon{+b, +t} 0n:
      {==}
    case 1n+(+p) WCon{+b, +t} 1n+(+j):
      pad.at(p, t, j)

def shr.at(n: Nat, w: Word(n), +i: Nat) -> {Nb.At(n, Word.shr(n, w), i) == Nb.At(n, w, 1n+i) : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      pad.at(p, t, i)

def shr.bit(m: U32, +i: Nat) -> {Bit(U32.shr(m), i) == Bit(m, 1n+i) : Bool}:
  match m:
    case U32{+w}:
      shr.at(32n, w, i)

def shrn.bit(k: Nat, +m: U32, +i: Nat) -> {Bit(U32.shrn(m, k), i) == Bit(m, Nat.add(k, i)) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Bool, Bit(U32.shr(U32.shrn(m, p)), i), Bit(U32.shrn(m, p), 1n+i), Bit(m, 1n+Nat.add(p, i)), shr.bit(U32.shrn(m, p), i),
        (%K.add.succ(p, i) : {Bit(U32.shrn(m, p), 1n+i) == Bit(m, _) : Bool}; shrn.bit(p, m, 1n+i)))

def low.bit(m: U32) -> {U32.is_eq(U32.and(m, 1), 0) == Bool.not(Bit(m, 0n)) : Bool}:
  match m:
    case U32{+w}:
      Nb.zero(w, 0n)

def not.not(b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def goes.bit(+m: U32, +i: Nat) -> {Goes(m, i) == Bit(m, i) : Bool}:
  +x = U32.shrn(m, i)
  %Equal.sym(Bool, U32.is_eq(U32.and(x, 1), 0), Bool.not(Bit(x, 0n)), low.bit(x)) : {Bool.not(_) == Bit(m, i) : Bool}
  %Equal.sym(Bool, Bool.not(Bool.not(Bit(x, 0n))), Bit(x, 0n), not.not(Bit(x, 0n))) : {_ == Bit(m, i) : Bool}
  %K.add.zero(i) : {Bit(U32.shrn(m, i), 0n) == Bit(m, _) : Bool}
  shrn.bit(i, m, 0n)

# One bit
# -------

def zero.at(n: Nat, i: Nat) -> {Nb.At(n, Word.zero(n), i) == False{} : Bool}:
  match n i:
    case 0n _:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+j):
      zero.at(p, j)

def one.at(n: Nat, i: Nat, h: T(Nat.is_lt(i, n))) -> {Nb.At(n, Nb.One(n, i), i) == True{} : Bool}:
  match n i:
    case 0n +i:
      K.lt.zero({Nb.At(0n, Nb.One(0n, i), i) == True{} : Bool}, i, h)
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+j):
      one.at(p, j, h)

def one.other(n: Nat, j: Nat, i: Nat, h: {Nat.is_eq(j, i) == False{} : Bool}) -> {Nb.At(n, Nb.One(n, j), i) == False{} : Bool}:
  match n j i:
    case 0n _ _:
      {==}
    case 1n+_ 0n 0n:
      K.ft({True{} == False{} : Bool}, h)
    case 1n+(+p) 0n 1n+(+i):
      zero.at(p, i)
    case 1n+_ 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+j) 1n+(+i):
      one.other(p, j, i, h)

def put.zero(n: Nat) -> {Word.shl.put(n, False{}, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Word(p), Word.shl.put(p, False{}, Word.zero(p)), Word.zero(p), put.zero(p)) : {WCon{False{}, _} == Word.zero(1n+p) : Word(1n+p)}
      {==}

def put.true(n: Nat) -> {Word.shl.put(n, True{}, Word.zero(n)) == Nb.One(n, 0n) : Word(n)}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Word(p), Word.shl.put(p, False{}, Word.zero(p)), Word.zero(p), put.zero(p)) : {WCon{True{}, _} == Nb.One(1n+p, 0n) : Word(1n+p)}
      {==}

def put.one(n: Nat, i: Nat) -> {Word.shl.put(n, False{}, Nb.One(n, i)) == Nb.One(n, 1n+i) : Word(n)}:
  match n i:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      %Equal.sym(Word(p), Word.shl.put(p, True{}, Word.zero(p)), Nb.One(p, 0n), put.true(p)) : {WCon{False{}, _} == Nb.One(1n+p, 1n) : Word(1n+p)}
      {==}
    case 1n+(+p) 1n+(+j):
      %Equal.sym(Word(p), Word.shl.put(p, False{}, Nb.One(p, j)), Nb.One(p, 1n+j), put.one(p, j)) : {WCon{False{}, _} == Nb.One(1n+p, 2n+j) : Word(1n+p)}
      {==}

def shl.one(n: Nat, i: Nat) -> {Word.shl(n, Nb.One(n, i)) == Nb.One(n, 1n+i) : Word(n)}:
  match n i:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      %Equal.sym(Word(p), Word.shl.put(p, True{}, Word.zero(p)), Nb.One(p, 0n), put.true(p)) : {WCon{False{}, _} == Nb.One(1n+p, 1n) : Word(1n+p)}
      {==}
    case 1n+(+p) 1n+(+j):
      %Equal.sym(Word(p), Word.shl.put(p, False{}, Nb.One(p, j)), Nb.One(p, 1n+j), put.one(p, j)) : {WCon{False{}, _} == Nb.One(1n+p, 2n+j) : Word(1n+p)}
      {==}

def u32.shl(w: Word(32n)) -> {U32.shl(U32{w}) == U32{Word.shl(32n, w)} : U32}:
  {==}

def shln.one(i: Nat) -> {U32.shln(1, i) == U32{Nb.One(32n, i)} : U32}:
  match i:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(U32, U32.shln(1, p), U32{Nb.One(32n, p)}, shln.one(p)) : {U32.shl(_) == U32{Nb.One(32n, 1n+p)} : U32}
      %shl.one(32n, p) : {U32.shl(U32{Nb.One(32n, p)}) == U32{_} : U32}
      u32.shl(Nb.One(32n, p))

def or.at(n: Nat, a: Word(n), b: Word(n), i: Nat) -> {Nb.At(n, Word.or(n, a, b), i) == Bool.or(Nb.At(n, a, i), Nb.At(n, b, i)) : Bool}:
  match n a b i:
    case 0n WNil{} WNil{} _:
      {==}
    case 1n+_ WCon{_, _} WCon{_, _} 0n:
      {==}
    case 1n+(+p) WCon{_, +a} WCon{_, +b} 1n+(+j):
      or.at(p, a, b, j)

def or.bit(a: U32, b: U32, +i: Nat) -> {Bit(U32.or(a, b), i) == Bool.or(Bit(a, i), Bit(b, i)) : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      or.at(32n, x, y, i)

# The mask
# --------

def or.false(b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Some.cut(+c: Fl.Code, +n: Nat, +e: Cu.End, +i: Nat) -> Bool:
  Maybe.is_some(&2, Fl.Code, Cu.Code.cut(c, n, [i, 0n], e))

# one more bit j leaves the bit i
def add.other(z: Bool, +more: U32, +j: Nat, +i: Nat, h: {Nat.is_eq(j, i) == False{} : Bool}) -> {Bit(Bool.pick(U32, z, more, U32.or(more, U32.shln(1, j))), i) == Bit(more, i) : Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(U32, U32.shln(1, j), U32{Nb.One(32n, j)}, shln.one(j)) : {Bit(U32.or(more, _), i) == Bit(more, i) : Bool}
      %Equal.sym(Bool, Bit(U32.or(more, U32{Nb.One(32n, j)}), i), Bool.or(Bit(more, i), Nb.At(32n, Nb.One(32n, j), i)), or.bit(more, U32{Nb.One(32n, j)}, i)) : {_ == Bit(more, i) : Bool}
      %Equal.sym(Bool, Nb.At(32n, Nb.One(32n, j), i), False{}, one.other(32n, j, i, h)) : {Bool.or(Bit(more, i), _) == Bit(more, i) : Bool}
      or.false(Bit(more, i))

def add.this(z: Bool, +more: U32, +j: Nat, +l: T(Nat.is_lt(j, 32n)), h: {Bit(more, j) == False{} : Bool}) -> {Bit(Bool.pick(U32, z, more, U32.or(more, U32.shln(1, j))), j) == Bool.not(z) : Bool}:
  match z:
    case True{}:
      h
    case False{}:
      %Equal.sym(U32, U32.shln(1, j), U32{Nb.One(32n, j)}, shln.one(j)) : {Bit(U32.or(more, _), j) == True{} : Bool}
      %Equal.sym(Bool, Bit(U32.or(more, U32{Nb.One(32n, j)}), j), Bool.or(Bit(more, j), Nb.At(32n, Nb.One(32n, j), j)), or.bit(more, U32{Nb.One(32n, j)}, j)) : {_ == True{} : Bool}
      %Equal.sym(Bool, Bit(more, j), False{}, h) : {Bool.or(_, Nb.At(32n, Nb.One(32n, j), j)) == True{} : Bool}
      one.at(32n, j, l)

# no bit past m
def past(m: Nat, +c: Fl.Code, +n: Nat, +e: Cu.End, +i: Nat, +h: T(Nat.is_lt(m, i))) -> {Bit(Cu.Mask.of(m, c, n, e), i) == False{} : Bool}:
  match m:
    case 0n:
      zero.at(32n, i)
    case 1n+(+p):
      Equal.trans(Bool, Bit(Cu.Mask.of(1n+p, c, n, e), i), Bit(Cu.Mask.of(p, c, n, e), i), False{}, add.other(Some.cut(c, n, e, 1n+p), Cu.Mask.of(p, c, n, e), 1n+p, i, K.lt.ne(1n+p, i, h)), past(p, c, n, e, i, K.lt.pred(p, i, h)))

def eq.sym(a: Nat, b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      eq.sym(p, q)

# FACT of the next one: i is the last level, or one before
def of.if(z: Bool, +p: Nat, +c: Fl.Code, +n: Nat, +e: Cu.End, +i: Nat, +eq: {Nat.is_eq(1n+i, 1n+p) == z : Bool}, +l: T(Nat.is_lt(1n+p, 32n)),
  ih: {z == False{} : Bool} -> {Bit(Cu.Mask.of(p, c, n, e), 1n+i) == Bool.not(Some.cut(c, n, e, 1n+i)) : Bool}) -> {Bit(Cu.Mask.of(1n+p, c, n, e), 1n+i) == Bool.not(Some.cut(c, n, e, 1n+i)) : Bool}:
  match z:
    case True{}:
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, eq)) : {Bit(Cu.Mask.of(1n+p, c, n, e), 1n+_) == Bool.not(Some.cut(c, n, e, 1n+_)) : Bool}
      add.this(Some.cut(c, n, e, 1n+p), Cu.Mask.of(p, c, n, e), 1n+p, l, past(p, c, n, e, 1n+p, K.lt.next(p)))
    case False{}:
      Equal.trans(Bool, Bit(Cu.Mask.of(1n+p, c, n, e), 1n+i), Bit(Cu.Mask.of(p, c, n, e), 1n+i), Bool.not(Some.cut(c, n, e, 1n+i)),
        add.other(Some.cut(c, n, e, 1n+p), Cu.Mask.of(p, c, n, e), 1n+p, 1n+i, (%eq.sym(i, p) : {_ == False{} : Bool}; eq)), ih({==}))

def of(m: Nat, +c: Fl.Code, +n: Nat, +e: Cu.End, +i: Nat, +h: T(Nat.is_lt(i, m)), +l: T(Nat.is_lt(m, 32n))) -> {Bit(Cu.Mask.of(m, c, n, e), 1n+i) == Bool.not(Some.cut(c, n, e, 1n+i)) : Bool}:
  match m:
    case 0n:
      K.lt.zero({Bit(Cu.Mask.of(0n, c, n, e), 1n+i) == Bool.not(Some.cut(c, n, e, 1n+i)) : Bool}, i, h)
    case 1n+(+p):
      of.if(Nat.is_eq(1n+i, 1n+p), p, c, n, e, i, {==}, l, ne => of(p, c, n, e, i, K.lt.before(i, p, h, ne), K.lt.pred(p, 32n, l)))

# FACT
def bit(+m: Nat, +c: Fl.Code, +n: Nat, +e: Cu.End, +i: Nat, +h: T(Nat.is_lt(i, m)), +l: T(Nat.is_lt(m, 32n))) -> {Goes(Cu.Mask.of(m, c, n, e), 1n+i) == Bool.not(Some.cut(c, n, e, 1n+i)) : Bool}:
  Equal.trans(Bool, Goes(Cu.Mask.of(m, c, n, e), 1n+i), Bit(Cu.Mask.of(m, c, n, e), 1n+i), Bool.not(Some.cut(c, n, e, 1n+i)), goes.bit(Cu.Mask.of(m, c, n, e), 1n+i), of(m, c, n, e, i, h, l))
