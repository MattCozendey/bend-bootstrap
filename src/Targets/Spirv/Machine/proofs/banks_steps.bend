import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./assign.bend as A
import ./board_text.bend as Bt
import ./banks_text.bend as T
import ./banks.bend as Bk
import ./banks_steps_text.bend as X

# One lane after the other
# ========================

def Flip(q: Bool, +b: Bool) -> Bool:
  match q:
    case True{}:
      Bool.not(b)
    case False{}:
      b

def not.not(r: Bool) -> {Bool.not(Bool.not(r)) == r : Bool}:
  match r:
    case True{}:
      {==}
    case False{}:
      {==}

def le.lt.not(w: Nat, l: Nat) -> {Nat.is_le(w, l) == Bool.not(Nat.is_lt(l, w)) : Bool}:
  match w l:
    case 0n 0n:
      {==}
    case 0n 1n+(+p):
      {==}
    case 1n+(+q) 0n:
      {==}
    case 1n+(+q) 1n+(+p):
      le.lt.not(q, p)

def lt.same(p: Nat) -> {Nat.is_lt(p, p) == False{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      lt.same(q)

# all lanes before 1 + q are q, or before q
def lt.split(p: Nat, q: Nat, h: {Nat.is_eq(p, q) == False{} : Bool}) -> {Nat.is_lt(p, 1n+q) == Nat.is_lt(p, q) : Bool}:
  match p q:
    case 0n 0n:
      K.ft({Nat.is_lt(0n, 1n) == Nat.is_lt(0n, 0n) : Bool}, h)
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 0n:
      K.lt.none(p)
    case 1n+(+p) 1n+(+q):
      lt.split(p, q, h)

def next.pick(n: Bool, +r: Bool) -> {Flip(n, Bool.not(r)) == Bool.pick(Bool, n, r, Bool.not(r)) : Bool}:
  match n:
    case True{}:
      not.not(r)
    case False{}:
      {==}

# the lane 1 + p, in the first turn
def next.first(n: Bool, +r: Bool, +p: Nat, +w: Nat, +e: {Bool.not(Nat.is_lt(1n+p, w)) == n : Bool}) -> {Flip(n, Bool.not(r)) == X.Next(r, 1n, w, 1n+p) : Bool}:
  %Equal.sym(Bool, Nat.is_lt(p, 0n), False{}, K.lt.none(p)) : {Flip(n, Bool.not(r)) == Bool.pick(Bool, _ || Nat.is_le(w, 1n+p), r, Bool.not(r)) : Bool}
  %Equal.sym(Bool, Nat.is_le(w, 1n+p), Bool.not(Nat.is_lt(1n+p, w)), le.lt.not(w, 1n+p)) : {Flip(n, Bool.not(r)) == Bool.pick(Bool, _, r, Bool.not(r)) : Bool}
  %Equal.sym(Bool, Bool.not(Nat.is_lt(1n+p, w)), n, e) : {Flip(n, Bool.not(r)) == Bool.pick(Bool, _, r, Bool.not(r)) : Bool}
  next.pick(n, r)

def Later(+r: Bool, +q: Nat, +w: Nat, +l: Nat) -> Bool:
  Bool.pick(Bool, Nat.is_lt(l, 1n+q) || Nat.is_le(w, l), r, Bool.not(r))

def later(+r: Bool, +q: Nat, +w: Nat, +l: Nat) -> {Later(r, q, w, l) == X.Next(r, 1n+q, w, l) : Bool}:
  %Equal.sym(Bool, Nat.is_le(0n, q), True{}, K.le.of_zero(q)) : {Later(r, q, w, l) == Bool.pick(Bool, _ && (Nat.is_lt(l, 1n+q) || Nat.is_le(w, l)), r, Bool.not(r)) : Bool}
  {==}

# in the turn of 1 + q
def next.later(a: Bool, +r: Bool, +p: Nat, +q: Nat, +w: Nat, +h: {Nat.is_lt(1n+q, w) == True{} : Bool}, +e: {Nat.is_eq(p, q) == a : Bool}) -> {Flip(a, Later(r, q, w, 1n+p)) == Later(r, 1n+q, w, 1n+p) : Bool}:
  match a:
    case True{}:
      %Equal.sym(Nat, p, q, K.eq.nat(p, q, e)) : {Bool.not(Later(r, q, w, 1n+_)) == Later(r, 1n+q, w, 1n+_) : Bool}
      %Equal.sym(Bool, Nat.is_lt(q, 1n+q), True{}, K.lt.next(q)) : {Bool.not(Later(r, q, w, 1n+q)) == Bool.pick(Bool, _ || Nat.is_le(w, 1n+q), r, Bool.not(r)) : Bool}
      %Equal.sym(Bool, Nat.is_lt(q, q), False{}, lt.same(q)) : {Bool.not(Bool.pick(Bool, _ || Nat.is_le(w, 1n+q), r, Bool.not(r))) == r : Bool}
      %Equal.sym(Bool, Nat.is_le(w, 1n+q), Bool.not(Nat.is_lt(1n+q, w)), le.lt.not(w, 1n+q)) : {Bool.not(Bool.pick(Bool, _, r, Bool.not(r))) == r : Bool}
      %Equal.sym(Bool, Nat.is_lt(1n+q, w), True{}, h) : {Bool.not(Bool.pick(Bool, Bool.not(_), r, Bool.not(r))) == r : Bool}
      not.not(r)
    case False{}:
      %lt.split(p, q, e) : {Bool.pick(Bool, _ || Nat.is_le(w, 1n+p), r, Bool.not(r)) == Later(r, 1n+q, w, 1n+p) : Bool}
      {==}

def or.no(a: Bool) -> {(a || False{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# whether the lane l has another bank after the turn of o
def Turns(+o: Nat, +w: Nat, +l: Nat) -> Bool:
  Nat.is_eq(l, o) || (Nat.is_eq(o, 0n) && Bool.not(Nat.is_lt(l, w)))

def next(o: Nat, +r: Bool, +p: Nat, +w: Nat, +h: {Nat.is_lt(o, w) == True{} : Bool}) -> {Flip(Turns(o, w, 1n+p), X.Next(r, o, w, 1n+p)) == X.Next(r, 1n+o, w, 1n+p) : Bool}:
  match o:
    case 0n:
      next.first(Bool.not(Nat.is_lt(1n+p, w)), r, p, w, {==})
    case 1n+(+q):
      %Equal.sym(Bool, Nat.is_eq(p, q) || False{}, Nat.is_eq(p, q), or.no(Nat.is_eq(p, q))) : {Flip(_, X.Next(r, 1n+q, w, 1n+p)) == X.Next(r, 2n+q, w, 1n+p) : Bool}
      %later(r, q, w, 1n+p) : {Flip(Nat.is_eq(p, q), _) == X.Next(r, 2n+q, w, 1n+p) : Bool}
      %later(r, 1n+q, w, 1n+p) : {Flip(Nat.is_eq(p, q), Later(r, q, w, 1n+p)) == _ : Bool}
      next.later(Nat.is_eq(p, q), r, p, q, w, h, {==})

def and.no(a: Bool) -> {a && False{} == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# never both parities
def apart(o: Nat, +p: Nat, +c: Bool) -> {Nat.is_eq(1n+p, o) && (Nat.is_eq(o, 0n) && c) == False{} : Bool}:
  match o:
    case 0n:
      {==}
    case 1n+(+q):
      and.no(Nat.is_eq(p, q))

# The words
# ---------

def own.if(b: Bool, +p: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +o: Nat, +e: {Nat.is_eq(l, p) == b : Bool}, a: T.Turned(Nat.is_eq(p, o), bs, cs, two, p, 48n), h: Li.Le(1n+l, 1n+p), next: Li.Le(1n+l, p) -> T.Turned(Nat.is_eq(l, o), bs, cs, two, l, 48n)) -> T.Turned(Nat.is_eq(l, o), bs, cs, two, l, 48n):
  match b:
    case True{}:
      %Equal.sym(Nat, l, p, K.eq.nat(l, p, e)) : T.Turned(Nat.is_eq(_, o), bs, cs, two, _, 48n)
      a
    case False{}:
      next(K.lt.le(l, p, K.lt.before(l, p, K.le.lt(l, 1n+p, h), e)))

def own.at(k: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +o: Nat, t: X.Own.turned(k, bs, cs, two, o), h: Li.Le(1n+l, k)) -> T.Turned(Nat.is_eq(l, o), bs, cs, two, l, 48n):
  match k t:
    case 0n _:
      K.ff(T.Turned(Nat.is_eq(l, o), bs, cs, two, l, 48n), h)
    case 1n+(+p) Tuple{a, +more}:
      own.if(Nat.is_eq(l, p), p, l, bs, cs, two, o, {==}, a, h, g => own.at(p, l, bs, cs, two, o, more, g))

def class.if(b: Bool, +p: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +o: Nat, +w: Nat, +e: {Nat.is_eq(l, p) == b : Bool}, a: T.Turned(Nat.is_eq(o, 0n) && Nat.is_le(w, T.Pow(p)), bs, cs, two, 0n, Nat.add(90n, p)), h: Li.Le(1n+l, 1n+p),
    next: Li.Le(1n+l, p) -> T.Turned(Nat.is_eq(o, 0n) && Nat.is_le(w, T.Pow(l)), bs, cs, two, 0n, Nat.add(90n, l))) -> T.Turned(Nat.is_eq(o, 0n) && Nat.is_le(w, T.Pow(l)), bs, cs, two, 0n, Nat.add(90n, l)):
  match b:
    case True{}:
      %Equal.sym(Nat, l, p, K.eq.nat(l, p, e)) : T.Turned(Nat.is_eq(o, 0n) && Nat.is_le(w, T.Pow(_)), bs, cs, two, 0n, Nat.add(90n, _))
      a
    case False{}:
      next(K.lt.le(l, p, K.lt.before(l, p, K.le.lt(l, 1n+p, h), e)))

def class.at(k: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +o: Nat, +w: Nat, t: X.Classes.turned(k, bs, cs, two, o, w), h: Li.Le(1n+l, k)) -> T.Turned(Nat.is_eq(o, 0n) && Nat.is_le(w, T.Pow(l)), bs, cs, two, 0n, Nat.add(90n, l)):
  match k t:
    case 0n _:
      K.ff(T.Turned(Nat.is_eq(o, 0n) && Nat.is_le(w, T.Pow(l)), bs, cs, two, 0n, Nat.add(90n, l)), h)
    case 1n+(+p) Tuple{a, +more}:
      class.if(Nat.is_eq(l, p), p, l, bs, cs, two, o, w, {==}, a, h, g => class.at(p, l, bs, cs, two, o, w, more, g))

# One lane, by which of its two parities turned
# ---------------------------------------------

def turned(a: Bool, c: Bool, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +b: Bool, +x: U32, +y: U32, +sx: Bt.Slot.is(bs, two, l, 48n, x), +sy: Bt.Slot.is(bs, two, 0n, Nat.add(90n, T.Class(l)), y), +e: {U32.xor(x, y) == Me.Bit(b) : U32},
    tl: T.Turned(a, bs, cs, two, l, 48n), tc: T.Turned(c, bs, cs, two, 0n, Nat.add(90n, T.Class(l))), +no: {a && c == False{} : Bool}) -> T.Bank.of(cs, two, Flip(a || c, b), l):
  match a c:
    case True{} True{}:
      K.ft(T.Bank.of(cs, two, Bool.not(b), l), no)
    case True{} False{}:
      Bk.kept.if(True{}, l, bs, cs, two, b, x, y, sx, sy, e, tl, tc)
    case False{} True{}:
      Bk.kept.if(False{}, l, bs, cs, two, b, x, y, sx, sy, e, tl, tc)
    case False{} False{}:
      (x, (y, (Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, l, 48n), Bt.Slot(bs, two, l, 48n), Some{x}, tl, sx), (Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, 0n, Nat.add(90n, T.Class(l))), Bt.Slot(bs, two, 0n, Nat.add(90n, T.Class(l))), Some{y}, tc, sy), e))))

def one(+p: Nat, +o: Nat, +w: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +r: Bool, +hw: {Nat.is_lt(o, w) == True{} : Bool}, +ri: {Bk.Right(w, 1n+p) == True{} : Bool}, +hl: Li.Le(2n+p, 64n), +os: X.Own.turned(64n, bs, cs, two, o), +ks: X.Classes.turned(6n, bs, cs, two, o, w),
    k: T.Bank.of(bs, two, X.Next(r, o, w, 1n+p), 1n+p)) -> T.Bank.of(cs, two, X.Next(r, 1n+o, w, 1n+p), 1n+p):
  match k:
    case (+x, (+y, (+sx, (+sy, +e)))):
      +l : Nat = 1n+p
      +c = T.Class(l)
      +a = Nat.is_eq(l, o)
      +z = Nat.is_eq(o, 0n)
      +n = Bool.not(Nat.is_lt(l, w))
      +sm = Bk.Both.same(Nat.is_le(w, T.Pow(c)), n)
      +en = {Bk.bool.same(Nat.is_le(w, T.Pow(c)), n, K.and.l(sm, Nat.is_lt(c, 6n), ri)) : {Nat.is_le(w, T.Pow(c)) == n : Bool}}
      %next(o, r, p, w, hw) : T.Bank.of(cs, two, _, l)
      turned(a, z && n, l, bs, cs, two, X.Next(r, o, w, l), x, y, sx, sy, e, own.at(64n, l, bs, cs, two, o, os, hl),
        (%en : T.Turned(z && _, bs, cs, two, 0n, Nat.add(90n, c)); class.at(6n, c, bs, cs, two, o, w, ks, K.lt.le(c, 6n, K.and.r(sm, Nat.is_lt(c, 6n), ri)))), apart(o, p, n))

def all(k: Nat, +o: Nat, +w: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +r: Bool, +hw: {Nat.is_lt(o, w) == True{} : Bool}, +ri: {Bk.Rights(k, w) == True{} : Bool}, +hk: Li.Le(1n+k, 64n), +os: X.Own.turned(64n, bs, cs, two, o), +ks: X.Classes.turned(6n, bs, cs, two, o, w),
    b: X.Nexts(k, bs, two, r, o, w)) -> X.Nexts(k, cs, two, r, 1n+o, w):
  match k b:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, more}:
      (one(p, o, w, bs, cs, two, r, hw, K.and.l(Bk.Right(w, 1n+p), Bk.Rights(p, w), ri), hk, os, ks, a),
        all(p, o, w, bs, cs, two, r, hw, K.and.r(Bk.Right(w, 1n+p), Bk.Rights(p, w), ri), K.le.trans(1n+p, 2n+p, 64n, K.le.succ(1n+p, 1n+p, K.le.refl(1n+p)), hk), os, ks, more))

def first(o: Nat, +w: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +r: Bool, +s: Bt.Slot.is(bs, two, 0n, 48n, Me.Bit(X.Next(r, o, w, 0n))), t: T.Turned(Nat.is_eq(0n, o), bs, cs, two, 0n, 48n)) -> Bt.Slot.is(cs, two, 0n, 48n, Me.Bit(X.Next(r, 1n+o, w, 0n))):
  match o:
    case 0n:
      %not.not(r) : Bt.Slot.is(cs, two, 0n, 48n, Me.Bit(_))
      Bk.first.turned(True{}, bs, cs, two, Bool.not(r), {==}, s, t)
    case 1n+(+q):
      %later(r, 1n+q, w, 0n) : Bt.Slot.is(cs, two, 0n, 48n, Me.Bit(_))
      Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, 0n, 48n), Bt.Slot(bs, two, 0n, 48n), Some{Me.Bit(r)}, t, (%Equal.sym(Bool, Later(r, q, w, 0n), X.Next(r, 1n+q, w, 0n), later(r, q, w, 0n)) : Bt.Slot.is(bs, two, 0n, 48n, Me.Bit(_)); s))

def steps.of(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +c: Nat, +r: Bool, +o: Nat, +hc: Li.Le(c, 6n), +hw: {Nat.is_lt(o, T.Pow(c)) == True{} : Bool}, n: X.Now(bs, two, r, o, T.Pow(c)), t: X.Took(bs, cs, two, o, T.Pow(c))) -> X.Now(cs, two, r, 1n+o, T.Pow(c)):
  match n t:
    case Tuple{+s, ns} Tuple{+os, +ks}:
      (first(o, T.Pow(c), bs, cs, two, r, s, own.at(64n, 0n, bs, cs, two, o, os, {==})), all(63n, o, T.Pow(c), bs, cs, two, r, hw, Bk.rights(c, hc), {==}, os, ks, ns))

def steps() -> X.Steps():
  +bs => +cs => +two => +c => +r => +o => +hc => +hw => n => t => steps.of(bs, cs, two, c, r, o, hc, hw, n, t)

# The two ends
# ------------

def begins.all(k: Nat, +bs: Mm.Buffers, +two: Nat, +r: Bool, +w: Nat, b: T.Banks.of(k, bs, two, Bool.not(r))) -> X.Nexts(k, bs, two, r, 0n, w):
  match k b:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, more}:
      (a, begins.all(p, bs, two, r, w, more))

def begins.of(+bs: Mm.Buffers, +two: Nat, +r: Bool, +w: Nat, b: T.Banks.fine(bs, two, Bool.not(r))) -> X.Now(bs, two, r, 0n, w):
  match b:
    case (s, more):
      (s, begins.all(63n, bs, two, r, w, more))

def begins() -> X.Begins():
  +bs => +two => +r => +w => b => begins.of(bs, two, r, w, b)

def last.pick(a: Bool, +r: Bool) -> {Bool.pick(Bool, a || Bool.not(a), r, Bool.not(r)) == r : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def last(+r: Bool, +w: Nat, +l: Nat, +h: {Nat.is_lt(0n, w) == True{} : Bool}) -> {X.Next(r, w, w, l) == r : Bool}:
  %Equal.sym(Bool, Nat.is_le(1n, w), True{}, K.lt.le(0n, w, h)) : {Bool.pick(Bool, _ && (Nat.is_lt(l, w) || Nat.is_le(w, l)), r, Bool.not(r)) == r : Bool}
  %Equal.sym(Bool, Nat.is_le(w, l), Bool.not(Nat.is_lt(l, w)), le.lt.not(w, l)) : {Bool.pick(Bool, Nat.is_lt(l, w) || _, r, Bool.not(r)) == r : Bool}
  last.pick(Nat.is_lt(l, w), r)

def ends.all(k: Nat, +bs: Mm.Buffers, +two: Nat, +r: Bool, +w: Nat, +h: {Nat.is_lt(0n, w) == True{} : Bool}, b: X.Nexts(k, bs, two, r, w, w)) -> T.Banks.of(k, bs, two, r):
  match k b:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, more}:
      ((%last(r, w, 1n+p, h) : T.Bank.of(bs, two, _, 1n+p); a), ends.all(p, bs, two, r, w, h, more))

def ends.of(+bs: Mm.Buffers, +two: Nat, +r: Bool, +w: Nat, +h: {Nat.is_lt(0n, w) == True{} : Bool}, b: X.Now(bs, two, r, w, w)) -> T.Banks.fine(bs, two, r):
  match b:
    case (s, more):
      ((%last(r, w, 0n, h) : Bt.Slot.is(bs, two, 0n, 48n, Me.Bit(_)); s), ends.all(63n, bs, two, r, w, h, more))

def ends() -> X.Ends():
  +bs => +two => +c => +r => b => ends.of(bs, two, r, T.Pow(c), Bk.one.lane(c), b)
