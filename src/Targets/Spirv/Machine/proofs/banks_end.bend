import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./group.bend as Sl
import ./assign.bend as A
import ./board_text.bend as Bt
import ./search.bend as S
import ./find.bend as F
import ./places.bend as P
import ./writes.bend as Wr
import ./banks_text.bend as T
import ./banks_run.bend as R

# The words that the lanes write at the end are those of T.Dispatched
# ===================================================================

# Words of the first slice
# ------------------------

def split(+two: Nat, +i: Nat) -> {P.At(0n, two, i) == U32.add(Gr.U(i), Gr.U(Sl.Slice.links(two))) : U32}:
  Equal.trans(U32, P.At(0n, two, i), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)), U32.add(Gr.U(i), Gr.U(Sl.Slice.links(two))), Gr.nat(Sl.Slice.links(two), i), Gr.comm(Gr.U(Sl.Slice.links(two)), Gr.U(i)))

def apart.if(q: Bool, +two: Nat, +i: Nat, +j: Nat, +e: {U32.is_eq(P.At(0n, two, i), P.At(0n, two, j)) == q : Bool}, +ne: {U32.is_eq(Gr.U(i), Gr.U(j)) == False{} : Bool}) -> {q == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      +k = Gr.U(Sl.Slice.links(two))
      +s = {Gr.cancel(Gr.U(i), Gr.U(j), k, Equal.trans(U32, U32.add(Gr.U(i), k), P.At(0n, two, i), U32.add(Gr.U(j), k), Equal.sym(U32, P.At(0n, two, i), U32.add(Gr.U(i), k), split(two, i)),
        Equal.trans(U32, P.At(0n, two, i), P.At(0n, two, j), U32.add(Gr.U(j), k), No.eq.of(P.At(0n, two, i), P.At(0n, two, j), e), split(two, j)))) : {Gr.U(i) == Gr.U(j) : U32}}
      Equal.trans(Bool, True{}, U32.is_eq(Gr.U(j), Gr.U(j)), False{}, Equal.sym(Bool, U32.is_eq(Gr.U(j), Gr.U(j)), True{}, No.eq.same(Gr.U(j))), (%s : {U32.is_eq(_, Gr.U(j)) == False{} : Bool}; ne))

# two words behind the machine of the first lane are two
def apart(+two: Nat, +i: Nat, +j: Nat, +si: S.Small(i), +sj: S.Small(j), +ne: {Nat.is_eq(i, j) == False{} : Bool}) -> {U32.is_eq(P.At(0n, two, i), P.At(0n, two, j)) == False{} : Bool}:
  apart.if(U32.is_eq(P.At(0n, two, i), P.At(0n, two, j)), two, i, j, {==},
    Equal.trans(Bool, U32.is_eq(Gr.U(i), Gr.U(j)), Nat.is_eq(i, j), False{}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(Gr.U(i), Gr.U(j)), Nat.cmp(i, j), F.cmp.small(i, j, si, sj)), ne))

def write.other(+two: Nat, +i: Nat, +j: Nat, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +si: S.Small(i), +sj: S.Small(j), +ne: {Nat.is_eq(i, j) == False{} : Bool}, h: {Bt.Hold.go(bs, two, 0n, i, x) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> {Bt.Slot(cs, two, 0n, j) == Bt.Slot(bs, two, 0n, j) : Maybe<&2, U32>}:
  Wr.other(bs, 0, P.At(0n, two, i), x, cs, 0, P.At(0n, two, j), h, (%Equal.sym(Bool, U32.is_eq(P.At(0n, two, j), P.At(0n, two, i)), False{}, apart(two, j, i, sj, si, Equal.trans(Bool, Nat.is_eq(j, i), Nat.is_eq(i, j), False{}, No.neq.sym(j, i), ne))) : {Bool.not(_) == True{} : Bool}; {==}))

# A class
# -------

def Same(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +i: Nat) -> Data:
  {Bt.Slot(cs, two, 0n, i) == Bt.Slot(bs, two, 0n, i) : Maybe<&2, U32>}

def flip.turned(+two: Nat, +l: Nat, +i: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, s: Sigma<U32, x => {Bt.Slot(bs, two, l, i) == Some{x} : Maybe<&2, U32>} & {Bt.Hold.go(bs, two, l, i, U32.xor(x, 1)) == Some{cs} : Maybe<&2, Mm.Buffers>}>) -> T.Turned(True{}, bs, cs, two, l, i):
  match s:
    case (+x, (a, b)):
      %Equal.sym(Maybe<&2, U32>, Bt.Slot(bs, two, l, i), Some{x}, a) : {Bt.Slot(cs, two, l, i) == Maybe.map(&2, U32, U32, y => U32.xor(y, 1), _) : Maybe<&2, U32>}
      Wr.there(bs, 0, P.At(l, two, i), U32.xor(x, 1), cs, b)

def one.turned(q: Bool, +two: Nat, +i: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: {T.Count.one(q, bs, two, i) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> T.Turned(q, bs, cs, two, 0n, i):
  match q:
    case True{}:
      flip.turned(two, 0n, i, bs, cs, R.one.slot(Bt.Slot(bs, two, 0n, i), bs, two, i, cs, h))
    case False{}:
      %K.some.inj(Mm.Buffers, bs, cs, h) : Same(bs, _, two, i)
      {==}

def flip.same(+two: Nat, +i: Nat, +j: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +si: S.Small(i), +sj: S.Small(j), +ne: {Nat.is_eq(i, j) == False{} : Bool}, s: Sigma<U32, x => {Bt.Slot(bs, two, 0n, i) == Some{x} : Maybe<&2, U32>} & {Bt.Hold.go(bs, two, 0n, i, U32.xor(x, 1)) == Some{cs} : Maybe<&2, Mm.Buffers>}>) -> Same(bs, cs, two, j):
  match s:
    case (+x, (_, b)):
      write.other(two, i, j, U32.xor(x, 1), bs, cs, si, sj, ne, b)

def one.same(q: Bool, +two: Nat, +i: Nat, +j: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +si: S.Small(i), +sj: S.Small(j), +ne: {Nat.is_eq(i, j) == False{} : Bool}, +h: {T.Count.one(q, bs, two, i) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> Same(bs, cs, two, j):
  match q:
    case True{}:
      flip.same(two, i, j, bs, cs, si, sj, ne, R.one.slot(Bt.Slot(bs, two, 0n, i), bs, two, i, cs, h))
    case False{}:
      %K.some.inj(Mm.Buffers, bs, cs, h) : Same(bs, _, two, j)
      {==}

# All of them
# -----------

def turned.after(q: Bool, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +i: Nat, s: Same(ds, cs, two, i), t: T.Turned(q, bs, ds, two, 0n, i)) -> T.Turned(q, bs, cs, two, 0n, i):
  match q:
    case True{}:
      Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, 0n, i), Bt.Slot(ds, two, 0n, i), Maybe.map(&2, U32, U32, x => U32.xor(x, 1), Bt.Slot(bs, two, 0n, i)), s, t)
    case False{}:
      Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, 0n, i), Bt.Slot(ds, two, 0n, i), Bt.Slot(bs, two, 0n, i), s, t)

def turned.if(q: Bool, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +i: Nat, s: Same(bs, ds, two, i), t: T.Turned(q, ds, cs, two, 0n, i)) -> T.Turned(q, bs, cs, two, 0n, i):
  match q:
    case True{}:
      Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, 0n, i), Maybe.map(&2, U32, U32, x => U32.xor(x, 1), Bt.Slot(ds, two, 0n, i)), Maybe.map(&2, U32, U32, x => U32.xor(x, 1), Bt.Slot(bs, two, 0n, i)), t,
        Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => Maybe.map(&2, U32, U32, x => U32.xor(x, 1), m), Bt.Slot(ds, two, 0n, i), Bt.Slot(bs, two, 0n, i), s))
    case False{}:
      Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, 0n, i), Bt.Slot(ds, two, 0n, i), Bt.Slot(bs, two, 0n, i), t, s)

def turned.before(+q: Bool, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +i: Nat, s: Same(bs, ds, two, i), t: T.Turned(q, ds, cs, two, 0n, i)) -> T.Turned(q, bs, cs, two, 0n, i):
  turned.if(q, bs, ds, cs, two, i, s, t)

def Steps(+p: Nat, +c: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +w: Nat) -> Type:
  Sigma<Mm.Buffers, ds => {T.Count.one(Nat.is_le(w, T.Pow(c)), bs, two, Nat.add(90n, c)) == Some{ds} : Maybe<&2, Mm.Buffers>} & {T.Counted(p, 1n+c, ds, two, w) == Some{cs} : Maybe<&2, Mm.Buffers>}>

def small.class(+c: Nat, h: Li.Le(c, 6n)) -> S.Small(Nat.add(90n, c)):
  K.le.trans(Nat.add(90n, c), Nat.add(90n, 6n), 448n, K.le.mono(90n, c, 6n, h), {==})

def ne.less(a: Nat, b: Nat, h: Li.Le(1n+a, b)) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a b:
    case _ 0n:
      K.ff({Nat.is_eq(0n, a) == False{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+(+a) 1n+(+b):
      ne.less(a, b, h)

# a class before those that are counted is as it was
def same.step(+p: Nat, +c: Nat, +i: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +w: Nat, +hc: Li.Le(c, 6n), +h: Li.Le(1n+i, c), s: Steps(p, c, bs, cs, two, w), next: @+ds: Mm.Buffers -> {T.Counted(p, 1n+c, ds, two, w) == Some{cs} : Maybe<&2, Mm.Buffers>} -> Same(ds, cs, two, Nat.add(90n, i))) -> Same(bs, cs, two, Nat.add(90n, i)):
  match s:
    case (+ds, (a, b)):
      +j = Nat.add(90n, i)
      Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, 0n, j), Bt.Slot(ds, two, 0n, j), Bt.Slot(bs, two, 0n, j), next(ds)(b),
        one.same(Nat.is_le(w, T.Pow(c)), two, Nat.add(90n, c), j, bs, ds, small.class(c, hc), small.class(i, K.le.trans(i, 1n+i, 6n, K.le.succ(i, i, K.le.refl(i)), K.le.trans(1n+i, c, 6n, h, hc))), ne.less(i, c, h), a))

def same.from(k: Nat, +c: Nat, +i: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +w: Nat, +hk: Li.Le(Nat.add(k, c), 6n), +h: Li.Le(1n+i, c), g: {T.Counted(k, c, bs, two, w) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> Same(bs, cs, two, Nat.add(90n, i)):
  match k:
    case 0n:
      %K.some.inj(Mm.Buffers, bs, cs, g) : Same(bs, _, two, Nat.add(90n, i))
      {==}
    case 1n+(+p):
      same.step(p, c, i, bs, cs, two, w, K.le.trans(c, Nat.add(1n+p, c), 6n, K.le.right(1n+p, c), hk), h, R.step.split(T.Count.one(Nat.is_le(w, T.Pow(c)), bs, two, Nat.add(90n, c)), p, 1n+c, two, w, cs, g),
        +ds => b => same.from(p, 1n+c, i, ds, cs, two, w, (%Equal.sym(Nat, Nat.add(p, 1n+c), 1n+Nat.add(p, c), K.add.succ(p, c)) : Li.Le(_, 6n); hk), K.le.succ(1n+i, c, h), b))

def more(c: Nat, i: Nat, h: Li.Le(c, i), e: {Nat.is_eq(c, i) == False{} : Bool}) -> Li.Le(1n+c, i):
  match c i:
    case 0n 0n:
      K.ft(Li.Le(1n, 0n), e)
    case 0n 1n+(+i):
      K.le.of_zero(i)
    case 1n+(+c) 0n:
      K.ff(Li.Le(2n+c, 0n), h)
    case 1n+(+c) 1n+(+i):
      more(c, i, h, e)

def turned.step(q: Bool, +p: Nat, +c: Nat, +i: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +w: Nat, +e: {Nat.is_eq(c, i) == q : Bool}, +hk: Li.Le(Nat.add(p, 1n+c), 6n), +h: Li.Le(c, i), +i6: Li.Le(i, 6n), s: Steps(p, c, bs, cs, two, w),
    next: Li.Le(1n+c, i) -> @+ds: Mm.Buffers -> {T.Counted(p, 1n+c, ds, two, w) == Some{cs} : Maybe<&2, Mm.Buffers>} -> T.Turned(Nat.is_le(w, T.Pow(i)), ds, cs, two, 0n, Nat.add(90n, i))) -> T.Turned(Nat.is_le(w, T.Pow(i)), bs, cs, two, 0n, Nat.add(90n, i)):
  match q s:
    case True{} Tuple{+ds, (a, b)}:
      %K.eq.nat(c, i, e) : T.Turned(Nat.is_le(w, T.Pow(_)), bs, cs, two, 0n, Nat.add(90n, _))
      turned.after(Nat.is_le(w, T.Pow(c)), bs, ds, cs, two, Nat.add(90n, c), same.from(p, 1n+c, c, ds, cs, two, w, hk, K.le.refl(1n+c), b), one.turned(Nat.is_le(w, T.Pow(c)), two, Nat.add(90n, c), bs, ds, a))
    case False{} Tuple{+ds, (a, b)}:
      +l = {more(c, i, h, e) : Li.Le(1n+c, i)}
      turned.before(Nat.is_le(w, T.Pow(i)), bs, ds, cs, two, Nat.add(90n, i),
        one.same(Nat.is_le(w, T.Pow(c)), two, Nat.add(90n, c), Nat.add(90n, i), bs, ds, small.class(c, K.le.trans(c, i, 6n, h, i6)), small.class(i, i6), e, a), next(l)(ds)(b))

def turned.from(k: Nat, +c: Nat, +i: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +w: Nat, +hk: Li.Le(Nat.add(k, c), 6n), +h: Li.Le(c, i), +g: Li.Le(1n+i, Nat.add(k, c)), +i6: Li.Le(i, 6n), z: {T.Counted(k, c, bs, two, w) == Some{cs} : Maybe<&2, Mm.Buffers>}) ->
    T.Turned(Nat.is_le(w, T.Pow(i)), bs, cs, two, 0n, Nat.add(90n, i)):
  match k:
    case 0n:
      K.ff(T.Turned(Nat.is_le(w, T.Pow(i)), bs, cs, two, 0n, Nat.add(90n, i)), Equal.trans(Bool, False{}, Nat.is_le(1n+i, i), True{}, Equal.sym(Bool, Nat.is_le(1n+i, i), False{}, Na.succ.not(i)), K.le.trans(1n+i, c, i, g, h)))
    case 1n+(+p):
      +e = {Equal.sym(Nat, Nat.add(p, 1n+c), 1n+Nat.add(p, c), K.add.succ(p, c)) : {1n+Nat.add(p, c) == Nat.add(p, 1n+c) : Nat}}
      turned.step(Nat.is_eq(c, i), p, c, i, bs, cs, two, w, {==}, (%e : Li.Le(_, 6n); hk), h, i6, R.step.split(T.Count.one(Nat.is_le(w, T.Pow(c)), bs, two, Nat.add(90n, c)), p, 1n+c, two, w, cs, z),
        l => +ds => b => turned.from(p, 1n+c, i, ds, cs, two, w, (%e : Li.Le(_, 6n); hk), l, (%e : Li.Le(1n+i, _); g), i6, b))

def classes(k: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +w: Nat, +h: Li.Le(k, 6n), +z: {T.Counted(6n, 0n, bs, two, w) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> T.Classes.turned(k, bs, cs, two, w):
  match k:
    case 0n:
      Unit{}
    case 1n+(+p):
      +q = K.le.trans(p, 1n+p, 6n, K.le.succ(p, p, K.le.refl(p)), h)
      (turned.from(6n, 0n, p, bs, cs, two, w, {==}, K.le.of_zero(p), h, q, z), classes(p, bs, cs, two, w, q, z))

# WHAT THE FIRST LANE COUNTS is what T.Dispatched says of the classes
def counted(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +w: Nat, +z: {T.Counted(6n, 0n, bs, two, w) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> T.Classes.turned(6n, bs, cs, two, w):
  classes(6n, bs, cs, two, w, {==}, z)

# the own parity of a lane, after its last write
def turned.own(+two: Nat, +l: Nat, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, a: Bt.Slot.is(bs, two, l, 48n, x), b: {Bt.Hold.go(bs, two, l, 48n, U32.xor(x, 1)) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> T.Turned(True{}, bs, cs, two, l, 48n):
  flip.turned(two, l, 48n, bs, cs, (x, (a, b)))

# the epoch in the bank of the next dispatch
def said(+two: Nat, +b: Bool, +e: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, h: {Bt.Hold.go(bs, two, 0n, Nat.add(50n, A.One(b)), e) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> Bt.Slot.is(cs, two, 0n, Nat.add(50n, A.One(b)), e):
  Wr.there(bs, 0, P.At(0n, two, Nat.add(50n, A.One(b))), e, cs, h)
