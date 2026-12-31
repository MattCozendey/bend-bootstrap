# The first code of the lane machine has a meaning
# ================================================
#
# G2 of handover/lane-law-split.txt. LEMMA starts: Start of ./passes.bend runs on each lane that the host starts (Ready): control has all slices, the lane finds the bank b, the first lane says how many lanes there were (u), and
# the word that the lane still has to say to a record (104) is 0 or a place in the memory (Echo).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./floats/numbers.bend as Fn
import ./floats/mul.bend as Fm
import ./operand.bend as O
import ./words.bend as Wo
import ./writes.bend as W
import ./stores.bend as St
import ./lets.bend as Le
import ./passes_step.bend as Ps
import ./passes_count.bend as Pc
import ./park_words.bend as Pw
import ../peers.bend as Pr
import ./assign.bend as A
import ./board_text.bend as Bt
import ./banks_text.bend as T
import ./banks_run.bend as Rn
import ./banks_peers.bend as Pe
import ./banks_hears.bend as He
import ./begins.bend as Bg
import ./places.bend as P
import ./search.bend as Se
import ./width_text.bend as Wt
import ./width.bend as Wd
import ./passes.bend as Pa
import ./passes_code.bend as Pd
import ./park_pass.bend as Pp
import ./park_kept.bend as Pt
import ./sure.bend as Su

def Vals() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# there is a run
def Ok(+m: Maybe<&2, Me.St>) -> Data:
  Yes(Maybe.is_some(&2, Me.St, m))

def ok.eq(+a: Maybe<&2, Me.St>, +b: Maybe<&2, Me.St>, e: {a == b : Maybe<&2, Me.St>}, h: Ok(b)) -> Ok(a):
  %Equal.sym(Maybe<&2, Me.St>, a, b, e) : Ok(_)
  h

def ok.some(+a: Maybe<&2, Me.St>, +s: Me.St, e: {a == Some{s} : Maybe<&2, Me.St>}) -> Ok(a):
  ok.eq(a, Some{s}, e, {==})

# The statement
# -------------

# the word that the lane still says to a record is 0, or the record is there
def Echo(+bs: Mm.Buffers, +two: Nat, +l: Nat) -> Data:
  Sigma<&2, &2, U32, x => K.P2(Bt.Slot.is(bs, two, l, 104n, x), Either<&2, &2, {x == 0 : U32}, W.In(bs, 1, O.Right(x, 2n))>)>

# what the lane l needs of the buffers
def Lane.ready(+two: Nat, +b: Bool, +u: Nat, +l: Nat, +bs: Mm.Buffers) -> Data:
  K.P2(Pw.Room(bs, 0, Su.Need(two)), K.P2(T.Banks.fine(bs, two, b), K.P2(Sigma<&2, &2, U32, e => T.Epoch.fine(bs, two, b, e)>, K.P2(K.P2(Bt.Slot.is(bs, two, 0n, Nat.add(82n, A.One(b)), Gr.U(u)), Li.Le(u, 64n)), Echo(bs, two, l)))))

# Words of a lane
# ---------------

def Size(+two: Nat) -> Nat:
  Sl.Slice.size(two)

# the place of the word i behind the machine of the lane l
def Spot(+l: Nat, +two: Nat, +i: Nat) -> Nat:
  Nat.add(Nat.mul(l, Size(two)), Nat.add(Sl.Slice.links(two), i))

def spot.lt(+l: Nat, +two: Nat, +i: Nat, +hl: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, 128n)) -> Li.Le(1n+Spot(l, two, i), Su.Need(two)):
  Sl.lanes.inside(l, 64n, two, Nat.add(Sl.Slice.links(two), i), Su.Need(two), hl, Sl.link.word(two, i, hi), K.le.add(Nat.mul(64n, Size(two)), 64n))

def spot.in(+l: Nat, +two: Nat, +i: Nat, +bs: Mm.Buffers, r: Pw.Room(bs, 0, Su.Need(two)), +hl: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, 128n)) -> W.In(bs, 0, Gr.U(Spot(l, two, i))):
  Pw.room.in(bs, 0, Su.Need(two), r, Spot(l, two, i), spot.lt(l, two, i, hl, hi))

def need.fits(+two: Nat, +bs: Mm.Buffers, r: Pw.Room(bs, 0, Su.Need(two))) -> Pc.Fits(Su.Need(two)):
  (_, (_, (_, (_, f)))) = r
  f

def spot.fits(+l: Nat, +two: Nat, +i: Nat, +f: Pc.Fits(Su.Need(two)), +hl: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, 128n)) -> Pc.Fits(Spot(l, two, i)):
  N.fits.le(Nu.n32(), Spot(l, two, i), Su.Need(two), K.lt.weak(Spot(l, two, i), Su.Need(two), K.le.lt(Spot(l, two, i), Su.Need(two), spot.lt(l, two, i, hl, hi))), f)

# there is a word
def slot.some(+l: Nat, +two: Nat, +i: Nat, +bs: Mm.Buffers, +r: Pw.Room(bs, 0, Su.Need(two)), +hl: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, 128n)) -> Sigma<&2, &2, U32, x => Bt.Slot.is(bs, two, l, i, x)>:
  +p = Gr.U(Spot(l, two, i))
  (Pw.Val(Me.Read(bs, 0, p)), Pw.read.some(bs, 0, p, spot.in(l, two, i, bs, r, hl, hi)))

def Put(+bs: Mm.Buffers, +l: Nat, +two: Nat, +i: Nat, +x: U32) -> Mm.Buffers:
  St.Do(bs, 0, Gr.U(Spot(l, two, i)), x)

def put.is(+bs: Mm.Buffers, +l: Nat, +two: Nat, +i: Nat, +x: U32, +r: Pw.Room(bs, 0, Su.Need(two)), +hl: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, 128n)) -> {Bt.Hold.go(bs, two, l, i, x) == Some{Put(bs, l, two, i, x)} : Maybe<&2, Mm.Buffers>}:
  St.do.is(bs, 0, Gr.U(Spot(l, two, i)), x, spot.in(l, two, i, bs, r, hl, hi))

# another word
def slot.near(+bs: Mm.Buffers, +l: Nat, +two: Nat, +i: Nat, +x: U32, +m: Nat, +j: Nat, +r: Pw.Room(bs, 0, Su.Need(two)), +hl: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, 128n), +hm: Li.Le(1n+m, 64n), +hj: Li.Le(1n+j, 128n), ne: {Nat.is_eq(Spot(l, two, i), Spot(m, two, j)) == False{} : Bool}) ->
  {Bt.Slot(Put(bs, l, two, i, x), two, m, j) == Bt.Slot(bs, two, m, j) : Maybe<&2, U32>}:
  +f = need.fits(two, bs, r)
  Pp.stays(bs, 0, Gr.U(Spot(l, two, i)), x, 0, Gr.U(Spot(m, two, j)), spot.in(l, two, i, bs, r, hl, hi), Pp.other.word(Spot(l, two, i), Spot(m, two, j), spot.fits(l, two, i, f, hl, hi), spot.fits(m, two, j, f, hm, hj), ne))

# a word of the first lane is none of a later one
def first.ne(+l: Nat, +two: Nat, +i: Nat, +j: Nat, +h0: Li.Le(1n, l), +hj: Li.Le(1n+j, 128n)) -> {Nat.is_eq(Spot(l, two, i), Spot(0n, two, j)) == False{} : Bool}:
  Pt.eq.flip(Spot(0n, two, j), Spot(l, two, i), Pp.lt.ne(Spot(0n, two, j), Spot(l, two, i), Sl.lanes.apart(0n, l, two, Nat.add(Sl.Slice.links(two), j), Nat.add(Sl.Slice.links(two), i), h0, Sl.link.word(two, j, hj))))

def add.ne(a: Nat, +i: Nat, +j: Nat, +h: {Nat.is_eq(i, j) == False{} : Bool}) -> {Nat.is_eq(Nat.add(a, i), Nat.add(a, j)) == False{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+(+p):
      add.ne(p, i, j, h)

def own.ne(+l: Nat, +two: Nat, +i: Nat, +j: Nat, +h: {Nat.is_eq(i, j) == False{} : Bool}) -> {Nat.is_eq(Spot(l, two, i), Spot(l, two, j)) == False{} : Bool}:
  add.ne(Nat.mul(l, Size(two)), Nat.add(Sl.Slice.links(two), i), Nat.add(Sl.Slice.links(two), j), add.ne(Sl.Slice.links(two), i, j, h))

# What stays when a later lane writes a word of its links
# -------------------------------------------------------

def Facts.more(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +bs: Mm.Buffers) -> Data:
  K.P2({Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, K.P2(Bt.Slot.is(bs, two, 0n, Nat.add(82n, A.One(b)), Gr.U(u)), Echo(bs, two, l)))

def Facts(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +bs: Mm.Buffers) -> Data:
  K.P2(Pw.Room(bs, 0, Su.Need(two)), Facts.more(l, two, b, u, bs))

def one.lt(+k: Nat, b: Bool, +h: Li.Le(2n+k, 128n)) -> Li.Le(1n+Nat.add(k, A.One(b)), 128n):
  match b:
    case True{}:
      %K.add.comm(1n, k) : Li.Le(1n+_, 128n)
      h
    case False{}:
      %Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : Li.Le(1n+_, 128n)
      K.le.trans(1n+k, 2n+k, 128n, K.le.succ(1n+k, 1n+k, K.le.refl(1n+k)), h)

def in.put(+bs: Mm.Buffers, +l: Nat, +two: Nat, +i: Nat, +x: U32, +hi: W.In(bs, 0, Gr.U(Spot(l, two, i))), +j: U32, h: W.In(bs, 1, j)) -> W.In(Put(bs, l, two, i, x), 1, j):
  W.in.move(bs, Put(bs, l, two, i, x), 1, j, St.do.size(bs, 0, Gr.U(Spot(l, two, i)), x, 1, hi), h)

def put.got(+bs: Mm.Buffers, +l: Nat, +two: Nat, +i: Nat, +x: U32, +r: Pw.Room(bs, 0, Su.Need(two)), +hl: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, 128n)) -> Bt.Slot.is(Put(bs, l, two, i, x), two, l, i, x):
  +j = Gr.U(Spot(l, two, i))
  %Equal.sym(Maybe<&2, U32>, Me.Read(Put(bs, l, two, i, x), 0, j), Bool.pick(Maybe<&2, U32>, St.Same(0, j, 0, j), Some{x}, Me.Read(bs, 0, j)), St.get.do(bs, 0, j, x, 0, j, spot.in(l, two, i, bs, r, hl, hi))) : {_ == Some{x} : Maybe<&2, U32>}
  %Equal.sym(Bool, St.Same(0, j, 0, j), True{}, Wo.same(j)) : {Bool.pick(Maybe<&2, U32>, _, Some{x}, Me.Read(bs, 0, j)) == Some{x} : Maybe<&2, U32>}
  {==}

def echo.place(+bs: Mm.Buffers, +l: Nat, +two: Nat, +i: Nat, +x: U32, +y: U32, +hi: W.In(bs, 0, Gr.U(Spot(l, two, i))), d: Either<&2, &2, {y == 0 : U32}, W.In(bs, 1, O.Right(y, 2n))>) -> Either<&2, &2, {y == 0 : U32}, W.In(Put(bs, l, two, i, x), 1, O.Right(y, 2n))>:
  match d:
    case Inl{e}:
      Inl{e}
    case Inr{g}:
      Inr{in.put(bs, l, two, i, x, hi, O.Right(y, 2n), g)}

# the word 104 is what it was, or 0
def echo.if(q: Bool, +bs: Mm.Buffers, +l: Nat, +two: Nat, +i: Nat, +x: U32, +e: {Nat.is_eq(i, 104n) == q : Bool}, +r: Pw.Room(bs, 0, Su.Need(two)), +hl: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, 128n), h: Echo(bs, two, l), z: Either<&2, &2, {x == 0 : U32}, {Nat.is_eq(i, 104n) == False{} : Bool}>) -> Echo(Put(bs, l, two, i, x), two, l):
  match q h z:
    case True{} _ Inl{+ex}:
      +ei = K.eq.nat(i, 104n, e)
      (0, ((%Equal.sym(U32, x, 0, ex) : Bt.Slot.is(Put(bs, l, two, i, _), two, l, 104n, 0); %Equal.sym(Nat, i, 104n, ei) : Bt.Slot.is(Put(bs, l, two, _, 0), two, l, 104n, 0); put.got(bs, l, two, 104n, 0, r, hl, {==})), Inl{{==}}))
    case True{} _ Inr{+ne}:
      K.ft(Echo(Put(bs, l, two, i, x), two, l), Equal.trans(Bool, True{}, Nat.is_eq(i, 104n), False{}, Equal.sym(Bool, Nat.is_eq(i, 104n), True{}, e), ne))
    case False{} Tuple{+y, Tuple{+ey, d}} _:
      (y, (Equal.trans(Maybe<&2, U32>, Bt.Slot(Put(bs, l, two, i, x), two, l, 104n), Bt.Slot(bs, two, l, 104n), Some{y}, slot.near(bs, l, two, i, x, l, 104n, r, hl, hi, hl, {==}, own.ne(l, two, i, 104n, e)), ey), echo.place(bs, l, two, i, x, y, spot.in(l, two, i, bs, r, hl, hi), d)))

def facts.put(+l: Nat, +two: Nat, +b: Bool, +u: Nat, +bs: Mm.Buffers, +i: Nat, +x: U32, f: Facts(l, two, b, u, bs), +h0: Li.Le(1n, l), +hl: Li.Le(1n+l, 64n), +hi: Li.Le(1n+i, 128n), z: Either<&2, &2, {x == 0 : U32}, {Nat.is_eq(i, 104n) == False{} : Bool}>) -> Facts(l, two, b, u, Put(bs, l, two, i, x)):
  (+r, (t, (s, e))) = f
  +w = spot.in(l, two, i, bs, r, hl, hi)
  +j = Nat.add(82n, A.One(b))
  +hj = one.lt(82n, b, {==})
  (Pw.room.do(bs, 0, Gr.U(Spot(l, two, i)), x, 0, Su.Need(two), r, w), (Equal.trans(Maybe<&2, U32>, Me.Read(Put(bs, l, two, i, x), 3, 4), Me.Read(bs, 3, 4), Some{Gr.U(two)}, Su.other.buf(bs, Gr.U(Spot(l, two, i)), x, w), t),
    (Equal.trans(Maybe<&2, U32>, Bt.Slot(Put(bs, l, two, i, x), two, 0n, j), Bt.Slot(bs, two, 0n, j), Some{Gr.U(u)}, slot.near(bs, l, two, i, x, 0n, j, r, hl, hi, {==}, hj, first.ne(l, two, i, j, h0, hj)), s), echo.if(Nat.is_eq(i, 104n), bs, l, two, i, x, {==}, r, hl, hi, e, z))))

# the words ps are words of the links
def Links(ps: List<&2, Nat>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      K.P2(Li.Le(1n+i, 128n), Links(rest))

def Left(+m: Maybe<&2, Mm.Buffers>, +l: Nat, +two: Nat, +b: Bool, +u: Nat) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => K.P2({m == Some{cs} : Maybe<&2, Mm.Buffers>}, Facts(l, two, b, u, cs))>

# they are 0 then
def zeros(ps: List<&2, Nat>, +l: Nat, +two: Nat, +b: Bool, +u: Nat, +bs: Mm.Buffers, +f: Facts(l, two, b, u, bs), +h0: Li.Le(1n, l), +hl: Li.Le(1n+l, 64n), k: Links(ps)) -> Left(T.Holds(ps, 0, Some{bs}, two, l), l, two, b, u):
  match ps k:
    case Nil{} _:
      (bs, ({==}, f))
    case Con{+i, +rest} Tuple{+hi, ks}:
      +ds = Put(bs, l, two, i, 0)
      %Equal.sym(Maybe<&2, Mm.Buffers>, Bt.Hold.go(bs, two, l, i, 0), Some{ds}, put.is(bs, l, two, i, 0, K.p2.fst(Pw.Room(bs, 0, Su.Need(two)), Facts.more(l, two, b, u, bs), f), hl, hi)) : Left(T.Holds(rest, 0, _, two, l), l, two, b, u)
      zeros(rest, l, two, b, u, ds, facts.put(l, two, b, u, bs, i, 0, f, h0, hl, hi, Inl{{==}}), h0, hl, ks)

# LEMMA: a lane hears of an epoch
def heard(same: Bool, +l: Nat, +two: Nat, +b: Bool, +u: Nat, +e: U32, +bs: Mm.Buffers, +f: Facts(l, two, b, u, bs), +h0: Li.Le(1n, l), +hl: Li.Le(1n+l, 64n)) -> Left(T.Heard(same, bs, two, l, e), l, two, b, u):
  match same:
    case True{}:
      (bs, ({==}, f))
    case False{}:
      +ds = Put(bs, l, two, 47n, e)
      %Equal.sym(Maybe<&2, Mm.Buffers>, Bt.Hold.go(bs, two, l, 47n, e), Some{ds}, put.is(bs, l, two, 47n, e, K.p2.fst(Pw.Room(bs, 0, Su.Need(two)), Facts.more(l, two, b, u, bs), f), hl, {==})) : Left(T.Holds([96n, 97n, 87n, 104n, 80n, 81n, 84n, 17n], 0, _, two, l), l, two, b, u)
      zeros([96n, 97n, 87n, 104n, 80n, 81n, 84n, 17n], l, two, b, u, ds, facts.put(l, two, b, u, bs, 47n, e, f, h0, hl, {==}, Inr{{==}}), h0, hl, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))
