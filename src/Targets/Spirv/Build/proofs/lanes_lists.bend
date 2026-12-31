# Two lists of the same boards, and a record from its address
# ==========================================================
#
# For ./lanes_counted.bend. Each clause of the state that speaks of the boards of the last dispatch names a list of its own. All of them are read from the same words, so the shorter one is the start of the longer one, and who takes an
# offer by the shorter one takes it by the longer one. A record is known by its address in bytes: the memory of the module has fewer than 65536 pages.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/eight.bend as Eg
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Model/proofs/up.bend as Up
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/operand.bend as O
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/boot.bend as Bo
import ../../Link/proofs/frames.bend as Fm
import ./lanes_before.bend as Be
import ./lanes_apart.bend as Ap
import ./lanes_state.bend as S
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp
import ./lanes_still_state.bend as St

def Words() -> Data:
  List<&2, U32>

def And(xs: Words(), ys: Words()) -> Words():
  List.append(&2, U32, xs, ys)

def Len(xs: Words()) -> Nat:
  List.length(&2, U32, xs)

# The start of a list
# -------------------

def Starts(+xs: Words(), +zs: Words()) -> Data:
  Hp.Ex(Words(), ys => {zs == And(xs, ys) : Words()})

def con(+x: U32, +y: U32, +xs: Words(), +zs: Words(), +e: {y == x : U32}, h: Starts(xs, zs)) -> Starts(Con{x, xs}, Con{y, zs}):
  match h:
    case (+ys, +f):
      (ys, Equal.trans(Words(), Con{y, zs}, Con{x, zs}, Con{x, And(xs, ys)}, Equal.cong(U32, Words(), a => Con{a, zs}, y, x, e), Equal.cong(Words(), Words(), a => Con{x, a}, zs, And(xs, ys), f)))

def word(+bs: Mm.Buffers, +two: Nat, +l: Nat, +i: Nat, +x: U32, +y: U32, +a: Bt.Slot.is(bs, two, l, i, x), +b: Bt.Slot.is(bs, two, l, i, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, Bt.Slot(bs, two, l, i), Some{y}, Equal.sym(Maybe<&2, U32>, Bt.Slot(bs, two, l, i), Some{x}, a), b))

def counted(+w: U32, +u: U32, +e: U32, +x: U32, +y: U32, +a: {x == Bt.Counted(w, e) : U32}, +b: {y == Bt.Counted(u, e) : U32}, +c: {w == u : U32}) -> {y == x : U32}:
  Equal.trans(U32, y, Bt.Counted(u, e), x, b, Equal.trans(U32, Bt.Counted(u, e), Bt.Counted(w, e), x, Equal.cong(U32, U32, z => Bt.Counted(z, e), u, w, Equal.sym(U32, w, u, c)), Equal.sym(U32, x, Bt.Counted(w, e), a)))

# LEMMA. The shorter list of the boards from j on is the start of the longer one
def starts(xs: Words(), zs: Words(), +j: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, le: Gc.Le(Len(xs), Len(zs)), h: Bt.Shown(xs, j, bs, two, b, e), g: Bt.Shown(zs, j, bs, two, b, e)) -> Starts(xs, zs):
  match xs zs h g:
    case Nil{} +zs0 _ _:
      (zs0, {==})
    case Con{+x, +xs1} Nil{} _ _:
      K.ff(Starts(Con{x, xs1}, Nil{}), le)
    case Con{+x, +xs1} Con{+y, +zs1} Tuple{Tuple{+w, Tuple{+a, +c}}, r} Tuple{Tuple{+u, Tuple{+d, +f}}, q}:
      con(x, y, xs1, zs1, counted(w, u, e, x, y, c, f, word(bs, two, j, Bt.Place(b, 0n), w, u, a, d)), starts(xs1, zs1, 1n+j, bs, two, b, e, le, r, q))

def nth(l: Nat, xs: Words(), +ys: Words(), h: Gc.Le(1n+l, Len(xs))) -> {Gr.Nth(l, And(xs, ys)) == Gr.Nth(l, xs) : U32}:
  match l xs:
    case +l0 Nil{}:
      K.ff({Gr.Nth(l0, ys) == Gr.Nth(l0, Nil{}) : U32}, h)
    case 0n Con{_, _}:
      {==}
    case 1n+(+p) Con{_, +rest}:
      nth(p, rest, ys, h)

def first(l: Nat, xs: Words(), +ys: Words(), h: Gc.Le(l, Len(xs))) -> {As.First(l, And(xs, ys)) == As.First(l, xs) : Words()}:
  match l xs:
    case 0n _:
      {==}
    case 1n+(+p) Nil{}:
      K.ff({As.First(1n+p, ys) == Nil{} : Words()}, h)
    case 1n+(+p) Con{+x, +rest}:
      Equal.cong(Words(), Words(), a => Con{x, a}, As.First(p, And(rest, ys)), As.First(p, rest), first(p, rest, ys, h))

def none(l: Nat) -> {Gr.Nth(l, Nil{}) == 0 : U32}:
  match l:
    case 0n:
      {==}
    case 1n+_:
      {==}

# a free lane is one of the list
def free(l: Nat, xs: Words(), h: S.Yes(As.Free(Gr.Nth(l, xs)))) -> Gc.Le(1n+l, Len(xs)):
  match l xs:
    case +l0 Nil{}:
      K.ff(Gc.Le(1n+l0, 0n), (%none(l0) : S.Yes(As.Free(_)); h))
    case 0n Con{_, +rest}:
      K.le.of_zero(Len(rest))
    case 1n+(+p) Con{_, +rest}:
      free(p, rest, h)

def down(+l: Nat, +n: Nat, h: Gc.Le(1n+l, n)) -> Gc.Le(l, n):
  K.le.trans(l, 1n+l, n, K.le.succ(l, l, K.le.refl(l)), h)

# LEMMA. Who takes an offer by a list takes it by each longer one
def takes(+xs: Words(), +ys: Words(), +l: Nat, +j: Nat, +k: Nat, h: As.Takes(xs, l, j, k)) -> As.Takes(And(xs, ys), l, j, k):
  match h:
    case (+a, (+b, +c)):
      +hl = {free(l, xs, a) : Gc.Le(1n+l, Len(xs))}
      +hj = {St.shows.low(j, xs, k, c) : Gc.Le(1n+j, Len(xs))}
      +ea = Equal.sym(Words(), As.First(j, And(xs, ys)), As.First(j, xs), first(j, xs, ys, down(j, Len(xs), hj)))
      +eb = Equal.sym(Words(), As.First(l, And(xs, ys)), As.First(l, xs), first(l, xs, ys, down(l, Len(xs), hl)))
      ((%Equal.sym(U32, Gr.Nth(l, And(xs, ys)), Gr.Nth(l, xs), nth(l, xs, ys, hl)) : S.Yes(As.Free(_)); a),
        ((%ea : {Nat.add(As.Opens(_), k) == As.Frees(As.First(l, And(xs, ys))) : Nat}; %eb : {Nat.add(As.Opens(As.First(j, xs)), k) == As.Frees(_) : Nat}; b),
          (%Equal.sym(U32, Gr.Nth(j, And(xs, ys)), Gr.Nth(j, xs), nth(j, xs, ys, hj)) : S.Yes(Nat.is_lt(k, As.Open(_))); c)))

def gives.of(+xs: Words(), +zs: Words(), +l: Nat, +j: Nat, +k: Nat, s: Starts(xs, zs), h: As.Takes(xs, l, j, k)) -> S.Yes(Nat.is_lt(k, As.Gives(zs, j))):
  match s:
    case (+ys, +e):
      %Equal.sym(Words(), zs, And(xs, ys), e) : S.Yes(Nat.is_lt(k, As.Gives(_, j)))
      As.taken.of(And(xs, ys), l, j, k, takes(xs, ys, l, j, k, h))

# LEMMA. An offer that some lane takes by one list is one that its lane gives by each longer list of the same boards
def gives(+xs: Words(), +zs: Words(), +l: Nat, +j: Nat, +k: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +le: Gc.Le(Len(xs), Len(zs)), h: Bt.Shown(xs, 0n, bs, two, b, e), g: Bt.Shown(zs, 0n, bs, two, b, e), t: As.Takes(xs, l, j, k)) -> S.Yes(Nat.is_lt(k, As.Gives(zs, j))):
  gives.of(xs, zs, l, j, k, starts(xs, zs, 0n, bs, two, b, e, le, h, g), t)

# A record from its address
# -------------------------

def double.one(+a: Nat, +b: Nat, +e: {Nat.double(a) == Nat.double(b) : Nat}) -> {a == b : Nat}:
  Equal.trans(Nat, a, Q.half(Nat.double(a)), b, Equal.sym(Nat, Q.half(Nat.double(a)), a, Rf.half.double(a)), (%Equal.sym(Nat, Nat.double(a), Nat.double(b), e) : {Q.half(_) == b : Nat}; Rf.half.double(b)))

def number(+a: Nat, +h: Mn.Near(a)) -> {U32.to_nat(S.Bytes(a)) == Mn.T(3n, a) : Nat}:
  %Equal.sym(U32, S.Bytes(a), Gr.U(Mn.T(3n, a)), Mn.bytes(a)) : {U32.to_nat(_) == Mn.T(3n, a) : Nat}
  Dou.u32.number(Mn.T(3n, a), Mp.fits8(a, h))

# LEMMA. Two records with one address are one
def bytes.one(+a: Nat, +b: Nat, +ha: Mn.Near(a), +hb: Mn.Near(b), +e: {S.Bytes(a) == S.Bytes(b) : U32}) -> {a == b : Nat}:
  +t = Equal.trans(Nat, Mn.T(3n, a), U32.to_nat(S.Bytes(a)), Mn.T(3n, b), Equal.sym(Nat, U32.to_nat(S.Bytes(a)), Mn.T(3n, a), number(a, ha)),
    Equal.trans(Nat, U32.to_nat(S.Bytes(a)), U32.to_nat(S.Bytes(b)), Mn.T(3n, b), Equal.cong(U32, Nat, z => U32.to_nat(z), S.Bytes(a), S.Bytes(b), e), number(b, hb)))
  double.one(a, b, double.one(Nat.double(a), Nat.double(b), double.one(Nat.double(Nat.double(a)), Nat.double(Nat.double(b)), t)))

# The words of the memory
# -----------------------

def shift(+n: U32, +m: Nat, +e: {n == Gr.U(Mn.T(14n, m)) : U32}, +h: Mn.Fits(Mn.T(14n, m))) -> {U32.shrn(n, 1n) == Gr.U(Mn.T(13n, m)) : U32}:
  %Equal.sym(U32, n, Gr.U(Mn.T(14n, m)), e) : {U32.shrn(_, 1n) == Gr.U(Mn.T(13n, m)) : U32}
  %Be.shr1.is(Gr.U(Mn.T(14n, m))) : {_ == Gr.U(Mn.T(13n, m)) : U32}
  %Equal.sym(U32, O.Right(Gr.U(Mn.T(14n, m)), 1n), Gr.U(Q.halved(1n, Mn.T(14n, m))), Mn.right(1n, Mn.T(14n, m), h)) : {_ == Gr.U(Mn.T(13n, m)) : U32}
  %Q.times2.out(13n, m) : {Gr.U(Q.half(_)) == Gr.U(Mn.T(13n, m)) : U32}
  %Equal.sym(Nat, Q.half(Nat.double(Mn.T(13n, m))), Mn.T(13n, m), Rf.half.double(Mn.T(13n, m))) : {Gr.U(_) == Gr.U(Mn.T(13n, m)) : U32}
  {==}

def most(+q: U32, +l: {U32.is_lt(q, 65536) == True{} : Bool}) -> Gc.Le(U32.to_nat(q), U32.to_nat(65535)):
  K.lt.le(U32.to_nat(q), 1n+U32.to_nat(65535), (%Na.inc.to(65535, 65536, {==}) : {Nat.is_lt(U32.to_nat(q), _) == True{} : Bool}; Q.lt.nat(q, 65536, l)))

def fits14(+m: Nat, +h: Gc.Le(m, U32.to_nat(65535))) -> Mn.Fits(Mn.T(14n, m)):
  %Mn.twice.up(3n, 11n, m) : Mn.Fits(_)
  Mp.fits8(Mn.T(11n, m), K.le.trans(Mn.T(11n, m), Mn.T(11n, U32.to_nat(65535)), Mn.T(13n, U32.to_nat(65535)), Dou.times2.le(11n, m, U32.to_nat(65535), h),
    (%Mn.twice.up(11n, 2n, U32.to_nat(65535)) : Gc.Le(Mn.T(11n, U32.to_nat(65535)), _); Dou.times2.le(11n, U32.to_nat(65535), Mn.T(2n, U32.to_nat(65535)), Eg.up(2n, U32.to_nat(65535))))))

def pages(+n: U32, +q: U32, +l: {U32.is_lt(q, 65536) == True{} : Bool}, +e: {U32.mul(q, 16384) == n : U32}) -> {n == Gr.U(Mn.T(14n, U32.to_nat(q))) : U32}:
  Equal.trans(U32, n, U32.mul(q, 16384), Gr.U(Mn.T(14n, U32.to_nat(q))), Equal.sym(U32, U32.mul(q, 16384), n, e),
    (%Na.from.to(q) : {U32.mul(_, 16384) == Gr.U(Mn.T(14n, U32.to_nat(q))) : U32}; Fm.u32.mul.page(U32.to_nat(q), Bo.u32.lt_most.fits16(q, l))))

def number.le(+x: Nat) -> Gc.Le(U32.to_nat(Gr.U(x)), x):
  %Nu.u32.from(x) : Gc.Le(U32.to_nat(_), x)
  Na.bits.le(x)

def halves(+n: U32, +m: Nat, +c: Nat, +e: {n == Gr.U(Mn.T(14n, m)) : U32}, +h: Mn.Fits(Mn.T(14n, m)), +l: Gc.Le(m, c)) -> Gc.Le(U32.to_nat(U32.shrn(n, 1n)), Mn.T(13n, c)):
  %Equal.sym(U32, U32.shrn(n, 1n), Gr.U(Mn.T(13n, m)), shift(n, m, e, h)) : Gc.Le(U32.to_nat(_), Mn.T(13n, c))
  K.le.trans(U32.to_nat(Gr.U(Mn.T(13n, m))), Mn.T(13n, m), Mn.T(13n, c), number.le(Mn.T(13n, m)), Dou.times2.le(13n, m, c, l))

# LEMMA. Each word of 64 bits of a memory with whole pages is near
def memory(+n: U32, h: Up.Paged(n)) -> Mn.Near(U32.to_nat(U32.shrn(n, 1n))):
  match h:
    case (+l, +e):
      halves(n, U32.to_nat(U32.div(n, 16384)), U32.to_nat(65535), pages(n, U32.div(n, 16384), l, e), fits14(U32.to_nat(U32.div(n, 16384)), most(U32.div(n, 16384), l)), most(U32.div(n, 16384), l))

def within.con(+a: Nat, +n: Nat, +xs: List<&2, Gc.Spot>, +ys: List<&2, Gc.Spot>, +lo: Nat, +hi: Nat, b: Gc.And(Gc.Le(lo, a), Gc.Le(Nat.add(n, a), hi)), h: Gc.And(Ap.Within(xs, lo, hi), Ap.Within(ys, lo, hi))) -> Gc.And(Ap.Within(Con{Gc.Spot{a, n}, xs}, lo, hi), Ap.Within(ys, lo, hi)):
  match h:
    case (c, d):
      ((b, c), d)

def within.app(xs: List<&2, Gc.Spot>, +ys: List<&2, Gc.Spot>, +lo: Nat, +hi: Nat, h: Ap.Within(List.append(&2, Gc.Spot, xs, ys), lo, hi)) -> Gc.And(Ap.Within(xs, lo, hi), Ap.Within(ys, lo, hi)):
  match xs h:
    case Nil{} h0:
      (Unit{}, h0)
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{b, c}:
      within.con(a, n, rest, ys, lo, hi, b, within.app(rest, ys, lo, hi, c))

def within.has(ps: List<&2, Gc.Spot>, +a: Nat, +n: Nat, +lo: Nat, +hi: Nat, h: Ap.Within(ps, lo, hi), i: Gc.Spots.has(ps, a, n)) -> Gc.Le(Nat.add(n, a), hi):
  match ps h i:
    case Nil{} _ i0:
      Empty.absurd(Gc.Le(Nat.add(n, a), hi), i0)
    case Con{Gc.Spot{+b, +m}, +rest} Tuple{Tuple{_, c}, _} Inl{Tuple{+e, +f}}:
      %e : Gc.Le(Nat.add(n, _), hi)
      %f : Gc.Le(Nat.add(_, b), hi)
      c
    case Con{Gc.Spot{+b, +m}, +rest} Tuple{_, d} Inr{j}:
      within.has(rest, a, n, lo, hi, d, j)
