# compiler: the memory at the start of the program
# ================================================
#
# The data segment writes the book's cells from byte 16 = 16 × 1: its bytes
# are, cell by cell, the four words of each (wb.cells: four write32 per cell,
# WC), so the cells read back as they are (rc.wc); the input written after
# them from a = 16 (k + 1) keeps them (rc.wb), and reads back itself (rb.wb);
# run's start writes mem[8] = 0 and mem[12] = fst (B3), keeping cells, input
# and the zero tail above 16 * fst (ZGe). These give Q.Inv at the start of the
# program.

import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/i32/impl.bend as Wa
import ./impl.bend as Cr
import ../need_big.bend as N
import ./module_round_trip.bend as M
import ./simulation_steps.bend as S
import ./simulation_memory_bytes.bend as Y
import ./simulation_numbers.bend as Z
import ./simulation_relation.bend as Q

# Small helpers
# -------------

def cons.cong(-A: Data, -x: A, -y: A, -xs: List<&2, A>, -ys: List<&2, A>, ex: {x == y : A}, es: {xs == ys : List<&2, A>}) ->
  {Con{x, xs} == Con{y, ys} : List<&2, A>}:
  %ex : {Con{x, xs} == Con{_, ys} : List<&2, A>}
  %es : {Con{x, xs} == Con{x, _} : List<&2, A>}
  {==}

def ne.sym(+a: U32, +b: U32, e: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  Y.U32.ne(b, a, h => N.false_ne_true(Equal.trans(Bool, False{}, U32.is_eq(a, b), True{}, Equal.sym(Bool, U32.is_eq(a, b), False{}, e),
    (%h : {U32.is_eq(_, b) == True{} : Bool}; Y.U32.is_eq.refl(b)))))

def ne.rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), d: Either<&2, &2, N.Le(1n+x, y), N.Le(1n+y, x)>) ->
  {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case GT{}:
      {==}
    case EQ{}:
      match d:
        case Inl{h}:
          Empty.absurd({True{} == False{} : Bool}, N.not_succ_le(y, (%r : N.Le(1n+_, y); h)))
        case Inr{h}:
          Empty.absurd({True{} == False{} : Bool}, N.not_succ_le(x, (%Equal.sym(Nat, x, y, r) : N.Le(1n+_, x); h)))

def ne.nat(+a: U32, +b: U32, d: Either<&2, &2, N.Le(1n+U32.to_nat(a), U32.to_nat(b)), N.Le(1n+U32.to_nat(b), U32.to_nat(a))>) ->
  {U32.is_eq(a, b) == False{} : Bool}:
  ne.rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), d)

def inc.add1(+x: U32) -> {U32.add(x, 1) == U32.inc(x) : U32}:
  Equal.trans(U32, U32.add(x, U32.inc(0)), U32.inc(U32.add(x, 0)), U32.inc(x), Z.add.inc(x, 0),
    Equal.cong(U32, U32, z => U32.inc(z), U32.add(x, 0), x, Y.U32.add_zero(x)))

def inc.eq(+c: U32, +Cn: Nat, +ec: {U32.to_nat(c) == Cn : Nat}, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, h: N.Le(2n+Cn, W)) ->
  {U32.to_nat(U32.inc(c)) == 1n+Cn : Nat}:
  +h1 = N.le_rw_l(2n+Cn, 1n+Nat.add(U32.to_nat(c), 1n), W,
    Equal.cong(Nat, Nat, z => 1n+z, 1n+Cn, Nat.add(U32.to_nat(c), 1n),
      Equal.trans(Nat, 1n+Cn, Nat.add(Cn, 1n), Nat.add(U32.to_nat(c), 1n), Z.add.comm(1n, Cn),
        Equal.cong(Nat, Nat, z => Nat.add(z, 1n), Cn, U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), Cn, ec)))), h)
  Equal.trans(Nat, U32.to_nat(U32.inc(c)), U32.to_nat(U32.add(c, 1)), 1n+Cn,
    Equal.cong(U32, Nat, z => U32.to_nat(z), U32.inc(c), U32.add(c, 1), Equal.sym(U32, U32.add(c, 1), U32.inc(c), inc.add1(c))),
    Equal.trans(Nat, U32.to_nat(U32.add(c, 1)), Nat.add(U32.to_nat(c), 1n), 1n+Cn,
      Z.u32.add_ex(c, 1, W, hW, h1),
      Equal.trans(Nat, Nat.add(U32.to_nat(c), 1n), Nat.add(Cn, 1n), 1n+Cn,
        Equal.cong(Nat, Nat, z => Nat.add(z, 1n), U32.to_nat(c), Cn, ec), Z.add.comm(Cn, 1n))))

def lit.P() -> {268435456 == U32{N.bit(32n, 28n)} : U32}:
  {==}

def val.P() -> {U32.to_nat(268435456) == N.D(28n, 1n) : Nat}:
  %Equal.sym(U32, 268435456, U32{N.bit(32n, 28n)}, lit.P()) : {U32.to_nat(_) == N.D(28n, 1n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{N.bit(32n, 28n)}), Word.to_nat(32n, N.bit(32n, 28n)), N.u32_to_nat(N.bit(32n, 28n))) : {_ == N.D(28n, 1n) : Nat}
  N.bit_val(32n, 28n, Unit{})

# P.le at an abstract c = 2^28: no proof term has a closed Le(2^30, 2^30)
# type, which BendTT's translation would evaluate (Nat.is_le, one step per unit)
def P.le.of(+c: Nat, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +ec: {c == N.D(28n, 1n) : Nat}) -> N.Le(c, P):
  +e1 = Equal.trans(Nat, N.D(4n, c), N.D(4n, N.D(28n, 1n)), N.D(4n, P),
    Equal.cong(Nat, Nat, z => N.D(4n, z), c, N.D(28n, 1n), ec),
    Equal.trans(Nat, N.D(4n, N.D(28n, 1n)), N.D(32n, 1n), N.D(4n, P), N.D_add(4n, 28n, 32n, 1n, {==}),
      Equal.trans(Nat, N.D(32n, 1n), W, N.D(4n, P), Z.d32.w(W, hW), Equal.sym(Nat, N.D(4n, P), W, hP))))
  Z.dle(4n, c, P, N.le_rw_r(N.D(4n, c), N.D(4n, c), N.D(4n, P), e1, N.le_refl(N.D(4n, c))))

def P.le(+P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}) -> N.Le(U32.to_nat(268435456), P):
  P.le.of(U32.to_nat(268435456), P, W, hW, hP, val.P())

def le.P.W(+x: Nat, +P: Nat, +W: Nat, +hP: {N.D(4n, P) == W : Nat}, h: N.Le(x, P)) -> N.Le(x, W):
  N.le_trans(x, P, W, h,
    N.le_rw_r(P, N.D(4n, P), W, hP,
      N.le_trans(P, Nat.double(P), N.D(4n, P), Q.le.double(P),
        N.le_trans(Nat.double(P), Nat.double(Nat.double(P)), N.D(4n, P), Q.le.double(Nat.double(P)),
          N.le_trans(Nat.double(Nat.double(P)), Nat.double(Nat.double(Nat.double(P))), N.D(4n, P), Q.le.double(Nat.double(Nat.double(P))),
            Q.le.double(Nat.double(Nat.double(Nat.double(P)))))))))

def le.D4.W(+x: Nat, +P: Nat, +W: Nat, +hP: {N.D(4n, P) == W : Nat}, h: N.Le(x, P)) -> N.Le(N.D(4n, x), W):
  N.le_rw_r(N.D(4n, x), N.D(4n, P), W, hP, M.D_mono(4n, x, P, h))

# Disjoint byte/word ranges
# -------------------------

def add.k.nat(+a: U32, +k: U32, +Kn: Nat, +ek: {U32.to_nat(k) == Kn : Nat}, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  h: N.Le(1n+Nat.add(U32.to_nat(a), Kn), W)) -> {U32.to_nat(U32.add(a, k)) == Nat.add(U32.to_nat(a), Kn) : Nat}:
  +h1 = N.le_rw_l(1n+Nat.add(U32.to_nat(a), Kn), 1n+Nat.add(U32.to_nat(a), U32.to_nat(k)), W,
    Equal.cong(Nat, Nat, z => 1n+Nat.add(U32.to_nat(a), z), Kn, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), Kn, ek)), h)
  Equal.trans(Nat, U32.to_nat(U32.add(a, k)), Nat.add(U32.to_nat(a), U32.to_nat(k)), Nat.add(U32.to_nat(a), Kn),
    Z.u32.add_ex(a, k, W, hW, h1), Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(a), z), U32.to_nat(k), Kn, ek))

def ne.off.go(+x: U32, +a: U32, +k: U32, +Kn: Nat, +ea: {U32.to_nat(U32.add(a, k)) == Nat.add(U32.to_nat(a), Kn) : Nat},
  +hk: N.Le(1n+Kn, 4n), sep: Either<&2, &2, N.Le(4n+U32.to_nat(a), U32.to_nat(x)), N.Le(1n+U32.to_nat(x), U32.to_nat(a))>) ->
  {U32.is_eq(x, U32.add(a, k)) == False{} : Bool}:
  match sep:
    case Inl{h}:
      +A = U32.to_nat(a)
      +X = U32.to_nat(x)
      +h1 = N.le_trans(1n+Nat.add(A, Kn), Nat.add(A, 4n), X,
        N.le_rw_l(Nat.add(A, 1n+Kn), 1n+Nat.add(A, Kn), Nat.add(A, 4n), N.add_succ_r(A, Kn), N.add_mono(A, A, 1n+Kn, 4n, N.le_refl(A), hk)),
        N.le_rw_l(4n+A, Nat.add(A, 4n), X, Z.add.comm(4n, A), h))
      ne.nat(x, U32.add(a, k), Inr{N.le_rw_l(1n+Nat.add(A, Kn), 1n+U32.to_nat(U32.add(a, k)), X,
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(A, Kn), U32.to_nat(U32.add(a, k)), Equal.sym(Nat, U32.to_nat(U32.add(a, k)), Nat.add(A, Kn), ea)), h1)})
    case Inr{h}:
      +A = U32.to_nat(a)
      +X = U32.to_nat(x)
      +h1 = N.le_trans(1n+X, A, Nat.add(A, Kn), h, N.le_add_r(A, Kn))
      ne.nat(x, U32.add(a, k), Inl{N.le_rw_r(1n+X, Nat.add(A, Kn), U32.to_nat(U32.add(a, k)),
        Equal.sym(Nat, U32.to_nat(U32.add(a, k)), Nat.add(A, Kn), ea), h1)})

def ne.off(+x: U32, +a: U32, +k: U32, +Kn: Nat, +ek: {U32.to_nat(k) == Kn : Nat}, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hk: N.Le(1n+Kn, 4n), +ha: N.Le(4n+U32.to_nat(a), W),
  sep: Either<&2, &2, N.Le(4n+U32.to_nat(a), U32.to_nat(x)), N.Le(1n+U32.to_nat(x), U32.to_nat(a))>) ->
  {U32.is_eq(x, U32.add(a, k)) == False{} : Bool}:
  +A = U32.to_nat(a)
  +hka = N.le_trans(1n+Nat.add(A, Kn), Nat.add(A, 4n), W,
    N.le_rw_l(Nat.add(A, 1n+Kn), 1n+Nat.add(A, Kn), Nat.add(A, 4n), N.add_succ_r(A, Kn), N.add_mono(A, A, 1n+Kn, 4n, N.le_refl(A), hk)),
    N.le_rw_l(4n+A, Nat.add(A, 4n), W, Z.add.comm(4n, A), ha))
  ne.off.go(x, a, k, Kn, add.k.nat(a, k, Kn, ek, W, hW, hka), hk, sep)

def out4.n0(+x: U32, +a: U32, sep: Either<&2, &2, N.Le(4n+U32.to_nat(a), U32.to_nat(x)), N.Le(1n+U32.to_nat(x), U32.to_nat(a))>) ->
  {U32.is_eq(x, a) == False{} : Bool}:
  match sep:
    case Inl{h}:
      ne.nat(x, a, Inr{N.le_trans(1n+U32.to_nat(a), 4n+U32.to_nat(a), U32.to_nat(x), Z.le.add_r(1n, 4n, U32.to_nat(a), Unit{}), h)})
    case Inr{h}:
      ne.nat(x, a, Inl{h})

def out4.of(+x: U32, +a: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +ha: N.Le(4n+U32.to_nat(a), W),
  +sep: Either<&2, &2, N.Le(4n+U32.to_nat(a), U32.to_nat(x)), N.Le(1n+U32.to_nat(x), U32.to_nat(a))>) -> Y.Out4(x, a):
  ((out4.n0(x, a, sep), ne.off(x, a, 1, 1n, {==}, W, hW, Unit{}, ha, sep)),
   (ne.off(x, a, 2, 2n, {==}, W, hW, Unit{}, ha, sep), ne.off(x, a, 3, 3n, {==}, W, hW, Unit{}, ha, sep)))

def sep.shift.go(+b: U32, +a: U32, +j: U32, +Jn: Nat, +eb: {U32.to_nat(U32.add(b, j)) == Nat.add(U32.to_nat(b), Jn) : Nat},
  +hj: N.Le(1n+Jn, 4n), sep: Either<&2, &2, N.Le(4n+U32.to_nat(a), U32.to_nat(b)), N.Le(4n+U32.to_nat(b), U32.to_nat(a))>) ->
  Either<&2, &2, N.Le(4n+U32.to_nat(a), U32.to_nat(U32.add(b, j))), N.Le(1n+U32.to_nat(U32.add(b, j)), U32.to_nat(a))>:
  match sep:
    case Inl{h}:
      +B = U32.to_nat(b)
      +A = U32.to_nat(a)
      Inl{N.le_rw_r(4n+A, Nat.add(B, Jn), U32.to_nat(U32.add(b, j)), Equal.sym(Nat, U32.to_nat(U32.add(b, j)), Nat.add(B, Jn), eb),
        N.le_trans(4n+A, B, Nat.add(B, Jn), h, N.le_add_r(B, Jn)))}
    case Inr{h}:
      +B = U32.to_nat(b)
      +A = U32.to_nat(a)
      +h1 = N.le_trans(1n+Nat.add(B, Jn), Nat.add(B, 4n), A,
        N.le_rw_l(Nat.add(B, 1n+Jn), 1n+Nat.add(B, Jn), Nat.add(B, 4n), N.add_succ_r(B, Jn), N.add_mono(B, B, 1n+Jn, 4n, N.le_refl(B), hj)),
        N.le_rw_l(4n+B, Nat.add(B, 4n), A, Z.add.comm(4n, B), h))
      Inr{N.le_rw_l(1n+Nat.add(B, Jn), 1n+U32.to_nat(U32.add(b, j)), A,
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(B, Jn), U32.to_nat(U32.add(b, j)), Equal.sym(Nat, U32.to_nat(U32.add(b, j)), Nat.add(B, Jn), eb)), h1)}

def sep.shift(+b: U32, +a: U32, +j: U32, +Jn: Nat, +ej: {U32.to_nat(j) == Jn : Nat}, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hj: N.Le(1n+Jn, 4n), +hb: N.Le(4n+U32.to_nat(b), W),
  sep: Either<&2, &2, N.Le(4n+U32.to_nat(a), U32.to_nat(b)), N.Le(4n+U32.to_nat(b), U32.to_nat(a))>) ->
  Either<&2, &2, N.Le(4n+U32.to_nat(a), U32.to_nat(U32.add(b, j))), N.Le(1n+U32.to_nat(U32.add(b, j)), U32.to_nat(a))>:
  +B = U32.to_nat(b)
  +hjb = N.le_trans(1n+Nat.add(B, Jn), Nat.add(B, 4n), W,
    N.le_rw_l(Nat.add(B, 1n+Jn), 1n+Nat.add(B, Jn), Nat.add(B, 4n), N.add_succ_r(B, Jn), N.add_mono(B, B, 1n+Jn, 4n, N.le_refl(B), hj)),
    N.le_rw_l(4n+B, Nat.add(B, 4n), W, Z.add.comm(4n, B), hb))
  sep.shift.go(b, a, j, Jn, add.k.nat(b, j, Jn, ej, W, hW, hjb), hj, sep)

def disj4.s0(+b: U32, +a: U32, sep: Either<&2, &2, N.Le(4n+U32.to_nat(a), U32.to_nat(b)), N.Le(4n+U32.to_nat(b), U32.to_nat(a))>) ->
  Either<&2, &2, N.Le(4n+U32.to_nat(a), U32.to_nat(b)), N.Le(1n+U32.to_nat(b), U32.to_nat(a))>:
  match sep:
    case Inl{h}: Inl{h}
    case Inr{h}: Inr{N.le_trans(1n+U32.to_nat(b), 4n+U32.to_nat(b), U32.to_nat(a), Z.le.add_r(1n, 4n, U32.to_nat(b), Unit{}), h)}

def disj4.of(+b: U32, +a: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hb: N.Le(4n+U32.to_nat(b), W), +ha: N.Le(4n+U32.to_nat(a), W),
  +sep: Either<&2, &2, N.Le(4n+U32.to_nat(a), U32.to_nat(b)), N.Le(4n+U32.to_nat(b), U32.to_nat(a))>) -> Y.Disj4(b, a):
  ((out4.of(b, a, W, hW, ha, disj4.s0(b, a, sep)), out4.of(U32.add(b, 1), a, W, hW, ha, sep.shift(b, a, 1, 1n, {==}, W, hW, Unit{}, hb, sep))),
   (out4.of(U32.add(b, 2), a, W, hW, ha, sep.shift(b, a, 2, 2n, {==}, W, hW, Unit{}, hb, sep)),
    out4.of(U32.add(b, 3), a, W, hW, ha, sep.shift(b, a, 3, 3n, {==}, W, hW, Unit{}, hb, sep))))

def in4.flip(-A: Data, -B: Data, s: Either<&2, &2, A, B>) -> Either<&2, &2, B, A>:
  match s:
    case Inl{h}: Inr{h}
    case Inr{h}: Inl{h}

def in4.from(+b: U32, +x: U32, o: Y.Out4(x, b)) -> Y.In4(b, x):
  (o01, o23) = o
  (n0, n1) = o01
  (n2, n3) = o23
  ((ne.sym(x, b, n0), ne.sym(x, U32.add(b, 1), n1)), (ne.sym(x, U32.add(b, 2), n2), ne.sym(x, U32.add(b, 3), n3)))

def in4.of(+b: U32, +x: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hb: N.Le(4n+U32.to_nat(b), W),
  +sep: Either<&2, &2, N.Le(1n+U32.to_nat(x), U32.to_nat(b)), N.Le(4n+U32.to_nat(b), U32.to_nat(x))>) -> Y.In4(b, x):
  in4.from(b, x, out4.of(x, b, W, hW, hb, in4.flip(N.Le(1n+U32.to_nat(x), U32.to_nat(b)), N.Le(4n+U32.to_nat(b), U32.to_nat(x)), sep)))

# Field arithmetic (16-byte cells, 4 fields)
# ------------------------------------------

def O(j: Nat) -> Nat:
  match j:
    case 0n: 0n
    case 1n: 4n
    case 2n: 8n
    case 3n: 12n
    case _: 16n

def fld.nat(+c: U32, j: Nat, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hc: N.Le(1n+U32.to_nat(c), P), hj: N.Le(4n+O(j), 16n)) ->
  {U32.to_nat(Q.at.f(c, j)) == Nat.add(O(j), N.D(4n, U32.to_nat(c))) : Nat}:
  match j:
    case 0n:
      +C = U32.to_nat(c)
      +eA = Q.at.nat(c, P, W, hW, hP, hc)
      Equal.trans(Nat, U32.to_nat(U32.add(Cr.Cir.at(c), 0)), U32.to_nat(Cr.Cir.at(c)), N.D(4n, C),
        Equal.cong(U32, Nat, z => U32.to_nat(z), U32.add(Cr.Cir.at(c), 0), Cr.Cir.at(c), Y.U32.add_zero(Cr.Cir.at(c))), eA)
    case 1n:
      +C = U32.to_nat(c)
      +eA = Q.at.nat(c, P, W, hW, hP, hc)
      +hroom = le.D4.W(1n+C, P, W, hP, hc)
      +hl = N.le_rw_l(5n+N.D(4n, C), 1n+Nat.add(U32.to_nat(Cr.Cir.at(c)), 4n), W,
        Equal.cong(Nat, Nat, z => 1n+z, 4n+N.D(4n, C), Nat.add(U32.to_nat(Cr.Cir.at(c)), 4n),
          Equal.trans(Nat, 4n+N.D(4n, C), Nat.add(N.D(4n, C), 4n), Nat.add(U32.to_nat(Cr.Cir.at(c)), 4n), Z.add.comm(4n, N.D(4n, C)),
            Equal.cong(Nat, Nat, z => Nat.add(z, 4n), N.D(4n, C), U32.to_nat(Cr.Cir.at(c)), Equal.sym(Nat, U32.to_nat(Cr.Cir.at(c)), N.D(4n, C), eA)))),
        N.le_trans(5n+N.D(4n, C), 16n+N.D(4n, C), W, Z.le.add_r(5n, 16n, N.D(4n, C), Unit{}), hroom))
      Equal.trans(Nat, U32.to_nat(U32.add(Cr.Cir.at(c), 4)), Nat.add(U32.to_nat(Cr.Cir.at(c)), 4n), 4n+N.D(4n, C),
        Z.u32.add_ex(Cr.Cir.at(c), 4, W, hW, hl),
        Equal.trans(Nat, Nat.add(U32.to_nat(Cr.Cir.at(c)), 4n), Nat.add(N.D(4n, C), 4n), 4n+N.D(4n, C),
          Equal.cong(Nat, Nat, z => Nat.add(z, 4n), U32.to_nat(Cr.Cir.at(c)), N.D(4n, C), eA), Z.add.comm(N.D(4n, C), 4n)))
    case 2n:
      +C = U32.to_nat(c)
      +eA = Q.at.nat(c, P, W, hW, hP, hc)
      +hroom = le.D4.W(1n+C, P, W, hP, hc)
      +hl = N.le_rw_l(9n+N.D(4n, C), 1n+Nat.add(U32.to_nat(Cr.Cir.at(c)), 8n), W,
        Equal.cong(Nat, Nat, z => 1n+z, 8n+N.D(4n, C), Nat.add(U32.to_nat(Cr.Cir.at(c)), 8n),
          Equal.trans(Nat, 8n+N.D(4n, C), Nat.add(N.D(4n, C), 8n), Nat.add(U32.to_nat(Cr.Cir.at(c)), 8n), Z.add.comm(8n, N.D(4n, C)),
            Equal.cong(Nat, Nat, z => Nat.add(z, 8n), N.D(4n, C), U32.to_nat(Cr.Cir.at(c)), Equal.sym(Nat, U32.to_nat(Cr.Cir.at(c)), N.D(4n, C), eA)))),
        N.le_trans(9n+N.D(4n, C), 16n+N.D(4n, C), W, Z.le.add_r(9n, 16n, N.D(4n, C), Unit{}), hroom))
      Equal.trans(Nat, U32.to_nat(U32.add(Cr.Cir.at(c), 8)), Nat.add(U32.to_nat(Cr.Cir.at(c)), 8n), 8n+N.D(4n, C),
        Z.u32.add_ex(Cr.Cir.at(c), 8, W, hW, hl),
        Equal.trans(Nat, Nat.add(U32.to_nat(Cr.Cir.at(c)), 8n), Nat.add(N.D(4n, C), 8n), 8n+N.D(4n, C),
          Equal.cong(Nat, Nat, z => Nat.add(z, 8n), U32.to_nat(Cr.Cir.at(c)), N.D(4n, C), eA), Z.add.comm(N.D(4n, C), 8n)))
    case 3n:
      +C = U32.to_nat(c)
      +eA = Q.at.nat(c, P, W, hW, hP, hc)
      +hroom = le.D4.W(1n+C, P, W, hP, hc)
      +hl = N.le_rw_l(13n+N.D(4n, C), 1n+Nat.add(U32.to_nat(Cr.Cir.at(c)), 12n), W,
        Equal.cong(Nat, Nat, z => 1n+z, 12n+N.D(4n, C), Nat.add(U32.to_nat(Cr.Cir.at(c)), 12n),
          Equal.trans(Nat, 12n+N.D(4n, C), Nat.add(N.D(4n, C), 12n), Nat.add(U32.to_nat(Cr.Cir.at(c)), 12n), Z.add.comm(12n, N.D(4n, C)),
            Equal.cong(Nat, Nat, z => Nat.add(z, 12n), N.D(4n, C), U32.to_nat(Cr.Cir.at(c)), Equal.sym(Nat, U32.to_nat(Cr.Cir.at(c)), N.D(4n, C), eA)))),
        N.le_trans(13n+N.D(4n, C), 16n+N.D(4n, C), W, Z.le.add_r(13n, 16n, N.D(4n, C), Unit{}), hroom))
      Equal.trans(Nat, U32.to_nat(U32.add(Cr.Cir.at(c), 12)), Nat.add(U32.to_nat(Cr.Cir.at(c)), 12n), 12n+N.D(4n, C),
        Z.u32.add_ex(Cr.Cir.at(c), 12, W, hW, hl),
        Equal.trans(Nat, Nat.add(U32.to_nat(Cr.Cir.at(c)), 12n), Nat.add(N.D(4n, C), 12n), 12n+N.D(4n, C),
          Equal.cong(Nat, Nat, z => Nat.add(z, 12n), U32.to_nat(Cr.Cir.at(c)), N.D(4n, C), eA), Z.add.comm(N.D(4n, C), 12n)))
    case 4n+q:
      Empty.absurd({U32.to_nat(Q.at.f(c, 4n+q)) == Nat.add(16n, N.D(4n, U32.to_nat(c))) : Nat}, hj)

def fld.room(+c: U32, +j: Nat, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hc: N.Le(1n+U32.to_nat(c), P), +hj: N.Le(4n+O(j), 16n)) -> N.Le(4n+U32.to_nat(Q.at.f(c, j)), W):
  +C = U32.to_nat(c)
  +ef = fld.nat(c, j, P, W, hW, hP, hc, hj)
  N.le_rw_l(4n+Nat.add(O(j), N.D(4n, C)), 4n+U32.to_nat(Q.at.f(c, j)), W,
    Equal.cong(Nat, Nat, z => 4n+z, Nat.add(O(j), N.D(4n, C)), U32.to_nat(Q.at.f(c, j)), Equal.sym(Nat, U32.to_nat(Q.at.f(c, j)), Nat.add(O(j), N.D(4n, C)), ef)),
    N.le_rw_l(Nat.add(4n+O(j), N.D(4n, C)), 4n+Nat.add(O(j), N.D(4n, C)), W, Z.add.assoc(4n, O(j), N.D(4n, C)),
      N.le_trans(Nat.add(4n+O(j), N.D(4n, C)), 16n+N.D(4n, C), W, Z.le.add_r(4n+O(j), 16n, N.D(4n, C), hj), le.D4.W(1n+C, P, W, hP, hc))))

def fld.v32.sep(+C: Nat, +j1: Nat, +j2: Nat, +a1: U32, +a2: U32,
  +e1: {U32.to_nat(a1) == Nat.add(O(j1), N.D(4n, C)) : Nat}, +e2: {U32.to_nat(a2) == Nat.add(O(j2), N.D(4n, C)) : Nat},
  hd: Either<&2, &2, N.Le(4n+O(j1), O(j2)), N.Le(4n+O(j2), O(j1))>) ->
  Either<&2, &2, N.Le(4n+U32.to_nat(a1), U32.to_nat(a2)), N.Le(4n+U32.to_nat(a2), U32.to_nat(a1))>:
  match hd:
    case Inl{h}:
      Inl{N.le_rw_l(4n+Nat.add(O(j1), N.D(4n, C)), 4n+U32.to_nat(a1), U32.to_nat(a2),
        Equal.cong(Nat, Nat, z => 4n+z, Nat.add(O(j1), N.D(4n, C)), U32.to_nat(a1), Equal.sym(Nat, U32.to_nat(a1), Nat.add(O(j1), N.D(4n, C)), e1)),
        N.le_rw_r(4n+Nat.add(O(j1), N.D(4n, C)), Nat.add(O(j2), N.D(4n, C)), U32.to_nat(a2), Equal.sym(Nat, U32.to_nat(a2), Nat.add(O(j2), N.D(4n, C)), e2),
          N.le_rw_l(Nat.add(4n+O(j1), N.D(4n, C)), 4n+Nat.add(O(j1), N.D(4n, C)), Nat.add(O(j2), N.D(4n, C)), Z.add.assoc(4n, O(j1), N.D(4n, C)),
            Z.le.add_r(4n+O(j1), O(j2), N.D(4n, C), h))))}
    case Inr{h}:
      Inr{N.le_rw_l(4n+Nat.add(O(j2), N.D(4n, C)), 4n+U32.to_nat(a2), U32.to_nat(a1),
        Equal.cong(Nat, Nat, z => 4n+z, Nat.add(O(j2), N.D(4n, C)), U32.to_nat(a2), Equal.sym(Nat, U32.to_nat(a2), Nat.add(O(j2), N.D(4n, C)), e2)),
        N.le_rw_r(4n+Nat.add(O(j2), N.D(4n, C)), Nat.add(O(j1), N.D(4n, C)), U32.to_nat(a1), Equal.sym(Nat, U32.to_nat(a1), Nat.add(O(j1), N.D(4n, C)), e1),
          N.le_rw_l(Nat.add(4n+O(j2), N.D(4n, C)), 4n+Nat.add(O(j2), N.D(4n, C)), Nat.add(O(j1), N.D(4n, C)), Z.add.assoc(4n, O(j2), N.D(4n, C)),
            Z.le.add_r(4n+O(j2), O(j1), N.D(4n, C), h))))}

def fld.v32.other(+m: Wa.Wasm.Bytes, +c: U32, +j1: Nat, +j2: Nat, +v: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hP: {N.D(4n, P) == W : Nat}, +hc: N.Le(1n+U32.to_nat(c), P), +h1: N.Le(4n+O(j1), 16n), +h2: N.Le(4n+O(j2), 16n),
  +hd: Either<&2, &2, N.Le(4n+O(j1), O(j2)), N.Le(4n+O(j2), O(j1))>) ->
  {Y.V32(Wa.Wasm.write32(m, Q.at.f(c, j1), v), Q.at.f(c, j2)) == Y.V32(m, Q.at.f(c, j2)) : U32}:
  +a1 = Q.at.f(c, j1)
  +a2 = Q.at.f(c, j2)
  +e1 = fld.nat(c, j1, P, W, hW, hP, hc, h1)
  +e2 = fld.nat(c, j2, P, W, hW, hP, hc, h2)
  Y.V32.out32(m, a1, v, a2, disj4.of(a2, a1, W, hW, fld.room(c, j2, P, W, hW, hP, hc, h2), fld.room(c, j1, P, W, hW, hP, hc, h1),
    fld.v32.sep(U32.to_nat(c), j1, j2, a1, a2, e1, e2, hd)))

def cell.cong(-a0: U32, -a1: U32, -a2: U32, -a3: U32, -b0: U32, -b1: U32, -b2: U32, -b3: U32,
  e0: {a0 == b0 : U32}, e1: {a1 == b1 : U32}, e2: {a2 == b2 : U32}, e3: {a3 == b3 : U32}) ->
  {Cr.Cir.Cell{a0, a1, a2, a3} == Cr.Cir.Cell{b0, b1, b2, b3} : Cr.Cir.Cell}:
  %e0 : {Cr.Cir.Cell{a0, a1, a2, a3} == Cr.Cir.Cell{_, b1, b2, b3} : Cr.Cir.Cell}
  %e1 : {Cr.Cir.Cell{a0, a1, a2, a3} == Cr.Cir.Cell{a0, _, b2, b3} : Cr.Cir.Cell}
  %e2 : {Cr.Cir.Cell{a0, a1, a2, a3} == Cr.Cir.Cell{a0, a1, _, b3} : Cr.Cir.Cell}
  %e3 : {Cr.Cir.Cell{a0, a1, a2, a3} == Cr.Cir.Cell{a0, a1, a2, _} : Cr.Cir.Cell}
  {==}

# writing field j of cell c sets only that field in RCell
def rcell.set(+m: Wa.Wasm.Bytes, +c: U32, j: Nat, +v: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hP: {N.D(4n, P) == W : Nat}, +hc: N.Le(1n+U32.to_nat(c), P), hj: {Nat.is_le(j, 3n) == True{} : Bool}) ->
  {Q.RCell(Wa.Wasm.write32(m, Q.at.f(c, j), v), c) == Cr.Cir.Cell.set(j, Q.RCell(m, c), v) : Cr.Cir.Cell}:
  match j:
    case 0n:
      cell.cong(Y.V32(Wa.Wasm.write32(m, Q.at.f(c, 0n), v), Q.at.f(c, 0n)), Y.V32(Wa.Wasm.write32(m, Q.at.f(c, 0n), v), Q.at.f(c, 1n)),
        Y.V32(Wa.Wasm.write32(m, Q.at.f(c, 0n), v), Q.at.f(c, 2n)), Y.V32(Wa.Wasm.write32(m, Q.at.f(c, 0n), v), Q.at.f(c, 3n)),
        v, Y.V32(m, Q.at.f(c, 1n)), Y.V32(m, Q.at.f(c, 2n)), Y.V32(m, Q.at.f(c, 3n)),
        Y.V32.same(m, Q.at.f(c, 0n), v),
        fld.v32.other(m, c, 0n, 1n, v, P, W, hW, hP, hc, Unit{}, Unit{}, Inl{Unit{}}),
        fld.v32.other(m, c, 0n, 2n, v, P, W, hW, hP, hc, Unit{}, Unit{}, Inl{Unit{}}),
        fld.v32.other(m, c, 0n, 3n, v, P, W, hW, hP, hc, Unit{}, Unit{}, Inl{Unit{}}))
    case 1n:
      cell.cong(Y.V32(Wa.Wasm.write32(m, Q.at.f(c, 1n), v), Q.at.f(c, 0n)), Y.V32(Wa.Wasm.write32(m, Q.at.f(c, 1n), v), Q.at.f(c, 1n)),
        Y.V32(Wa.Wasm.write32(m, Q.at.f(c, 1n), v), Q.at.f(c, 2n)), Y.V32(Wa.Wasm.write32(m, Q.at.f(c, 1n), v), Q.at.f(c, 3n)),
        Y.V32(m, Q.at.f(c, 0n)), v, Y.V32(m, Q.at.f(c, 2n)), Y.V32(m, Q.at.f(c, 3n)),
        fld.v32.other(m, c, 1n, 0n, v, P, W, hW, hP, hc, Unit{}, Unit{}, Inr{Unit{}}),
        Y.V32.same(m, Q.at.f(c, 1n), v),
        fld.v32.other(m, c, 1n, 2n, v, P, W, hW, hP, hc, Unit{}, Unit{}, Inl{Unit{}}),
        fld.v32.other(m, c, 1n, 3n, v, P, W, hW, hP, hc, Unit{}, Unit{}, Inl{Unit{}}))
    case 2n:
      cell.cong(Y.V32(Wa.Wasm.write32(m, Q.at.f(c, 2n), v), Q.at.f(c, 0n)), Y.V32(Wa.Wasm.write32(m, Q.at.f(c, 2n), v), Q.at.f(c, 1n)),
        Y.V32(Wa.Wasm.write32(m, Q.at.f(c, 2n), v), Q.at.f(c, 2n)), Y.V32(Wa.Wasm.write32(m, Q.at.f(c, 2n), v), Q.at.f(c, 3n)),
        Y.V32(m, Q.at.f(c, 0n)), Y.V32(m, Q.at.f(c, 1n)), v, Y.V32(m, Q.at.f(c, 3n)),
        fld.v32.other(m, c, 2n, 0n, v, P, W, hW, hP, hc, Unit{}, Unit{}, Inr{Unit{}}),
        fld.v32.other(m, c, 2n, 1n, v, P, W, hW, hP, hc, Unit{}, Unit{}, Inr{Unit{}}),
        Y.V32.same(m, Q.at.f(c, 2n), v),
        fld.v32.other(m, c, 2n, 3n, v, P, W, hW, hP, hc, Unit{}, Unit{}, Inl{Unit{}}))
    case 3n:
      cell.cong(Y.V32(Wa.Wasm.write32(m, Q.at.f(c, 3n), v), Q.at.f(c, 0n)), Y.V32(Wa.Wasm.write32(m, Q.at.f(c, 3n), v), Q.at.f(c, 1n)),
        Y.V32(Wa.Wasm.write32(m, Q.at.f(c, 3n), v), Q.at.f(c, 2n)), Y.V32(Wa.Wasm.write32(m, Q.at.f(c, 3n), v), Q.at.f(c, 3n)),
        Y.V32(m, Q.at.f(c, 0n)), Y.V32(m, Q.at.f(c, 1n)), Y.V32(m, Q.at.f(c, 2n)), v,
        fld.v32.other(m, c, 3n, 0n, v, P, W, hW, hP, hc, Unit{}, Unit{}, Inr{Unit{}}),
        fld.v32.other(m, c, 3n, 1n, v, P, W, hW, hP, hc, Unit{}, Unit{}, Inr{Unit{}}),
        fld.v32.other(m, c, 3n, 2n, v, P, W, hW, hP, hc, Unit{}, Unit{}, Inr{Unit{}}),
        Y.V32.same(m, Q.at.f(c, 3n), v))
    case 4n+q:
      Empty.absurd({Q.RCell(Wa.Wasm.write32(m, Q.at.f(c, 4n+q), v), c) == Cr.Cir.Cell.set(4n+q, Q.RCell(m, c), v) : Cr.Cir.Cell}, N.false_ne_true(hj))

def rcell.w32.sep(+C: Nat, +j: Nat, +a: U32, +b: U32, +eb: {U32.to_nat(b) == Nat.add(O(j), N.D(4n, C)) : Nat},
  +hj: N.Le(4n+O(j), 16n), sep: Either<&2, &2, N.Le(16n+N.D(4n, C), U32.to_nat(a)), N.Le(4n+U32.to_nat(a), N.D(4n, C))>) ->
  Either<&2, &2, N.Le(4n+U32.to_nat(a), U32.to_nat(b)), N.Le(4n+U32.to_nat(b), U32.to_nat(a))>:
  match sep:
    case Inl{h}:
      Inr{N.le_rw_l(4n+Nat.add(O(j), N.D(4n, C)), 4n+U32.to_nat(b), U32.to_nat(a),
        Equal.cong(Nat, Nat, z => 4n+z, Nat.add(O(j), N.D(4n, C)), U32.to_nat(b), Equal.sym(Nat, U32.to_nat(b), Nat.add(O(j), N.D(4n, C)), eb)),
        N.le_rw_l(Nat.add(4n+O(j), N.D(4n, C)), 4n+Nat.add(O(j), N.D(4n, C)), U32.to_nat(a), Z.add.assoc(4n, O(j), N.D(4n, C)),
          N.le_trans(Nat.add(4n+O(j), N.D(4n, C)), 16n+N.D(4n, C), U32.to_nat(a), Z.le.add_r(4n+O(j), 16n, N.D(4n, C), hj), h)))}
    case Inr{h}:
      Inl{N.le_rw_r(4n+U32.to_nat(a), Nat.add(O(j), N.D(4n, C)), U32.to_nat(b), Equal.sym(Nat, U32.to_nat(b), Nat.add(O(j), N.D(4n, C)), eb),
        N.le_trans(4n+U32.to_nat(a), N.D(4n, C), Nat.add(O(j), N.D(4n, C)), h, N.le_add_l(O(j), N.D(4n, C))))}

# a word write outside cell c keeps field j of cell c
def rcell.w32.f(+m: Wa.Wasm.Bytes, +a: U32, +v: U32, +c: U32, +j: Nat, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hP: {N.D(4n, P) == W : Nat}, +hc: N.Le(1n+U32.to_nat(c), P), +hj: N.Le(4n+O(j), 16n), +ha: N.Le(4n+U32.to_nat(a), W),
  +sep: Either<&2, &2, N.Le(16n+N.D(4n, U32.to_nat(c)), U32.to_nat(a)), N.Le(4n+U32.to_nat(a), N.D(4n, U32.to_nat(c)))>) ->
  {Y.V32(Wa.Wasm.write32(m, a, v), Q.at.f(c, j)) == Y.V32(m, Q.at.f(c, j)) : U32}:
  +b = Q.at.f(c, j)
  +eb = fld.nat(c, j, P, W, hW, hP, hc, hj)
  Y.V32.out32(m, a, v, b, disj4.of(b, a, W, hW, fld.room(c, j, P, W, hW, hP, hc, hj), ha, rcell.w32.sep(U32.to_nat(c), j, a, b, eb, hj, sep)))

def rcell.w32(+m: Wa.Wasm.Bytes, +a: U32, +v: U32, +c: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hP: {N.D(4n, P) == W : Nat}, +hc: N.Le(1n+U32.to_nat(c), P), +ha: N.Le(4n+U32.to_nat(a), W),
  +sep: Either<&2, &2, N.Le(16n+N.D(4n, U32.to_nat(c)), U32.to_nat(a)), N.Le(4n+U32.to_nat(a), N.D(4n, U32.to_nat(c)))>) ->
  {Q.RCell(Wa.Wasm.write32(m, a, v), c) == Q.RCell(m, c) : Cr.Cir.Cell}:
  cell.cong(Y.V32(Wa.Wasm.write32(m, a, v), Q.at.f(c, 0n)), Y.V32(Wa.Wasm.write32(m, a, v), Q.at.f(c, 1n)),
    Y.V32(Wa.Wasm.write32(m, a, v), Q.at.f(c, 2n)), Y.V32(Wa.Wasm.write32(m, a, v), Q.at.f(c, 3n)),
    Y.V32(m, Q.at.f(c, 0n)), Y.V32(m, Q.at.f(c, 1n)), Y.V32(m, Q.at.f(c, 2n)), Y.V32(m, Q.at.f(c, 3n)),
    rcell.w32.f(m, a, v, c, 0n, P, W, hW, hP, hc, Unit{}, ha, sep),
    rcell.w32.f(m, a, v, c, 1n, P, W, hW, hP, hc, Unit{}, ha, sep),
    rcell.w32.f(m, a, v, c, 2n, P, W, hW, hP, hc, Unit{}, ha, sep),
    rcell.w32.f(m, a, v, c, 3n, P, W, hW, hP, hc, Unit{}, ha, sep))

def rcell.w8.sep(+C: Nat, +j: Nat, +x: U32, +a: U32, +ea: {U32.to_nat(a) == Nat.add(O(j), N.D(4n, C)) : Nat},
  +hj: N.Le(4n+O(j), 16n), sep: Either<&2, &2, N.Le(16n+N.D(4n, C), U32.to_nat(x)), N.Le(1n+U32.to_nat(x), N.D(4n, C))>) ->
  Either<&2, &2, N.Le(1n+U32.to_nat(x), U32.to_nat(a)), N.Le(4n+U32.to_nat(a), U32.to_nat(x))>:
  match sep:
    case Inl{h}:
      Inr{N.le_rw_l(4n+Nat.add(O(j), N.D(4n, C)), 4n+U32.to_nat(a), U32.to_nat(x),
        Equal.cong(Nat, Nat, z => 4n+z, Nat.add(O(j), N.D(4n, C)), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), Nat.add(O(j), N.D(4n, C)), ea)),
        N.le_rw_l(Nat.add(4n+O(j), N.D(4n, C)), 4n+Nat.add(O(j), N.D(4n, C)), U32.to_nat(x), Z.add.assoc(4n, O(j), N.D(4n, C)),
          N.le_trans(Nat.add(4n+O(j), N.D(4n, C)), 16n+N.D(4n, C), U32.to_nat(x), Z.le.add_r(4n+O(j), 16n, N.D(4n, C), hj), h)))}
    case Inr{h}:
      Inl{N.le_rw_r(1n+U32.to_nat(x), Nat.add(O(j), N.D(4n, C)), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), Nat.add(O(j), N.D(4n, C)), ea),
        N.le_trans(1n+U32.to_nat(x), N.D(4n, C), Nat.add(O(j), N.D(4n, C)), h, N.le_add_l(O(j), N.D(4n, C))))}

def rcell.w8.f(+m: Wa.Wasm.Bytes, +x: U32, +b: Word(8n), +c: U32, +j: Nat, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hP: {N.D(4n, P) == W : Nat}, +hc: N.Le(1n+U32.to_nat(c), P), +hj: N.Le(4n+O(j), 16n),
  +sep: Either<&2, &2, N.Le(16n+N.D(4n, U32.to_nat(c)), U32.to_nat(x)), N.Le(1n+U32.to_nat(x), N.D(4n, U32.to_nat(c)))>) ->
  {Y.V32(Wa.Wasm.write8(m, x, b), Q.at.f(c, j)) == Y.V32(m, Q.at.f(c, j)) : U32}:
  +a = Q.at.f(c, j)
  +ea = fld.nat(c, j, P, W, hW, hP, hc, hj)
  Y.V32.out8(m, x, b, a, in4.of(a, x, W, hW, fld.room(c, j, P, W, hW, hP, hc, hj), rcell.w8.sep(U32.to_nat(c), j, x, a, ea, hj, sep)))

def rcell.w8(+m: Wa.Wasm.Bytes, +x: U32, +b: Word(8n), +c: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hP: {N.D(4n, P) == W : Nat}, +hc: N.Le(1n+U32.to_nat(c), P),
  +sep: Either<&2, &2, N.Le(16n+N.D(4n, U32.to_nat(c)), U32.to_nat(x)), N.Le(1n+U32.to_nat(x), N.D(4n, U32.to_nat(c)))>) ->
  {Q.RCell(Wa.Wasm.write8(m, x, b), c) == Q.RCell(m, c) : Cr.Cir.Cell}:
  cell.cong(Y.V32(Wa.Wasm.write8(m, x, b), Q.at.f(c, 0n)), Y.V32(Wa.Wasm.write8(m, x, b), Q.at.f(c, 1n)),
    Y.V32(Wa.Wasm.write8(m, x, b), Q.at.f(c, 2n)), Y.V32(Wa.Wasm.write8(m, x, b), Q.at.f(c, 3n)),
    Y.V32(m, Q.at.f(c, 0n)), Y.V32(m, Q.at.f(c, 1n)), Y.V32(m, Q.at.f(c, 2n)), Y.V32(m, Q.at.f(c, 3n)),
    rcell.w8.f(m, x, b, c, 0n, P, W, hW, hP, hc, Unit{}, sep),
    rcell.w8.f(m, x, b, c, 1n, P, W, hW, hP, hc, Unit{}, sep),
    rcell.w8.f(m, x, b, c, 2n, P, W, hW, hP, hc, Unit{}, sep),
    rcell.w8.f(m, x, b, c, 3n, P, W, hW, hP, hc, Unit{}, sep))

def RC.w8.sc(+r: Nat, +c: U32, +Cn: Nat, +ec: {U32.to_nat(c) == Cn : Nat}, +x: U32,
  sep: Either<&2, &2, N.Le(N.D(4n, 1n+Nat.add(r, Cn)), U32.to_nat(x)), N.Le(1n+U32.to_nat(x), N.D(4n, Cn))>) ->
  Either<&2, &2, N.Le(16n+N.D(4n, U32.to_nat(c)), U32.to_nat(x)), N.Le(1n+U32.to_nat(x), N.D(4n, U32.to_nat(c)))>:
  match sep:
    case Inl{h}:
      Inl{N.le_rw_l(16n+N.D(4n, Cn), 16n+N.D(4n, U32.to_nat(c)), U32.to_nat(x),
        Equal.cong(Nat, Nat, z => 16n+N.D(4n, z), Cn, U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), Cn, ec)),
        N.le_trans(N.D(4n, 1n+Cn), N.D(4n, 1n+Nat.add(r, Cn)), U32.to_nat(x), M.D_mono(4n, 1n+Cn, 1n+Nat.add(r, Cn), N.le_add_l(r, Cn)), h))}
    case Inr{h}:
      Inr{N.le_rw_r(1n+U32.to_nat(x), N.D(4n, Cn), N.D(4n, U32.to_nat(c)),
        Equal.cong(Nat, Nat, z => N.D(4n, z), Cn, U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), Cn, ec)), h)}

def RC.w8.sr(+r: Nat, +Cn: Nat, +x: U32,
  sep: Either<&2, &2, N.Le(N.D(4n, 1n+Nat.add(r, Cn)), U32.to_nat(x)), N.Le(1n+U32.to_nat(x), N.D(4n, Cn))>) ->
  Either<&2, &2, N.Le(N.D(4n, Nat.add(r, 1n+Cn)), U32.to_nat(x)), N.Le(1n+U32.to_nat(x), N.D(4n, 1n+Cn))>:
  match sep:
    case Inl{h}:
      Inl{N.le_rw_l(N.D(4n, 1n+Nat.add(r, Cn)), N.D(4n, Nat.add(r, 1n+Cn)), U32.to_nat(x),
        Equal.cong(Nat, Nat, z => N.D(4n, z), 1n+Nat.add(r, Cn), Nat.add(r, 1n+Cn), Equal.sym(Nat, Nat.add(r, 1n+Cn), 1n+Nat.add(r, Cn), N.add_succ_r(r, Cn))), h)}
    case Inr{h}:
      Inr{N.le_trans(1n+U32.to_nat(x), N.D(4n, Cn), 16n+N.D(4n, Cn), h, N.le_add_l(16n, N.D(4n, Cn)))}

# a byte write outside cells c..c+q-1 keeps RC
def RC.w8(q: Nat, +m: Wa.Wasm.Bytes, +x: U32, +b: Word(8n), +c: U32, +Cn: Nat, +ec: {U32.to_nat(c) == Cn : Nat},
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hcq: N.Le(Nat.add(q, Cn), P),
  +sep: Either<&2, &2, N.Le(N.D(4n, Nat.add(q, Cn)), U32.to_nat(x)), N.Le(1n+U32.to_nat(x), N.D(4n, Cn))>) ->
  {Q.RC(q, Wa.Wasm.write8(m, x, b), c) == Q.RC(q, m, c) : List<&2, Cr.Cir.Cell>}:
  match q:
    case 0n:
      {==}
    case 1n+(+r):
      +hq = N.le_rw_l(1n+Nat.add(r, Cn), Nat.add(r, 1n+Cn), P, Equal.sym(Nat, Nat.add(r, 1n+Cn), 1n+Nat.add(r, Cn), N.add_succ_r(r, Cn)), hcq)
      +h1 = N.le_trans(1n+Cn, 1n+Nat.add(r, Cn), P, N.le_add_l(r, Cn), hcq)
      +hc = N.le_rw_l(1n+Cn, 1n+U32.to_nat(c), P, Equal.cong(Nat, Nat, z => 1n+z, Cn, U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), Cn, ec)), h1)
      +ei = inc.eq(c, Cn, ec, W, hW, N.le_trans(2n+Cn, 16n+N.D(4n, Cn), W,
        N.le_trans(2n+Cn, 2n+N.D(4n, Cn), 16n+N.D(4n, Cn), le.P.W(Cn, Cn, N.D(4n, Cn), {==}, N.le_refl(Cn)), Z.le.add_r(2n, 16n, N.D(4n, Cn), Unit{})),
        le.D4.W(1n+Cn, P, W, hP, h1)))
      cons.cong(Cr.Cir.Cell, Q.RCell(Wa.Wasm.write8(m, x, b), c), Q.RCell(m, c), Q.RC(r, Wa.Wasm.write8(m, x, b), U32.inc(c)), Q.RC(r, m, U32.inc(c)),
        rcell.w8(m, x, b, c, P, W, hW, hP, hc, RC.w8.sc(r, c, Cn, ec, x, sep)),
        RC.w8(r, m, x, b, U32.inc(c), 1n+Cn, ei, P, W, hW, hP, hq, RC.w8.sr(r, Cn, x, sep)))

# a word write before cell c keeps RC
def RC.w32.lo(q: Nat, +m: Wa.Wasm.Bytes, +a: U32, +v: U32, +c: U32, +Cn: Nat, +ec: {U32.to_nat(c) == Cn : Nat},
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +ha: N.Le(4n+U32.to_nat(a), W), +hcq: N.Le(Nat.add(q, Cn), P), +hlo: N.Le(4n+U32.to_nat(a), N.D(4n, Cn))) ->
  {Q.RC(q, Wa.Wasm.write32(m, a, v), c) == Q.RC(q, m, c) : List<&2, Cr.Cir.Cell>}:
  match q:
    case 0n:
      {==}
    case 1n+(+r):
      +hq = N.le_rw_l(1n+Nat.add(r, Cn), Nat.add(r, 1n+Cn), P, Equal.sym(Nat, Nat.add(r, 1n+Cn), 1n+Nat.add(r, Cn), N.add_succ_r(r, Cn)), hcq)
      +h1 = N.le_trans(1n+Cn, 1n+Nat.add(r, Cn), P, N.le_add_l(r, Cn), hcq)
      +hc = N.le_rw_l(1n+Cn, 1n+U32.to_nat(c), P, Equal.cong(Nat, Nat, z => 1n+z, Cn, U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), Cn, ec)), h1)
      +ei = inc.eq(c, Cn, ec, W, hW, N.le_trans(2n+Cn, 16n+N.D(4n, Cn), W,
        N.le_trans(2n+Cn, 2n+N.D(4n, Cn), 16n+N.D(4n, Cn), le.P.W(Cn, Cn, N.D(4n, Cn), {==}, N.le_refl(Cn)), Z.le.add_r(2n, 16n, N.D(4n, Cn), Unit{})),
        le.D4.W(1n+Cn, P, W, hP, h1)))
      +sc = {Inr{N.le_rw_r(4n+U32.to_nat(a), N.D(4n, Cn), N.D(4n, U32.to_nat(c)),
        Equal.cong(Nat, Nat, z => N.D(4n, z), Cn, U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), Cn, ec)), hlo)} :
        Either<&2, &2, N.Le(16n+N.D(4n, U32.to_nat(c)), U32.to_nat(a)), N.Le(4n+U32.to_nat(a), N.D(4n, U32.to_nat(c)))>}
      +hlo2 = N.le_trans(4n+U32.to_nat(a), N.D(4n, Cn), 16n+N.D(4n, Cn), hlo, N.le_add_l(16n, N.D(4n, Cn)))
      cons.cong(Cr.Cir.Cell, Q.RCell(Wa.Wasm.write32(m, a, v), c), Q.RCell(m, c), Q.RC(r, Wa.Wasm.write32(m, a, v), U32.inc(c)), Q.RC(r, m, U32.inc(c)),
        rcell.w32(m, a, v, c, P, W, hW, hP, hc, ha, sc), RC.w32.lo(r, m, a, v, U32.inc(c), 1n+Cn, ei, P, W, hW, hP, ha, hq, hlo2))

# a word write before x keeps RB from x
def RB.w32.lo(q: Nat, +m: Wa.Wasm.Bytes, +a: U32, +v: U32, +x: U32, +Xn: Nat, +ex: {U32.to_nat(x) == Xn : Nat},
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +ha: N.Le(4n+U32.to_nat(a), W), +hlo: N.Le(4n+U32.to_nat(a), Xn),
  +hx: N.Le(1n+Nat.add(q, Xn), W)) -> {Q.RB(q, Wa.Wasm.write32(m, a, v), x) == Q.RB(q, m, x) : List<&2, Word(8n)>}:
  match q:
    case 0n:
      {==}
    case 1n+(+r):
      +hq = N.le_rw_l(2n+Nat.add(r, Xn), 1n+Nat.add(r, 1n+Xn), W,
        Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(r, Xn), Nat.add(r, 1n+Xn), Equal.sym(Nat, Nat.add(r, 1n+Xn), 1n+Nat.add(r, Xn), N.add_succ_r(r, Xn))), hx)
      +ei = inc.eq(x, Xn, ex, W, hW, N.le_trans(2n+Xn, 2n+Nat.add(r, Xn), W, N.le_add_l(r, Xn), hx))
      +sx = {Inl{N.le_rw_r(4n+U32.to_nat(a), Xn, U32.to_nat(x), Equal.sym(Nat, U32.to_nat(x), Xn, ex), hlo)} :
        Either<&2, &2, N.Le(4n+U32.to_nat(a), U32.to_nat(x)), N.Le(1n+U32.to_nat(x), U32.to_nat(a))>}
      cons.cong(Word(8n), Y.R8(Wa.Wasm.write32(m, a, v), x), Y.R8(m, x), Q.RB(r, Wa.Wasm.write32(m, a, v), U32.inc(x)), Q.RB(r, m, U32.inc(x)),
        Y.R8.out32(m, a, v, x, out4.of(x, a, W, hW, ha, sx)), RB.w32.lo(r, m, a, v, U32.inc(x), 1n+Xn, ei, W, hW, ha, N.le_succ(4n+U32.to_nat(a), Xn, hlo), hq))

# Cir.Cells lookup after set
# --------------------------

def cz(+n: Nat, +w: Word(n)) -> {Cr.Cir.Cells.get.at(n, w, Cr.Cir.Cells.none{}) == Cr.Cir.Cell.zero() : Cr.Cir.Cell}:
  match n:
    case 0n: {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}: {==}
        case WCon{True{}, t}: {==}

def cs.at(+n: Nat, +w: Word(n), +m: Cr.Cir.Cells, +c: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.get.at(n, w, Cr.Cir.Cells.set.at(n, w, m, c)) == c : Cr.Cir.Cell}:
  match n:
    case 0n: {==}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          match m:
            case Cr.Cir.Cells.node{+lo, +hi}: cs.at(p, t, lo, c)
            case Cr.Cir.Cells.none{}: cs.at(p, t, Cr.Cir.Cells.none{}, c)
            case Cr.Cir.Cells.one{+x}: cs.at(p, t, Cr.Cir.Cells.none{}, c)
        case WCon{True{}, +t}:
          match m:
            case Cr.Cir.Cells.node{+lo, +hi}: cs.at(p, t, hi, c)
            case Cr.Cir.Cells.none{}: cs.at(p, t, Cr.Cir.Cells.none{}, c)
            case Cr.Cir.Cells.one{+x}: cs.at(p, t, Cr.Cir.Cells.none{}, c)

def co.at(+n: Nat, +w: Word(n), +w2: Word(n), +m: Cr.Cir.Cells, +c: Cr.Cir.Cell,
  ne: {Cmp.is_eq(Word.cmp(n, w2, w)) == False{} : Bool}) ->
  {Cr.Cir.Cells.get.at(n, w2, Cr.Cir.Cells.set.at(n, w, m, c)) == Cr.Cir.Cells.get.at(n, w2, m) : Cr.Cir.Cell}:
  match n:
    case 0n:
      match w w2:
        case WNil{} WNil{}:
          Empty.absurd({Cr.Cir.Cells.get.at(0n, WNil{}, Cr.Cir.Cells.set.at(0n, WNil{}, m, c)) == Cr.Cir.Cells.get.at(0n, WNil{}, m) : Cr.Cir.Cell},
            N.true_ne_false(ne))
    case 1n+p:
      match w w2:
        case WCon{False{}, +t} WCon{False{}, +t2}:
          match m:
            case Cr.Cir.Cells.node{+lo, +hi}: co.at(p, t, t2, lo, c, Y.ne.ff(Word.cmp(p, t2, t), ne))
            case Cr.Cir.Cells.none{}:
              Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get.at(p, t2, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, c)),
                Cr.Cir.Cells.get.at(p, t2, Cr.Cir.Cells.none{}), Cr.Cir.Cell.zero(),
                co.at(p, t, t2, Cr.Cir.Cells.none{}, c, Y.ne.ff(Word.cmp(p, t2, t), ne)), cz(p, t2))
            case Cr.Cir.Cells.one{+x}:
              Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get.at(p, t2, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, c)),
                Cr.Cir.Cells.get.at(p, t2, Cr.Cir.Cells.none{}), Cr.Cir.Cell.zero(),
                co.at(p, t, t2, Cr.Cir.Cells.none{}, c, Y.ne.ff(Word.cmp(p, t2, t), ne)), cz(p, t2))
        case WCon{True{}, +t} WCon{True{}, +t2}:
          match m:
            case Cr.Cir.Cells.node{+lo, +hi}: co.at(p, t, t2, hi, c, Y.ne.tt(Word.cmp(p, t2, t), ne))
            case Cr.Cir.Cells.none{}:
              Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get.at(p, t2, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, c)),
                Cr.Cir.Cells.get.at(p, t2, Cr.Cir.Cells.none{}), Cr.Cir.Cell.zero(),
                co.at(p, t, t2, Cr.Cir.Cells.none{}, c, Y.ne.tt(Word.cmp(p, t2, t), ne)), cz(p, t2))
            case Cr.Cir.Cells.one{+x}:
              Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get.at(p, t2, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, c)),
                Cr.Cir.Cells.get.at(p, t2, Cr.Cir.Cells.none{}), Cr.Cir.Cell.zero(),
                co.at(p, t, t2, Cr.Cir.Cells.none{}, c, Y.ne.tt(Word.cmp(p, t2, t), ne)), cz(p, t2))
        case WCon{False{}, +t} WCon{True{}, +t2}:
          match m:
            case Cr.Cir.Cells.node{+lo, +hi}: {==}
            case Cr.Cir.Cells.none{}: cz(p, t2)
            case Cr.Cir.Cells.one{+x}: cz(p, t2)
        case WCon{True{}, +t} WCon{False{}, +t2}:
          match m:
            case Cr.Cir.Cells.node{+lo, +hi}: {==}
            case Cr.Cir.Cells.none{}: cz(p, t2)
            case Cr.Cir.Cells.one{+x}: cz(p, t2)

def cells.same(+m: Cr.Cir.Cells, +i: U32, +c: Cr.Cir.Cell) -> {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, i, c), i) == c : Cr.Cir.Cell}:
  match i:
    case U32{+w}:
      cs.at(32n, w, m, c)

def cells.other(+m: Cr.Cir.Cells, +i: U32, +j: U32, +c: Cr.Cir.Cell, ne: {U32.is_eq(j, i) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, i, c), j) == Cr.Cir.Cells.get(m, j) : Cr.Cir.Cell}:
  match i j:
    case U32{+w} U32{+w2}:
      co.at(32n, w, w2, m, c, ne)

# Cir.bytes equivalence to direct recursion
# -----------------------------------------

def bytes.cat(cs: List<&2, Cr.Cir.Cell>, tail: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match cs:
    case Nil{}:
      tail
    case Con{Cr.Cir.Cell{a, b, c, d}, rest}:
      Cr.Cir.word.bytes(a, Cr.Cir.word.bytes(b, Cr.Cir.word.bytes(c, Cr.Cir.word.bytes(d, bytes.cat(rest, tail)))))

def bytes.go.rev(cs: List<&2, Cr.Cir.Cell>, rs: List<&2, Cr.Cir.Cell>, tail: List<&2, Word(8n)>) ->
  {Cr.Cir.bytes.go(List.reverse.go(&2, Cr.Cir.Cell, cs, rs), tail) == Cr.Cir.bytes.go(rs, bytes.cat(cs, tail)) : List<&2, Word(8n)>}:
  match cs:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Cell{a, b, c, d}, rest}:
      bytes.go.rev(rest, Con{Cr.Cir.Cell{a, b, c, d}, rs}, tail)

def bytes.eq(cs: List<&2, Cr.Cir.Cell>) -> {Cr.Cir.bytes(cs) == bytes.cat(cs, Nil{}) : List<&2, Word(8n)>}:
  bytes.go.rev(cs, Nil{}, Nil{})

def bytes.cat.len(cs: List<&2, Cr.Cir.Cell>) ->
  {List.length(&2, Word(8n), bytes.cat(cs, Nil{})) == N.D(4n, List.length(&2, Cr.Cir.Cell, cs)) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Cell{a, b, c, d}, rest}:
      Equal.cong(Nat, Nat, z => 16n+z, List.length(&2, Word(8n), bytes.cat(rest, Nil{})), N.D(4n, List.length(&2, Cr.Cir.Cell, rest)), bytes.cat.len(rest))

# Words written byte by byte
# --------------------------

def W4(+m: Wa.Wasm.Bytes, +x: U32, +y1: U32, +y2: U32, +y3: U32, +w: U32) -> Wa.Wasm.Bytes:
  Wa.Wasm.write8(Wa.Wasm.write8(Wa.Wasm.write8(Wa.Wasm.write8(m, x, Sd.Byte.from_u32(w)), y1, Sd.Byte.from_u32(U32.shrn(w, 8n))),
    y2, Sd.Byte.from_u32(U32.shrn(w, 16n))), y3, Sd.Byte.from_u32(U32.shrn(w, 24n)))

# c + j, as j increments
def inc.j(+j: Nat, +x: U32) -> {Z.incn(j, x) == U32.add(x, U32.from_nat(j)) : U32}:
  Equal.trans(U32, Z.incn(j, x), U32.add(U32.from_nat(j), x), U32.add(x, U32.from_nat(j)), Z.incn.add(j, x),
    U32.add_comm(U32.from_nat(j), x))

# the four bytes of w, written from x, are write32
def wb.word(+w: U32, +acc: List<&2, Word(8n)>, +x: U32, +m: Wa.Wasm.Bytes) ->
  {Wa.Wasm.write.bytes(Cr.Cir.word.bytes(w, acc), x, m) == Wa.Wasm.write.bytes(acc, Z.incn(4n, x), Wa.Wasm.write32(m, x, w)) : Wa.Wasm.Bytes}:
  %inc.j(1n, x) : {Wa.Wasm.write.bytes(acc, Z.incn(4n, x), W4(m, x, Z.incn(1n, x), Z.incn(2n, x), Z.incn(3n, x), w)) ==
    Wa.Wasm.write.bytes(acc, Z.incn(4n, x), W4(m, x, _, U32.add(x, 2), U32.add(x, 3), w)) : Wa.Wasm.Bytes}
  %inc.j(2n, x) : {Wa.Wasm.write.bytes(acc, Z.incn(4n, x), W4(m, x, Z.incn(1n, x), Z.incn(2n, x), Z.incn(3n, x), w)) ==
    Wa.Wasm.write.bytes(acc, Z.incn(4n, x), W4(m, x, Z.incn(1n, x), _, U32.add(x, 3), w)) : Wa.Wasm.Bytes}
  %inc.j(3n, x) : {Wa.Wasm.write.bytes(acc, Z.incn(4n, x), W4(m, x, Z.incn(1n, x), Z.incn(2n, x), Z.incn(3n, x), w)) ==
    Wa.Wasm.write.bytes(acc, Z.incn(4n, x), W4(m, x, Z.incn(1n, x), Z.incn(2n, x), _, w)) : Wa.Wasm.Bytes}
  {==}

# the four words of a cell, written to its fields
def W4c(+m: Wa.Wasm.Bytes, +c: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32) -> Wa.Wasm.Bytes:
  Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m, Q.at.f(c, 0n), x0), Q.at.f(c, 1n), x1),
    Q.at.f(c, 2n), x2), Q.at.f(c, 3n), x3)

def W4x(+m: Wa.Wasm.Bytes, +x: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32) -> Wa.Wasm.Bytes:
  Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m, x, x0), Z.incn(4n, x), x1),
    Z.incn(8n, x), x2), Z.incn(12n, x), x3)

def W4c.eq(+m: Wa.Wasm.Bytes, +c: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32) ->
  {W4x(m, Cr.Cir.at(c), x0, x1, x2, x3) == W4c(m, c, x0, x1, x2, x3) : Wa.Wasm.Bytes}:
  +x = Cr.Cir.at(c)
  %Equal.sym(U32, U32.add(x, 0), x, Y.U32.add_zero(x)) : {W4x(m, x, x0, x1, x2, x3) ==
    Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m, _, x0), Q.at.f(c, 1n), x1),
      Q.at.f(c, 2n), x2), Q.at.f(c, 3n), x3) : Wa.Wasm.Bytes}
  %inc.j(4n, x) : {W4x(m, x, x0, x1, x2, x3) ==
    Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m, x, x0), _, x1),
      Q.at.f(c, 2n), x2), Q.at.f(c, 3n), x3) : Wa.Wasm.Bytes}
  %inc.j(8n, x) : {W4x(m, x, x0, x1, x2, x3) ==
    Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m, x, x0), Z.incn(4n, x), x1),
      _, x2), Q.at.f(c, 3n), x3) : Wa.Wasm.Bytes}
  %inc.j(12n, x) : {W4x(m, x, x0, x1, x2, x3) ==
    Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m, x, x0), Z.incn(4n, x), x1),
      Z.incn(8n, x), x2), _, x3) : Wa.Wasm.Bytes}
  {==}

# a cell's bytes, written from its first byte
def wb.cell(+x0: U32, +x1: U32, +x2: U32, +x3: U32, +R: List<&2, Word(8n)>, +x: U32, +m: Wa.Wasm.Bytes) ->
  {Wa.Wasm.write.bytes(Cr.Cir.word.bytes(x0, Cr.Cir.word.bytes(x1, Cr.Cir.word.bytes(x2, Cr.Cir.word.bytes(x3, R)))), x, m) ==
    Wa.Wasm.write.bytes(R, Z.incn(16n, x), W4x(m, x, x0, x1, x2, x3)) : Wa.Wasm.Bytes}:
  +m1 = Wa.Wasm.write32(m, x, x0)
  +m2 = Wa.Wasm.write32(m1, Z.incn(4n, x), x1)
  +m3 = Wa.Wasm.write32(m2, Z.incn(8n, x), x2)
  +R3 = Cr.Cir.word.bytes(x3, R)
  +R2 = Cr.Cir.word.bytes(x2, R3)
  +R1 = Cr.Cir.word.bytes(x1, R2)
  Equal.trans(Wa.Wasm.Bytes, Wa.Wasm.write.bytes(Cr.Cir.word.bytes(x0, R1), x, m), Wa.Wasm.write.bytes(R1, Z.incn(4n, x), m1),
    Wa.Wasm.write.bytes(R, Z.incn(16n, x), W4x(m, x, x0, x1, x2, x3)), wb.word(x0, R1, x, m),
  Equal.trans(Wa.Wasm.Bytes, Wa.Wasm.write.bytes(R1, Z.incn(4n, x), m1), Wa.Wasm.write.bytes(R2, Z.incn(8n, x), m2),
    Wa.Wasm.write.bytes(R, Z.incn(16n, x), W4x(m, x, x0, x1, x2, x3)), wb.word(x1, R2, Z.incn(4n, x), m1),
  Equal.trans(Wa.Wasm.Bytes, Wa.Wasm.write.bytes(R2, Z.incn(8n, x), m2), Wa.Wasm.write.bytes(R3, Z.incn(12n, x), m3),
    Wa.Wasm.write.bytes(R, Z.incn(16n, x), W4x(m, x, x0, x1, x2, x3)), wb.word(x2, R3, Z.incn(8n, x), m2),
    wb.word(x3, R, Z.incn(12n, x), m3))))

# Cells written word by word
# --------------------------

def u32.inj(+x: U32, +y: U32, e: {U32.to_nat(x) == U32.to_nat(y) : Nat}) -> {x == y : U32}:
  Equal.trans(U32, x, U32.from_nat(U32.to_nat(x)), y, Equal.sym(U32, U32.from_nat(U32.to_nat(x)), x, Z.from.to(x)),
    Equal.trans(U32, U32.from_nat(U32.to_nat(x)), U32.from_nat(U32.to_nat(y)), y,
      Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(x), U32.to_nat(y), e), Z.from.to(y)))

# the cell after c starts 16 bytes after it
def at.inc(+c: U32, +Cn: Nat, +ec: {U32.to_nat(c) == Cn : Nat}, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hP: {N.D(4n, P) == W : Nat}, +h: N.Le(2n+Cn, P)) -> {Z.incn(16n, Cr.Cir.at(c)) == Cr.Cir.at(U32.inc(c)) : U32}:
  +x = Cr.Cir.at(c)
  +h1 = N.le_trans(1n+Cn, 2n+Cn, P, N.le_succ(1n+Cn, 1n+Cn, N.le_refl(1n+Cn)), h)
  +hc = N.le_rw_l(1n+Cn, 1n+U32.to_nat(c), P, Equal.cong(Nat, Nat, z => 1n+z, Cn, U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), Cn, ec)), h1)
  +eA = Equal.trans(Nat, U32.to_nat(x), N.D(4n, U32.to_nat(c)), N.D(4n, Cn), Q.at.nat(c, P, W, hW, hP, hc),
    Equal.cong(Nat, Nat, z => N.D(4n, z), U32.to_nat(c), Cn, ec))
  +hr = N.le_rw_l(17n+N.D(4n, Cn), 17n+U32.to_nat(x), W,
    Equal.cong(Nat, Nat, z => 17n+z, N.D(4n, Cn), U32.to_nat(x), Equal.sym(Nat, U32.to_nat(x), N.D(4n, Cn), eA)),
    N.le_trans(17n+N.D(4n, Cn), 32n+N.D(4n, Cn), W, Z.le.add_r(17n, 32n, N.D(4n, Cn), Unit{}), le.D4.W(2n+Cn, P, W, hP, h)))
  +e1 = Equal.trans(Nat, U32.to_nat(Z.incn(16n, x)), U32.to_nat(U32.add(U32.from_nat(16n), x)), 16n+N.D(4n, Cn),
    Equal.cong(U32, Nat, z => U32.to_nat(z), Z.incn(16n, x), U32.add(U32.from_nat(16n), x), Z.incn.add(16n, x)),
    Equal.trans(Nat, U32.to_nat(U32.add(U32.from_nat(16n), x)), 16n+U32.to_nat(x), 16n+N.D(4n, Cn),
      Z.u32.add_ex(U32.from_nat(16n), x, W, hW, hr),
      Equal.cong(Nat, Nat, z => 16n+z, U32.to_nat(x), N.D(4n, Cn), eA)))
  +ei = inc.eq(c, Cn, ec, W, hW, le.P.W(2n+Cn, P, W, hP, h))
  +hci = N.le_rw_l(2n+Cn, 1n+U32.to_nat(U32.inc(c)), P, Equal.cong(Nat, Nat, z => 1n+z, 1n+Cn, U32.to_nat(U32.inc(c)), Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+Cn, ei)), h)
  +e2 = Equal.trans(Nat, U32.to_nat(Cr.Cir.at(U32.inc(c))), N.D(4n, U32.to_nat(U32.inc(c))), 16n+N.D(4n, Cn),
    Q.at.nat(U32.inc(c), P, W, hW, hP, hci), Equal.cong(Nat, Nat, z => N.D(4n, z), U32.to_nat(U32.inc(c)), 1n+Cn, ei))
  u32.inj(Z.incn(16n, x), Cr.Cir.at(U32.inc(c)), Equal.trans(Nat, U32.to_nat(Z.incn(16n, x)), 16n+N.D(4n, Cn), U32.to_nat(Cr.Cir.at(U32.inc(c))),
    e1, Equal.sym(Nat, U32.to_nat(Cr.Cir.at(U32.inc(c))), 16n+N.D(4n, Cn), e2)))

# the cells cs, from the cell c on, written word by word
def WC(cs: List<&2, Cr.Cir.Cell>, +c: U32, +m: Wa.Wasm.Bytes) -> Wa.Wasm.Bytes:
  match cs:
    case Nil{}:
      m
    case Con{Cr.Cir.Cell{+x0, +x1, +x2, +x3}, rest}:
      WC(rest, U32.inc(c), W4c(m, c, x0, x1, x2, x3))

# bytes.cat(cs, []), from 16 c on, is WC
def wb.cat(cs: List<&2, Cr.Cir.Cell>, +c: U32, +m: Wa.Wasm.Bytes, +Cn: Nat, +ec: {U32.to_nat(c) == Cn : Nat},
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +h: N.Le(1n+Nat.add(List.length(&2, Cr.Cir.Cell, cs), Cn), P)) ->
  {Wa.Wasm.write.bytes(bytes.cat(cs, Nil{}), Cr.Cir.at(c), m) == WC(cs, c, m) : Wa.Wasm.Bytes}:
  match cs:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Cell{+x0, +x1, +x2, +x3}, +rest}:
      +x = Cr.Cir.at(c)
      +R = bytes.cat(rest, Nil{})
      +m4 = W4c(m, c, x0, x1, x2, x3)
      +q = List.length(&2, Cr.Cir.Cell, rest)
      +h2 = N.le_rw_l(2n+Nat.add(q, Cn), 1n+Nat.add(q, 1n+Cn), P,
        Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(q, Cn), Nat.add(q, 1n+Cn), Equal.sym(Nat, Nat.add(q, 1n+Cn), 1n+Nat.add(q, Cn), N.add_succ_r(q, Cn))), h)
      +hc2 = N.le_trans(2n+Cn, 2n+Nat.add(q, Cn), P, N.le_add_l(q, Cn), h)
      +ei = inc.eq(c, Cn, ec, W, hW, le.P.W(2n+Cn, P, W, hP, hc2))
      Equal.trans(Wa.Wasm.Bytes, Wa.Wasm.write.bytes(bytes.cat(Con{Cr.Cir.Cell{x0, x1, x2, x3}, rest}, Nil{}), x, m),
        Wa.Wasm.write.bytes(R, Z.incn(16n, x), W4x(m, x, x0, x1, x2, x3)), WC(rest, U32.inc(c), m4),
        wb.cell(x0, x1, x2, x3, R, x, m),
        %Equal.sym(U32, Z.incn(16n, x), Cr.Cir.at(U32.inc(c)), at.inc(c, Cn, ec, P, W, hW, hP, hc2)) :
          {Wa.Wasm.write.bytes(R, _, W4x(m, x, x0, x1, x2, x3)) == WC(rest, U32.inc(c), m4) : Wa.Wasm.Bytes}
        %Equal.sym(Wa.Wasm.Bytes, W4x(m, x, x0, x1, x2, x3), m4, W4c.eq(m, c, x0, x1, x2, x3)) :
          {Wa.Wasm.write.bytes(R, Cr.Cir.at(U32.inc(c)), _) == WC(rest, U32.inc(c), m4) : Wa.Wasm.Bytes}
        wb.cat(rest, U32.inc(c), m4, 1n+Cn, ei, P, W, hW, hP, h2))

def wb.cells(+cs: List<&2, Cr.Cir.Cell>, +c: U32, +m: Wa.Wasm.Bytes, +Cn: Nat, +ec: {U32.to_nat(c) == Cn : Nat},
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +h: N.Le(1n+Nat.add(List.length(&2, Cr.Cir.Cell, cs), Cn), P)) ->
  {Wa.Wasm.write.bytes(Cr.Cir.bytes(cs), Cr.Cir.at(c), m) == WC(cs, c, m) : Wa.Wasm.Bytes}:
  %Equal.sym(List<&2, Word(8n)>, Cr.Cir.bytes(cs), bytes.cat(cs, Nil{}), bytes.eq(cs)) :
    {Wa.Wasm.write.bytes(_, Cr.Cir.at(c), m) == WC(cs, c, m) : Wa.Wasm.Bytes}
  wb.cat(cs, c, m, Cn, ec, P, W, hW, hP, h)

# a cell written word by word reads back as itself
def rcell.W4c(+m: Wa.Wasm.Bytes, +c: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32,
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hc: N.Le(1n+U32.to_nat(c), P)) -> {Q.RCell(W4c(m, c, x0, x1, x2, x3), c) == Cr.Cir.Cell{x0, x1, x2, x3} : Cr.Cir.Cell}:
  +m1 = Wa.Wasm.write32(m, Q.at.f(c, 0n), x0)
  +m2 = Wa.Wasm.write32(m1, Q.at.f(c, 1n), x1)
  +m3 = Wa.Wasm.write32(m2, Q.at.f(c, 2n), x2)
  +r1 = rcell.set(m, c, 0n, x0, P, W, hW, hP, hc, {==})
  +r2 = rcell.set(m1, c, 1n, x1, P, W, hW, hP, hc, {==})
  +r3 = rcell.set(m2, c, 2n, x2, P, W, hW, hP, hc, {==})
  +r4 = rcell.set(m3, c, 3n, x3, P, W, hW, hP, hc, {==})
  +S1 = Cr.Cir.Cell.set(0n, Q.RCell(m, c), x0)
  +S2 = Cr.Cir.Cell.set(1n, S1, x1)
  +S3 = Cr.Cir.Cell.set(2n, S2, x2)
  +e2 = Equal.trans(Cr.Cir.Cell, Q.RCell(m2, c), Cr.Cir.Cell.set(1n, Q.RCell(m1, c), x1), S2, r2,
    Equal.cong(Cr.Cir.Cell, Cr.Cir.Cell, z => Cr.Cir.Cell.set(1n, z, x1), Q.RCell(m1, c), S1, r1))
  +e3 = Equal.trans(Cr.Cir.Cell, Q.RCell(m3, c), Cr.Cir.Cell.set(2n, Q.RCell(m2, c), x2), S3, r3,
    Equal.cong(Cr.Cir.Cell, Cr.Cir.Cell, z => Cr.Cir.Cell.set(2n, z, x2), Q.RCell(m2, c), S2, e2))
  Equal.trans(Cr.Cir.Cell, Q.RCell(W4c(m, c, x0, x1, x2, x3), c), Cr.Cir.Cell.set(3n, Q.RCell(m3, c), x3), Cr.Cir.Cell{x0, x1, x2, x3}, r4,
    Equal.cong(Cr.Cir.Cell, Cr.Cir.Cell, z => Cr.Cir.Cell.set(3n, z, x3), Q.RCell(m3, c), S3, e3))

# a word written to field j of a later cell c2 keeps the cell c
def fr.out(+m: Wa.Wasm.Bytes, +c: U32, +c2: U32, +j: Nat, +v: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hP: {N.D(4n, P) == W : Nat}, +hc: N.Le(1n+U32.to_nat(c), P), +hc2: N.Le(1n+U32.to_nat(c2), P),
  +hj: N.Le(4n+O(j), 16n), +hs: N.Le(1n+U32.to_nat(c), U32.to_nat(c2))) ->
  {Q.RCell(Wa.Wasm.write32(m, Q.at.f(c2, j), v), c) == Q.RCell(m, c) : Cr.Cir.Cell}:
  +a = Q.at.f(c2, j)
  +T2 = N.D(4n, U32.to_nat(c2))
  +l = N.le_trans(N.D(4n, 1n+U32.to_nat(c)), T2, Nat.add(O(j), T2), M.D_mono(4n, 1n+U32.to_nat(c), U32.to_nat(c2), hs), N.le_add_l(O(j), T2))
  +s = {Inl{N.le_rw_r(16n+N.D(4n, U32.to_nat(c)), Nat.add(O(j), T2), U32.to_nat(a),
    Equal.sym(Nat, U32.to_nat(a), Nat.add(O(j), T2), fld.nat(c2, j, P, W, hW, hP, hc2, hj)), l)} :
    Either<&2, &2, N.Le(16n+N.D(4n, U32.to_nat(c)), U32.to_nat(a)), N.Le(4n+U32.to_nat(a), N.D(4n, U32.to_nat(c)))>}
  rcell.w32(m, a, v, c, P, W, hW, hP, hc, fld.room(c2, j, P, W, hW, hP, hc2, hj), s)

# the four words of a later cell keep the cell c
def fr.W4c(+m: Wa.Wasm.Bytes, +c: U32, +c2: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32,
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hc: N.Le(1n+U32.to_nat(c), P), +hc2: N.Le(1n+U32.to_nat(c2), P), +hs: N.Le(1n+U32.to_nat(c), U32.to_nat(c2))) ->
  {Q.RCell(W4c(m, c2, x0, x1, x2, x3), c) == Q.RCell(m, c) : Cr.Cir.Cell}:
  +m1 = Wa.Wasm.write32(m, Q.at.f(c2, 0n), x0)
  +m2 = Wa.Wasm.write32(m1, Q.at.f(c2, 1n), x1)
  +m3 = Wa.Wasm.write32(m2, Q.at.f(c2, 2n), x2)
  Equal.trans(Cr.Cir.Cell, Q.RCell(W4c(m, c2, x0, x1, x2, x3), c), Q.RCell(m3, c), Q.RCell(m, c), fr.out(m3, c, c2, 3n, x3, P, W, hW, hP, hc, hc2, Unit{}, hs),
  Equal.trans(Cr.Cir.Cell, Q.RCell(m3, c), Q.RCell(m2, c), Q.RCell(m, c), fr.out(m2, c, c2, 2n, x2, P, W, hW, hP, hc, hc2, Unit{}, hs),
  Equal.trans(Cr.Cir.Cell, Q.RCell(m2, c), Q.RCell(m1, c), Q.RCell(m, c), fr.out(m1, c, c2, 1n, x1, P, W, hW, hP, hc, hc2, Unit{}, hs),
    fr.out(m, c, c2, 0n, x0, P, W, hW, hP, hc, hc2, Unit{}, hs))))

# the cells written from c2 on keep a cell c before them
def rcell.wc(cs: List<&2, Cr.Cir.Cell>, +c2: U32, +m: Wa.Wasm.Bytes, +c: U32, +C2n: Nat, +ec2: {U32.to_nat(c2) == C2n : Nat},
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hc: N.Le(1n+U32.to_nat(c), P), +hs: N.Le(1n+U32.to_nat(c), C2n), +h: N.Le(Nat.add(List.length(&2, Cr.Cir.Cell, cs), C2n), P)) ->
  {Q.RCell(WC(cs, c2, m), c) == Q.RCell(m, c) : Cr.Cir.Cell}:
  match cs:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Cell{+x0, +x1, +x2, +x3}, +rest}:
      +q = List.length(&2, Cr.Cir.Cell, rest)
      +hq = N.le_rw_l(1n+Nat.add(q, C2n), Nat.add(q, 1n+C2n), P, Equal.sym(Nat, Nat.add(q, 1n+C2n), 1n+Nat.add(q, C2n), N.add_succ_r(q, C2n)), h)
      +h1 = N.le_trans(1n+C2n, 1n+Nat.add(q, C2n), P, N.le_add_l(q, C2n), h)
      +hc2 = N.le_rw_l(1n+C2n, 1n+U32.to_nat(c2), P, Equal.cong(Nat, Nat, z => 1n+z, C2n, U32.to_nat(c2), Equal.sym(Nat, U32.to_nat(c2), C2n, ec2)), h1)
      +hs2 = N.le_rw_r(1n+U32.to_nat(c), C2n, U32.to_nat(c2), Equal.sym(Nat, U32.to_nat(c2), C2n, ec2), hs)
      +ei = inc.eq(c2, C2n, ec2, W, hW, N.le_trans(2n+C2n, 16n+N.D(4n, C2n), W,
        N.le_trans(2n+C2n, 2n+N.D(4n, C2n), 16n+N.D(4n, C2n), le.P.W(C2n, C2n, N.D(4n, C2n), {==}, N.le_refl(C2n)), Z.le.add_r(2n, 16n, N.D(4n, C2n), Unit{})),
        le.D4.W(1n+C2n, P, W, hP, h1)))
      +m4 = W4c(m, c2, x0, x1, x2, x3)
      Equal.trans(Cr.Cir.Cell, Q.RCell(WC(rest, U32.inc(c2), m4), c), Q.RCell(m4, c), Q.RCell(m, c),
        rcell.wc(rest, U32.inc(c2), m4, c, 1n+C2n, ei, P, W, hW, hP, hc, N.le_succ(1n+U32.to_nat(c), C2n, hs), hq),
        fr.W4c(m, c, c2, x0, x1, x2, x3, P, W, hW, hP, hc, hc2, hs2))

# the cells cs written from c on read back as cs
def rc.wc(cs: List<&2, Cr.Cir.Cell>, +c: U32, +m: Wa.Wasm.Bytes, +Cn: Nat, +ec: {U32.to_nat(c) == Cn : Nat},
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +h: N.Le(Nat.add(List.length(&2, Cr.Cir.Cell, cs), Cn), P)) ->
  {Q.RC(List.length(&2, Cr.Cir.Cell, cs), WC(cs, c, m), c) == cs : List<&2, Cr.Cir.Cell>}:
  match cs:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Cell{+x0, +x1, +x2, +x3}, +rest}:
      +q = List.length(&2, Cr.Cir.Cell, rest)
      +hq = N.le_rw_l(1n+Nat.add(q, Cn), Nat.add(q, 1n+Cn), P, Equal.sym(Nat, Nat.add(q, 1n+Cn), 1n+Nat.add(q, Cn), N.add_succ_r(q, Cn)), h)
      +h1 = N.le_trans(1n+Cn, 1n+Nat.add(q, Cn), P, N.le_add_l(q, Cn), h)
      +hc = N.le_rw_l(1n+Cn, 1n+U32.to_nat(c), P, Equal.cong(Nat, Nat, z => 1n+z, Cn, U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), Cn, ec)), h1)
      +ei = inc.eq(c, Cn, ec, W, hW, N.le_trans(2n+Cn, 16n+N.D(4n, Cn), W,
        N.le_trans(2n+Cn, 2n+N.D(4n, Cn), 16n+N.D(4n, Cn), le.P.W(Cn, Cn, N.D(4n, Cn), {==}, N.le_refl(Cn)), Z.le.add_r(2n, 16n, N.D(4n, Cn), Unit{})),
        le.D4.W(1n+Cn, P, W, hP, h1)))
      +m4 = W4c(m, c, x0, x1, x2, x3)
      +X = WC(rest, U32.inc(c), m4)
      +hs = N.le_rw_l(1n+Cn, 1n+U32.to_nat(c), 1n+Cn, Equal.cong(Nat, Nat, z => 1n+z, Cn, U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), Cn, ec)), N.le_refl(1n+Cn))
      cons.cong(Cr.Cir.Cell, Q.RCell(X, c), Cr.Cir.Cell{x0, x1, x2, x3}, Q.RC(q, X, U32.inc(c)), rest,
        Equal.trans(Cr.Cir.Cell, Q.RCell(X, c), Q.RCell(m4, c), Cr.Cir.Cell{x0, x1, x2, x3},
          rcell.wc(rest, U32.inc(c), m4, c, 1n+Cn, ei, P, W, hW, hP, hc, hs, hq),
          rcell.W4c(m, c, x0, x1, x2, x3, P, W, hW, hP, hc)),
        rc.wc(rest, U32.inc(c), m4, 1n+Cn, ei, P, W, hW, hP, hq))

# The cells as Cir loads them
# ---------------------------

def get.load(cs: List<&2, Cr.Cir.Cell>, +c2: U32, +cl: Cr.Cir.Cells, +c: U32, +C2n: Nat, +ec2: {U32.to_nat(c2) == C2n : Nat},
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hs: N.Le(1n+U32.to_nat(c), C2n), +h: N.Le(Nat.add(List.length(&2, Cr.Cir.Cell, cs), C2n), P)) ->
  {Cr.Cir.Cells.get(Cr.Cir.load(cs, c2, cl), c) == Cr.Cir.Cells.get(cl, c) : Cr.Cir.Cell}:
  match cs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +q = List.length(&2, Cr.Cir.Cell, rest)
      +hq = N.le_rw_l(1n+Nat.add(q, C2n), Nat.add(q, 1n+C2n), P, Equal.sym(Nat, Nat.add(q, 1n+C2n), 1n+Nat.add(q, C2n), N.add_succ_r(q, C2n)), h)
      +h1 = N.le_trans(1n+C2n, 1n+Nat.add(q, C2n), P, N.le_add_l(q, C2n), h)
      +ei = inc.eq(c2, C2n, ec2, W, hW, N.le_trans(2n+C2n, 16n+N.D(4n, C2n), W,
        N.le_trans(2n+C2n, 2n+N.D(4n, C2n), 16n+N.D(4n, C2n), le.P.W(C2n, C2n, N.D(4n, C2n), {==}, N.le_refl(C2n)), Z.le.add_r(2n, 16n, N.D(4n, C2n), Unit{})),
        le.D4.W(1n+C2n, P, W, hP, h1)))
      +hs2 = N.le_rw_r(1n+U32.to_nat(c), C2n, U32.to_nat(c2), Equal.sym(Nat, U32.to_nat(c2), C2n, ec2), hs)
      +cl2 = Cr.Cir.Cells.set(cl, c2, x)
      Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.load(rest, U32.inc(c2), cl2), c), Cr.Cir.Cells.get(cl2, c), Cr.Cir.Cells.get(cl, c),
        get.load(rest, U32.inc(c2), cl2, c, 1n+C2n, ei, P, W, hW, hP, N.le_succ(1n+U32.to_nat(c), C2n, hs), hq),
        cells.other(cl, c2, c, x, ne.nat(c, c2, Inl{hs2})))

def gc.load(cs: List<&2, Cr.Cir.Cell>, +c: U32, +cl: Cr.Cir.Cells, +Cn: Nat, +ec: {U32.to_nat(c) == Cn : Nat},
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +h: N.Le(Nat.add(List.length(&2, Cr.Cir.Cell, cs), Cn), P)) ->
  {Q.GC(List.length(&2, Cr.Cir.Cell, cs), Cr.Cir.load(cs, c, cl), c) == cs : List<&2, Cr.Cir.Cell>}:
  match cs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +q = List.length(&2, Cr.Cir.Cell, rest)
      +hq = N.le_rw_l(1n+Nat.add(q, Cn), Nat.add(q, 1n+Cn), P, Equal.sym(Nat, Nat.add(q, 1n+Cn), 1n+Nat.add(q, Cn), N.add_succ_r(q, Cn)), h)
      +h1 = N.le_trans(1n+Cn, 1n+Nat.add(q, Cn), P, N.le_add_l(q, Cn), h)
      +ei = inc.eq(c, Cn, ec, W, hW, N.le_trans(2n+Cn, 16n+N.D(4n, Cn), W,
        N.le_trans(2n+Cn, 2n+N.D(4n, Cn), 16n+N.D(4n, Cn), le.P.W(Cn, Cn, N.D(4n, Cn), {==}, N.le_refl(Cn)), Z.le.add_r(2n, 16n, N.D(4n, Cn), Unit{})),
        le.D4.W(1n+Cn, P, W, hP, h1)))
      +cl2 = Cr.Cir.Cells.set(cl, c, x)
      +X = Cr.Cir.load(rest, U32.inc(c), cl2)
      +hs = N.le_rw_l(1n+Cn, 1n+U32.to_nat(c), 1n+Cn, Equal.cong(Nat, Nat, z => 1n+z, Cn, U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), Cn, ec)), N.le_refl(1n+Cn))
      cons.cong(Cr.Cir.Cell, Cr.Cir.Cells.get(X, c), x, Q.GC(q, X, U32.inc(c)), rest,
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(X, c), Cr.Cir.Cells.get(cl2, c), x,
          get.load(rest, U32.inc(c), cl2, c, 1n+Cn, ei, P, W, hW, hP, hs, hq), cells.same(cl, c, x)),
        gc.load(rest, U32.inc(c), cl2, 1n+Cn, ei, P, W, hW, hP, hq))

# The input and zero tail
# -----------------------

def r8.wb(xs: List<&2, Word(8n)>, +x: U32, +m: Wa.Wasm.Bytes, +y: U32, +Xn: Nat, +ex: {U32.to_nat(x) == Xn : Nat},
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hy: N.Le(1n+U32.to_nat(y), Xn), +hx: N.Le(1n+Nat.add(List.length(&2, Word(8n), xs), Xn), W)) ->
  {Y.R8(Wa.Wasm.write.bytes(xs, x, m), y) == Y.R8(m, y) : Word(8n)}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +q = List.length(&2, Word(8n), rest)
      +hq = N.le_rw_l(2n+Nat.add(q, Xn), 1n+Nat.add(q, 1n+Xn), W,
        Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(q, Xn), Nat.add(q, 1n+Xn), Equal.sym(Nat, Nat.add(q, 1n+Xn), 1n+Nat.add(q, Xn), N.add_succ_r(q, Xn))), hx)
      +ei = inc.eq(x, Xn, ex, W, hW, N.le_trans(2n+Xn, 2n+Nat.add(q, Xn), W, N.le_add_l(q, Xn), hx))
      +hx2 = N.le_rw_r(1n+U32.to_nat(y), Xn, U32.to_nat(x), Equal.sym(Nat, U32.to_nat(x), Xn, ex), hy)
      Equal.trans(Word(8n), Y.R8(Wa.Wasm.write.bytes(rest, U32.inc(x), Wa.Wasm.write8(m, x, b)), y), Y.R8(Wa.Wasm.write8(m, x, b), y), Y.R8(m, y),
        r8.wb(rest, U32.inc(x), Wa.Wasm.write8(m, x, b), y, 1n+Xn, ei, W, hW, N.le_succ(1n+U32.to_nat(y), Xn, hy), hq),
        Y.R8.other(m, x, y, b, ne.nat(y, x, Inl{hx2})))

def rb.wb(xs: List<&2, Word(8n)>, +x: U32, +m: Wa.Wasm.Bytes, +Xn: Nat, +ex: {U32.to_nat(x) == Xn : Nat},
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hx: N.Le(1n+Nat.add(List.length(&2, Word(8n), xs), Xn), W)) ->
  {Q.RB(List.length(&2, Word(8n), xs), Wa.Wasm.write.bytes(xs, x, m), x) == xs : List<&2, Word(8n)>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +q = List.length(&2, Word(8n), rest)
      +hq = N.le_rw_l(2n+Nat.add(q, Xn), 1n+Nat.add(q, 1n+Xn), W,
        Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(q, Xn), Nat.add(q, 1n+Xn), Equal.sym(Nat, Nat.add(q, 1n+Xn), 1n+Nat.add(q, Xn), N.add_succ_r(q, Xn))), hx)
      +ei = inc.eq(x, Xn, ex, W, hW, N.le_trans(2n+Xn, 2n+Nat.add(q, Xn), W, N.le_add_l(q, Xn), hx))
      +m1 = Wa.Wasm.write8(m, x, b)
      +X = Wa.Wasm.write.bytes(rest, U32.inc(x), m1)
      +hy = N.le_rw_l(1n+Xn, 1n+U32.to_nat(x), 1n+Xn, Equal.cong(Nat, Nat, z => 1n+z, Xn, U32.to_nat(x), Equal.sym(Nat, U32.to_nat(x), Xn, ex)), N.le_refl(1n+Xn))
      cons.cong(Word(8n), Y.R8(X, x), b, Q.RB(q, X, U32.inc(x)), rest,
        Equal.trans(Word(8n), Y.R8(X, x), Y.R8(m1, x), b, r8.wb(rest, U32.inc(x), m1, x, 1n+Xn, ei, W, hW, hy, hq), Y.R8.same(m, x, b)),
        rb.wb(rest, U32.inc(x), m1, 1n+Xn, ei, W, hW, hq))

def rc.wb(xs: List<&2, Word(8n)>, +x: U32, +m: Wa.Wasm.Bytes, +q: Nat, +c: U32, +Cn: Nat, +ec: {U32.to_nat(c) == Cn : Nat},
  +Xn: Nat, +ex: {U32.to_nat(x) == Xn : Nat},
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hs: N.Le(N.D(4n, Nat.add(q, Cn)), Xn), +hcq: N.Le(Nat.add(q, Cn), P), +hx: N.Le(1n+Nat.add(List.length(&2, Word(8n), xs), Xn), W)) ->
  {Q.RC(q, Wa.Wasm.write.bytes(xs, x, m), c) == Q.RC(q, m, c) : List<&2, Cr.Cir.Cell>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +r = List.length(&2, Word(8n), rest)
      +hq = N.le_rw_l(2n+Nat.add(r, Xn), 1n+Nat.add(r, 1n+Xn), W,
        Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(r, Xn), Nat.add(r, 1n+Xn), Equal.sym(Nat, Nat.add(r, 1n+Xn), 1n+Nat.add(r, Xn), N.add_succ_r(r, Xn))), hx)
      +ei = inc.eq(x, Xn, ex, W, hW, N.le_trans(2n+Xn, 2n+Nat.add(r, Xn), W, N.le_add_l(r, Xn), hx))
      +m1 = Wa.Wasm.write8(m, x, b)
      +hs2 = N.le_rw_r(N.D(4n, Nat.add(q, Cn)), Xn, U32.to_nat(x), Equal.sym(Nat, U32.to_nat(x), Xn, ex), hs)
      Equal.trans(List<&2, Cr.Cir.Cell>, Q.RC(q, Wa.Wasm.write.bytes(rest, U32.inc(x), m1), c), Q.RC(q, m1, c), Q.RC(q, m, c),
        rc.wb(rest, U32.inc(x), m1, q, c, Cn, ec, 1n+Xn, ei, P, W, hW, hP, N.le_succ(N.D(4n, Nat.add(q, Cn)), Xn, hs), hcq, hq),
        RC.w8(q, m, x, b, c, Cn, ec, P, W, hW, hP, hcq,
          {Inl{hs2} : Either<&2, &2, N.Le(N.D(4n, Nat.add(q, Cn)), U32.to_nat(x)), N.Le(1n+U32.to_nat(x), N.D(4n, Cn))>}))

# writing bytes below w preserves ZGe(m, w)
def zge.wb(xs: List<&2, Word(8n)>, +x: U32, +m: Wa.Wasm.Bytes, +w: U32, +Xn: Nat, +ex: {U32.to_nat(x) == Xn : Nat},
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, hz: {Q.ZGe(m, w) == True{} : Bool},
  +hxw: N.Le(Nat.add(List.length(&2, Word(8n), xs), Xn), U32.to_nat(w))) ->
  {Q.ZGe(Wa.Wasm.write.bytes(xs, x, m), w) == True{} : Bool}:
  match xs:
    case Nil{}:
      hz
    case Con{+b, +rest}:
      +q = List.length(&2, Word(8n), rest)
      +hq = N.le_rw_l(1n+Nat.add(q, Xn), Nat.add(q, 1n+Xn), U32.to_nat(w), Equal.sym(Nat, Nat.add(q, 1n+Xn), 1n+Nat.add(q, Xn), N.add_succ_r(q, Xn)), hxw)
      +hlt = N.le_trans(1n+Xn, 1n+Nat.add(q, Xn), U32.to_nat(w), N.le_add_l(q, Xn), hxw)
      +hltx = N.le_rw_l(1n+Xn, 1n+U32.to_nat(x), U32.to_nat(w), Equal.cong(Nat, Nat, z => 1n+z, Xn, U32.to_nat(x), Equal.sym(Nat, U32.to_nat(x), Xn, ex)), hlt)
      +ei = inc.eq(x, Xn, ex, W, hW, N.le_trans(2n+Xn, 1n+U32.to_nat(w), W, hlt, Z.u32.w(w, W, hW)))
      zge.wb(rest, U32.inc(x), Wa.Wasm.write8(m, x, b), w, 1n+Xn, ei, W, hW, Q.ZGe.write8(m, w, x, b, hz, Z.lt.to(x, w, hltx)), hq)

# The relation at the start
# -------------------------

def B0(+cells: List<&2, Cr.Cir.Cell>) -> Wa.Wasm.Bytes:
  Wa.Wasm.write.bytes(Cr.Cir.bytes(cells), 16, Wa.Wasm.Bytes.zero{})

def B2(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>) -> Wa.Wasm.Bytes:
  Wa.Wasm.write.bytes(i, Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), B0(cells))

def B3(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +fst: U32) -> Wa.Wasm.Bytes:
  Wa.Wasm.write32(Wa.Wasm.write32(B2(cells, i), 8, 0), 12, fst)

def sub.self(+x: Nat) -> {Nat.sub(x, x) == 0n : Nat}:
  match x:
    case 0n: {==}
    case 1n+p: sub.self(p)

def disj.h8.h12() -> Y.Disj4(8, 12):
  (((({==}, {==}), ({==}, {==})), (({==}, {==}), ({==}, {==}))),
   ((({==}, {==}), ({==}, {==})), (({==}, {==}), ({==}, {==}))))

def zt.start(b: Bool, +cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +fst: U32,
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +eA: {U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))) == N.D(4n, 1n+List.length(&2, Cr.Cir.Cell, cells)) : Nat},
  +hEF: N.Le(Nat.add(U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), List.length(&2, Word(8n), i)), N.D(4n, U32.to_nat(fst))),
  eb: {U32.is_lt(fst, 268435456) == b : Bool}) ->
  Q.ZT.lt(b, fst, B3(cells, i, fst)):
  match b:
    case False{}:
      Unit{}
    case True{}:
      +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
      +a = Cr.Cir.input.at(k)
      +A = U32.to_nat(a)
      +Kc = List.length(&2, Cr.Cir.Cell, cells)
      +L = List.length(&2, Word(8n), i)
      +w = Cr.Cir.at(fst)
      +hFP = N.le_trans(1n+U32.to_nat(fst), U32.to_nat(268435456), P, Z.lt.of(fst, 268435456, eb), P.le(P, W, hW, hP))
      +ew = Q.at.nat(fst, P, W, hW, hP, hFP)
      +hAw = N.le_rw_r(A, N.D(4n, U32.to_nat(fst)), U32.to_nat(w), Equal.sym(Nat, U32.to_nat(w), N.D(4n, U32.to_nat(fst)), ew),
        N.le_trans(A, Nat.add(A, L), N.D(4n, U32.to_nat(fst)), N.le_add_r(A, L), hEF))
      +h16w = N.le_trans(16n, A, U32.to_nat(w),
        N.le_rw_r(16n, 16n+N.D(4n, Kc), A, Equal.sym(Nat, A, 16n+N.D(4n, Kc), eA), N.le_add_r(16n, N.D(4n, Kc))), hAw)
      +hB0len = Equal.trans(Nat, Nat.add(List.length(&2, Word(8n), Cr.Cir.bytes(cells)), 16n), Nat.add(N.D(4n, Kc), 16n), A,
        Equal.cong(Nat, Nat, z => Nat.add(z, 16n), List.length(&2, Word(8n), Cr.Cir.bytes(cells)), N.D(4n, Kc),
          Equal.trans(Nat, List.length(&2, Word(8n), Cr.Cir.bytes(cells)), List.length(&2, Word(8n), bytes.cat(cells, Nil{})), N.D(4n, Kc),
            Equal.cong(List<&2, Word(8n)>, Nat, z => List.length(&2, Word(8n), z), Cr.Cir.bytes(cells), bytes.cat(cells, Nil{}), bytes.eq(cells)),
            bytes.cat.len(cells))),
        Equal.trans(Nat, Nat.add(N.D(4n, Kc), 16n), 16n+N.D(4n, Kc), A, Z.add.comm(N.D(4n, Kc), 16n), Equal.sym(Nat, A, 16n+N.D(4n, Kc), eA)))
      +hz0 = zge.wb(Cr.Cir.bytes(cells), 16, Wa.Wasm.Bytes.zero{}, w, 16n, {==}, W, hW, Q.ZGe.zero(w),
        N.le_rw_l(A, Nat.add(List.length(&2, Word(8n), Cr.Cir.bytes(cells)), 16n), U32.to_nat(w), Equal.sym(Nat, Nat.add(List.length(&2, Word(8n), Cr.Cir.bytes(cells)), 16n), A, hB0len), hAw))
      +hLAw = N.le_rw_l(Nat.add(A, L), Nat.add(L, A), U32.to_nat(w), Z.add.comm(A, L),
        N.le_rw_r(Nat.add(A, L), N.D(4n, U32.to_nat(fst)), U32.to_nat(w), Equal.sym(Nat, U32.to_nat(w), N.D(4n, U32.to_nat(fst)), ew), hEF))
      +hz2 = zge.wb(i, a, B0(cells), w, A, {==}, W, hW, hz0, hLAw)
      +hz3 = Q.ZGe.write32(B2(cells, i), w, 8, 0, hz2,
        Z.lt.to(8, w, N.le_trans(9n, 16n, U32.to_nat(w), Unit{}, h16w)),
        Z.lt.to(9, w, N.le_trans(10n, 16n, U32.to_nat(w), Unit{}, h16w)),
        Z.lt.to(10, w, N.le_trans(11n, 16n, U32.to_nat(w), Unit{}, h16w)),
        Z.lt.to(11, w, N.le_trans(12n, 16n, U32.to_nat(w), Unit{}, h16w)))
      Q.ZGe.write32(Wa.Wasm.write32(B2(cells, i), 8, 0), w, 12, fst, hz3,
        Z.lt.to(12, w, N.le_trans(13n, 16n, U32.to_nat(w), Unit{}, h16w)),
        Z.lt.to(13, w, N.le_trans(14n, 16n, U32.to_nat(w), Unit{}, h16w)),
        Z.lt.to(14, w, N.le_trans(15n, 16n, U32.to_nat(w), Unit{}, h16w)),
        Z.lt.to(15, w, h16w))

# the relation holds as the program starts, with free = 0, next = first = fst, after mem[8] = 0 and mem[12] = fst
def inv0(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +len: U32, +p2: U32, +lim: U32, +fst: U32,
  +P: Nat, +G: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +eK: {U32.to_nat(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) == List.length(&2, Cr.Cir.Cell, cells) : Nat},
  +hK: N.Le(2n+List.length(&2, Cr.Cir.Cell, cells), P),
  +eLn: {len == Cr.Wasm.encode.len(Word(8n), i) : U32},
  +hEP: N.Le(Nat.add(16n, Nat.add(U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), List.length(&2, Word(8n), i))), N.D(4n, P)),
  +hEB: N.Le(Nat.add(U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), List.length(&2, Word(8n), i)), Q.PB(p2)),
  +hEF: N.Le(Nat.add(U32.to_nat(Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells))), List.length(&2, Word(8n), i)), N.D(4n, U32.to_nat(fst))),
  +hFP: N.Le(U32.to_nat(fst), P), +hlm: N.Le(U32.to_nat(lim), G), +hpl: N.Le(U32.to_nat(p2), U32.to_nat(lim))) ->
  Q.Inv(P, G, Cr.Cir.input.at(Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), len, Cr.Cir.load(cells, 1, Cr.Cir.Cells.none{}), 0, fst, fst,
    Cr.Wasm.encode.len(Cr.Cir.Cell, cells), p2, lim, i, [], 0, B3(cells, i, fst)):
  +k = Cr.Wasm.encode.len(Cr.Cir.Cell, cells)
  +a = Cr.Cir.input.at(k)
  +A = U32.to_nat(a)
  +Kc = List.length(&2, Cr.Cir.Cell, cells)
  +L = List.length(&2, Word(8n), i)
  +cl = Cr.Cir.load(cells, 1, Cr.Cir.Cells.none{})
  +m2 = B2(cells, i)
  +m2a = Wa.Wasm.write32(m2, 8, 0)
  +m3 = B3(cells, i, fst)
  +hK1 = N.le_trans(1n+Kc, 2n+Kc, P, N.le_succ(1n+Kc, 1n+Kc, N.le_refl(1n+Kc)), hK)
  # A = 16 (K + 1)
  +ei = inc.eq(k, Kc, eK, W, hW, le.P.W(2n+Kc, P, W, hP, hK))
  +hK1i = N.le_rw_l(2n+Kc, 1n+U32.to_nat(U32.inc(k)), P, Equal.cong(Nat, Nat, z => 1n+z, 1n+Kc, U32.to_nat(U32.inc(k)), Equal.sym(Nat, U32.to_nat(U32.inc(k)), 1n+Kc, ei)), hK)
  +eA = Equal.trans(Nat, A, N.D(4n, U32.to_nat(U32.inc(k))), N.D(4n, 1n+Kc),
    Q.at.nat(U32.inc(k), P, W, hW, hP, hK1i), Equal.cong(Nat, Nat, z => N.D(4n, z), U32.to_nat(U32.inc(k)), 1n+Kc, ei))
  # the input's bytes do not wrap
  +hx = N.le_rw_l(1n+Nat.add(A, L), 1n+Nat.add(L, A), W, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(A, L), Nat.add(L, A), Z.add.comm(A, L)),
    N.le_rw_r(1n+Nat.add(A, L), N.D(4n, P), W, hP,
      N.le_trans(1n+Nat.add(A, L), Nat.add(16n, Nat.add(A, L)), N.D(4n, P), Z.le.add_r(1n, 16n, Nat.add(A, L), Unit{}), hEP)))
  +hx1 = {hx : N.Le(1n+Nat.add(L, A), W)}
  # 16 <= A and 16 <= W
  +h16A = N.le_rw_r(16n, 16n+N.D(4n, Kc), A, Equal.sym(Nat, A, 16n+N.D(4n, Kc), eA), N.le_add_r(16n, N.D(4n, Kc)))
  +h16W = N.le_trans(16n, A, W, h16A, N.le_trans(A, 1n+Nat.add(L, A), W, N.le_trans(A, Nat.add(L, A), 1n+Nat.add(L, A), N.le_add_l(L, A), N.le_succ(Nat.add(L, A), Nat.add(L, A), N.le_refl(Nat.add(L, A)))), hx1))
  +h12W = N.le_trans(12n, 16n, W, Unit{}, h16W)
  # the book's cells
  +hKP = N.le_rw_l(1n+Kc, Nat.add(Kc, 1n), P, Equal.trans(Nat, 1n+Kc, 1n+Nat.add(Kc, 0n), Nat.add(Kc, 1n),
    Equal.cong(Nat, Nat, z => 1n+z, Kc, Nat.add(Kc, 0n), Equal.sym(Nat, Nat.add(Kc, 0n), Kc, N.add_zero(Kc))),
    Equal.sym(Nat, Nat.add(Kc, 1n), 1n+Nat.add(Kc, 0n), N.add_succ_r(Kc, 0n))), hK1)
  +hK2 = N.le_rw_l(2n+Kc, 1n+Nat.add(Kc, 1n), P, Equal.cong(Nat, Nat, z => 1n+z, 1n+Kc, Nat.add(Kc, 1n),
    Equal.trans(Nat, 1n+Kc, 1n+Nat.add(Kc, 0n), Nat.add(Kc, 1n),
      Equal.cong(Nat, Nat, z => 1n+z, Kc, Nat.add(Kc, 0n), Equal.sym(Nat, Nat.add(Kc, 0n), Kc, N.add_zero(Kc))),
      Equal.sym(Nat, Nat.add(Kc, 1n), 1n+Nat.add(Kc, 0n), N.add_succ_r(Kc, 0n)))), hK)
  +hs = N.le_rw_r(N.D(4n, Nat.add(Kc, 1n)), N.D(4n, 1n+Kc), A, Equal.sym(Nat, A, N.D(4n, 1n+Kc), eA),
    N.le_rw_r(N.D(4n, Nat.add(Kc, 1n)), N.D(4n, Nat.add(Kc, 1n)), N.D(4n, 1n+Kc),
      Equal.cong(Nat, Nat, z => N.D(4n, z), Nat.add(Kc, 1n), 1n+Kc, Z.add.comm(Kc, 1n)), N.le_refl(N.D(4n, Nat.add(Kc, 1n)))))
  +eRC2a = Equal.trans(List<&2, Cr.Cir.Cell>, Q.RC(Kc, m2, 1), Q.RC(Kc, B0(cells), 1), Q.GC(Kc, cl, 1),
    rc.wb(i, a, B0(cells), Kc, 1, 1n, {==}, A, {==}, P, W, hW, hP, hs, hKP, hx1),
    Equal.trans(List<&2, Cr.Cir.Cell>, Q.RC(Kc, B0(cells), 1), Q.RC(Kc, WC(cells, 1, Wa.Wasm.Bytes.zero{}), 1), Q.GC(Kc, cl, 1),
      Equal.cong(Wa.Wasm.Bytes, List<&2, Cr.Cir.Cell>, z => Q.RC(Kc, z, 1), B0(cells), WC(cells, 1, Wa.Wasm.Bytes.zero{}),
        wb.cells(cells, 1, Wa.Wasm.Bytes.zero{}, 1n, {==}, P, W, hW, hP, hK2)),
      Equal.trans(List<&2, Cr.Cir.Cell>, Q.RC(Kc, WC(cells, 1, Wa.Wasm.Bytes.zero{}), 1), cells, Q.GC(Kc, cl, 1),
        rc.wc(cells, 1, Wa.Wasm.Bytes.zero{}, 1n, {==}, P, W, hW, hP, hKP),
        Equal.sym(List<&2, Cr.Cir.Cell>, Q.GC(Kc, cl, 1), cells, gc.load(cells, 1, Cr.Cir.Cells.none{}, 1n, {==}, P, W, hW, hP, hKP)))))
  +eRC = Equal.trans(List<&2, Cr.Cir.Cell>, Q.RC(Kc, m3, 1), Q.RC(Kc, m2a, 1), Q.GC(Kc, cl, 1),
    RC.w32.lo(Kc, m2a, 12, fst, 1, 1n, {==}, P, W, hW, hP, h16W, hKP, Unit{}),
    Equal.trans(List<&2, Cr.Cir.Cell>, Q.RC(Kc, m2a, 1), Q.RC(Kc, m2, 1), Q.GC(Kc, cl, 1),
      RC.w32.lo(Kc, m2, 8, 0, 1, 1n, {==}, P, W, hW, hP, h12W, hKP, Unit{}), eRC2a))
  +eRC2 = {(%Equal.sym(Nat, U32.to_nat(k), Kc, eK) : {Q.RC(_, m3, 1) == Q.GC(_, cl, 1) : List<&2, Cr.Cir.Cell>}; eRC) :
    {Q.RC(U32.to_nat(k), m3, 1) == Q.GC(U32.to_nat(k), cl, 1) : List<&2, Cr.Cir.Cell>}}
  # the input
  +eRB = Equal.trans(List<&2, Word(8n)>, Q.RB(L, m3, a), Q.RB(L, m2a, a), i,
    RB.w32.lo(L, m2a, 12, fst, a, A, {==}, W, hW, h16W, h16A, hx1),
    Equal.trans(List<&2, Word(8n)>, Q.RB(L, m2a, a), Q.RB(L, m2, a), i,
      RB.w32.lo(L, m2, 8, 0, a, A, {==}, W, hW, h12W, N.le_trans(12n, 16n, A, Unit{}, h16A), hx1),
      rb.wb(i, a, B0(cells), A, {==}, W, hW, hx1)))
  # mem[8] = 0 and mem[12] = fst
  +eFr = Equal.trans(U32, Y.V32(m3, 8), Y.V32(m2a, 8), 0, Y.V32.out32(m2a, 12, fst, 8, disj.h8.h12()), Y.V32.same(m2, 8, 0))
  +eNx = Y.V32.same(m2a, 12, fst)
  # zero tail
  +eZT = zt.start(U32.is_lt(fst, 268435456), cells, i, fst, P, W, hW, hP, eA, hEF, {==})
  # the machine's cells: none yet
  +FI = U32.to_nat(fst)
  +eM = {(%Equal.sym(Nat, Nat.sub(FI, FI), 0n, sub.self(FI)) : {Q.RC(_, m3, fst) == Q.GC(_, cl, fst) : List<&2, Cr.Cir.Cell>}; {==}) :
    {Q.RC(Nat.sub(FI, FI), m3, fst) == Q.GC(Nat.sub(FI, FI), cl, fst) : List<&2, Cr.Cir.Cell>}}
  +eCF = {(%Equal.sym(Nat, Nat.sub(FI, FI), 0n, sub.self(FI)) : Q.CF(_, FI, Q.PB(p2)); Unit{}) : Q.CF(Nat.sub(FI, FI), FI, Q.PB(p2))}
  +eA2 = Equal.trans(Nat, A, N.D(4n, 1n+Kc), N.D(4n, 1n+U32.to_nat(k)), eA,
    Equal.cong(Nat, Nat, z => N.D(4n, 1n+z), Kc, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), Kc, eK)))
  +hK3 = N.le_rw_l(2n+Kc, 2n+U32.to_nat(k), P, Equal.cong(Nat, Nat, z => 2n+z, Kc, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), Kc, eK)), hK)
  +bnd = {(((eA2, hK3), (hEP, hEB)), ((hEF, hFP), ((eCF, Unit{}), (hlm, hpl)))) :
    Q.Bounds(P, G, a, fst, fst, k, p2, lim, i, 0)}
  ((({==}, eLn), (eRC2, eRB)), ((N.le_refl(FI), eM), (({==}, (eFr, eNx)), (eZT, bnd))))
