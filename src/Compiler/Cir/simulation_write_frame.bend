# compiler: the frame of the model's memory writes
# ================================================
#
# A write of a byte or a word keeps every byte, word and cell of the memory
# that lies elsewhere, and so every view of simulation_relation.bend that does
# not hold it (RB.w32, RB.w8, RC.w32, RC.w8), plus mem[8], mem[12] and the
# zero tail ZT. inv.store, inv.write8, inv.write12 and inv.release maintain
# Q.Inv across all memory-writing Cir operations.

import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/impl.bend as Wa
import ./impl.bend as Cr
import ../need_big.bend as N
import ./instrs_round_trip.bend as I
import ./module_round_trip.bend as M
import ./simulation_steps.bend as S
import ./simulation_memory_bytes.bend as Y
import ./simulation_numbers.bend as Z
import ./simulation_relation.bend as Q

# The cells of Cir
# ----------------

def cz(+n: Nat, +w: Word(n)) -> {Cr.Cir.Cells.get.at(n, w, Cr.Cir.Cells.none{}) == Cr.Cir.Cell.zero() : Cr.Cir.Cell}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          {==}
        case WCon{True{}, t}:
          {==}

def cs.at(+n: Nat, +w: Word(n), +m: Cr.Cir.Cells, +c: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.get.at(n, w, Cr.Cir.Cells.set.at(n, w, m, c)) == c : Cr.Cir.Cell}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          match m:
            case Cr.Cir.Cells.node{+lo, +hi}:
              cs.at(p, t, lo, c)
            case Cr.Cir.Cells.none{}:
              cs.at(p, t, Cr.Cir.Cells.none{}, c)
            case Cr.Cir.Cells.one{+x}:
              cs.at(p, t, Cr.Cir.Cells.none{}, c)
        case WCon{True{}, +t}:
          match m:
            case Cr.Cir.Cells.node{+lo, +hi}:
              cs.at(p, t, hi, c)
            case Cr.Cir.Cells.none{}:
              cs.at(p, t, Cr.Cir.Cells.none{}, c)
            case Cr.Cir.Cells.one{+x}:
              cs.at(p, t, Cr.Cir.Cells.none{}, c)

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
            case Cr.Cir.Cells.node{+lo, +hi}:
              co.at(p, t, t2, lo, c, Y.ne.ff(Word.cmp(p, t2, t), ne))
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
            case Cr.Cir.Cells.node{+lo, +hi}:
              co.at(p, t, t2, hi, c, Y.ne.tt(Word.cmp(p, t2, t), ne))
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
            case Cr.Cir.Cells.node{+lo, +hi}:
              {==}
            case Cr.Cir.Cells.none{}:
              cz(p, t2)
            case Cr.Cir.Cells.one{+x}:
              cz(p, t2)
        case WCon{True{}, +t} WCon{False{}, +t2}:
          match m:
            case Cr.Cir.Cells.node{+lo, +hi}:
              {==}
            case Cr.Cir.Cells.none{}:
              cz(p, t2)
            case Cr.Cir.Cells.one{+x}:
              cz(p, t2)

def cells.same(+m: Cr.Cir.Cells, +i: U32, +c: Cr.Cir.Cell) -> {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, i, c), i) == c : Cr.Cir.Cell}:
  match i:
    case U32{+w}:
      cs.at(32n, w, m, c)

def cells.other(+m: Cr.Cir.Cells, +i: U32, +j: U32, +c: Cr.Cir.Cell, ne: {U32.is_eq(j, i) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, i, c), j) == Cr.Cir.Cells.get(m, j) : Cr.Cir.Cell}:
  match i j:
    case U32{+w} U32{+w2}:
      co.at(32n, w, w2, m, c, ne)

# Numbers that differ
# -------------------

def lt.ne(+x: Nat, +y: Nat, h: N.Le(1n+x, y), e: {x == y : Nat}) -> Empty:
  N.not_succ_le(y, N.le_rw_l(1n+x, 1n+y, y, Equal.cong(Nat, Nat, z => 1n+z, x, y, e), h))

def Ne(+x: Nat, +y: Nat) -> Data:
  Either<&2, &2, N.Le(1n+x, y), N.Le(1n+y, x)>

def ne.either(+x: Nat, +y: Nat, h: Ne(x, y), e: {x == y : Nat}) -> Empty:
  match h:
    case Inl{l}:
      lt.ne(x, y, l, e)
    case Inr{r}:
      lt.ne(y, x, r, Equal.sym(Nat, x, y, e))

def ne.nat(+x: U32, +y: U32, h: Ne(U32.to_nat(x), U32.to_nat(y))) -> {U32.is_eq(x, y) == False{} : Bool}:
  Y.U32.ne(x, y, e => ne.either(U32.to_nat(x), U32.to_nat(y), h, Equal.cong(U32, Nat, z => U32.to_nat(z), x, y, e)))

# Powers of two and 2^28 = 268435456
# ----------------------------------

def lit.p28.w() -> {268435456 == U32{N.bit(32n, 28n)} : U32}:
  {==}

def lit.p28() -> {U32.to_nat(268435456) == N.D(28n, 1n) : Nat}:
  %Equal.sym(U32, 268435456, U32{N.bit(32n, 28n)}, lit.p28.w()) : {U32.to_nat(_) == N.D(28n, 1n) : Nat}
  %Equal.sym(Nat, U32.to_nat(U32{N.bit(32n, 28n)}), Word.to_nat(32n, N.bit(32n, 28n)), N.u32_to_nat(N.bit(32n, 28n))) : {_ == N.D(28n, 1n) : Nat}
  N.bit_val(32n, 28n, Unit{})

def le.antisym(x: Nat, y: Nat, h1: N.Le(x, y), h2: N.Le(y, x)) -> {x == y : Nat}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({0n == 1n+q : Nat}, h2)
    case 1n+p 0n:
      Empty.absurd({1n+p == 0n : Nat}, h1)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, p, q, le.antisym(p, q, h1, h2))

def D.inj(+k: Nat, +x: Nat, +y: Nat, +e: {N.D(k, x) == N.D(k, y) : Nat}) -> {x == y : Nat}:
  le.antisym(x, y,
    Z.dle(k, x, y, N.le_rw_r(N.D(k, x), N.D(k, x), N.D(k, y), e, N.le_refl(N.D(k, x)))),
    Z.dle(k, y, x, N.le_rw_r(N.D(k, y), N.D(k, y), N.D(k, x), Equal.sym(Nat, N.D(k, x), N.D(k, y), e), N.le_refl(N.D(k, y)))))

def P.val(+P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}) -> {P == N.D(28n, 1n) : Nat}:
  D.inj(4n, P, N.D(28n, 1n),
    Equal.trans(Nat, N.D(4n, P), W, N.D(4n, N.D(28n, 1n)), hP,
      Equal.trans(Nat, W, N.D(32n, 1n), N.D(4n, N.D(28n, 1n)),
        Equal.sym(Nat, N.D(32n, 1n), W, Z.d32.w(W, hW)),
        Equal.sym(Nat, N.D(4n, N.D(28n, 1n)), N.D(32n, 1n), N.D_add(4n, 28n, 32n, 1n, {==})))))

def lit.P(+P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}) -> {U32.to_nat(268435456) == P : Nat}:
  Equal.trans(Nat, U32.to_nat(268435456), N.D(28n, 1n), P, lit.p28(), Equal.sym(Nat, P, N.D(28n, 1n), P.val(P, W, hW, hP)))

def le.d4(+x: Nat) -> N.Le(x, N.D(4n, x)):
  N.le_trans(x, Nat.double(x), N.D(4n, x), Q.le.double(x),
    N.le_trans(Nat.double(x), N.D(2n, x), N.D(4n, x), Q.le.double(Nat.double(x)),
      N.le_trans(N.D(2n, x), N.D(3n, x), N.D(4n, x), Q.le.double(N.D(2n, x)), Q.le.double(N.D(3n, x)))))

# Addresses
# ---------

def Out(+x: Nat, +a: Nat, +w: Nat) -> Data:
  Either<&2, &2, N.Le(1n+x, a), N.Le(Nat.add(w, a), x)>

def Sep(+b: Nat, +a: Nat) -> Data:
  Either<&2, &2, N.Le(4n+b, a), N.Le(4n+a, b)>

def lit.le(+a: Nat, +b: Nat, +X: Nat, +W: Nat, h: N.Le(a, b), r: N.Le(Nat.add(b, X), W)) -> N.Le(Nat.add(a, X), W):
  N.le_trans(Nat.add(a, X), Nat.add(b, X), W, Z.le.add_r(a, b, X, h), r)

def add.nat(+a: U32, +j: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  h: N.Le(1n+Nat.add(U32.to_nat(j), U32.to_nat(a)), W)) ->
  {U32.to_nat(U32.add(a, j)) == Nat.add(U32.to_nat(j), U32.to_nat(a)) : Nat}:
  +A = U32.to_nat(a)
  +J = U32.to_nat(j)
  +h2 = N.le_rw_l(1n+Nat.add(J, A), 1n+Nat.add(A, J), W,
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(J, A), Nat.add(A, J), Z.add.comm(J, A)), h)
  Equal.trans(Nat, U32.to_nat(U32.add(a, j)), Nat.add(A, J), Nat.add(J, A), Z.u32.add_ex(a, j, W, hW, h2), Z.add.comm(A, J))

def inc.add1(+c: U32) -> {U32.add(c, 1) == U32.inc(c) : U32}:
  Equal.trans(U32, U32.add(c, 1), U32.inc(U32.add(c, 0)), U32.inc(c), Z.add.inc(c, 0),
    Equal.cong(U32, U32, z => U32.inc(z), U32.add(c, 0), c, Y.U32.add_zero(c)))

def inc.nat(+c: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, h: N.Le(2n+U32.to_nat(c), W)) ->
  {U32.to_nat(U32.inc(c)) == 1n+U32.to_nat(c) : Nat}:
  +C = U32.to_nat(c)
  Equal.trans(Nat, U32.to_nat(U32.inc(c)), U32.to_nat(U32.add(c, 1)), 1n+C,
    Equal.cong(U32, Nat, z => U32.to_nat(z), U32.inc(c), U32.add(c, 1), Equal.sym(U32, U32.add(c, 1), U32.inc(c), inc.add1(c))),
    add.nat(c, 1, W, hW, h))

def out.ne.go(+X: Nat, +A: Nat, +J: Nat, +w: Nat, +T: Nat, e: {T == Nat.add(J, A) : Nat}, hj: N.Le(1n+J, w), o: Out(X, A, w)) -> Ne(X, T):
  match o:
    case Inl{l}:
      Inl{N.le_rw_r(1n+X, Nat.add(J, A), T, Equal.sym(Nat, T, Nat.add(J, A), e), N.le_trans(1n+X, A, Nat.add(J, A), l, N.le_add_l(J, A)))}
    case Inr{r}:
      Inr{N.le_rw_l(1n+Nat.add(J, A), 1n+T, X, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(J, A), T, Equal.sym(Nat, T, Nat.add(J, A), e)),
        N.le_trans(1n+Nat.add(J, A), Nat.add(w, A), X, Z.le.add_r(1n+J, w, A, hj), r))}

def out.ne(+x: U32, +a: U32, +j: U32, +w: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  hA: N.Le(1n+Nat.add(U32.to_nat(j), U32.to_nat(a)), W), hj: N.Le(1n+U32.to_nat(j), w),
  o: Out(U32.to_nat(x), U32.to_nat(a), w)) -> {U32.is_eq(x, U32.add(a, j)) == False{} : Bool}:
  ne.nat(x, U32.add(a, j), out.ne.go(U32.to_nat(x), U32.to_nat(a), U32.to_nat(j), w, U32.to_nat(U32.add(a, j)),
    add.nat(a, j, W, hW, hA), hj, o))

def out.ne0.go(+X: Nat, +A: Nat, +w: Nat, hw: N.Le(1n, w), o: Out(X, A, w)) -> Ne(X, A):
  match o:
    case Inl{l}:
      Inl{l}
    case Inr{r}:
      Inr{N.le_trans(1n+A, Nat.add(w, A), X, Z.le.add_r(1n, w, A, hw), r)}

def out.ne0(+x: U32, +a: U32, +w: Nat, hw: N.Le(1n, w), o: Out(U32.to_nat(x), U32.to_nat(a), w)) -> {U32.is_eq(x, a) == False{} : Bool}:
  ne.nat(x, a, out.ne0.go(U32.to_nat(x), U32.to_nat(a), w, hw, o))

def out4(+x: U32, +a: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hA: N.Le(4n+U32.to_nat(a), W),
  +o: Out(U32.to_nat(x), U32.to_nat(a), 4n)) -> Y.Out4(x, a):
  +A = U32.to_nat(a)
  +h3 = N.weaken(3n+A, W, hA)
  +h2 = N.weaken(2n+A, W, h3)
  ((out.ne0(x, a, 4n, Unit{}, o), out.ne(x, a, 1, 4n, W, hW, h2, Unit{}, o)),
   (out.ne(x, a, 2, 4n, W, hW, h3, Unit{}, o), out.ne(x, a, 3, 4n, W, hW, hA, Unit{}, o)))

def sep.out(+B: Nat, +A: Nat, +J: Nat, +T: Nat, e: {T == Nat.add(J, B) : Nat}, hj: N.Le(1n+J, 4n), s: Sep(B, A)) -> Out(T, A, 4n):
  match s:
    case Inl{l}:
      Inl{N.le_rw_l(1n+Nat.add(J, B), 1n+T, A, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(J, B), T, Equal.sym(Nat, T, Nat.add(J, B), e)),
        N.le_trans(1n+Nat.add(J, B), 4n+B, A, Z.le.add_r(1n+J, 4n, B, hj), l))}
    case Inr{r}:
      Inr{N.le_rw_r(4n+A, Nat.add(J, B), T, Equal.sym(Nat, T, Nat.add(J, B), e), N.le_trans(4n+A, B, Nat.add(J, B), r, N.le_add_l(J, B)))}

def sep.out0(+B: Nat, +A: Nat, s: Sep(B, A)) -> Out(B, A, 4n):
  match s:
    case Inl{l}:
      Inl{N.le_trans(1n+B, 4n+B, A, Z.le.add_r(1n, 4n, B, Unit{}), l)}
    case Inr{r}:
      Inr{r}

def disj4(+b: U32, +a: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hB: N.Le(4n+U32.to_nat(b), W), +hA: N.Le(4n+U32.to_nat(a), W),
  +s: Sep(U32.to_nat(b), U32.to_nat(a))) -> Y.Disj4(b, a):
  +B = U32.to_nat(b)
  +A = U32.to_nat(a)
  +h3 = N.weaken(3n+B, W, hB)
  +h2 = N.weaken(2n+B, W, h3)
  ((out4(b, a, W, hW, hA, sep.out0(B, A, s)),
    out4(U32.add(b, 1), a, W, hW, hA, sep.out(B, A, 1n, U32.to_nat(U32.add(b, 1)), add.nat(b, 1, W, hW, h2), Unit{}, s))),
   (out4(U32.add(b, 2), a, W, hW, hA, sep.out(B, A, 2n, U32.to_nat(U32.add(b, 2)), add.nat(b, 2, W, hW, h3), Unit{}, s)),
    out4(U32.add(b, 3), a, W, hW, hA, sep.out(B, A, 3n, U32.to_nat(U32.add(b, 3)), add.nat(b, 3, W, hW, hB), Unit{}, s))))

def in.ne.go(+X: Nat, +B: Nat, +J: Nat, +T: Nat, e: {T == Nat.add(J, B) : Nat}, hj: N.Le(1n+J, 4n), o: Out(X, B, 4n)) -> Ne(T, X):
  match o:
    case Inl{l}:
      Inr{N.le_rw_r(1n+X, Nat.add(J, B), T, Equal.sym(Nat, T, Nat.add(J, B), e), N.le_trans(1n+X, B, Nat.add(J, B), l, N.le_add_l(J, B)))}
    case Inr{r}:
      Inl{N.le_rw_l(1n+Nat.add(J, B), 1n+T, X, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(J, B), T, Equal.sym(Nat, T, Nat.add(J, B), e)),
        N.le_trans(1n+Nat.add(J, B), 4n+B, X, Z.le.add_r(1n+J, 4n, B, hj), r))}

def in.ne0.go(+X: Nat, +B: Nat, o: Out(X, B, 4n)) -> Ne(B, X):
  match o:
    case Inl{l}:
      Inr{l}
    case Inr{r}:
      Inl{N.le_trans(1n+B, 4n+B, X, Z.le.add_r(1n, 4n, B, Unit{}), r)}

def in4(+b: U32, +x: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hB: N.Le(4n+U32.to_nat(b), W),
  +o: Out(U32.to_nat(x), U32.to_nat(b), 4n)) -> Y.In4(b, x):
  +B = U32.to_nat(b)
  +X = U32.to_nat(x)
  +h3 = N.weaken(3n+B, W, hB)
  +h2 = N.weaken(2n+B, W, h3)
  ((ne.nat(b, x, in.ne0.go(X, B, o)),
    ne.nat(U32.add(b, 1), x, in.ne.go(X, B, 1n, U32.to_nat(U32.add(b, 1)), add.nat(b, 1, W, hW, h2), Unit{}, o))),
   (ne.nat(U32.add(b, 2), x, in.ne.go(X, B, 2n, U32.to_nat(U32.add(b, 2)), add.nat(b, 2, W, hW, h3), Unit{}, o)),
    ne.nat(U32.add(b, 3), x, in.ne.go(X, B, 3n, U32.to_nat(U32.add(b, 3)), add.nat(b, 3, W, hW, hB), Unit{}, o))))

# Cells in the memory (16-byte cells, 4 fields)
# ---------------------------------------------

# 16 × c, the first byte of the cell c, for c < P = 2^28
def at.nat(+c: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  hc: N.Le(1n+U32.to_nat(c), P)) -> {U32.to_nat(Cr.Cir.at(c)) == N.D(4n, U32.to_nat(c)) : Nat}:
  Q.at.nat(c, P, W, hW, hP, hc)

# a cell below P ends at or below W = 16 * P
def cell.room(+C: Nat, +P: Nat, +W: Nat, +hP: {N.D(4n, P) == W : Nat}, h: N.Le(1n+C, P)) -> N.Le(16n+N.D(4n, C), W):
  N.le_rw_r(16n+N.D(4n, C), N.D(4n, P), W, hP, M.D_mono(4n, 1n+C, P, h))

def O(j: Nat) -> Nat:
  U32.to_nat(U32.shln(U32.from_nat(j), 2n))

# the first byte of field j of the cell c: O(j) + 16c
def fld.nat(+c: U32, +j: Nat, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hc: N.Le(1n+U32.to_nat(c), P), hj: N.Le(4n+O(j), 16n)) ->
  {U32.to_nat(Q.at.f(c, j)) == Nat.add(O(j), N.D(4n, U32.to_nat(c))) : Nat}:
  +X = N.D(4n, U32.to_nat(c))
  +ea = at.nat(c, P, W, hW, hP, hc)
  +room = cell.room(U32.to_nat(c), P, W, hP, hc)
  +h1 = lit.le(1n+O(j), 16n, X, W, N.le_trans(1n+O(j), 4n+O(j), 16n, Z.le.add_r(1n, 4n, O(j), Unit{}), hj), room)
  +h2 = N.le_rw_l(1n+Nat.add(O(j), X), 1n+Nat.add(O(j), U32.to_nat(Cr.Cir.at(c))), W,
    Equal.cong(Nat, Nat, z => 1n+Nat.add(O(j), z), X, U32.to_nat(Cr.Cir.at(c)), Equal.sym(Nat, U32.to_nat(Cr.Cir.at(c)), X, ea)), h1)
  Equal.trans(Nat, U32.to_nat(Q.at.f(c, j)), Nat.add(O(j), U32.to_nat(Cr.Cir.at(c))), Nat.add(O(j), X),
    add.nat(Cr.Cir.at(c), U32.shln(U32.from_nat(j), 2n), W, hW, h2),
    Equal.cong(Nat, Nat, z => Nat.add(O(j), z), U32.to_nat(Cr.Cir.at(c)), X, ea))

# field j of a cell, and its 4 bytes, end by W
def fld.room(+c: U32, +j: Nat, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hc: N.Le(1n+U32.to_nat(c), P), +hj: N.Le(4n+O(j), 16n)) ->
  N.Le(4n+U32.to_nat(Q.at.f(c, j)), W):
  +X = N.D(4n, U32.to_nat(c))
  +e = fld.nat(c, j, P, W, hW, hP, hc, hj)
  N.le_rw_l(4n+Nat.add(O(j), X), 4n+U32.to_nat(Q.at.f(c, j)), W,
    Equal.cong(Nat, Nat, z => 4n+z, Nat.add(O(j), X), U32.to_nat(Q.at.f(c, j)), Equal.sym(Nat, U32.to_nat(Q.at.f(c, j)), Nat.add(O(j), X), e)),
    lit.le(4n+O(j), 16n, X, W, hj, cell.room(U32.to_nat(c), P, W, hP, hc)))

def fsep(+X: Nat, +Oj: Nat, +T: Nat, e: {T == Nat.add(Oj, X) : Nat}, hO: N.Le(4n+Oj, 16n), +A: Nat,
  s: Either<&2, &2, N.Le(16n+X, A), N.Le(4n+A, X)>) -> Sep(T, A):
  match s:
    case Inl{l}:
      Inl{N.le_rw_l(4n+Nat.add(Oj, X), 4n+T, A, Equal.cong(Nat, Nat, z => 4n+z, Nat.add(Oj, X), T, Equal.sym(Nat, T, Nat.add(Oj, X), e)),
        N.le_trans(4n+Nat.add(Oj, X), 16n+X, A, Z.le.add_r(4n+Oj, 16n, X, hO), l))}
    case Inr{r}:
      Inr{N.le_rw_r(4n+A, Nat.add(Oj, X), T, Equal.sym(Nat, T, Nat.add(Oj, X), e), N.le_trans(4n+A, X, Nat.add(Oj, X), r, N.le_add_l(Oj, X)))}

def fout(+X: Nat, +Oj: Nat, +T: Nat, e: {T == Nat.add(Oj, X) : Nat}, hO: N.Le(4n+Oj, 16n), +A: Nat,
  s: Either<&2, &2, N.Le(16n+X, A), N.Le(1n+A, X)>) -> Out(A, T, 4n):
  match s:
    case Inl{l}:
      Inr{N.le_rw_l(4n+Nat.add(Oj, X), Nat.add(4n, T), A, Equal.cong(Nat, Nat, z => 4n+z, Nat.add(Oj, X), T, Equal.sym(Nat, T, Nat.add(Oj, X), e)),
        N.le_trans(4n+Nat.add(Oj, X), 16n+X, A, Z.le.add_r(4n+Oj, 16n, X, hO), l))}
    case Inr{r}:
      Inl{N.le_rw_r(1n+A, Nat.add(Oj, X), T, Equal.sym(Nat, T, Nat.add(Oj, X), e), N.le_trans(1n+A, X, Nat.add(Oj, X), r, N.le_add_l(Oj, X)))}

def fpair(+X: Nat, +Oj: Nat, +Ok: Nat, +Tj: Nat, +Tk: Nat, ej: {Tj == Nat.add(Oj, X) : Nat}, ek: {Tk == Nat.add(Ok, X) : Nat},
  d: Sep(Oj, Ok)) -> Sep(Tj, Tk):
  match d:
    case Inl{l}:
      Inl{N.le_rw_r(4n+Tj, Nat.add(Ok, X), Tk, Equal.sym(Nat, Tk, Nat.add(Ok, X), ek),
        N.le_rw_l(4n+Nat.add(Oj, X), 4n+Tj, Nat.add(Ok, X), Equal.cong(Nat, Nat, z => 4n+z, Nat.add(Oj, X), Tj, Equal.sym(Nat, Tj, Nat.add(Oj, X), ej)),
          Z.le.add_r(4n+Oj, Ok, X, l)))}
    case Inr{r}:
      Inr{N.le_rw_r(4n+Tk, Nat.add(Oj, X), Tj, Equal.sym(Nat, Tj, Nat.add(Oj, X), ej),
        N.le_rw_l(4n+Nat.add(Ok, X), 4n+Tk, Nat.add(Oj, X), Equal.cong(Nat, Nat, z => 4n+z, Nat.add(Ok, X), Tk, Equal.sym(Nat, Tk, Nat.add(Ok, X), ek)),
          Z.le.add_r(4n+Ok, Oj, X, r)))}

def cell.cong4(-x0: U32, -x1: U32, -x2: U32, -x3: U32, -y0: U32, -y1: U32, -y2: U32, -y3: U32,
  e0: {x0 == y0 : U32}, e1: {x1 == y1 : U32}, e2: {x2 == y2 : U32}, e3: {x3 == y3 : U32}) ->
  {Cr.Cir.Cell{x0, x1, x2, x3} == Cr.Cir.Cell{y0, y1, y2, y3} : Cr.Cir.Cell}:
  %e0 : {Cr.Cir.Cell{x0, x1, x2, x3} == Cr.Cir.Cell{_, y1, y2, y3} : Cr.Cir.Cell}
  %e1 : {Cr.Cir.Cell{x0, x1, x2, x3} == Cr.Cir.Cell{x0, _, y2, y3} : Cr.Cir.Cell}
  %e2 : {Cr.Cir.Cell{x0, x1, x2, x3} == Cr.Cir.Cell{x0, x1, _, y3} : Cr.Cir.Cell}
  %e3 : {Cr.Cir.Cell{x0, x1, x2, x3} == Cr.Cir.Cell{x0, x1, x2, _} : Cr.Cir.Cell}
  {==}

def fld.w32(+m: Wa.Wasm.Bytes, +a: U32, +v: U32, +c: U32, +j: Nat, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hP: {N.D(4n, P) == W : Nat}, +hc: N.Le(1n+U32.to_nat(c), P), +hA: N.Le(4n+U32.to_nat(a), W), +hj: N.Le(4n+O(j), 16n),
  s: Either<&2, &2, N.Le(16n+N.D(4n, U32.to_nat(c)), U32.to_nat(a)), N.Le(4n+U32.to_nat(a), N.D(4n, U32.to_nat(c)))>) ->
  {Y.V32(Wa.Wasm.write32(m, a, v), Q.at.f(c, j)) == Y.V32(m, Q.at.f(c, j)) : U32}:
  +f = Q.at.f(c, j)
  Y.V32.out32(m, a, v, f, disj4(f, a, W, hW, fld.room(c, j, P, W, hW, hP, hc, hj), hA,
    fsep(N.D(4n, U32.to_nat(c)), O(j), U32.to_nat(f), fld.nat(c, j, P, W, hW, hP, hc, hj), hj, U32.to_nat(a), s)))

def rcell.w32(+m: Wa.Wasm.Bytes, +a: U32, +v: U32, +c: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hP: {N.D(4n, P) == W : Nat}, +hc: N.Le(1n+U32.to_nat(c), P), +hA: N.Le(4n+U32.to_nat(a), W),
  +s: Either<&2, &2, N.Le(16n+N.D(4n, U32.to_nat(c)), U32.to_nat(a)), N.Le(4n+U32.to_nat(a), N.D(4n, U32.to_nat(c)))>) ->
  {Q.RCell(Wa.Wasm.write32(m, a, v), c) == Q.RCell(m, c) : Cr.Cir.Cell}:
  +m2 = Wa.Wasm.write32(m, a, v)
  cell.cong4(Y.V32(m2, Q.at.f(c, 0n)), Y.V32(m2, Q.at.f(c, 1n)), Y.V32(m2, Q.at.f(c, 2n)), Y.V32(m2, Q.at.f(c, 3n)),
    Y.V32(m, Q.at.f(c, 0n)), Y.V32(m, Q.at.f(c, 1n)), Y.V32(m, Q.at.f(c, 2n)), Y.V32(m, Q.at.f(c, 3n)),
    fld.w32(m, a, v, c, 0n, P, W, hW, hP, hc, hA, Unit{}, s), fld.w32(m, a, v, c, 1n, P, W, hW, hP, hc, hA, Unit{}, s),
    fld.w32(m, a, v, c, 2n, P, W, hW, hP, hc, hA, Unit{}, s), fld.w32(m, a, v, c, 3n, P, W, hW, hP, hc, hA, Unit{}, s))

def fld.w8(+m: Wa.Wasm.Bytes, +x: U32, +y: Word(8n), +c: U32, +j: Nat, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hP: {N.D(4n, P) == W : Nat}, +hc: N.Le(1n+U32.to_nat(c), P), +hj: N.Le(4n+O(j), 16n),
  s: Either<&2, &2, N.Le(16n+N.D(4n, U32.to_nat(c)), U32.to_nat(x)), N.Le(1n+U32.to_nat(x), N.D(4n, U32.to_nat(c)))>) ->
  {Y.V32(Wa.Wasm.write8(m, x, y), Q.at.f(c, j)) == Y.V32(m, Q.at.f(c, j)) : U32}:
  +f = Q.at.f(c, j)
  Y.V32.out8(m, x, y, f, in4(f, x, W, hW, fld.room(c, j, P, W, hW, hP, hc, hj),
    fout(N.D(4n, U32.to_nat(c)), O(j), U32.to_nat(f), fld.nat(c, j, P, W, hW, hP, hc, hj), hj, U32.to_nat(x), s)))

def rcell.w8(+m: Wa.Wasm.Bytes, +x: U32, +y: Word(8n), +c: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hP: {N.D(4n, P) == W : Nat}, +hc: N.Le(1n+U32.to_nat(c), P),
  +s: Either<&2, &2, N.Le(16n+N.D(4n, U32.to_nat(c)), U32.to_nat(x)), N.Le(1n+U32.to_nat(x), N.D(4n, U32.to_nat(c)))>) ->
  {Q.RCell(Wa.Wasm.write8(m, x, y), c) == Q.RCell(m, c) : Cr.Cir.Cell}:
  +m2 = Wa.Wasm.write8(m, x, y)
  cell.cong4(Y.V32(m2, Q.at.f(c, 0n)), Y.V32(m2, Q.at.f(c, 1n)), Y.V32(m2, Q.at.f(c, 2n)), Y.V32(m2, Q.at.f(c, 3n)),
    Y.V32(m, Q.at.f(c, 0n)), Y.V32(m, Q.at.f(c, 1n)), Y.V32(m, Q.at.f(c, 2n)), Y.V32(m, Q.at.f(c, 3n)),
    fld.w8(m, x, y, c, 0n, P, W, hW, hP, hc, Unit{}, s), fld.w8(m, x, y, c, 1n, P, W, hW, hP, hc, Unit{}, s),
    fld.w8(m, x, y, c, 2n, P, W, hW, hP, hc, Unit{}, s), fld.w8(m, x, y, c, 3n, P, W, hW, hP, hc, Unit{}, s))

def fld.other(+m: Wa.Wasm.Bytes, +i: U32, +j: Nat, +k: Nat, +x: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hP: {N.D(4n, P) == W : Nat}, +hc: N.Le(1n+U32.to_nat(i), P), +hj: N.Le(4n+O(j), 16n), +hk: N.Le(4n+O(k), 16n),
  d: Sep(O(j), O(k))) ->
  {Y.V32(Wa.Wasm.write32(m, Q.at.f(i, k), x), Q.at.f(i, j)) == Y.V32(m, Q.at.f(i, j)) : U32}:
  +fj = Q.at.f(i, j)
  +fk = Q.at.f(i, k)
  Y.V32.out32(m, fk, x, fj, disj4(fj, fk, W, hW, fld.room(i, j, P, W, hW, hP, hc, hj), fld.room(i, k, P, W, hW, hP, hc, hk),
    fpair(N.D(4n, U32.to_nat(i)), O(j), O(k), U32.to_nat(fj), U32.to_nat(fk),
      fld.nat(i, j, P, W, hW, hP, hc, hj), fld.nat(i, k, P, W, hW, hP, hc, hk), d)))

def rcell.set(+m: Wa.Wasm.Bytes, +i: U32, k: Nat, +x: U32, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hP: {N.D(4n, P) == W : Nat}, +hc: N.Le(1n+U32.to_nat(i), P), hk: {Nat.is_le(k, 3n) == True{} : Bool}) ->
  {Q.RCell(Wa.Wasm.write32(m, Q.at.f(i, k), x), i) == Cr.Cir.Cell.set(k, Q.RCell(m, i), x) : Cr.Cir.Cell}:
  match k:
    case 0n:
      +m2 = Wa.Wasm.write32(m, Q.at.f(i, 0n), x)
      cell.cong4(Y.V32(m2, Q.at.f(i, 0n)), Y.V32(m2, Q.at.f(i, 1n)), Y.V32(m2, Q.at.f(i, 2n)), Y.V32(m2, Q.at.f(i, 3n)),
        x, Y.V32(m, Q.at.f(i, 1n)), Y.V32(m, Q.at.f(i, 2n)), Y.V32(m, Q.at.f(i, 3n)),
        Y.V32.same(m, Q.at.f(i, 0n), x), fld.other(m, i, 1n, 0n, x, P, W, hW, hP, hc, Unit{}, Unit{}, Inr{Unit{}}),
        fld.other(m, i, 2n, 0n, x, P, W, hW, hP, hc, Unit{}, Unit{}, Inr{Unit{}}),
        fld.other(m, i, 3n, 0n, x, P, W, hW, hP, hc, Unit{}, Unit{}, Inr{Unit{}}))
    case 1n:
      +m2 = Wa.Wasm.write32(m, Q.at.f(i, 1n), x)
      cell.cong4(Y.V32(m2, Q.at.f(i, 0n)), Y.V32(m2, Q.at.f(i, 1n)), Y.V32(m2, Q.at.f(i, 2n)), Y.V32(m2, Q.at.f(i, 3n)),
        Y.V32(m, Q.at.f(i, 0n)), x, Y.V32(m, Q.at.f(i, 2n)), Y.V32(m, Q.at.f(i, 3n)),
        fld.other(m, i, 0n, 1n, x, P, W, hW, hP, hc, Unit{}, Unit{}, Inl{Unit{}}), Y.V32.same(m, Q.at.f(i, 1n), x),
        fld.other(m, i, 2n, 1n, x, P, W, hW, hP, hc, Unit{}, Unit{}, Inr{Unit{}}),
        fld.other(m, i, 3n, 1n, x, P, W, hW, hP, hc, Unit{}, Unit{}, Inr{Unit{}}))
    case 2n:
      +m2 = Wa.Wasm.write32(m, Q.at.f(i, 2n), x)
      cell.cong4(Y.V32(m2, Q.at.f(i, 0n)), Y.V32(m2, Q.at.f(i, 1n)), Y.V32(m2, Q.at.f(i, 2n)), Y.V32(m2, Q.at.f(i, 3n)),
        Y.V32(m, Q.at.f(i, 0n)), Y.V32(m, Q.at.f(i, 1n)), x, Y.V32(m, Q.at.f(i, 3n)),
        fld.other(m, i, 0n, 2n, x, P, W, hW, hP, hc, Unit{}, Unit{}, Inl{Unit{}}),
        fld.other(m, i, 1n, 2n, x, P, W, hW, hP, hc, Unit{}, Unit{}, Inl{Unit{}}),
        Y.V32.same(m, Q.at.f(i, 2n), x), fld.other(m, i, 3n, 2n, x, P, W, hW, hP, hc, Unit{}, Unit{}, Inr{Unit{}}))
    case 3n:
      +m2 = Wa.Wasm.write32(m, Q.at.f(i, 3n), x)
      cell.cong4(Y.V32(m2, Q.at.f(i, 0n)), Y.V32(m2, Q.at.f(i, 1n)), Y.V32(m2, Q.at.f(i, 2n)), Y.V32(m2, Q.at.f(i, 3n)),
        Y.V32(m, Q.at.f(i, 0n)), Y.V32(m, Q.at.f(i, 1n)), Y.V32(m, Q.at.f(i, 2n)), x,
        fld.other(m, i, 0n, 3n, x, P, W, hW, hP, hc, Unit{}, Unit{}, Inl{Unit{}}),
        fld.other(m, i, 1n, 3n, x, P, W, hW, hP, hc, Unit{}, Unit{}, Inl{Unit{}}),
        fld.other(m, i, 2n, 3n, x, P, W, hW, hP, hc, Unit{}, Unit{}, Inl{Unit{}}), Y.V32.same(m, Q.at.f(i, 3n), x))
    case 4n+k4:
      Empty.absurd({Q.RCell(Wa.Wasm.write32(m, Q.at.f(i, 4n+k4), x), i) == Cr.Cir.Cell.set(4n+k4, Q.RCell(m, i), x) : Cr.Cir.Cell}, N.false_ne_true(hk))

# Views
# -----

def cons.cong(-A: Data, -h1: A, -h2: A, -t1: List<&2, A>, -t2: List<&2, A>, eh: {h1 == h2 : A}, et: {t1 == t2 : List<&2, A>}) ->
  {Con{h1, t1} == Con{h2, t2} : List<&2, A>}:
  %eh : {Con{h1, t1} == Con{_, t2} : List<&2, A>}
  %et : {Con{h1, t1} == Con{h1, _} : List<&2, A>}
  {==}

def rb.out(+q: Nat, +X: Nat, +Xn: Nat, ex: {X == Xn : Nat}, +A: Nat, +w: Nat,
  s: Either<&2, &2, N.Le(1n+Nat.add(q, Xn), A), N.Le(Nat.add(w, A), Xn)>) -> Out(X, A, w):
  match s:
    case Inl{l}:
      Inl{N.le_rw_l(1n+Xn, 1n+X, A, Equal.cong(Nat, Nat, z => 1n+z, Xn, X, Equal.sym(Nat, X, Xn, ex)),
        N.le_trans(1n+Xn, 1n+Nat.add(q, Xn), A, N.le_add_l(q, Xn), l))}
    case Inr{r}:
      Inr{N.le_rw_r(Nat.add(w, A), Xn, X, Equal.sym(Nat, X, Xn, ex), r)}

def rb.next(+p: Nat, +Xn: Nat, +A: Nat, +w: Nat,
  s: Either<&2, &2, N.Le(1n+Nat.add(p, Xn), A), N.Le(Nat.add(w, A), Xn)>) ->
  Either<&2, &2, N.Le(Nat.add(p, 1n+Xn), A), N.Le(Nat.add(w, A), 1n+Xn)>:
  match s:
    case Inl{l}:
      Inl{N.le_rw_l(1n+Nat.add(p, Xn), Nat.add(p, 1n+Xn), A, Equal.sym(Nat, Nat.add(p, 1n+Xn), 1n+Nat.add(p, Xn), N.add_succ_r(p, Xn)), l)}
    case Inr{r}:
      Inr{N.le_succ(Nat.add(w, A), Xn, r)}

def inc.eq(+x: U32, +Xn: Nat, +ex: {U32.to_nat(x) == Xn : Nat}, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, h: N.Le(2n+Xn, W)) ->
  {U32.to_nat(U32.inc(x)) == 1n+Xn : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.inc(x)), 1n+U32.to_nat(x), 1n+Xn,
    inc.nat(x, W, hW, N.le_rw_l(2n+Xn, 2n+U32.to_nat(x), W, Equal.cong(Nat, Nat, z => 2n+z, Xn, U32.to_nat(x), Equal.sym(Nat, U32.to_nat(x), Xn, ex)), h)),
    Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(x), Xn, ex))

def RB.w32(q: Nat, +m: Wa.Wasm.Bytes, +a: U32, +v: U32, +x: U32, +Xn: Nat, +ex: {U32.to_nat(x) == Xn : Nat},
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hA: N.Le(4n+U32.to_nat(a), W), +hx: N.Le(Nat.add(q, Xn), W),
  +s: Either<&2, &2, N.Le(Nat.add(q, Xn), U32.to_nat(a)), N.Le(4n+U32.to_nat(a), Xn)>) ->
  {Q.RB(q, Wa.Wasm.write32(m, a, v), x) == Q.RB(q, m, x) : List<&2, Word(8n)>}:
  match q:
    case 0n:
      {==}
    case 1n+(+p):
      match p:
        case 0n:
          +m2 = Wa.Wasm.write32(m, a, v)
          +A = U32.to_nat(a)
          +hd = Y.R8.out32(m, a, v, x, out4(x, a, W, hW, hA, rb.out(0n, U32.to_nat(x), Xn, ex, A, 4n, s)))
          cons.cong(Word(8n), Y.R8(m2, x), Y.R8(m, x), Q.RB(0n, m2, U32.inc(x)), Q.RB(0n, m, U32.inc(x)), hd, {==})
        case 1n+(+r):
          +m2 = Wa.Wasm.write32(m, a, v)
          +A = U32.to_nat(a)
          +hd = Y.R8.out32(m, a, v, x, out4(x, a, W, hW, hA, rb.out(1n+r, U32.to_nat(x), Xn, ex, A, 4n, s)))
          +h2 = N.le_trans(2n+Xn, 2n+Nat.add(r, Xn), W, N.le_add_l(r, Xn), hx)
          +ex2 = inc.eq(x, Xn, ex, W, hW, h2)
          +hx2 = N.le_rw_l(2n+Nat.add(r, Xn), 1n+Nat.add(r, 1n+Xn), W,
            Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(r, Xn), Nat.add(r, 1n+Xn), Equal.sym(Nat, Nat.add(r, 1n+Xn), 1n+Nat.add(r, Xn), N.add_succ_r(r, Xn))), hx)
          cons.cong(Word(8n), Y.R8(m2, x), Y.R8(m, x), Q.RB(1n+r, m2, U32.inc(x)), Q.RB(1n+r, m, U32.inc(x)), hd,
            RB.w32(1n+r, m, a, v, U32.inc(x), 1n+Xn, ex2, W, hW, hA, hx2, rb.next(1n+r, Xn, A, 4n, s)))

def RB.w8(q: Nat, +m: Wa.Wasm.Bytes, +a: U32, +b: Word(8n), +x: U32, +Xn: Nat, +ex: {U32.to_nat(x) == Xn : Nat},
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hx: N.Le(Nat.add(q, Xn), W),
  +s: Either<&2, &2, N.Le(Nat.add(q, Xn), U32.to_nat(a)), N.Le(1n+U32.to_nat(a), Xn)>) ->
  {Q.RB(q, Wa.Wasm.write8(m, a, b), x) == Q.RB(q, m, x) : List<&2, Word(8n)>}:
  match q:
    case 0n:
      {==}
    case 1n+(+p):
      match p:
        case 0n:
          +m2 = Wa.Wasm.write8(m, a, b)
          +A = U32.to_nat(a)
          +hd = Y.R8.other(m, a, x, b, out.ne0(x, a, 1n, Unit{}, rb.out(0n, U32.to_nat(x), Xn, ex, A, 1n, s)))
          cons.cong(Word(8n), Y.R8(m2, x), Y.R8(m, x), Q.RB(0n, m2, U32.inc(x)), Q.RB(0n, m, U32.inc(x)), hd, {==})
        case 1n+(+r):
          +m2 = Wa.Wasm.write8(m, a, b)
          +A = U32.to_nat(a)
          +hd = Y.R8.other(m, a, x, b, out.ne0(x, a, 1n, Unit{}, rb.out(1n+r, U32.to_nat(x), Xn, ex, A, 1n, s)))
          +h2 = N.le_trans(2n+Xn, 2n+Nat.add(r, Xn), W, N.le_add_l(r, Xn), hx)
          +ex2 = inc.eq(x, Xn, ex, W, hW, h2)
          +hx2 = N.le_rw_l(2n+Nat.add(r, Xn), 1n+Nat.add(r, 1n+Xn), W,
            Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(r, Xn), Nat.add(r, 1n+Xn), Equal.sym(Nat, Nat.add(r, 1n+Xn), 1n+Nat.add(r, Xn), N.add_succ_r(r, Xn))), hx)
          cons.cong(Word(8n), Y.R8(m2, x), Y.R8(m, x), Q.RB(1n+r, m2, U32.inc(x)), Q.RB(1n+r, m, U32.inc(x)), hd,
            RB.w8(1n+r, m, a, b, U32.inc(x), 1n+Xn, ex2, W, hW, hx2, rb.next(1n+r, Xn, A, 1n, s)))

def rc.out(+p: Nat, +X: Nat, +Cn: Nat, ex: {X == Cn : Nat}, +A: Nat, +w: Nat,
  s: Either<&2, &2, N.Le(N.D(4n, 1n+Nat.add(p, Cn)), A), N.Le(Nat.add(w, A), N.D(4n, Cn))>) ->
  Either<&2, &2, N.Le(16n+N.D(4n, X), A), N.Le(Nat.add(w, A), N.D(4n, X))>:
  match s:
    case Inl{l}:
      Inl{N.le_rw_l(16n+N.D(4n, Cn), 16n+N.D(4n, X), A, Equal.cong(Nat, Nat, z => 16n+N.D(4n, z), Cn, X, Equal.sym(Nat, X, Cn, ex)),
        N.le_trans(16n+N.D(4n, Cn), 16n+N.D(4n, Nat.add(p, Cn)), A,
          N.add_mono(16n, 16n, N.D(4n, Cn), N.D(4n, Nat.add(p, Cn)), N.le_refl(16n), M.D_mono(4n, Cn, Nat.add(p, Cn), N.le_add_l(p, Cn))), l))}
    case Inr{r}:
      Inr{N.le_rw_r(Nat.add(w, A), N.D(4n, Cn), N.D(4n, X), Equal.cong(Nat, Nat, z => N.D(4n, z), Cn, X, Equal.sym(Nat, X, Cn, ex)), r)}

def rc.next(+p: Nat, +Cn: Nat, +A: Nat, +w: Nat,
  s: Either<&2, &2, N.Le(N.D(4n, 1n+Nat.add(p, Cn)), A), N.Le(Nat.add(w, A), N.D(4n, Cn))>) ->
  Either<&2, &2, N.Le(N.D(4n, Nat.add(p, 1n+Cn)), A), N.Le(Nat.add(w, A), N.D(4n, 1n+Cn))>:
  match s:
    case Inl{l}:
      Inl{N.le_rw_l(N.D(4n, 1n+Nat.add(p, Cn)), N.D(4n, Nat.add(p, 1n+Cn)), A,
        Equal.cong(Nat, Nat, z => N.D(4n, z), 1n+Nat.add(p, Cn), Nat.add(p, 1n+Cn), Equal.sym(Nat, Nat.add(p, 1n+Cn), 1n+Nat.add(p, Cn), N.add_succ_r(p, Cn))), l)}
    case Inr{r}:
      Inr{N.le_trans(Nat.add(w, A), N.D(4n, Cn), 16n+N.D(4n, Cn), r, N.le_add_l(16n, N.D(4n, Cn)))}

def rc.inc(+c: U32, +Cn: Nat, +ec: {U32.to_nat(c) == Cn : Nat}, +p: Nat, +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hP: {N.D(4n, P) == W : Nat}, +hcq: N.Le(1n+Nat.add(p, Cn), P)) -> {U32.to_nat(U32.inc(c)) == 1n+Cn : Nat}:
  +hc = N.le_trans(1n+Cn, 1n+Nat.add(p, Cn), P, N.le_add_l(p, Cn), hcq)
  inc.eq(c, Cn, ec, W, hW, N.le_trans(2n+Cn, 16n+N.D(4n, Cn), W,
    N.add_mono(2n, 16n, Cn, N.D(4n, Cn), Unit{}, le.d4(Cn)), cell.room(Cn, P, W, hP, hc)))

def rc.hc(+c: U32, +Cn: Nat, +ec: {U32.to_nat(c) == Cn : Nat}, +p: Nat, +P: Nat, hcq: N.Le(1n+Nat.add(p, Cn), P)) -> N.Le(1n+U32.to_nat(c), P):
  N.le_rw_l(1n+Cn, 1n+U32.to_nat(c), P, Equal.cong(Nat, Nat, z => 1n+z, Cn, U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), Cn, ec)),
    N.le_trans(1n+Cn, 1n+Nat.add(p, Cn), P, N.le_add_l(p, Cn), hcq))

def rc.hcq(+p: Nat, +Cn: Nat, +P: Nat, hcq: N.Le(1n+Nat.add(p, Cn), P)) -> N.Le(Nat.add(p, 1n+Cn), P):
  N.le_rw_l(1n+Nat.add(p, Cn), Nat.add(p, 1n+Cn), P, Equal.sym(Nat, Nat.add(p, 1n+Cn), 1n+Nat.add(p, Cn), N.add_succ_r(p, Cn)), hcq)

def RC.w32(q: Nat, +m: Wa.Wasm.Bytes, +a: U32, +v: U32, +c: U32, +Cn: Nat, +ec: {U32.to_nat(c) == Cn : Nat},
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hA: N.Le(4n+U32.to_nat(a), W), +hcq: N.Le(Nat.add(q, Cn), P),
  +s: Either<&2, &2, N.Le(N.D(4n, Nat.add(q, Cn)), U32.to_nat(a)), N.Le(4n+U32.to_nat(a), N.D(4n, Cn))>) ->
  {Q.RC(q, Wa.Wasm.write32(m, a, v), c) == Q.RC(q, m, c) : List<&2, Cr.Cir.Cell>}:
  match q:
    case 0n:
      {==}
    case 1n+(+p):
      +m2 = Wa.Wasm.write32(m, a, v)
      +A = U32.to_nat(a)
      cons.cong(Cr.Cir.Cell, Q.RCell(m2, c), Q.RCell(m, c), Q.RC(p, m2, U32.inc(c)), Q.RC(p, m, U32.inc(c)),
        rcell.w32(m, a, v, c, P, W, hW, hP, rc.hc(c, Cn, ec, p, P, hcq), hA, rc.out(p, U32.to_nat(c), Cn, ec, A, 4n, s)),
        RC.w32(p, m, a, v, U32.inc(c), 1n+Cn, rc.inc(c, Cn, ec, p, P, W, hW, hP, hcq), P, W, hW, hP, hA, rc.hcq(p, Cn, P, hcq),
          rc.next(p, Cn, A, 4n, s)))

def RC.w8(q: Nat, +m: Wa.Wasm.Bytes, +x: U32, +b: Word(8n), +c: U32, +Cn: Nat, +ec: {U32.to_nat(c) == Cn : Nat},
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hcq: N.Le(Nat.add(q, Cn), P),
  +s: Either<&2, &2, N.Le(N.D(4n, Nat.add(q, Cn)), U32.to_nat(x)), N.Le(1n+U32.to_nat(x), N.D(4n, Cn))>) ->
  {Q.RC(q, Wa.Wasm.write8(m, x, b), c) == Q.RC(q, m, c) : List<&2, Cr.Cir.Cell>}:
  match q:
    case 0n:
      {==}
    case 1n+(+p):
      +m2 = Wa.Wasm.write8(m, x, b)
      +X = U32.to_nat(x)
      cons.cong(Cr.Cir.Cell, Q.RCell(m2, c), Q.RCell(m, c), Q.RC(p, m2, U32.inc(c)), Q.RC(p, m, U32.inc(c)),
        rcell.w8(m, x, b, c, P, W, hW, hP, rc.hc(c, Cn, ec, p, P, hcq), rc.out(p, U32.to_nat(c), Cn, ec, X, 1n, s)),
        RC.w8(p, m, x, b, U32.inc(c), 1n+Cn, rc.inc(c, Cn, ec, p, P, W, hW, hP, hcq), P, W, hW, hP, rc.hcq(p, Cn, P, hcq),
          rc.next(p, Cn, X, 1n, s)))

# Steps of stores
# ---------------

def store.step(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +o: U32, +x: U32, +v: U32,
  +k: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  hin: {Wa.Wasm.inside(pg, x, o, 4) == True{} : Bool}) ->
  {S.msteps(1n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.store{o}, k}, ls, res, Con{v, Con{x, stk}}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(k, ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, Wa.Wasm.write32(m, U32.add(x, o), v)}) : S.MStep}:
  %Equal.sym(Bool, Wa.Wasm.inside(pg, x, o, 4), True{}, hin) :
    {S.mstep.of(Wa.Wasm.step.stored(_, U32.is_eq(4, 4), U32.add(x, o), v, k, ls, res, stk, loc, Wa.Wasm.Memory{pg, lm, gs, m}), callers) ==
      Q.Cfg(k, ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, Wa.Wasm.write32(m, U32.add(x, o), v)}) : S.MStep}
  {==}

def store8.step(+ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +o: U32, +x: U32, +v: U32,
  +k: List<&2, Wa.Wasm.Instr>, +ls: List<&2, Wa.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +callers: List<&2, Wa.Wasm.Frame>, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: Wa.Wasm.Bytes,
  hin: {Wa.Wasm.inside(pg, x, o, 1) == True{} : Bool}) ->
  {S.msteps(1n, ts, fns, Q.Cfg(Con{Wa.Wasm.Instr.store8{o}, k}, ls, res, Con{v, Con{x, stk}}, loc, callers, Wa.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(k, ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, Wa.Wasm.write8(m, U32.add(x, o), Sd.Byte.from_u32(v))}) : S.MStep}:
  %Equal.sym(Bool, Wa.Wasm.inside(pg, x, o, 1), True{}, hin) :
    {S.mstep.of(Wa.Wasm.step.stored(_, U32.is_eq(1, 4), U32.add(x, o), v, k, ls, res, stk, loc, Wa.Wasm.Memory{pg, lm, gs, m}), callers) ==
      Q.Cfg(k, ls, res, stk, loc, callers, Wa.Wasm.Memory{pg, lm, gs, Wa.Wasm.write8(m, U32.add(x, o), Sd.Byte.from_u32(v))}) : S.MStep}
  {==}

# Bytes that fit
# --------------

def w16(+W: Nat, +hW: {W == Z.H.W(32n) : Nat}) -> N.Le(16n, W):
  N.weaken(16n, W, Z.u32.w(16, W, hW))

def nle.lt(a: Nat, b: Nat, e: {Nat.is_le(a, b) == False{} : Bool}) -> N.Le(1n+b, a):
  match a b:
    case 0n 0n:
      Empty.absurd(N.Le(1n, 0n), N.true_ne_false(e))
    case 0n 1n+q:
      Empty.absurd(N.Le(2n+q, 0n), N.true_ne_false(e))
    case 1n+p 0n:
      N.le_zero(p)
    case 1n+p 1n+q:
      nle.lt(p, q, e)

def fits.ok(+p: U32, +x: U32, +w: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hw: N.Le(1n, U32.to_nat(w)),
  +h: N.Le(Nat.add(U32.to_nat(x), U32.to_nat(w)), Q.PB(p)), +hb: N.Le(Q.PB(p), W)) -> {Wa.Wasm.fits(p, x, w) == True{} : Bool}:
  +X = U32.to_nat(x)
  +h1 = N.le_rw_l(Nat.add(X, U32.to_nat(w)), Nat.add(Nat.add(X, U32.to_nat(0)), U32.to_nat(w)), Q.PB(p),
    Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(w)), X, Nat.add(X, U32.to_nat(0)), Equal.sym(Nat, Nat.add(X, 0n), X, N.add_zero(X))), h)
  +e1 = Z.inside.le(p, x, 0, w, W, hW, hw, h1, hb)
  +t1 = {(%Equal.sym(Bool, U32.is_lt(x, x), False{}, Z.nlt.of(x, x, N.le_refl(X))) :
      {Bool.and(Bool.not(_), Wa.Wasm.fits(p, x, w)) == Wa.Wasm.fits(p, x, w) : Bool}; {==}) :
    {Bool.and(Bool.not(U32.is_lt(x, x)), Wa.Wasm.fits(p, x, w)) == Wa.Wasm.fits(p, x, w) : Bool}}
  +t2 = Equal.cong(U32, Bool, z => Bool.and(Bool.not(U32.is_lt(z, x)), Wa.Wasm.fits(p, z, w)), U32.add(x, 0), x, Y.U32.add_zero(x))
  Equal.trans(Bool, Wa.Wasm.fits(p, x, w), Bool.and(Bool.not(U32.is_lt(x, x)), Wa.Wasm.fits(p, x, w)), True{},
    Equal.sym(Bool, Bool.and(Bool.not(U32.is_lt(x, x)), Wa.Wasm.fits(p, x, w)), Wa.Wasm.fits(p, x, w), t1),
    Equal.trans(Bool, Bool.and(Bool.not(U32.is_lt(x, x)), Wa.Wasm.fits(p, x, w)),
      Bool.and(Bool.not(U32.is_lt(U32.add(x, 0), x)), Wa.Wasm.fits(p, U32.add(x, 0), w)), True{},
      Equal.sym(Bool, Bool.and(Bool.not(U32.is_lt(U32.add(x, 0), x)), Wa.Wasm.fits(p, U32.add(x, 0), w)),
        Bool.and(Bool.not(U32.is_lt(x, x)), Wa.Wasm.fits(p, x, w)), t2), e1))

def fits0.go(+p: U32, +x: U32, c1: {U32.is_lt(x, x) == False{} : Bool}, c2: {U32.is_zero(x) == False{} : Bool},
  c3: {U32.is_lt(U32.shrn(U32.sub(x, 1), 16n), p) == True{} : Bool}) -> {Wa.Wasm.fits.end(U32.is_lt(x, x), p, x) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(x, x), False{}, c1) : {Wa.Wasm.fits.end(_, p, x) == True{} : Bool}
  %Equal.sym(Bool, U32.is_zero(x), False{}, c2) : {Bool.or(_, U32.is_lt(U32.shrn(U32.sub(x, 1), 16n), p)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(U32.shrn(U32.sub(x, 1), 16n), p), True{}, c3) : {Bool.or(False{}, _) == True{} : Bool}
  {==}

def fits0(+p: U32, +x: U32, +h1: N.Le(1n, U32.to_nat(x)), +h: N.Le(U32.to_nat(x), Q.PB(p))) -> {Wa.Wasm.fits(p, x, 0) == True{} : Bool}:
  +X = U32.to_nat(x)
  +d = U32.sub(x, 1)
  +sh = U32.shrn(d, 16n)
  +ed = Z.dec.nat(x, h1)
  +h4 = N.le_trans(1n+N.D(16n, U32.to_nat(sh)), 1n+U32.to_nat(d), Q.PB(p), Z.shrn.le(16n, d),
    N.le_rw_l(X, 1n+U32.to_nat(d), Q.PB(p), Equal.sym(Nat, 1n+U32.to_nat(d), X, ed), h))
  +c3 = Z.lt.to(sh, p, Z.dlt(16n, U32.to_nat(sh), U32.to_nat(p), h4))
  +t2 = Equal.cong(U32, Bool, z => Wa.Wasm.fits.end(U32.is_lt(z, x), p, z), U32.add(x, 0), x, Y.U32.add_zero(x))
  Equal.trans(Bool, Wa.Wasm.fits(p, x, 0), Wa.Wasm.fits.end(U32.is_lt(x, x), p, x), True{},
    t2, fits0.go(p, x, Z.nlt.of(x, x, N.le_refl(X)), Z.nz.to(x, h1), c3))

# Reading the output
# ------------------

def rb.read(q: Nat, +m: Wa.Wasm.Bytes, +x: U32) -> {Wa.Wasm.read.bytes(q, m, x) == Q.RB(q, m, x) : List<&2, Word(8n)>}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Wa.Wasm.Peek<Word(8n)>, Wa.Wasm.read8(m, x), Wa.Wasm.Peek{Y.R8(m, x), m}, Y.read8.eq(m, x)) :
        {Wa.Wasm.read.bytes.of(_, m2 => Wa.Wasm.read.bytes(p, m2, U32.inc(x))) == Q.RB(1n+p, m, x) : List<&2, Word(8n)>}
      cons.cong(Word(8n), Y.R8(m, x), Y.R8(m, x), Wa.Wasm.read.bytes(p, m, U32.inc(x)), Q.RB(p, m, U32.inc(x)), {==}, rb.read(p, m, U32.inc(x)))

def out.ok(+pg: U32, +lm: U32, +gs: List<&2, Bool>, +m2: Wa.Wasm.Bytes, +A0: U32, +on: U32,
  f8: {Wa.Wasm.fits(pg, 0, 8) == True{} : Bool}, v0: {Y.V32(m2, 0) == A0 : U32}, v4: {Y.V32(m2, 4) == on : U32},
  fo: {Wa.Wasm.fits(pg, A0, on) == True{} : Bool}) ->
  {Wa.Wasm.run.output(Wa.Wasm.Memory{pg, lm, gs, m2}) == Wa.Wasm.Outcome.result{Wa.Wasm.read.bytes(U32.to_nat(on), m2, A0)} : Wa.Wasm.Outcome}:
  +R = {Wa.Wasm.Outcome.result{Wa.Wasm.read.bytes(U32.to_nat(on), m2, A0)} : Wa.Wasm.Outcome}
  %Equal.sym(Bool, Wa.Wasm.fits(pg, 0, 8), True{}, f8) : {Wa.Wasm.run.output.at(_, pg, m2) == R : Wa.Wasm.Outcome}
  %Equal.sym(Wa.Wasm.Peek<U32>, Wa.Wasm.read32(m2, 0), Wa.Wasm.Peek{Y.V32(m2, 0), m2}, Y.read32.eq(m2, 0)) :
    {Wa.Wasm.run.output.a(pg, _) == R : Wa.Wasm.Outcome}
  %Equal.sym(U32, Y.V32(m2, 0), A0, v0) : {Wa.Wasm.run.output.n(pg, _, Wa.Wasm.read32(m2, 4)) == R : Wa.Wasm.Outcome}
  %Equal.sym(Wa.Wasm.Peek<U32>, Wa.Wasm.read32(m2, 4), Wa.Wasm.Peek{Y.V32(m2, 4), m2}, Y.read32.eq(m2, 4)) :
    {Wa.Wasm.run.output.n(pg, A0, _) == R : Wa.Wasm.Outcome}
  %Equal.sym(U32, Y.V32(m2, 4), on, v4) : {Wa.Wasm.run.output.if(Wa.Wasm.fits(pg, A0, _), m2, A0, _) == R : Wa.Wasm.Outcome}
  %Equal.sym(Bool, Wa.Wasm.fits(pg, A0, on), True{}, fo) : {Wa.Wasm.run.output.if(_, m2, A0, on) == R : Wa.Wasm.Outcome}
  {==}

def is.con(l: List<&2, Word(8n)>) -> Data:
  match l:
    case Nil{}:
      Empty
    case Con{_, _}:
      Unit

def revgo.ne(t: List<&2, Word(8n)>, -h: Word(8n), -acc: List<&2, Word(8n)>, e: {List.reverse.go(&2, Word(8n), t, Con{h, acc}) == Nil{} : List<&2, Word(8n)>}) -> Empty:
  match t:
    case Nil{}:
      %e : is.con(_)
      Unit{}
    case Con{h2, t2}:
      revgo.ne(t2, h2, Con{h, acc}, e)

def rev.nil(ou: List<&2, Word(8n)>, e: {Nil{} == List.reverse(&2, Word(8n), ou) : List<&2, Word(8n)>}) -> {ou == Nil{} : List<&2, Word(8n)>}:
  match ou:
    case Nil{}:
      {==}
    case Con{h, t}:
      Empty.absurd({Con{h, t} == Nil{} : List<&2, Word(8n)>}, revgo.ne(t, h, Nil{}, Equal.sym(List<&2, Word(8n)>, Nil{}, List.reverse(&2, Word(8n), Con{h, t}), e)))

# Bounds of the run
# -----------------

# the input starts at byte 16 or later, so the memory has 16 bytes or more
def b.a16(-P: Nat, -G: Nat, +a: U32, -nx: U32, -fi: U32, +im: U32, -pg: U32, -lm: U32, -inp: List<&2, Word(8n)>, -on: U32,
  +hB: Q.Bounds(P, G, a, nx, fi, im, pg, lm, inp, on)) -> N.Le(16n, U32.to_nat(a)):
  +K = U32.to_nat(im)
  N.le_rw_r(16n, N.D(4n, 1n+K), U32.to_nat(a), Equal.sym(Nat, U32.to_nat(a), N.D(4n, 1n+K), Q.b.a(P, G, a, nx, fi, im, pg, lm, inp, on, hB)),
    N.le_add_r(16n, N.D(4n, K)))

def b.pb16(-P: Nat, -G: Nat, +a: U32, -nx: U32, -fi: U32, +im: U32, +pg: U32, -lm: U32, +inp: List<&2, Word(8n)>, -on: U32,
  +hB: Q.Bounds(P, G, a, nx, fi, im, pg, lm, inp, on)) -> N.Le(16n, Q.PB(pg)):
  +A = U32.to_nat(a)
  N.le_trans(16n, A, Q.PB(pg), b.a16(P, G, a, nx, fi, im, pg, lm, inp, on, hB),
    N.le_trans(A, Nat.add(A, List.length(&2, Word(8n), inp)), Q.PB(pg), N.le_add_r(A, List.length(&2, Word(8n), inp)),
      Q.b.epb(P, G, a, nx, fi, im, pg, lm, inp, on, hB)))

def inv.x16(+P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes, +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m)) ->
  N.Le(16n, N.D(4n, U32.to_nat(nx))):
  +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
  +A = U32.to_nat(a)
  +FI = U32.to_nat(fi)
  N.le_trans(16n, N.D(4n, FI), N.D(4n, U32.to_nat(nx)),
    N.le_trans(16n, A, N.D(4n, FI), b.a16(P, G, a, nx, fi, im, pg, lm, inp, on, hB),
      N.le_trans(A, Nat.add(A, List.length(&2, Word(8n), inp)), N.D(4n, FI), N.le_add_r(A, List.length(&2, Word(8n), inp)),
        Q.b.efi(P, G, a, nx, fi, im, pg, lm, inp, on, hB))),
    M.D_mono(4n, FI, U32.to_nat(nx), Q.inv.fle(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)))

def inv.fi16(+P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes, +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m)) ->
  N.Le(16n, N.D(4n, U32.to_nat(fi))):
  +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
  +A = U32.to_nat(a)
  N.le_trans(16n, A, N.D(4n, U32.to_nat(fi)), b.a16(P, G, a, nx, fi, im, pg, lm, inp, on, hB),
    N.le_trans(A, Nat.add(A, List.length(&2, Word(8n), inp)), N.D(4n, U32.to_nat(fi)), N.le_add_r(A, List.length(&2, Word(8n), inp)),
      Q.b.efi(P, G, a, nx, fi, im, pg, lm, inp, on, hB)))

# mem[8] and mem[12] are always inside memory
def in.mem8(+P: Nat, +G: Nat, +a: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32, +inp: List<&2, Word(8n)>, +on: U32,
  +hB: Q.Bounds(P, G, a, nx, fi, im, pg, lm, inp, on), +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hG: {N.D(16n, G) == W : Nat}) ->
  {Wa.Wasm.inside(pg, 0, 8, 4) == True{} : Bool}:
  Z.inside.le(pg, 0, 8, 4, W, hW, Unit{},
    N.le_trans(12n, 16n, Q.PB(pg), Unit{}, b.pb16(P, G, a, nx, fi, im, pg, lm, inp, on, hB)),
    Q.pb.le(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hG))

def in.mem12(+P: Nat, +G: Nat, +a: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32, +inp: List<&2, Word(8n)>, +on: U32,
  +hB: Q.Bounds(P, G, a, nx, fi, im, pg, lm, inp, on), +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hG: {N.D(16n, G) == W : Nat}) ->
  {Wa.Wasm.inside(pg, 0, 12, 4) == True{} : Bool}:
  Z.inside.le(pg, 0, 12, 4, W, hW, Unit{},
    b.pb16(P, G, a, nx, fi, im, pg, lm, inp, on, hB),
    Q.pb.le(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hG))

def d04() -> Y.Disj4(0, 4):
  (((({==}, {==}), ({==}, {==})), (({==}, {==}), ({==}, {==}))), ((({==}, {==}), ({==}, {==})), (({==}, {==}), ({==}, {==}))))

def d812() -> Y.Disj4(8, 12):
  (((({==}, {==}), ({==}, {==})), (({==}, {==}), ({==}, {==}))), ((({==}, {==}), ({==}, {==})), (({==}, {==}), ({==}, {==}))))

def d128() -> Y.Disj4(12, 8):
  (((({==}, {==}), ({==}, {==})), (({==}, {==}), ({==}, {==}))), ((({==}, {==}), ({==}, {==})), (({==}, {==}), ({==}, {==}))))

# Writing a word at a >= 16 preserves mem[8] and mem[12]
def mem8.w32(+m: Wa.Wasm.Bytes, +a: U32, +v: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hA: N.Le(4n+U32.to_nat(a), W), h16: N.Le(16n, U32.to_nat(a))) ->
  {Y.V32(Wa.Wasm.write32(m, a, v), 8) == Y.V32(m, 8) : U32}:
  Y.V32.out32(m, a, v, 8, disj4(8, a, W, hW, N.le_trans(12n, 16n, W, Unit{}, w16(W, hW)), hA,
    Inl{N.le_trans(12n, 16n, U32.to_nat(a), Unit{}, h16)}))

def mem12.w32(+m: Wa.Wasm.Bytes, +a: U32, +v: U32, +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  +hA: N.Le(4n+U32.to_nat(a), W), h16: N.Le(16n, U32.to_nat(a))) ->
  {Y.V32(Wa.Wasm.write32(m, a, v), 12) == Y.V32(m, 12) : U32}:
  Y.V32.out32(m, a, v, 12, disj4(12, a, W, hW, w16(W, hW), hA, Inl{h16}))

def mem8.w8(+m: Wa.Wasm.Bytes, +x: U32, +y: Word(8n), +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  h16: N.Le(16n, U32.to_nat(x))) -> {Y.V32(Wa.Wasm.write8(m, x, y), 8) == Y.V32(m, 8) : U32}:
  Y.V32.out8(m, x, y, 8, in4(8, x, W, hW, N.le_trans(12n, 16n, W, Unit{}, w16(W, hW)),
    Inr{N.le_trans(12n, 16n, U32.to_nat(x), Unit{}, h16)}))

def mem12.w8(+m: Wa.Wasm.Bytes, +x: U32, +y: Word(8n), +W: Nat, +hW: {W == Z.H.W(32n) : Nat},
  h16: N.Le(16n, U32.to_nat(x))) -> {Y.V32(Wa.Wasm.write8(m, x, y), 12) == Y.V32(m, 12) : U32}:
  Y.V32.out8(m, x, y, 12, in4(12, x, W, hW, w16(W, hW), Inr{h16}))

# Zero tail preservation across a 32-bit write ending at or before 16 * nx
def zt.w32.lt(b: Bool, +m: Wa.Wasm.Bytes, +a: U32, +v: U32, +nx: U32,
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +eb: {U32.is_lt(nx, 268435456) == b : Bool},
  +hA: N.Le(4n+U32.to_nat(a), N.D(4n, U32.to_nat(nx))),
  hzt: Q.ZT.lt(b, nx, m)) -> Q.ZT.lt(b, nx, Wa.Wasm.write32(m, a, v)):
  match b:
    case False{}:
      Unit{}
    case True{}:
      +hnx = N.le_rw_r(1n+U32.to_nat(nx), U32.to_nat(268435456), P, lit.P(P, W, hW, hP), Z.lt.of(nx, 268435456, eb))
      +et = at.nat(nx, P, W, hW, hP, hnx)
      +hW4 = N.le_trans(4n+U32.to_nat(a), N.D(4n, U32.to_nat(nx)), W, hA,
        N.le_rw_r(N.D(4n, U32.to_nat(nx)), N.D(4n, P), W, hP, M.D_mono(4n, U32.to_nat(nx), P, N.weaken(U32.to_nat(nx), P, hnx))))
      +A = U32.to_nat(a)
      +TN = U32.to_nat(Cr.Cir.at(nx))
      +hA_tn = N.le_rw_r(4n+A, N.D(4n, U32.to_nat(nx)), TN, Equal.sym(Nat, TN, N.D(4n, U32.to_nat(nx)), et), hA)
      +e1 = add.nat(a, 1, W, hW, N.weaken(2n+A, W, N.weaken(3n+A, W, hW4)))
      +e2 = add.nat(a, 2, W, hW, N.weaken(3n+A, W, hW4))
      +e3 = add.nat(a, 3, W, hW, hW4)
      +lt0 = Z.lt.to(a, Cr.Cir.at(nx), N.weaken(1n+A, TN, N.weaken(2n+A, TN, N.weaken(3n+A, TN, hA_tn))))
      +lt1 = Z.lt.to(U32.add(a, 1), Cr.Cir.at(nx),
        N.le_rw_l(2n+A, 1n+U32.to_nat(U32.add(a, 1)), TN, Equal.cong(Nat, Nat, z => 1n+z, 1n+A, U32.to_nat(U32.add(a, 1)), Equal.sym(Nat, U32.to_nat(U32.add(a, 1)), 1n+A, e1)),
          N.weaken(2n+A, TN, N.weaken(3n+A, TN, hA_tn))))
      +lt2 = Z.lt.to(U32.add(a, 2), Cr.Cir.at(nx),
        N.le_rw_l(3n+A, 1n+U32.to_nat(U32.add(a, 2)), TN, Equal.cong(Nat, Nat, z => 1n+z, 2n+A, U32.to_nat(U32.add(a, 2)), Equal.sym(Nat, U32.to_nat(U32.add(a, 2)), 2n+A, e2)),
          N.weaken(3n+A, TN, hA_tn)))
      +lt3 = Z.lt.to(U32.add(a, 3), Cr.Cir.at(nx),
        N.le_rw_l(4n+A, 1n+U32.to_nat(U32.add(a, 3)), TN, Equal.cong(Nat, Nat, z => 1n+z, 3n+A, U32.to_nat(U32.add(a, 3)), Equal.sym(Nat, U32.to_nat(U32.add(a, 3)), 3n+A, e3)),
          hA_tn))
      Q.ZGe.write32(m, Cr.Cir.at(nx), a, v, hzt, lt0, lt1, lt2, lt3)

def zt.w32(o: Nat, +m: Wa.Wasm.Bytes, +a: U32, +v: U32, +nx: U32,
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hA: N.Le(4n+U32.to_nat(a), N.D(4n, U32.to_nat(nx))),
  hzt: Q.ZT(o, nx, m)) -> Q.ZT(o, nx, Wa.Wasm.write32(m, a, v)):
  match o:
    case 0n:
      zt.w32.lt(U32.is_lt(nx, 268435456), m, a, v, nx, P, W, hW, hP, {==}, hA, hzt)
    case 1n+_:
      Unit{}

# Output view preservation when writing a word ending at or before 16 * nx
# (handles nx == 2^28 cleanly because on == 0 in that case)
def out.w32(o: Nat, +m: Wa.Wasm.Bytes, +a: U32, +v: U32, +nx: U32, +pg: U32,
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hA: N.Le(4n+U32.to_nat(a), W), +s_out: N.Le(4n+U32.to_nat(a), N.D(4n, U32.to_nat(nx))),
  +hof: Q.OF(o, U32.to_nat(nx), Q.PB(pg)), +hb: N.Le(Q.PB(pg), W)) ->
  {Q.RB(o, Wa.Wasm.write32(m, a, v), Cr.Cir.at(nx)) == Q.RB(o, m, Cr.Cir.at(nx)) : List<&2, Word(8n)>}:
  match o:
    case 0n:
      {==}
    case 1n+(+q):
      +NX = U32.to_nat(nx)
      +X = N.D(4n, NX)
      +h1 = N.le_trans(Nat.add(X, 1n+q), Q.PB(pg), W, hof, hb)
      +h1X = N.le_trans(1n+X, Nat.add(X, 1n+q), W,
        N.le_rw_l(Nat.add(X, 1n), 1n+X, Nat.add(X, 1n+q), Z.add.comm(X, 1n), N.add_mono(X, X, 1n, 1n+q, N.le_refl(X), N.le_zero(q))), h1)
      +hnx = Z.dlt(4n, NX, P, N.le_rw_r(1n+X, W, N.D(4n, P), Equal.sym(Nat, N.D(4n, P), W, hP), h1X))
      +ex = at.nat(nx, P, W, hW, hP, hnx)
      +hxw = N.le_rw_l(Nat.add(X, 1n+q), Nat.add(1n+q, X), W, Z.add.comm(X, 1n+q), h1)
      RB.w32(1n+q, m, a, v, Cr.Cir.at(nx), X, ex, W, hW, hA, hxw, Inr{s_out})

def b.inw(+P: Nat, +G: Nat, +a: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32, +inp: List<&2, Word(8n)>, +on: U32,
  +W: Nat, +hP: {N.D(4n, P) == W : Nat},
  +hB: Q.Bounds(P, G, a, nx, fi, im, pg, lm, inp, on)) -> N.Le(Nat.add(List.length(&2, Word(8n), inp), U32.to_nat(a)), W):
  +A = U32.to_nat(a)
  +L = List.length(&2, Word(8n), inp)
  N.le_rw_r(Nat.add(L, A), N.D(4n, P), W, hP,
    N.le_trans(Nat.add(L, A), Nat.add(16n, Nat.add(A, L)), N.D(4n, P),
      N.le_rw_l(Nat.add(A, L), Nat.add(L, A), Nat.add(16n, Nat.add(A, L)), Z.add.comm(A, L), N.le_add_l(16n, Nat.add(A, L))),
      Q.b.e16(P, G, a, nx, fi, im, pg, lm, inp, on, hB)))

# Writing mem[8] (free) or mem[12] (next)
# ---------------------------------------

def inv.write8(+P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +fr2: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat}) ->
  Q.Inv(P, G, a, n, cl, fr2, nx, fi, im, pg, lm, inp, ou, on, Wa.Wasm.write32(m, 8, fr2)):
  +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
  +m2 = Wa.Wasm.write32(m, 8, fr2)
  +K = U32.to_nat(im)
  +NX = U32.to_nat(nx)
  +FI = U32.to_nat(fi)
  +L = List.length(&2, Word(8n), inp)
  +fle = Q.inv.fle(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
  +hA = N.le_trans(12n, 16n, W, Unit{}, w16(W, hW))
  +hcb = N.le_rw_l(1n+K, Nat.add(K, 1n), P, Equal.sym(Nat, Nat.add(K, 1n), 1n+K, I.add.one(K)), N.weaken(1n+K, P, Q.b.k(P, G, a, nx, fi, im, pg, lm, inp, on, hB)))
  +hcm = N.le_rw_l(NX, Nat.add(Nat.sub(NX, FI), FI), P, Equal.sym(Nat, Nat.add(Nat.sub(NX, FI), FI), NX, Z.sub.add(NX, FI, fle)),
    Q.b.nx(P, G, a, nx, fi, im, pg, lm, inp, on, hB))
  +book = Equal.trans(List<&2, Cr.Cir.Cell>, Q.RC(K, m2, 1), Q.RC(K, m, 1), Q.GC(K, cl, 1),
    RC.w32(K, m, 8, fr2, 1, 1n, {==}, P, W, hW, hP, hA, hcb, Inr{Unit{}}), Q.inv.book(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))
  +inp2 = Equal.trans(List<&2, Word(8n)>, Q.RB(L, m2, a), Q.RB(L, m, a), inp,
    RB.w32(L, m, 8, fr2, a, U32.to_nat(a), {==}, W, hW, hA, b.inw(P, G, a, nx, fi, im, pg, lm, inp, on, W, hP, hB),
      Inr{N.le_trans(12n, 16n, U32.to_nat(a), Unit{}, b.a16(P, G, a, nx, fi, im, pg, lm, inp, on, hB))}),
    Q.inv.inp(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))
  +mach = Equal.trans(List<&2, Cr.Cir.Cell>, Q.RC(Nat.sub(NX, FI), m2, fi), Q.RC(Nat.sub(NX, FI), m, fi), Q.GC(Nat.sub(NX, FI), cl, fi),
    RC.w32(Nat.sub(NX, FI), m, 8, fr2, fi, FI, {==}, P, W, hW, hP, hA, hcm,
      Inr{N.le_trans(12n, 16n, N.D(4n, FI), Unit{}, inv.fi16(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))}),
    Q.inv.mach(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))
  +h12nx = N.le_trans(12n, 16n, N.D(4n, NX), Unit{}, inv.x16(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))
  +out2 = Equal.trans(List<&2, Word(8n)>, Q.RB(U32.to_nat(on), m2, Cr.Cir.at(nx)), Q.RB(U32.to_nat(on), m, Cr.Cir.at(nx)), List.reverse(&2, Word(8n), ou),
    out.w32(U32.to_nat(on), m, 8, fr2, nx, pg, P, W, hW, hP, hA, h12nx, Q.b.of(P, G, a, nx, fi, im, pg, lm, inp, on, hB),
      Q.pb.le(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hG)),
    Q.inv.out(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))
  +efr2 = Y.V32.same(m, 8, fr2)
  +enx2 = Equal.trans(U32, Y.V32(m2, 12), Y.V32(m, 12), nx, Y.V32.out32(m, 8, fr2, 12, d128()), Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))
  +zt2 = zt.w32(U32.to_nat(on), m, 8, fr2, nx, P, W, hW, hP, h12nx, Q.inv.zt(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))
  (((Q.inv.ea(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI), Q.q.size(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)), (book, inp2)),
   ((fle, mach), ((out2, (efr2, enx2)), (zt2, hB))))

# A store into a view
# -------------------

def nat.ne(+x: Nat, +y: Nat, k: {x == y : Nat} -> Empty) -> Ne(x, y):
  match x y:
    case 0n 0n:
      Empty.absurd(Ne(0n, 0n), k({==}))
    case 0n 1n+q:
      Inl{N.le_zero(q)}
    case 1n+p 0n:
      Inr{N.le_zero(p)}
    case 1n+p 1n+q:
      nat.ne(p, q, e => k(Equal.cong(Nat, Nat, z => 1n+z, p, q, e)))

def ne.of(+c: U32, +i: U32, e: {U32.is_eq(c, i) == False{} : Bool}) -> Ne(U32.to_nat(c), U32.to_nat(i)):
  nat.ne(U32.to_nat(c), U32.to_nat(i), h => Y.ne.lit(c, i, e,
    Equal.trans(U32, c, U32.from_nat(U32.to_nat(c)), i, Equal.sym(U32, U32.from_nat(U32.to_nat(c)), c, Z.from.to(c)),
      Equal.trans(U32, U32.from_nat(U32.to_nat(c)), U32.from_nat(U32.to_nat(i)), i,
        Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(c), U32.to_nat(i), h), Z.from.to(i)))))

def cell.sep(+C: Nat, +I: Nat, +Ok: Nat, hk: N.Le(4n+Ok, 16n), d: Ne(C, I)) ->
  Either<&2, &2, N.Le(16n+N.D(4n, C), Nat.add(Ok, N.D(4n, I))), N.Le(4n+Nat.add(Ok, N.D(4n, I)), N.D(4n, C))>:
  match d:
    case Inl{l}:
      Inl{N.le_trans(16n+N.D(4n, C), N.D(4n, I), Nat.add(Ok, N.D(4n, I)), M.D_mono(4n, 1n+C, I, l), N.le_add_l(Ok, N.D(4n, I)))}
    case Inr{r}:
      Inr{N.le_trans(4n+Nat.add(Ok, N.D(4n, I)), 16n+N.D(4n, I), N.D(4n, C), Z.le.add_r(4n+Ok, 16n, N.D(4n, I), hk), M.D_mono(4n, 1n+I, C, r))}

def rw.sep(+C: Nat, +T: Nat, +T2: Nat, e: {T == T2 : Nat},
  s: Either<&2, &2, N.Le(16n+N.D(4n, C), T2), N.Le(4n+T2, N.D(4n, C))>) ->
  Either<&2, &2, N.Le(16n+N.D(4n, C), T), N.Le(4n+T, N.D(4n, C))>:
  match s:
    case Inl{l}:
      Inl{N.le_rw_r(16n+N.D(4n, C), T2, T, Equal.sym(Nat, T, T2, e), l)}
    case Inr{r}:
      Inr{N.le_rw_l(4n+T2, 4n+T, N.D(4n, C), Equal.cong(Nat, Nat, z => 4n+z, T2, T, Equal.sym(Nat, T, T2, e)), r)}

def rc.st.head(b: Bool, +m: Wa.Wasm.Bytes, +cl: Cr.Cir.Cells, +c: U32, +i: U32, +k: Nat, +x: U32,
  +hk: {Nat.is_le(k, 3n) == True{} : Bool}, +hk4: N.Le(4n+O(k), 16n),
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hc: N.Le(1n+U32.to_nat(c), P), +hi: N.Le(1n+U32.to_nat(i), P), +eb: {U32.is_eq(c, i) == b : Bool},
  +oldh: {Q.RCell(m, c) == Cr.Cir.Cells.get(cl, c) : Cr.Cir.Cell}) ->
  {Q.RCell(Wa.Wasm.write32(m, Q.at.f(i, k), x), c) == Cr.Cir.Cells.get(Cr.Cir.Cells.set(cl, i, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cl, i), x)), c) : Cr.Cir.Cell}:
  match b:
    case True{}:
      +m2 = Wa.Wasm.write32(m, Q.at.f(i, k), x)
      +cv = Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cl, i), x)
      +cl2 = Cr.Cir.Cells.set(cl, i, cv)
      +eci = Y.U32.eq(c, i, eb)
      +oldi = {(%eci : {Q.RCell(m, _) == Cr.Cir.Cells.get(cl, _) : Cr.Cir.Cell}; oldh) : {Q.RCell(m, i) == Cr.Cir.Cells.get(cl, i) : Cr.Cir.Cell}}
      %Equal.sym(U32, c, i, eci) : {Q.RCell(m2, _) == Cr.Cir.Cells.get(cl2, _) : Cr.Cir.Cell}
      Equal.trans(Cr.Cir.Cell, Q.RCell(m2, i), Cr.Cir.Cell.set(k, Q.RCell(m, i), x), Cr.Cir.Cells.get(cl2, i),
        rcell.set(m, i, k, x, P, W, hW, hP, hi, hk),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cell.set(k, Q.RCell(m, i), x), cv, Cr.Cir.Cells.get(cl2, i),
          Equal.cong(Cr.Cir.Cell, Cr.Cir.Cell, z => Cr.Cir.Cell.set(k, z, x), Q.RCell(m, i), Cr.Cir.Cells.get(cl, i), oldi),
          Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(cl2, i), cv, cells.same(cl, i, cv))))
    case False{}:
      +m2 = Wa.Wasm.write32(m, Q.at.f(i, k), x)
      +cv = Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cl, i), x)
      +cl2 = Cr.Cir.Cells.set(cl, i, cv)
      +I = U32.to_nat(i)
      +Aw = Q.at.f(i, k)
      +ea = fld.nat(i, k, P, W, hW, hP, hi, hk4)
      +s0 = cell.sep(U32.to_nat(c), I, O(k), hk4, ne.of(c, i, eb))
      +s = rw.sep(U32.to_nat(c), U32.to_nat(Aw), Nat.add(O(k), N.D(4n, I)), ea, s0)
      Equal.trans(Cr.Cir.Cell, Q.RCell(m2, c), Q.RCell(m, c), Cr.Cir.Cells.get(cl2, c),
        rcell.w32(m, Aw, x, c, P, W, hW, hP, hc, fld.room(i, k, P, W, hW, hP, hi, hk4), s),
        Equal.trans(Cr.Cir.Cell, Q.RCell(m, c), Cr.Cir.Cells.get(cl, c), Cr.Cir.Cells.get(cl2, c), oldh,
          Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(cl2, c), Cr.Cir.Cells.get(cl, c), cells.other(cl, i, c, cv, eb))))

def RC.st(q: Nat, +m: Wa.Wasm.Bytes, +cl: Cr.Cir.Cells, +c: U32, +Cn: Nat, +ec: {U32.to_nat(c) == Cn : Nat},
  +i: U32, +k: Nat, +x: U32, +hk: {Nat.is_le(k, 3n) == True{} : Bool}, +hk4: N.Le(4n+O(k), 16n),
  +P: Nat, +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat},
  +hcq: N.Le(Nat.add(q, Cn), P), +hi: N.Le(1n+U32.to_nat(i), P),
  +old: {Q.RC(q, m, c) == Q.GC(q, cl, c) : List<&2, Cr.Cir.Cell>}) ->
  {Q.RC(q, Wa.Wasm.write32(m, Q.at.f(i, k), x), c) == Q.GC(q, Cr.Cir.Cells.set(cl, i, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cl, i), x)), c) : List<&2, Cr.Cir.Cell>}:
  match q:
    case 0n:
      {==}
    case 1n+(+p):
      +m2 = Wa.Wasm.write32(m, Q.at.f(i, k), x)
      +cl2 = Cr.Cir.Cells.set(cl, i, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cl, i), x))
      +oldh = Equal.cong(List<&2, Cr.Cir.Cell>, Cr.Cir.Cell, l => Q.hd.cell(l), Q.RC(1n+p, m, c), Q.GC(1n+p, cl, c), old)
      +oldt = Equal.cong(List<&2, Cr.Cir.Cell>, List<&2, Cr.Cir.Cell>, l => Q.tl.cell(l), Q.RC(1n+p, m, c), Q.GC(1n+p, cl, c), old)
      cons.cong(Cr.Cir.Cell, Q.RCell(m2, c), Cr.Cir.Cells.get(cl2, c), Q.RC(p, m2, U32.inc(c)), Q.GC(p, cl2, U32.inc(c)),
        rc.st.head(U32.is_eq(c, i), m, cl, c, i, k, x, hk, hk4, P, W, hW, hP, rc.hc(c, Cn, ec, p, P, hcq), hi, {==}, oldh),
        RC.st(p, m, cl, U32.inc(c), 1n+Cn, rc.inc(c, Cn, ec, p, P, W, hW, hP, hcq), i, k, x, hk, hk4, P, W, hW, hP,
          rc.hcq(p, Cn, P, hcq), hi, oldt))

# The relation after a store
# --------------------------

def ok4(k: Nat, hk: {Nat.is_le(k, 3n) == True{} : Bool}) -> N.Le(4n+O(k), 16n):
  match k:
    case 0n:
      Unit{}
    case 1n:
      Unit{}
    case 2n:
      Unit{}
    case 3n:
      Unit{}
    case 4n+k4:
      Empty.absurd(N.Le(4n+O(4n+k4), 16n), N.false_ne_true(hk))

def fend(+I: Nat, +Ok: Nat, hk4: N.Le(4n+Ok, 16n)) -> N.Le(4n+Nat.add(Ok, N.D(4n, I)), N.D(4n, 1n+I)):
  Z.le.add_r(4n+Ok, 16n, N.D(4n, I), hk4)

def inv.store.go(+P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes, +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +i: U32, +k: Nat, +x: U32, +hk: {Nat.is_le(k, 3n) == True{} : Bool}, +hi: N.Le(1n+U32.to_nat(i), P),
  +h16: N.Le(16n, U32.to_nat(Q.at.f(i, k))),
  +s_in: Either<&2, &2, N.Le(Nat.add(List.length(&2, Word(8n), inp), U32.to_nat(a)), U32.to_nat(Q.at.f(i, k))), N.Le(4n+U32.to_nat(Q.at.f(i, k)), U32.to_nat(a))>,
  +s_out: N.Le(4n+U32.to_nat(Q.at.f(i, k)), N.D(4n, U32.to_nat(nx)))) ->
  Q.Inv(P, G, a, n, Cr.Cir.Cells.set(cl, i, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cl, i), x)), fr, nx, fi, im, pg, lm, inp, ou, on,
    Wa.Wasm.write32(m, Q.at.f(i, k), x)):
  +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
  +hk4 = ok4(k, hk)
  +Aw = Q.at.f(i, k)
  +hA = fld.room(i, k, P, W, hW, hP, hi, hk4)
  +K = U32.to_nat(im)
  +NX = U32.to_nat(nx)
  +FI = U32.to_nat(fi)
  +L = List.length(&2, Word(8n), inp)
  +fle = Q.inv.fle(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
  +hcb = N.le_rw_l(1n+K, Nat.add(K, 1n), P, Equal.sym(Nat, Nat.add(K, 1n), 1n+K, I.add.one(K)), N.weaken(1n+K, P, Q.b.k(P, G, a, nx, fi, im, pg, lm, inp, on, hB)))
  +hcm = N.le_rw_l(NX, Nat.add(Nat.sub(NX, FI), FI), P, Equal.sym(Nat, Nat.add(Nat.sub(NX, FI), FI), NX, Z.sub.add(NX, FI, fle)),
    Q.b.nx(P, G, a, nx, fi, im, pg, lm, inp, on, hB))
  +book = RC.st(K, m, cl, 1, 1n, {==}, i, k, x, hk, hk4, P, W, hW, hP, hcb, hi, Q.inv.book(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))
  +mach = RC.st(Nat.sub(NX, FI), m, cl, fi, FI, {==}, i, k, x, hk, hk4, P, W, hW, hP, hcm, hi, Q.inv.mach(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))
  +m2 = Wa.Wasm.write32(m, Aw, x)
  +inp2 = Equal.trans(List<&2, Word(8n)>, Q.RB(L, m2, a), Q.RB(L, m, a), inp,
    RB.w32(L, m, Aw, x, a, U32.to_nat(a), {==}, W, hW, hA, b.inw(P, G, a, nx, fi, im, pg, lm, inp, on, W, hP, hB), s_in),
    Q.inv.inp(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))
  +out2 = Equal.trans(List<&2, Word(8n)>, Q.RB(U32.to_nat(on), m2, Cr.Cir.at(nx)), Q.RB(U32.to_nat(on), m, Cr.Cir.at(nx)), List.reverse(&2, Word(8n), ou),
    out.w32(U32.to_nat(on), m, Aw, x, nx, pg, P, W, hW, hP, hA, s_out, Q.b.of(P, G, a, nx, fi, im, pg, lm, inp, on, hB),
      Q.pb.le(P, G, a, nx, fi, im, pg, lm, inp, on, hB, W, hG)),
    Q.inv.out(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))
  +efr2 = Equal.trans(U32, Y.V32(m2, 8), Y.V32(m, 8), fr, mem8.w32(m, Aw, x, W, hW, hA, h16),
    Q.inv.free(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))
  +enx2 = Equal.trans(U32, Y.V32(m2, 12), Y.V32(m, 12), nx, mem12.w32(m, Aw, x, W, hW, hA, h16),
    Q.inv.next(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))
  +zt2 = zt.w32(U32.to_nat(on), m, Aw, x, nx, P, W, hW, hP, s_out, Q.inv.zt(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI))
  (((Q.inv.ea(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI), Q.q.size(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)), (book, inp2)),
   ((fle, mach), ((out2, (efr2, enx2)), (zt2, hB))))

def inv.store.if(b1: Bool, +P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes, +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +i: U32, +k: Nat, +x: U32, +hk: {Nat.is_le(k, 3n) == True{} : Bool},
  +e1: {Bool.and(Bool.not(U32.is_zero(i)), U32.is_le(i, im)) == b1 : Bool},
  +hc: {Bool.or(b1, Bool.and(U32.is_le(fi, i), U32.is_lt(i, nx))) == True{} : Bool}) ->
  Q.Inv(P, G, a, n, Cr.Cir.Cells.set(cl, i, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cl, i), x)), fr, nx, fi, im, pg, lm, inp, ou, on,
    Wa.Wasm.write32(m, Q.at.f(i, k), x)):
  match b1:
    case True{}:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hk4 = ok4(k, hk)
      +I = U32.to_nat(i)
      +K = U32.to_nat(im)
      +A = U32.to_nat(a)
      +L = List.length(&2, Word(8n), inp)
      +T = U32.to_nat(Q.at.f(i, k))
      +I1 = Z.nz.of(i, Z.not.t(U32.is_zero(i), I.and.l(Bool.not(U32.is_zero(i)), U32.is_le(i, im), e1)))
      +IK = Z.le.of(i, im, I.and.r(Bool.not(U32.is_zero(i)), U32.is_le(i, im), e1))
      +hi = N.le_trans(1n+I, 1n+K, P, IK, N.weaken(1n+K, P, Q.b.k(P, G, a, nx, fi, im, pg, lm, inp, on, hB)))
      +ea = fld.nat(i, k, P, W, hW, hP, hi, hk4)
      +h16 = N.le_rw_r(16n, Nat.add(O(k), N.D(4n, I)), T, Equal.sym(Nat, T, Nat.add(O(k), N.D(4n, I)), ea),
        N.le_trans(16n, N.D(4n, I), Nat.add(O(k), N.D(4n, I)), M.D_mono(4n, 1n, I, I1), N.le_add_l(O(k), N.D(4n, I))))
      +h1 = N.le_rw_l(4n+Nat.add(O(k), N.D(4n, I)), 4n+T, N.D(4n, 1n+K),
        Equal.cong(Nat, Nat, z => 4n+z, Nat.add(O(k), N.D(4n, I)), T, Equal.sym(Nat, T, Nat.add(O(k), N.D(4n, I)), ea)),
        N.le_trans(4n+Nat.add(O(k), N.D(4n, I)), N.D(4n, 1n+I), N.D(4n, 1n+K), fend(I, O(k), hk4), M.D_mono(4n, 1n+I, 1n+K, IK)))
      +h2 = N.le_rw_r(4n+T, N.D(4n, 1n+K), A, Equal.sym(Nat, A, N.D(4n, 1n+K), Q.b.a(P, G, a, nx, fi, im, pg, lm, inp, on, hB)), h1)
      +h3 = N.le_trans(4n+T, A, N.D(4n, U32.to_nat(nx)), h2,
        N.le_trans(A, Nat.add(A, L), N.D(4n, U32.to_nat(nx)), N.le_add_r(A, L),
          N.le_trans(Nat.add(A, L), N.D(4n, U32.to_nat(fi)), N.D(4n, U32.to_nat(nx)), Q.b.efi(P, G, a, nx, fi, im, pg, lm, inp, on, hB),
            M.D_mono(4n, U32.to_nat(fi), U32.to_nat(nx), Q.inv.fle(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)))))
      inv.store.go(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, i, k, x, hk, hi, h16, Inr{h2}, h3)
    case False{}:
      +hB = Q.inv.bounds(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI)
      +hk4 = ok4(k, hk)
      +I = U32.to_nat(i)
      +A = U32.to_nat(a)
      +L = List.length(&2, Word(8n), inp)
      +T = U32.to_nat(Q.at.f(i, k))
      +hfi = Z.le.of(fi, i, I.and.l(U32.is_le(fi, i), U32.is_lt(i, nx), hc))
      +hnx = Z.lt.of(i, nx, I.and.r(U32.is_le(fi, i), U32.is_lt(i, nx), hc))
      +hi = N.le_trans(1n+I, U32.to_nat(nx), P, hnx, Q.b.nx(P, G, a, nx, fi, im, pg, lm, inp, on, hB))
      +ea = fld.nat(i, k, P, W, hW, hP, hi, hk4)
      +h16 = N.le_rw_r(16n, Nat.add(O(k), N.D(4n, I)), T, Equal.sym(Nat, T, Nat.add(O(k), N.D(4n, I)), ea),
        N.le_trans(16n, N.D(4n, U32.to_nat(fi)), Nat.add(O(k), N.D(4n, I)),
          inv.fi16(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI),
          N.le_trans(N.D(4n, U32.to_nat(fi)), N.D(4n, I), Nat.add(O(k), N.D(4n, I)), M.D_mono(4n, U32.to_nat(fi), I, hfi), N.le_add_l(O(k), N.D(4n, I)))))
      +s_in = N.le_rw_r(Nat.add(L, A), Nat.add(O(k), N.D(4n, I)), T, Equal.sym(Nat, T, Nat.add(O(k), N.D(4n, I)), ea),
        N.le_trans(Nat.add(L, A), N.D(4n, I), Nat.add(O(k), N.D(4n, I)),
          N.le_trans(Nat.add(L, A), N.D(4n, U32.to_nat(fi)), N.D(4n, I),
            N.le_rw_l(Nat.add(A, L), Nat.add(L, A), N.D(4n, U32.to_nat(fi)), Z.add.comm(A, L), Q.b.efi(P, G, a, nx, fi, im, pg, lm, inp, on, hB)),
            M.D_mono(4n, U32.to_nat(fi), I, hfi)),
          N.le_add_l(O(k), N.D(4n, I))))
      +s_out = N.le_rw_l(4n+Nat.add(O(k), N.D(4n, I)), 4n+T, N.D(4n, U32.to_nat(nx)),
        Equal.cong(Nat, Nat, z => 4n+z, Nat.add(O(k), N.D(4n, I)), T, Equal.sym(Nat, T, Nat.add(O(k), N.D(4n, I)), ea)),
        N.le_trans(4n+Nat.add(O(k), N.D(4n, I)), N.D(4n, 1n+I), N.D(4n, U32.to_nat(nx)), fend(I, O(k), hk4), M.D_mono(4n, 1n+I, U32.to_nat(nx), hnx)))
      inv.store.go(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, i, k, x, hk, hi, h16, Inl{s_in}, s_out)

def inv.store(+P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes, +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +i: U32, +k: Nat, +x: U32, +hk: {Nat.is_le(k, 3n) == True{} : Bool}, +hc: {Cr.Cir.is_cell(i, im, fi, nx) == True{} : Bool}) ->
  Q.Inv(P, G, a, n, Cr.Cir.Cells.set(cl, i, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cl, i), x)), fr, nx, fi, im, pg, lm, inp, ou, on,
    Wa.Wasm.write32(m, Q.at.f(i, k), x)):
  inv.store.if(Bool.and(Bool.not(U32.is_zero(i)), U32.is_le(i, im)), P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI,
    W, hW, hP, hG, i, k, x, hk, {==}, hc)

# Overwriting the same key in Cir.Cells
def cs.over(+n: Nat, +w: Word(n), +m: Cr.Cir.Cells, +a: Cr.Cir.Cell, +b: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.set.at(n, w, Cr.Cir.Cells.set.at(n, w, m, a), b) == Cr.Cir.Cells.set.at(n, w, m, b) : Cr.Cir.Cells}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          match m:
            case Cr.Cir.Cells.node{+lo, +hi}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, hi},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, lo, a), b), Cr.Cir.Cells.set.at(p, t, lo, b), cs.over(p, t, lo, a, b))
            case Cr.Cir.Cells.none{}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, Cr.Cir.Cells.none{}},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, a), b), Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, b), cs.over(p, t, Cr.Cir.Cells.none{}, a, b))
            case Cr.Cir.Cells.one{+x}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, Cr.Cir.Cells.none{}},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, a), b), Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, b), cs.over(p, t, Cr.Cir.Cells.none{}, a, b))
        case WCon{True{}, +t}:
          match m:
            case Cr.Cir.Cells.node{+lo, +hi}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{lo, z},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, hi, a), b), Cr.Cir.Cells.set.at(p, t, hi, b), cs.over(p, t, hi, a, b))
            case Cr.Cir.Cells.none{}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{Cr.Cir.Cells.none{}, z},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, a), b), Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, b), cs.over(p, t, Cr.Cir.Cells.none{}, a, b))
            case Cr.Cir.Cells.one{+x}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{Cr.Cir.Cells.none{}, z},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, a), b), Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, b), cs.over(p, t, Cr.Cir.Cells.none{}, a, b))

def cells.over(+m: Cr.Cir.Cells, +i: U32, +a: Cr.Cir.Cell, +b: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, i, a), i, b) == Cr.Cir.Cells.set(m, i, b) : Cr.Cir.Cells}:
  match i:
    case U32{+w}:
      cs.over(32n, w, m, a, b)

def cell.set4(c: Cr.Cir.Cell, +v0: U32, +v1: U32, +v2: U32, +v3: U32) ->
  {Cr.Cir.Cell.set(3n, Cr.Cir.Cell.set(2n, Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, c, v0), v1), v2), v3) == Cr.Cir.Cell{v0, v1, v2, v3} : Cr.Cir.Cell}:
  match c:
    case Cr.Cir.Cell{_, _, _, _}:
      {==}

# Writing all 4 fields of an existing cell (used by make on free-list reuse and bump)
def inv.set4(+P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +i: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +hc: {Cr.Cir.is_cell(i, im, fi, nx) == True{} : Bool}) ->
  Q.Inv(P, G, a, n, Cr.Cir.Cells.set(cl, i, Cr.Cir.Cell{v0, v1, v2, v3}), fr, nx, fi, im, pg, lm, inp, ou, on,
    Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m, Q.at.f(i, 0n), v0), Q.at.f(i, 1n), v1), Q.at.f(i, 2n), v2), Q.at.f(i, 3n), v3)):
  +c0 = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cl, i), v0)
  +cl0 = Cr.Cir.Cells.set(cl, i, c0)
  +m0 = Wa.Wasm.write32(m, Q.at.f(i, 0n), v0)
  +h0 = inv.store(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, i, 0n, v0, {==}, hc)
  +c1 = Cr.Cir.Cell.set(1n, c0, v1)
  +cl1 = Cr.Cir.Cells.set(cl, i, c1)
  +m1 = Wa.Wasm.write32(m0, Q.at.f(i, 1n), v1)
  +h1a = inv.store(P, G, a, n, cl0, fr, nx, fi, im, pg, lm, inp, ou, on, m0, h0, W, hW, hP, hG, i, 1n, v1, {==}, hc)
  +e1 = Equal.trans(Cr.Cir.Cells,
    Cr.Cir.Cells.set(cl0, i, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(cl0, i), v1)), Cr.Cir.Cells.set(cl0, i, c1), cl1,
    Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(cl0, i, Cr.Cir.Cell.set(1n, z, v1)), Cr.Cir.Cells.get(cl0, i), c0, cells.same(cl, i, c0)),
    cells.over(cl, i, c0, c1))
  +h1 = {(%e1 : Q.Inv(P, G, a, n, _, fr, nx, fi, im, pg, lm, inp, ou, on, m1); h1a) : Q.Inv(P, G, a, n, cl1, fr, nx, fi, im, pg, lm, inp, ou, on, m1)}
  +c2 = Cr.Cir.Cell.set(2n, c1, v2)
  +cl2 = Cr.Cir.Cells.set(cl, i, c2)
  +m2 = Wa.Wasm.write32(m1, Q.at.f(i, 2n), v2)
  +h2a = inv.store(P, G, a, n, cl1, fr, nx, fi, im, pg, lm, inp, ou, on, m1, h1, W, hW, hP, hG, i, 2n, v2, {==}, hc)
  +e2 = Equal.trans(Cr.Cir.Cells,
    Cr.Cir.Cells.set(cl1, i, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(cl1, i), v2)), Cr.Cir.Cells.set(cl1, i, c2), cl2,
    Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(cl1, i, Cr.Cir.Cell.set(2n, z, v2)), Cr.Cir.Cells.get(cl1, i), c1, cells.same(cl, i, c1)),
    cells.over(cl, i, c1, c2))
  +h2 = {(%e2 : Q.Inv(P, G, a, n, _, fr, nx, fi, im, pg, lm, inp, ou, on, m2); h2a) : Q.Inv(P, G, a, n, cl2, fr, nx, fi, im, pg, lm, inp, ou, on, m2)}
  +c3 = Cr.Cir.Cell.set(3n, c2, v3)
  +cl3 = Cr.Cir.Cells.set(cl, i, Cr.Cir.Cell{v0, v1, v2, v3})
  +m3 = Wa.Wasm.write32(m2, Q.at.f(i, 3n), v3)
  +h3a = inv.store(P, G, a, n, cl2, fr, nx, fi, im, pg, lm, inp, ou, on, m2, h2, W, hW, hP, hG, i, 3n, v3, {==}, hc)
  +e3 = Equal.trans(Cr.Cir.Cells,
    Cr.Cir.Cells.set(cl2, i, Cr.Cir.Cell.set(3n, Cr.Cir.Cells.get(cl2, i), v3)), Cr.Cir.Cells.set(cl2, i, c3), cl3,
    Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(cl2, i, Cr.Cir.Cell.set(3n, z, v3)), Cr.Cir.Cells.get(cl2, i), c2, cells.same(cl, i, c2)),
    Equal.trans(Cr.Cir.Cells, Cr.Cir.Cells.set(cl2, i, c3), Cr.Cir.Cells.set(cl, i, c3), cl3,
      cells.over(cl, i, c2, c3),
      Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(cl, i, z), c3, Cr.Cir.Cell{v0, v1, v2, v3},
        cell.set4(Cr.Cir.Cells.get(cl, i), v0, v1, v2, v3))))
  %e3 : Q.Inv(P, G, a, n, _, fr, nx, fi, im, pg, lm, inp, ou, on, m3)
  h3a

# Releasing cell i: f0 := 46, f1 := fr, mem[8] := i
def inv.release(+P: Nat, +G: Nat, +a: U32, +n: U32, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32,
  +inp: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +m: Wa.Wasm.Bytes,
  +hI: Q.Inv(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m),
  +W: Nat, +hW: {W == Z.H.W(32n) : Nat}, +hP: {N.D(4n, P) == W : Nat}, +hG: {N.D(16n, G) == W : Nat},
  +i: U32, +hc: {Cr.Cir.is_cell(i, im, fi, nx) == True{} : Bool}) ->
  Q.Inv(P, G, a, n, Cr.Cir.Cells.set(cl, i, Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cl, i), 46), fr)),
    i, nx, fi, im, pg, lm, inp, ou, on,
    Wa.Wasm.write32(Wa.Wasm.write32(Wa.Wasm.write32(m, Q.at.f(i, 0n), 46), Q.at.f(i, 1n), fr), 8, i)):
  +c1 = Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cl, i), 46)
  +cl1 = Cr.Cir.Cells.set(cl, i, c1)
  +m1 = Wa.Wasm.write32(m, Q.at.f(i, 0n), 46)
  +h1 = inv.store(P, G, a, n, cl, fr, nx, fi, im, pg, lm, inp, ou, on, m, hI, W, hW, hP, hG, i, 0n, 46, {==}, hc)
  +h2 = inv.store(P, G, a, n, cl1, fr, nx, fi, im, pg, lm, inp, ou, on, m1, h1, W, hW, hP, hG, i, 1n, fr, {==}, hc)
  +m2 = Wa.Wasm.write32(m1, Q.at.f(i, 1n), fr)
  +c2 = Cr.Cir.Cell.set(1n, c1, fr)
  +ecl = Equal.trans(Cr.Cir.Cells,
    Cr.Cir.Cells.set(cl1, i, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(cl1, i), fr)),
    Cr.Cir.Cells.set(cl1, i, c2),
    Cr.Cir.Cells.set(cl, i, c2),
    Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(cl1, i, Cr.Cir.Cell.set(1n, z, fr)), Cr.Cir.Cells.get(cl1, i), c1, cells.same(cl, i, c1)),
    cells.over(cl, i, c1, c2))
  +h2b = {(%ecl : Q.Inv(P, G, a, n, _, fr, nx, fi, im, pg, lm, inp, ou, on, m2); h2) :
    Q.Inv(P, G, a, n, Cr.Cir.Cells.set(cl, i, c2), fr, nx, fi, im, pg, lm, inp, ou, on, m2)}
  inv.write8(P, G, a, n, Cr.Cir.Cells.set(cl, i, c2), fr, i, nx, fi, im, pg, lm, inp, ou, on, m2, h2b, W, hW, hP, hG)
