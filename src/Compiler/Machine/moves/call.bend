# compiler: layer B7, the proofs of the redexes and the calls
# ===========================================================
#
# One def per law of moves/spec.bend for M.redex (λ, Prj, Mat, and a call by
# M.call: the walk, the copy of its leaf, the frames of the arguments left)
# and for M.ev's Ref. M.call has no routine law (its loops move the arguments
# left into frames and release wenv): its run is proven here, once, as a
# helper that the call moves share. A body that is ?TODO is open.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../../Cir/simulation_memory_bytes.bend as SB
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ../routines/spec.bend as R
import ../memory/spec.bend as Me
import ./spec.bend as Mv
# import ../logic/impl.bend as LgP
# import ../header/impl.bend as HsP
# import ../canon/impl.bend as CP
# import ../am/impl.bend as AP
# import ../heap/view.bend as HpV
# import ../heap/count.bend as HpC
# import ../image/impl.bend as IP
# import ../routines/prims.bend as RP
# import ../routines/nth.bend as RN
# import ../routines/dec.bend as RD
# import ../routines/copy.bend as RC
# import ../routines/walk.bend as RW
# import ../routines/out.bend as RO
# import ../routines/input.bend as RI
# import ../memory/impl.bend as MeP

# =============================================================================
# Section 1: Basic Bool, Maybe, Nat, U32, List helpers
# =============================================================================

def cl.fromT(b: Bool, h: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, h)

def cl.or_elim_f(a: Bool, -b: Bool, +ha: {a == False{} : Bool}, +h: {Bool.or(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.bool.tf({b == True{} : Bool}, ha)

def cl.or_elim(a: Bool, b: Bool, -G: Type, +h: {Bool.or(a, b) == True{} : Bool},
  fa: @+ha: {a == True{} : Bool} -> G, fb: @+hb: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      fa({==})
    case False{}:
      fb(h)

def cl.or_fl(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      h

def cl.or_fr(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.bool.tf({b == False{} : Bool}, h)

def cl.or_assoc(a: Bool, b: Bool, c: Bool) -> {Bool.or(a, Bool.or(b, c)) == Bool.or(Bool.or(a, b), c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def cl.not_f_inv(a: Bool, +h: {Bool.not(a) == False{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.bool.tf({False{} == True{} : Bool}, h)

def cl.beq_eq(a: Bool, b: Bool, +h: {Hp.V.beq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.bool.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)

def cl.beq_refl(a: Bool) -> {Hp.V.beq(a, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def cl.some_eq(-A: Data, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, a), Some{a}, Some{b}, e)

def cl.none_ne_some(-A: Data, -G: Type, +a: A, +e: {None{} == Some{a} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%e : K.maybe.T(A, _); Unit{}))

def cl.mb_eq(r: Maybe<&2, U32>, +v: U32, +h: {I.Mb.is(r, v) == True{} : Bool}) -> {r == Some{v} : Maybe<&2, U32>}:
  match r:
    case Some{+u}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, u, v, SB.U32.eq(u, v, h))
    case None{}:
      K.bool.ff({None{} == Some{v} : Maybe<&2, U32>}, h)

# Nat arithmetic
# --------------

def cl.le_refl(+a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  cl.fromT(Nat.is_le(a, a), N.le_refl(a))

def cl.le_trans(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool}, +h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(a, c) == True{} : Bool}:
  cl.fromT(Nat.is_le(a, c), N.le_trans(a, b, c, N.toLe(a, b, h1), N.toLe(b, c, h2)))

def cl.le_add_l(a: Nat, b: Nat, c: Nat, h: N.Le(a, b)) -> N.Le(Nat.add(a, c), Nat.add(b, c)):
  match a b:
    case 0n _:
      N.le_add_l(b, c)
    case 1n+p 0n:
      Empty.absurd(N.Le(1n+Nat.add(p, c), c), h)
    case 1n+p 1n+q:
      cl.le_add_l(p, q, c, h)

def cl.le_add_r(a: Nat, b: Nat, c: Nat, h: N.Le(b, c)) -> N.Le(Nat.add(a, b), Nat.add(a, c)):
  match a:
    case 0n:
      h
    case 1n+p:
      cl.le_add_r(p, b, c, h)

def cl.le_add_both(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: N.Le(a, b), h2: N.Le(c, d)) -> N.Le(Nat.add(a, c), Nat.add(b, d)):
  N.le_trans(Nat.add(a, c), Nat.add(b, c), Nat.add(b, d), cl.le_add_l(a, b, c, h1), cl.le_add_r(b, c, d, h2))

def cl.le_add(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool}, +h2: {Nat.is_le(c, d) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}:
  cl.fromT(Nat.is_le(Nat.add(a, c), Nat.add(b, d)), cl.le_add_both(a, b, c, d, N.toLe(a, b, h1), N.toLe(c, d, h2)))

def cl.le_double(a: Nat, b: Nat, h: N.Le(a, b)) -> N.Le(Nat.double(a), Nat.double(b)):
  match a b:
    case 0n _:
      N.le_zero(Nat.double(b))
    case 1n+p 0n:
      Empty.absurd(N.Le(Nat.double(1n+p), 0n), h)
    case 1n+p 1n+q:
      cl.le_double(p, q, h)

def cl.le_double_inv(a: Nat, b: Nat, h: N.Le(Nat.double(a), Nat.double(b))) -> N.Le(a, b):
  match a b:
    case 0n _:
      N.le_zero(b)
    case 1n+p 0n:
      Empty.absurd(N.Le(1n+p, 0n), h)
    case 1n+p 1n+q:
      cl.le_double_inv(p, q, h)

def cl.le_zero(+b: Nat) -> {Nat.is_le(0n, b) == True{} : Bool}:
  cl.fromT(Nat.is_le(0n, b), N.le_zero(b))

def cl.le_max_l(+a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n _:
      cl.le_zero(b)
    case 1n+p 0n:
      cl.le_refl(p)
    case 1n+p 1n+q:
      cl.le_max_l(p, q)

def cl.le_max_r(+a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n _:
      cl.le_refl(b)
    case 1n+p 0n:
      cl.le_zero(1n+p)
    case 1n+p 1n+q:
      cl.le_max_r(p, q)

def cl.max_le(a: Nat, b: Nat, c: Nat, +ha: {Nat.is_le(a, c) == True{} : Bool}, +hb: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(Nat.max(a, b), c) == True{} : Bool}:
  match a b:
    case 0n _:
      hb
    case 1n+p 0n:
      ha
    case 1n+p 1n+q:
      match c:
        case 0n:
          K.bool.ff({Nat.is_le(1n+Nat.max(p, q), 0n) == True{} : Bool}, ha)
        case 1n+r:
          cl.max_le(p, q, r, ha, hb)

def cl.max_mono(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +h1: {Nat.is_le(a, c) == True{} : Bool}, +h2: {Nat.is_le(b, d) == True{} : Bool}) ->
  {Nat.is_le(Nat.max(a, b), Nat.max(c, d)) == True{} : Bool}:
  cl.max_le(a, b, Nat.max(c, d),
    cl.le_trans(a, c, Nat.max(c, d), h1, cl.le_max_l(c, d)),
    cl.le_trans(b, d, Nat.max(c, d), h2, cl.le_max_r(c, d)))

def cl.max_zero_r(a: Nat) -> {Nat.max(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      {==}

def cl.add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, N.add_zero(b))
    case 1n+p:
      %Equal.sym(Nat, Nat.add(p, b), Nat.add(b, p), cl.add_comm(p, b)) : {1n+_ == Nat.add(b, 1n+p) : Nat}
      Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), N.add_succ_r(b, p))

def cl.add_assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), cl.add_assoc(p, b, c))

def cl.le_mul_l(+k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(k, a), Nat.mul(k, b)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      cl.le_add(a, b, Nat.mul(p, a), Nat.mul(p, b), h, cl.le_mul_l(p, a, b, h))

def cl.sub_zero(b: Nat) -> {Nat.sub(b, 0n) == b : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+q:
      {==}

def cl.sub_add(+a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      K.bool.ff({1n+Nat.add(p, 0n) == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, Nat.sub(q, p)), q, cl.sub_add(p, q, h))

def cl.sub_succ_l(+a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.sub(1n+b, a) == 1n+Nat.sub(b, a) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      K.bool.ff({Nat.sub(0n, p) == 1n+0n : Nat}, h)
    case 1n+p 1n+q:
      cl.sub_succ_l(p, q, h)

def cl.sub_le_of_le_add(+a: Nat, +b: Nat, +c: Nat, +h: {Nat.is_le(a, Nat.add(b, c)) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(a, b), c) == True{} : Bool}:
  match a b:
    case 0n _:
      cl.le_zero(c)
    case 1n+p 0n:
      h
    case 1n+p 1n+q:
      cl.sub_le_of_le_add(p, q, c, h)

def cl.le_sub_mono(c: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(a, c), Nat.sub(b, c)) == True{} : Bool}:
  match c a b:
    case 0n 0n _:
      cl.le_zero(Nat.sub(b, 0n))
    case 0n 1n+p 0n:
      K.bool.ff({Nat.is_le(1n+p, 0n) == True{} : Bool}, h)
    case 0n 1n+p 1n+q:
      h
    case 1n+k 0n _:
      cl.le_zero(Nat.sub(b, 1n+k))
    case 1n+k 1n+p 0n:
      K.bool.ff({Nat.is_le(Nat.sub(p, k), 0n) == True{} : Bool}, h)
    case 1n+k 1n+p 1n+q:
      cl.le_sub_mono(k, p, q, h)

def cl.sub_max(c: Nat, +a: Nat, +b: Nat) -> {Nat.sub(Nat.max(a, b), c) == Nat.max(Nat.sub(a, c), Nat.sub(b, c)) : Nat}:
  match c a b:
    case 0n 0n 0n:
      {==}
    case 0n 0n 1n+q:
      {==}
    case 0n 1n+p 0n:
      {==}
    case 0n 1n+p 1n+q:
      {==}
    case 1n+k 0n 0n:
      {==}
    case 1n+k 0n 1n+q:
      {==}
    case 1n+k 1n+p 0n:
      Equal.sym(Nat, Nat.max(Nat.sub(p, k), 0n), Nat.sub(p, k), cl.max_zero_r(Nat.sub(p, k)))
    case 1n+k 1n+p 1n+q:
      cl.sub_max(k, p, q)

def cl.sub_add_cancel(+a: Nat, +b: Nat) -> {Nat.sub(Nat.add(a, b), a) == b : Nat}:
  match a:
    case 0n:
      cl.sub_zero(b)
    case 1n+p:
      cl.sub_add_cancel(p, b)

def cl.lt_of_le_succ(a: Nat, b: Nat, +h: {Nat.is_le(1n+a, b) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      h
    case 1n+p 1n+q:
      cl.lt_of_le_succ(p, q, h)

def cl.le_succ_of_lt(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(1n+a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+q:
      cl.le_zero(q)
    case 1n+p 0n:
      h
    case 1n+p 1n+q:
      cl.le_succ_of_lt(p, q, h)

def cl.lt_le(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_lt(a, c) == True{} : Bool}:
  cl.lt_of_le_succ(a, c, cl.le_trans(1n+a, b, c, cl.le_succ_of_lt(a, b, h1), h2))

def cl.le_of_lt(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  cl.fromT(Nat.is_le(a, b), N.weaken(a, b, N.toLe(1n+a, b, cl.le_succ_of_lt(a, b, h))))

# U32 helpers
# -----------

def cl.u32_eq_ok(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  SB.U32.eq(a, b, h)

def cl.word_cmp_refl(+n: Nat, +a: Word(n)) -> {Word.cmp(n, a, a) == EQ{} : Cmp}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          %Equal.sym(Cmp, Word.cmp(p, at, at), EQ{}, cl.word_cmp_refl(p, at)) :
            {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
          {==}
        case WCon{True{}, +at}:
          %Equal.sym(Cmp, Word.cmp(p, at, at), EQ{}, cl.word_cmp_refl(p, at)) :
            {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
          {==}

def cl.u32_eq_refl(+a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{+w}:
      Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, w, w), EQ{}, cl.word_cmp_refl(32n, w))

def cl.u32_eq_sym(+a: U32, +b: U32) -> {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool}:
  K.bool.case(U32.is_eq(a, b), {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool},
    +ht =>
      +e = cl.u32_eq_ok(a, b, ht)
      %e : {U32.is_eq(a, _) == U32.is_eq(_, a) : Bool}
      {==},
    +hf =>
      K.bool.case(U32.is_eq(b, a), {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool},
        +ht2 =>
          +e = cl.u32_eq_ok(b, a, ht2)
          +h1 = Equal.trans(Bool, True{}, U32.is_eq(b, b), U32.is_eq(a, b),
            Equal.sym(Bool, U32.is_eq(b, b), True{}, cl.u32_eq_refl(b)),
            Equal.cong(U32, Bool, z => U32.is_eq(z, b), b, a, e))
          K.bool.tf2({U32.is_eq(a, b) == U32.is_eq(b, a) : Bool}, U32.is_eq(a, b), Equal.sym(Bool, True{}, U32.is_eq(a, b), h1), hf),
        +hf2 =>
          Equal.trans(Bool, U32.is_eq(a, b), False{}, U32.is_eq(b, a), hf, Equal.sym(Bool, U32.is_eq(b, a), False{}, hf2))))

def cl.u32_ne_of_eq_f(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_ne(a, b) == True{} : Bool}:
  K.bool.not_f(U32.is_eq(a, b), h)

def cl.u32_eq_f_of_ne(+a: U32, +b: U32, +h: {U32.is_ne(a, b) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  K.bool.not_t(U32.is_eq(a, b), h)

def cl.cmp_lt_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: N.T(Cmp.is_lt(c))) -> N.Le(1n+x, y):
  match c:
    case LT{}:
      h
    case EQ{}:
      Empty.absurd(N.Le(1n+x, y), e)
    case GT{}:
      Empty.absurd(N.Le(1n+x, y), e)

def cl.u32_lt_nat(+a: U32, +b: U32, +e: {U32.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  cl.lt_of_le_succ(U32.to_nat(a), U32.to_nat(b),
    cl.fromT(Nat.is_le(1n+U32.to_nat(a), U32.to_nat(b)),
      cl.cmp_lt_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_lt(a, b), e))))

def cl.u32_le_nat(+a: U32, +b: U32, +e: {U32.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  cl.fromT(Nat.is_le(U32.to_nat(a), U32.to_nat(b)),
    N.rel_le(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_le(a, b), e)))

def cl.cmp_of_le(c: Cmp, +x: Nat, +y: Nat, hr: N.Rel(c, x, y), hl: N.Le(x, y)) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, hr, hl)))

def cl.nat_le_u32(+a: U32, +b: U32, +h: {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_le(a, b) == True{} : Bool}:
  cl.cmp_of_le(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toLe(U32.to_nat(a), U32.to_nat(b), h))

def cl.cmp_of_lt(c: Cmp, +x: Nat, +y: Nat, hr: N.Rel(c, x, y), hl: N.Le(1n+x, y)) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, hr), hl)))
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, hr, N.weaken(x, y, hl))))

def cl.nat_lt_u32(+a: U32, +b: U32, +h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_lt(a, b) == True{} : Bool}:
  cl.cmp_of_lt(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toLe(1n+U32.to_nat(a), U32.to_nat(b), cl.le_succ_of_lt(U32.to_nat(a), U32.to_nat(b), h)))

def cl.u32_ne_of_lt(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  K.bool.case(U32.is_eq(a, b), {U32.is_eq(a, b) == False{} : Bool},
    +he =>
      +eq = cl.u32_eq_ok(a, b, he)
      +hl = cl.le_succ_of_lt(U32.to_nat(a), U32.to_nat(b), cl.u32_lt_nat(a, b, h))
      Empty.absurd({U32.is_eq(a, b) == False{} : Bool},
        N.not_succ_le(U32.to_nat(a), N.le_rw_r(1n+U32.to_nat(a), U32.to_nat(b), U32.to_nat(a),
          Equal.cong(U32, Nat, z => U32.to_nat(z), b, a, Equal.sym(U32, a, b, eq)), N.toLe(1n+U32.to_nat(a), U32.to_nat(b), hl)))),
    +hf => hf)

def cl.u32_lt_trans(+a: U32, +b: U32, +c: U32, +h1: {U32.is_lt(a, b) == True{} : Bool}, +h2: {U32.is_lt(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  cl.nat_lt_u32(a, c, cl.lt_le(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), cl.u32_lt_nat(a, b, h1), cl.le_of_lt(U32.to_nat(b), U32.to_nat(c), cl.u32_lt_nat(b, c, h2))))

def cl.u32_le_lt(+a: U32, +b: U32, +c: U32, +h1: {U32.is_le(a, b) == True{} : Bool}, +h2: {U32.is_lt(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  cl.nat_lt_u32(a, c, cl.lt_of_le_succ(U32.to_nat(a), U32.to_nat(c),
    cl.le_trans(1n+U32.to_nat(a), 1n+U32.to_nat(b), U32.to_nat(c), cl.u32_le_nat(a, b, h1),
      cl.le_succ_of_lt(U32.to_nat(b), U32.to_nat(c), cl.u32_lt_nat(b, c, h2)))))

def cl.u32_lt_le(+a: U32, +b: U32, +c: U32, +h1: {U32.is_lt(a, b) == True{} : Bool}, +h2: {U32.is_le(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  cl.nat_lt_u32(a, c, cl.lt_le(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), cl.u32_lt_nat(a, b, h1), cl.u32_le_nat(b, c, h2)))

def cl.u32_le_trans(+a: U32, +b: U32, +c: U32, +h1: {U32.is_le(a, b) == True{} : Bool}, +h2: {U32.is_le(b, c) == True{} : Bool}) ->
  {U32.is_le(a, c) == True{} : Bool}:
  cl.nat_le_u32(a, c, cl.le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), cl.u32_le_nat(a, b, h1), cl.u32_le_nat(b, c, h2)))

def cl.word_ones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, cl.word_ones(p)}

def cl.cmp_le_ft(c: Cmp, +h: {Cmp.is_le(c) == True{} : Bool}) -> {Cmp.is_le(Word.cmp.fin(False{}, True{}, c)) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      h

def cl.cmp_le_tt(c: Cmp, +h: {Cmp.is_le(c) == True{} : Bool}) -> {Cmp.is_le(Word.cmp.fin(True{}, True{}, c)) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      h

def cl.cmp_lt_tt_inv(c: Cmp, +h: {Cmp.is_lt(Word.cmp.fin(True{}, True{}, c)) == True{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      h
    case GT{}:
      h

def cl.word_le_ones_cmp(+n: Nat, +w: Word(n)) -> {Cmp.is_le(Word.cmp(n, w, cl.word_ones(n))) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          cl.cmp_le_ft(Word.cmp(p, t, cl.word_ones(p)), cl.word_le_ones_cmp(p, t))
        case WCon{True{}, +t}:
          cl.cmp_le_tt(Word.cmp(p, t, cl.word_ones(p)), cl.word_le_ones_cmp(p, t))

def cl.u32_le_max(+a: U32) -> {U32.is_le(a, 4294967295) == True{} : Bool}:
  match a:
    case U32{+w}:
      cl.word_le_ones_cmp(32n, w)

def cl.word_inc_nat_cmp(+n: Nat, +w: Word(n), +h: {Cmp.is_lt(Word.cmp(n, w, cl.word_ones(n))) == True{} : Bool}) ->
  {Word.to_nat(n, Word.inc(n, w)) == 1n+Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          K.bool.ff({0n == 1n : Nat}, h)
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          {==}
        case WCon{True{}, +t}:
          +hp = cl.cmp_lt_tt_inv(Word.cmp(p, t, cl.word_ones(p)), h)
          %Equal.sym(Nat, Word.to_nat(p, Word.inc(p, t)), 1n+Word.to_nat(p, t), cl.word_inc_nat_cmp(p, t, hp)) :
            {Nat.double(_) == 1n+(1n+Nat.double(Word.to_nat(p, t))) : Nat}
          {==}

def cl.u32_inc_nat(+a: U32, +h: {U32.is_lt(a, 4294967295) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a:
    case U32{+w}:
      cl.word_inc_nat_cmp(32n, w, h)

def cl.u32_inc_nat_214(+a: U32, +h: {U32.is_le(a, 214748364) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  cl.u32_inc_nat(a, cl.u32_le_lt(a, 214748364, 4294967295, h, {==}))

def cl.u32_lt_inc(+a: U32, +h: {U32.is_le(a, 214748364) == True{} : Bool}) -> {U32.is_lt(a, U32.inc(a)) == True{} : Bool}:
  cl.nat_lt_u32(a, U32.inc(a),
    (%Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), cl.u32_inc_nat_214(a, h)) :
      {Nat.is_lt(U32.to_nat(a), _) == True{} : Bool}; cl.lt_of_le_succ(U32.to_nat(a), 1n+U32.to_nat(a), cl.le_refl(1n+U32.to_nat(a)))))

def cl.u32_eq_of_nat_eq(c: Cmp, +x: Nat, +y: Nat, hr: N.Rel(c, x, y), +e: {x == y : Nat}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case EQ{}:
      {==}
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, e), hr)))
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_rw_r(1n+y, x, y, e, hr)))

def cl.u32_of_to_nat_eq(+a: U32, +b: U32, +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  cl.u32_eq_ok(a, b, cl.u32_eq_of_nat_eq(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e))

# List & Mem & nodup & remove helpers
# -----------------------------------

def cl.mem_app(+xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32) ->
  {K.Mem(List.append(&2, U32, xs, ys), c) == Bool.or(K.Mem(xs, c), K.Mem(ys, c)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Bool, K.Mem(List.append(&2, U32, rest, ys), c), Bool.or(K.Mem(rest, c), K.Mem(ys, c)), cl.mem_app(rest, ys, c)) :
        {Bool.or(U32.is_eq(x, c), _) == Bool.or(Bool.or(U32.is_eq(x, c), K.Mem(rest, c)), K.Mem(ys, c)) : Bool}
      cl.or_assoc(U32.is_eq(x, c), K.Mem(rest, c), K.Mem(ys, c))

def cl.len_app(-A: Data, xs: List<&2, A>, ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.append(&2, A, rest, ys)),
        Nat.add(List.length(&2, A, rest), List.length(&2, A, ys)), cl.len_app(A, rest, ys))

def cl.app_nil_r(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, []) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z}, List.append(&2, A, rest, []), rest, cl.app_nil_r(A, rest))

def cl.remove(xs: List<&2, U32>, +c: U32) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{+x, +rest}:
      Bool.pick(List<&2, U32>, U32.is_eq(x, c), rest, Con{x, cl.remove(rest, c)})

def cl.remove_mem_ne(+xs: List<&2, U32>, +c: U32, +y: U32, +hne: {U32.is_eq(c, y) == False{} : Bool}) ->
  {K.Mem(cl.remove(xs, c), y) == K.Mem(xs, y) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.bool.case(U32.is_eq(x, c),
        {K.Mem(Bool.pick(List<&2, U32>, U32.is_eq(x, c), rest, Con{x, cl.remove(rest, c)}), y) == Bool.or(U32.is_eq(x, y), K.Mem(rest, y)) : Bool},
        +he =>
          +ex = cl.u32_eq_ok(x, c, he)
          %Equal.sym(Bool, U32.is_eq(x, c), True{}, he) :
            {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{x, cl.remove(rest, c)}), y) == Bool.or(U32.is_eq(x, y), K.Mem(rest, y)) : Bool}
          %Equal.sym(U32, x, c, ex) : {K.Mem(rest, y) == Bool.or(U32.is_eq(_, y), K.Mem(rest, y)) : Bool}
          %Equal.sym(Bool, U32.is_eq(c, y), False{}, hne) : {K.Mem(rest, y) == Bool.or(_, K.Mem(rest, y)) : Bool}
          {==},
        +hf =>
          %Equal.sym(Bool, U32.is_eq(x, c), False{}, hf) :
            {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{x, cl.remove(rest, c)}), y) == Bool.or(U32.is_eq(x, y), K.Mem(rest, y)) : Bool}
          Equal.cong(Bool, Bool, z => Bool.or(U32.is_eq(x, y), z), K.Mem(cl.remove(rest, c), y), K.Mem(rest, y), cl.remove_mem_ne(rest, c, y, hne)))

def cl.remove_mem_self(+xs: List<&2, U32>, +c: U32, +hnd: {Hp.V.nodup(xs) == True{} : Bool}) ->
  {K.Mem(cl.remove(xs, c), c) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hx = K.bool.not_t(K.Mem(rest, x), K.bool.and_l(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), hnd))
      +hr = K.bool.and_r(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), hnd)
      K.bool.case(U32.is_eq(x, c),
        {K.Mem(Bool.pick(List<&2, U32>, U32.is_eq(x, c), rest, Con{x, cl.remove(rest, c)}), c) == False{} : Bool},
        +he =>
          +ex = cl.u32_eq_ok(x, c, he)
          %Equal.sym(Bool, U32.is_eq(x, c), True{}, he) :
            {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{x, cl.remove(rest, c)}), c) == False{} : Bool}
          %ex : {K.Mem(rest, _) == False{} : Bool}
          hx,
        +hf =>
          %Equal.sym(Bool, U32.is_eq(x, c), False{}, hf) :
            {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{x, cl.remove(rest, c)}), c) == False{} : Bool}
          K.bool.or_f(U32.is_eq(x, c), K.Mem(cl.remove(rest, c), c), hf, cl.remove_mem_self(rest, c, hr)))

def cl.remove_nodup(+xs: List<&2, U32>, +c: U32, +hnd: {Hp.V.nodup(xs) == True{} : Bool}) ->
  {Hp.V.nodup(cl.remove(xs, c)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hx = K.bool.not_t(K.Mem(rest, x), K.bool.and_l(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), hnd))
      +hr = K.bool.and_r(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), hnd)
      K.bool.case(U32.is_eq(x, c),
        {Hp.V.nodup(Bool.pick(List<&2, U32>, U32.is_eq(x, c), rest, Con{x, cl.remove(rest, c)})) == True{} : Bool},
        +he =>
          %Equal.sym(Bool, U32.is_eq(x, c), True{}, he) :
            {Hp.V.nodup(Bool.pick(List<&2, U32>, _, rest, Con{x, cl.remove(rest, c)})) == True{} : Bool}
          hr,
        +hf =>
          %Equal.sym(Bool, U32.is_eq(x, c), False{}, hf) :
            {Hp.V.nodup(Bool.pick(List<&2, U32>, _, rest, Con{x, cl.remove(rest, c)})) == True{} : Bool}
          +hcx = Equal.trans(Bool, U32.is_eq(c, x), U32.is_eq(x, c), False{}, cl.u32_eq_sym(c, x), hf)
          +hmx = Equal.trans(Bool, K.Mem(cl.remove(rest, c), x), K.Mem(rest, x), False{}, cl.remove_mem_ne(rest, c, x, hcx), hx)
          K.bool.and_i(Bool.not(K.Mem(cl.remove(rest, c), x)), Hp.V.nodup(cl.remove(rest, c)),
            K.bool.not_f(K.Mem(cl.remove(rest, c), x), hmx), cl.remove_nodup(rest, c, hr)))

def cl.remove_len(+xs: List<&2, U32>, +c: U32, +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {1n+List.length(&2, U32, cl.remove(xs, c)) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      K.bool.ff({1n == 0n : Nat}, hm)
    case Con{+x, +rest}:
      K.bool.case(U32.is_eq(x, c),
        {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, U32.is_eq(x, c), rest, Con{x, cl.remove(rest, c)})) == 1n+List.length(&2, U32, rest) : Nat},
        +he =>
          %Equal.sym(Bool, U32.is_eq(x, c), True{}, he) :
            {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, _, rest, Con{x, cl.remove(rest, c)})) == 1n+List.length(&2, U32, rest) : Nat}
          {==},
        +hf =>
          %Equal.sym(Bool, U32.is_eq(x, c), False{}, hf) :
            {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, _, rest, Con{x, cl.remove(rest, c)})) == 1n+List.length(&2, U32, rest) : Nat}
          +hmr = cl.or_elim_f(U32.is_eq(x, c), K.Mem(rest, c), hf, hm)
          Equal.cong(Nat, Nat, z => 1n+z, 1n+List.length(&2, U32, cl.remove(rest, c)), List.length(&2, U32, rest),
            cl.remove_len(rest, c, hmr)))

def cl.nodup_app_l(+xs: List<&2, U32>, +ys: List<&2, U32>, +h: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}) ->
  {Hp.V.nodup(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hm = K.bool.not_t(K.Mem(List.append(&2, U32, rest, ys), x), K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), h))
      +hr = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), h)
      +hmo = Equal.trans(Bool, Bool.or(K.Mem(rest, x), K.Mem(ys, x)), K.Mem(List.append(&2, U32, rest, ys), x), False{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, rest, ys), x), Bool.or(K.Mem(rest, x), K.Mem(ys, x)), cl.mem_app(rest, ys, x)), hm)
      K.bool.and_i(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest),
        K.bool.not_f(K.Mem(rest, x), cl.or_fl(K.Mem(rest, x), K.Mem(ys, x), hmo)),
        cl.nodup_app_l(rest, ys, hr))

def cl.nodup_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +h: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}) ->
  {Hp.V.nodup(ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      cl.nodup_app_r(rest, ys, K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), h))

def cl.nodup_app_disj(+xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +h: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool},
  +hx: {K.Mem(xs, c) == True{} : Bool}) -> {K.Mem(ys, c) == False{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Mem(ys, c) == False{} : Bool}, hx)
    case Con{+x, +rest}:
      +hm = K.bool.not_t(K.Mem(List.append(&2, U32, rest, ys), x), K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), h))
      +hr = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), h)
      cl.or_elim(U32.is_eq(x, c), K.Mem(rest, c), {K.Mem(ys, c) == False{} : Bool}, hx,
        +he =>
          +ex = cl.u32_eq_ok(x, c, he)
          +hmo = Equal.trans(Bool, Bool.or(K.Mem(rest, x), K.Mem(ys, x)), K.Mem(List.append(&2, U32, rest, ys), x), False{},
            Equal.sym(Bool, K.Mem(List.append(&2, U32, rest, ys), x), Bool.or(K.Mem(rest, x), K.Mem(ys, x)), cl.mem_app(rest, ys, x)), hm)
          +hmy = cl.or_fr(K.Mem(rest, x), K.Mem(ys, x), hmo)
          %ex : {K.Mem(ys, _) == False{} : Bool}
          hmy,
        +hmr => cl.nodup_app_disj(rest, ys, c, hr, hmr))

def cl.disj_u32(xs: List<&2, U32>, +ys: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Bool.not(K.Mem(ys, x)) && cl.disj_u32(rest, ys)

def cl.nodup_app_i(+xs: List<&2, U32>, +ys: List<&2, U32>,
  +hx: {Hp.V.nodup(xs) == True{} : Bool}, +hy: {Hp.V.nodup(ys) == True{} : Bool},
  +hd: {cl.disj_u32(xs, ys) == True{} : Bool}) ->
  {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+x, +rest}:
      +hmx = K.bool.not_t(K.Mem(rest, x), K.bool.and_l(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), hx))
      +hr = K.bool.and_r(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), hx)
      +hmy = K.bool.not_t(K.Mem(ys, x), K.bool.and_l(Bool.not(K.Mem(ys, x)), cl.disj_u32(rest, ys), hd))
      +hdr = K.bool.and_r(Bool.not(K.Mem(ys, x)), cl.disj_u32(rest, ys), hd)
      +hma = Equal.trans(Bool, K.Mem(List.append(&2, U32, rest, ys), x), Bool.or(K.Mem(rest, x), K.Mem(ys, x)), False{},
        cl.mem_app(rest, ys, x), K.bool.or_f(K.Mem(rest, x), K.Mem(ys, x), hmx, hmy))
      K.bool.and_i(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)),
        K.bool.not_f(K.Mem(List.append(&2, U32, rest, ys), x), hma),
        cl.nodup_app_i(rest, ys, hr, hy, hdr))

# =============================================================================
# Section 2: Tot / Cir.eval / Same / Hw / Stat combinators
# =============================================================================

def cl.tot_nop(+st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, q: Q(st)) ->
  Lg.Tot(Cr.Cir.Stmt.nop{}, st, b, Q, H):
  Lg.tot.of_wp(Cr.Cir.Stmt.nop{}, st, b, _ => x => Q(x), H, q)

def cl.tot_halt(+k: U32, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, h: H(k, st)) ->
  Lg.Tot(Cr.Cir.Stmt.halt{k}, st, b, Q, H):
  Lg.tot.of_wp(Cr.Cir.Stmt.halt{k}, st, b, _ => x => Q(x), H, h)

def cl.tot_set(+r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>}, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  q: Q(Lg.St.set(st, r, v))) -> Lg.Tot(Cr.Cir.Stmt.set{r, e}, st, b, Q, H):
  Lg.tot.of_wp(Cr.Cir.Stmt.set{r, e}, st, b, _ => x => Q(x), H, Lg.wp.set(r, e, st, b, _ => x => Q(x), H, v, he, hr, q))

def cl.tot_store(+k: Nat, +c: Cr.Cir.Expr, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +i: U32, +v: U32, +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>}, +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}, q: Q(Lg.St.store(st, k, i, v))) ->
  Lg.Tot(Cr.Cir.Stmt.store{k, c, e}, st, b, Q, H):
  Lg.tot.of_wp(Cr.Cir.Stmt.store{k, c, e}, st, b, _ => x => Q(x), H,
    Lg.wp.store(k, c, e, st, b, _ => x => Q(x), H, i, v, hc, he, hi, q))

def cl.tot_bind(+a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b1: Nat, +b: Nat,
  -P: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H1: U32 -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hb: {Nat.is_le(b1, b) == True{} : Bool},
  ta: Lg.Tot(a, st, b1, P, H1),
  hh: @k: U32 -> @x: Cr.Cir.State -> H1(k, x) -> H(k, x),
  tc: @x: Cr.Cir.State -> P(x) -> Lg.Tot(c, x, b, Q, H)) -> Lg.Tot(Cr.Cir.Stmt.seq{a, c}, st, b, Q, H):
  Lg.tot.seq(a, c, st, b, Q, H, Lg.tot.wk(a, st, b1, b, P, x => Lg.Tot(c, x, b, Q, H), H1, H, hb, tc, hh, ta))

def cl.tot_bind_no(+a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b1: Nat, +b: Nat,
  -P: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hb: {Nat.is_le(b1, b) == True{} : Bool},
  ta: Lg.Tot(a, st, b1, P, Lg.No),
  tc: @x: Cr.Cir.State -> P(x) -> Lg.Tot(c, x, b, Q, H)) -> Lg.Tot(Cr.Cir.Stmt.seq{a, c}, st, b, Q, H):
  cl.tot_bind(a, c, st, b1, b, P, Q, Lg.No, H, hb, ta, k => x => e => Empty.absurd(H(k, x), e), tc)

def cl.tot_if_t(+c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(c, st) == Some{v} : Maybe<&2, U32>}, +hz: {U32.is_zero(v) == False{} : Bool},
  ty: Lg.Tot(y, st, b, Q, H)) -> Lg.Tot(Cr.Cir.Stmt.if{c, y, n}, st, b, Q, H):
  Lg.tot.if(c, y, n, st, b, Q, H, v, he,
    (%Equal.sym(Bool, U32.is_zero(v), False{}, hz) : Lg.Tot(Bool.pick(Cr.Cir.Stmt, _, n, y), st, b, Q, H); ty))

def cl.tot_if_f(+c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(c, st) == Some{v} : Maybe<&2, U32>}, +hz: {U32.is_zero(v) == True{} : Bool},
  tn: Lg.Tot(n, st, b, Q, H)) -> Lg.Tot(Cr.Cir.Stmt.if{c, y, n}, st, b, Q, H):
  Lg.tot.if(c, y, n, st, b, Q, H, v, he,
    (%Equal.sym(Bool, U32.is_zero(v), True{}, hz) : Lg.Tot(Bool.pick(Cr.Cir.Stmt, _, n, y), st, b, Q, H); tn))

# Cir.eval helpers
# ----------------

def cl.eval_op(+o: Wa.Wasm.Op, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +av: U32, +bv: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{av} : Maybe<&2, U32>}, +hb: {Cr.Cir.eval(b, st) == Some{bv} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Cr.Cir.Expr.op{o, a, b}, st) == Some{Wa.Wasm.op(o, av, bv)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st), Some{av}, ha) : {Cr.Cir.eval.op(o, _, Cr.Cir.eval(b, st)) == Some{Wa.Wasm.op(o, av, bv)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(b, st), Some{bv}, hb) : {Cr.Cir.eval.op(o, Some{av}, _) == Some{Wa.Wasm.op(o, av, bv)} : Maybe<&2, U32>}
  {==}

def cl.eval_eqz(+a: Cr.Cir.Expr, +st: Cr.Cir.State, +av: U32, +ha: {Cr.Cir.eval(a, st) == Some{av} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Cr.Cir.Expr.eqz{a}, st) == Some{Bool.to_u32(U32.is_zero(av))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st), Some{av}, ha) : {Cr.Cir.eval.eqz(_) == Some{Bool.to_u32(U32.is_zero(av))} : Maybe<&2, U32>}
  {==}

def cl.eval_field(+k: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32,
  +he: {Cr.Cir.eval(e, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Cr.Cir.Expr.field{k, e}, st) == Some{Hp.Fd(k, Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(e, s0), Some{i}, he) :
        {Cr.Cir.eval.field(k, _, s0) == Some{Hp.Fd(k, cells, i)} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(i, image, first, next), True{}, hi) :
        {Cr.Cir.eval.field.if(_, k, cells, i) == Some{Hp.Fd(k, cells, i)} : Maybe<&2, U32>}
      {==}

def cl.eval_q(+e: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32,
  +he: {Cr.Cir.eval(e, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.q(e), st) == Some{Hp.Qn(Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  +hf0 = cl.eval_field(0n, e, st, i, he, hi)
  +hshr = cl.eval_op(Wa.Wasm.Op.shr_u{}, Mc.M.f(0n, e), Mc.M.c(6), st, Hp.Fd(0n, Lg.St.cells(st), i), 6, hf0, {==})
  cl.eval_op(Wa.Wasm.Op.and{}, Mc.M.shr(Mc.M.f(0n, e), Mc.M.c(6)), Mc.M.c(3), st,
    Wa.Wasm.op(Wa.Wasm.Op.shr_u{}, Hp.Fd(0n, Lg.St.cells(st), i), 6), 3, hshr, {==})

def cl.eval_tag(+e: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32,
  +he: {Cr.Cir.eval(e, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.tag(e), st) == Some{Hp.Tg(Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  cl.eval_op(Wa.Wasm.Op.and{}, Mc.M.f(0n, e), Mc.M.c(63), st, Hp.Fd(0n, Lg.St.cells(st), i), 63,
    cl.eval_field(0n, e, st, i, he, hi), {==})

# Same, Hw, Stat helpers
# ----------------------

def cl.sub_has_t(xs: List<&2, Nat>, +ys: List<&2, Nat>, +r: Nat, +s: {K.Sub(xs, ys) == True{} : Bool},
  +h: {K.Has(xs, r) == True{} : Bool}) -> {K.Has(ys, r) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Has(ys, r) == True{} : Bool}, h)
    case Con{+x, +rest}:
      +hx = K.bool.and_l(K.Has(ys, x), K.Sub(rest, ys), s)
      +hr = K.bool.and_r(K.Has(ys, x), K.Sub(rest, ys), s)
      cl.or_elim(Nat.is_eq(x, r), K.Has(rest, r), {K.Has(ys, r) == True{} : Bool}, h,
        +he =>
          %K.nat.is_eq_ok(x, r, he) : {K.Has(ys, _) == True{} : Bool}
          hx,
        +hm => cl.sub_has_t(rest, ys, r, hr, hm))

def cl.regs_kept_refl(+rs: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat) -> {Lg.Regs.kept(rs, rs, ws, i) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.bool.and_i(Bool.or(K.Has(ws, i), U32.is_eq(x, x)), Lg.Regs.kept(rest, rest, ws, 1n+i),
        K.bool.or_r(K.Has(ws, i), U32.is_eq(x, x), cl.u32_eq_refl(x)),
        cl.regs_kept_refl(rest, ws, 1n+i))

def cl.regs_kept_trans(+rs1: List<&2, U32>, +rs2: List<&2, U32>, +rs3: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat,
  +h12: {Lg.Regs.kept(rs1, rs2, ws, i) == True{} : Bool},
  +h23: {Lg.Regs.kept(rs2, rs3, ws, i) == True{} : Bool}) -> {Lg.Regs.kept(rs1, rs3, ws, i) == True{} : Bool}:
  match rs1 rs2 rs3:
    case Nil{} Nil{} Nil{}:
      {==}
    case Con{+x, +xr} Con{+y, +yr} Con{+z, +zr}:
      +a1 = K.bool.and_l(Bool.or(K.Has(ws, i), U32.is_eq(x, y)), Lg.Regs.kept(xr, yr, ws, 1n+i), h12)
      +b1 = K.bool.and_r(Bool.or(K.Has(ws, i), U32.is_eq(x, y)), Lg.Regs.kept(xr, yr, ws, 1n+i), h12)
      +a2 = K.bool.and_l(Bool.or(K.Has(ws, i), U32.is_eq(y, z)), Lg.Regs.kept(yr, zr, ws, 1n+i), h23)
      +b2 = K.bool.and_r(Bool.or(K.Has(ws, i), U32.is_eq(y, z)), Lg.Regs.kept(yr, zr, ws, 1n+i), h23)
      +hhead = K.bool.case(K.Has(ws, i), {Bool.or(K.Has(ws, i), U32.is_eq(x, z)) == True{} : Bool},
        +ht => K.bool.or_l(K.Has(ws, i), U32.is_eq(x, z), ht),
        +hf =>
          +exy = cl.u32_eq_ok(x, y, cl.or_elim_f(K.Has(ws, i), U32.is_eq(x, y), hf, a1))
          +eyz = cl.u32_eq_ok(y, z, cl.or_elim_f(K.Has(ws, i), U32.is_eq(y, z), hf, a2))
          +exz = Equal.trans(U32, x, y, z, exy, eyz)
          K.bool.or_r(K.Has(ws, i), U32.is_eq(x, z), (%exz : {U32.is_eq(x, _) == True{} : Bool}; cl.u32_eq_refl(x))))
      K.bool.and_i(Bool.or(K.Has(ws, i), U32.is_eq(x, z)), Lg.Regs.kept(xr, zr, ws, 1n+i),
        hhead, cl.regs_kept_trans(xr, yr, zr, ws, 1n+i, b1, b2))
    case Con{_, _} Nil{} _:
      K.bool.ff({Lg.Regs.kept(rs1, rs3, ws, i) == True{} : Bool}, h12)
    case Nil{} Con{_, _} _:
      K.bool.ff({Lg.Regs.kept(rs1, rs3, ws, i) == True{} : Bool}, h12)
    case Nil{} Nil{} Con{_, _}:
      K.bool.ff({Lg.Regs.kept(rs1, rs3, ws, i) == True{} : Bool}, h23)
    case Con{_, _} Con{_, _} Nil{}:
      K.bool.ff({Lg.Regs.kept(rs1, rs3, ws, i) == True{} : Bool}, h23)

def cl.regs_kept_sub(+rs1: List<&2, U32>, +rs2: List<&2, U32>, +ws1: List<&2, Nat>, +ws2: List<&2, Nat>, +i: Nat,
  +hs: {K.Sub(ws1, ws2) == True{} : Bool},
  +hk: {Lg.Regs.kept(rs1, rs2, ws1, i) == True{} : Bool}) -> {Lg.Regs.kept(rs1, rs2, ws2, i) == True{} : Bool}:
  match rs1 rs2:
    case Nil{} Nil{}:
      {==}
    case Con{+x, +xr} Con{+y, +yr}:
      +a = K.bool.and_l(Bool.or(K.Has(ws1, i), U32.is_eq(x, y)), Lg.Regs.kept(xr, yr, ws1, 1n+i), hk)
      +b = K.bool.and_r(Bool.or(K.Has(ws1, i), U32.is_eq(x, y)), Lg.Regs.kept(xr, yr, ws1, 1n+i), hk)
      +hh = cl.or_elim(K.Has(ws1, i), U32.is_eq(x, y), {Bool.or(K.Has(ws2, i), U32.is_eq(x, y)) == True{} : Bool}, a,
        +hw => K.bool.or_l(K.Has(ws2, i), U32.is_eq(x, y), cl.sub_has_t(ws1, ws2, i, hs, hw)),
        +he => K.bool.or_r(K.Has(ws2, i), U32.is_eq(x, y), he))
      K.bool.and_i(Bool.or(K.Has(ws2, i), U32.is_eq(x, y)), Lg.Regs.kept(xr, yr, ws2, 1n+i),
        hh, cl.regs_kept_sub(xr, yr, ws1, ws2, 1n+i, hs, b))
    case Nil{} Con{_, _}:
      hk
    case Con{_, _} Nil{}:
      hk

def cl.regs_kept_set(+rs: List<&2, U32>, +r: Nat, +v: U32, +ws: List<&2, Nat>, +i: Nat,
  +hw: {K.Has(ws, Nat.add(i, r)) == True{} : Bool}) -> {Lg.Regs.kept(rs, List.set(&2, U32, rs, r, v), ws, i) == True{} : Bool}:
  match rs r:
    case Nil{} _:
      {==}
    case Con{+x, +rest} 0n:
      +hi = Equal.trans(Bool, K.Has(ws, i), K.Has(ws, Nat.add(i, 0n)), True{},
        Equal.cong(Nat, Bool, z => K.Has(ws, z), i, Nat.add(i, 0n), Equal.sym(Nat, Nat.add(i, 0n), i, N.add_zero(i))), hw)
      K.bool.and_i(Bool.or(K.Has(ws, i), U32.is_eq(x, v)), Lg.Regs.kept(rest, rest, ws, 1n+i),
        K.bool.or_l(K.Has(ws, i), U32.is_eq(x, v), hi),
        cl.regs_kept_refl(rest, ws, 1n+i))
    case Con{+x, +rest} 1n+p:
      +hw2 = Equal.trans(Bool, K.Has(ws, Nat.add(1n+i, p)), K.Has(ws, Nat.add(i, 1n+p)), True{},
        Equal.cong(Nat, Bool, z => K.Has(ws, z), 1n+Nat.add(i, p), Nat.add(i, 1n+p), Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), N.add_succ_r(i, p))), hw)
      K.bool.and_i(Bool.or(K.Has(ws, i), U32.is_eq(x, x)), Lg.Regs.kept(rest, List.set(&2, U32, rest, p, v), ws, 1n+i),
        K.bool.or_r(K.Has(ws, i), U32.is_eq(x, x), cl.u32_eq_refl(x)),
        cl.regs_kept_set(rest, p, v, ws, 1n+i, hw2))

def cl.cmp_eq_bit(ab: Bool, bb: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(ab, bb, c)) == True{} : Bool}) ->
  {ab == bb : Bool}:
  match ab bb c:
    case _ _ LT{}:
      K.bool.ff({ab == bb : Bool}, h)
    case _ _ GT{}:
      K.bool.ff({ab == bb : Bool}, h)
    case False{} False{} EQ{}:
      {==}
    case True{} True{} EQ{}:
      {==}
    case False{} True{} EQ{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case True{} False{} EQ{}:
      K.bool.ff({True{} == False{} : Bool}, h)

def cl.cmp_eq_tail(ab: Bool, bb: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(ab, bb, c)) == True{} : Bool}) ->
  {Cmp.is_eq(c) == True{} : Bool}:
  match ab bb c:
    case _ _ LT{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case _ _ GT{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case False{} False{} EQ{}:
      {==}
    case True{} True{} EQ{}:
      {==}
    case False{} True{} EQ{}:
      K.bool.ff({True{} == True{} : Bool}, h)
    case True{} False{} EQ{}:
      K.bool.ff({True{} == True{} : Bool}, h)

def cl.word_eq_ok(+n: Nat, +a: Word(n), +b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) ->
  {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +eb = cl.cmp_eq_bit(ab, bb, Word.cmp(p, at, bt), h)
          +et = cl.word_eq_ok(p, at, bt, cl.cmp_eq_tail(ab, bb, Word.cmp(p, at, bt), h))
          %eb : {WCon{ab, at} == WCon{_, bt} : Word(1n+p)}
          %et : {WCon{ab, at} == WCon{ab, _} : Word(1n+p)}
          {==}

def cl.name_eq_refl(+xs: List<&2, Word(8n)>) -> {Sd.Name.is_eq(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.bool.and_i(Cmp.is_eq(Word.cmp(8n, b, b)), Sd.Name.is_eq(rest, rest),
        Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(8n, b, b), EQ{}, cl.word_cmp_refl(8n, b)),
        cl.name_eq_refl(rest))

def cl.name_eq_ok(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +h: {Sd.Name.is_eq(a, b) == True{} : Bool}) ->
  {a == b : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.bool.ff({Nil{} == b : List<&2, Word(8n)>}, h)
    case Con{_, _} Nil{}:
      K.bool.ff({a == Nil{} : List<&2, Word(8n)>}, h)
    case Con{+x, +xr} Con{+y, +yr}:
      +ex = cl.word_eq_ok(8n, x, y, K.bool.and_l(Cmp.is_eq(Word.cmp(8n, x, y)), Sd.Name.is_eq(xr, yr), h))
      +er = cl.name_eq_ok(xr, yr, K.bool.and_r(Cmp.is_eq(Word.cmp(8n, x, y)), Sd.Name.is_eq(xr, yr), h))
      %ex : {Con{x, xr} == Con{_, yr} : List<&2, Word(8n)>}
      %er : {Con{x, xr} == Con{x, _} : List<&2, Word(8n)>}
      {==}

def cl.same_refl(+st: Cr.Cir.State, +ws: List<&2, Nat>) -> {R.Same(st, st, ws) == True{} : Bool}:
  +h1 = cl.regs_kept_refl(Lg.St.regs(st), ws, 0n)
  +h2 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st), ws, 0n), U32.is_eq(Lg.St.limit(st), Lg.St.limit(st)), h1, cl.u32_eq_refl(Lg.St.limit(st)))
  +h3 = K.bool.and_i(_, Sd.Name.is_eq(Lg.St.input(st), Lg.St.input(st)), h2, cl.name_eq_refl(Lg.St.input(st)))
  +h4 = K.bool.and_i(_, U32.is_eq(Lg.St.first(st), Lg.St.first(st)), h3, cl.u32_eq_refl(Lg.St.first(st)))
  +h5 = K.bool.and_i(_, U32.is_eq(Lg.St.image(st), Lg.St.image(st)), h4, cl.u32_eq_refl(Lg.St.image(st)))
  +h6 = K.bool.and_i(_, U32.is_eq(Lg.St.outn(st), Lg.St.outn(st)), h5, cl.u32_eq_refl(Lg.St.outn(st)))
  K.bool.and_i(_, Sd.Name.is_eq(Lg.St.out(st), Lg.St.out(st)), h6, cl.name_eq_refl(Lg.St.out(st)))

def cl.same_trans(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +st3: Cr.Cir.State, +ws: List<&2, Nat>,
  +h12: {R.Same(st1, st2, ws) == True{} : Bool},
  +h23: {R.Same(st2, st3, ws) == True{} : Bool}) -> {R.Same(st1, st3, ws) == True{} : Bool}:
  +p16 = K.bool.and_l(_, Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st1)), h12)
  +o12 = cl.name_eq_ok(Lg.St.out(st2), Lg.St.out(st1), K.bool.and_r(_, Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st1)), h12))
  +p15 = K.bool.and_l(_, U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st1)), p16)
  +on12 = cl.u32_eq_ok(Lg.St.outn(st2), Lg.St.outn(st1), K.bool.and_r(_, U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st1)), p16))
  +p14 = K.bool.and_l(_, U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)), p15)
  +im12 = cl.u32_eq_ok(Lg.St.image(st2), Lg.St.image(st1), K.bool.and_r(_, U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)), p15))
  +p13 = K.bool.and_l(_, U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)), p14)
  +fi12 = cl.u32_eq_ok(Lg.St.first(st2), Lg.St.first(st1), K.bool.and_r(_, U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)), p14))
  +p12 = K.bool.and_l(_, Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)), p13)
  +in12 = cl.name_eq_ok(Lg.St.input(st2), Lg.St.input(st1), K.bool.and_r(_, Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)), p13))
  +rk12 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)), p12)
  +lm12 = cl.u32_eq_ok(Lg.St.limit(st2), Lg.St.limit(st1), K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)), p12))
  +q26 = K.bool.and_l(_, Sd.Name.is_eq(Lg.St.out(st3), Lg.St.out(st2)), h23)
  +o23 = cl.name_eq_ok(Lg.St.out(st3), Lg.St.out(st2), K.bool.and_r(_, Sd.Name.is_eq(Lg.St.out(st3), Lg.St.out(st2)), h23))
  +q25 = K.bool.and_l(_, U32.is_eq(Lg.St.outn(st3), Lg.St.outn(st2)), q26)
  +on23 = cl.u32_eq_ok(Lg.St.outn(st3), Lg.St.outn(st2), K.bool.and_r(_, U32.is_eq(Lg.St.outn(st3), Lg.St.outn(st2)), q26))
  +q24 = K.bool.and_l(_, U32.is_eq(Lg.St.image(st3), Lg.St.image(st2)), q25)
  +im23 = cl.u32_eq_ok(Lg.St.image(st3), Lg.St.image(st2), K.bool.and_r(_, U32.is_eq(Lg.St.image(st3), Lg.St.image(st2)), q25))
  +q23 = K.bool.and_l(_, U32.is_eq(Lg.St.first(st3), Lg.St.first(st2)), q24)
  +fi23 = cl.u32_eq_ok(Lg.St.first(st3), Lg.St.first(st2), K.bool.and_r(_, U32.is_eq(Lg.St.first(st3), Lg.St.first(st2)), q24))
  +q22 = K.bool.and_l(_, Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st2)), q23)
  +in23 = cl.name_eq_ok(Lg.St.input(st3), Lg.St.input(st2), K.bool.and_r(_, Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st2)), q23))
  +rk23 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n), U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st2)), q22)
  +lm23 = cl.u32_eq_ok(Lg.St.limit(st3), Lg.St.limit(st2), K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n), U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st2)), q22))
  +h1 = cl.regs_kept_trans(Lg.St.regs(st1), Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n, rk12, rk23)
  +hlm = Equal.trans(U32, Lg.St.limit(st3), Lg.St.limit(st2), Lg.St.limit(st1), lm23, lm12)
  +hin = Equal.trans(List<&2, Word(8n)>, Lg.St.input(st3), Lg.St.input(st2), Lg.St.input(st1), in23, in12)
  +hfi = Equal.trans(U32, Lg.St.first(st3), Lg.St.first(st2), Lg.St.first(st1), fi23, fi12)
  +him = Equal.trans(U32, Lg.St.image(st3), Lg.St.image(st2), Lg.St.image(st1), im23, im12)
  +hon = Equal.trans(U32, Lg.St.outn(st3), Lg.St.outn(st2), Lg.St.outn(st1), on23, on12)
  +ho = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st3), Lg.St.out(st2), Lg.St.out(st1), o23, o12)
  +r2 = K.bool.and_i(_, U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st1)), h1, (%hlm : {U32.is_eq(Lg.St.limit(st3), _) == True{} : Bool}; cl.u32_eq_refl(Lg.St.limit(st3))))
  +r3 = K.bool.and_i(_, Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st1)), r2, (%hin : {Sd.Name.is_eq(Lg.St.input(st3), _) == True{} : Bool}; cl.name_eq_refl(Lg.St.input(st3))))
  +r4 = K.bool.and_i(_, U32.is_eq(Lg.St.first(st3), Lg.St.first(st1)), r3, (%hfi : {U32.is_eq(Lg.St.first(st3), _) == True{} : Bool}; cl.u32_eq_refl(Lg.St.first(st3))))
  +r5 = K.bool.and_i(_, U32.is_eq(Lg.St.image(st3), Lg.St.image(st1)), r4, (%him : {U32.is_eq(Lg.St.image(st3), _) == True{} : Bool}; cl.u32_eq_refl(Lg.St.image(st3))))
  +r6 = K.bool.and_i(_, U32.is_eq(Lg.St.outn(st3), Lg.St.outn(st1)), r5, (%hon : {U32.is_eq(Lg.St.outn(st3), _) == True{} : Bool}; cl.u32_eq_refl(Lg.St.outn(st3))))
  K.bool.and_i(_, Sd.Name.is_eq(Lg.St.out(st3), Lg.St.out(st1)), r6, (%ho : {Sd.Name.is_eq(Lg.St.out(st3), _) == True{} : Bool}; cl.name_eq_refl(Lg.St.out(st3))))

def cl.same_set(+st: Cr.Cir.State, +r: Nat, +v: U32, +ws: List<&2, Nat>, +hw: {K.Has(ws, r) == True{} : Bool}) ->
  {R.Same(st, Lg.St.set(st, r, v), ws) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +h1 = cl.regs_kept_set(regs, r, v, ws, 0n, hw)
      +h2 = K.bool.and_i(_, U32.is_eq(limit, limit), h1, cl.u32_eq_refl(limit))
      +h3 = K.bool.and_i(_, Sd.Name.is_eq(input, input), h2, cl.name_eq_refl(input))
      +h4 = K.bool.and_i(_, U32.is_eq(first, first), h3, cl.u32_eq_refl(first))
      +h5 = K.bool.and_i(_, U32.is_eq(image, image), h4, cl.u32_eq_refl(image))
      +h6 = K.bool.and_i(_, U32.is_eq(outn, outn), h5, cl.u32_eq_refl(outn))
      K.bool.and_i(_, Sd.Name.is_eq(out, out), h6, cl.name_eq_refl(out))

def cl.same_store(+st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32, +ws: List<&2, Nat>) ->
  {R.Same(st, Lg.St.store(st, k, c, v), ws) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +h1 = cl.regs_kept_refl(regs, ws, 0n)
      +h2 = K.bool.and_i(_, U32.is_eq(limit, limit), h1, cl.u32_eq_refl(limit))
      +h3 = K.bool.and_i(_, Sd.Name.is_eq(input, input), h2, cl.name_eq_refl(input))
      +h4 = K.bool.and_i(_, U32.is_eq(first, first), h3, cl.u32_eq_refl(first))
      +h5 = K.bool.and_i(_, U32.is_eq(image, image), h4, cl.u32_eq_refl(image))
      +h6 = K.bool.and_i(_, U32.is_eq(outn, outn), h5, cl.u32_eq_refl(outn))
      K.bool.and_i(_, Sd.Name.is_eq(out, out), h6, cl.name_eq_refl(out))

def cl.same_put(+st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell, +ws: List<&2, Nat>) ->
  {R.Same(st, R.Alloc.put(st, c, v), ws) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +h1 = cl.regs_kept_refl(regs, ws, 0n)
      +h2 = K.bool.and_i(_, U32.is_eq(limit, limit), h1, cl.u32_eq_refl(limit))
      +h3 = K.bool.and_i(_, Sd.Name.is_eq(input, input), h2, cl.name_eq_refl(input))
      +h4 = K.bool.and_i(_, U32.is_eq(first, first), h3, cl.u32_eq_refl(first))
      +h5 = K.bool.and_i(_, U32.is_eq(image, image), h4, cl.u32_eq_refl(image))
      +h6 = K.bool.and_i(_, U32.is_eq(outn, outn), h5, cl.u32_eq_refl(outn))
      K.bool.and_i(_, Sd.Name.is_eq(out, out), h6, cl.name_eq_refl(out))

def cl.same_alloc_raw(+st: Cr.Cir.State, +r: Nat, +p: U32, +ws: List<&2, Nat>, +hr: {K.Has(ws, r) == True{} : Bool}) ->
  {R.Same(st, Lg.St.alloc(st, r, p), ws) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +h1 = cl.regs_kept_set(regs, r, next, ws, 0n, hr)
      +h2 = K.bool.and_i(_, U32.is_eq(limit, limit), h1, cl.u32_eq_refl(limit))
      +h3 = K.bool.and_i(_, Sd.Name.is_eq(input, input), h2, cl.name_eq_refl(input))
      +h4 = K.bool.and_i(_, U32.is_eq(first, first), h3, cl.u32_eq_refl(first))
      +h5 = K.bool.and_i(_, U32.is_eq(image, image), h4, cl.u32_eq_refl(image))
      +h6 = K.bool.and_i(_, U32.is_eq(outn, outn), h5, cl.u32_eq_refl(outn))
      K.bool.and_i(_, Sd.Name.is_eq(out, out), h6, cl.name_eq_refl(out))

def cl.same_alloc(+st: Cr.Cir.State, +r: Nat, +ws: List<&2, Nat>,
  +hr: {K.Has(ws, r) == True{} : Bool}, +hf: {K.Has(ws, Mc.R.free()) == True{} : Bool}) ->
  {R.Same(st, R.Alloc.st(st, r), ws) == True{} : Bool}:
  K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
    {R.Same(st, R.Alloc.st.of(U32.is_zero(Lg.St.reg(st, Mc.R.free())), st, r), ws) == True{} : Bool},
    +hz =>
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, hz) :
        {R.Same(st, R.Alloc.st.of(_, st, r), ws) == True{} : Bool}
      cl.same_alloc_raw(st, r, R.Alloc.pages(st), ws, hr),
    +hnz =>
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hnz) :
        {R.Same(st, R.Alloc.st.of(_, st, r), ws) == True{} : Bool}
      +f = Lg.St.reg(st, Mc.R.free())
      +st1 = Lg.St.set(st, r, f)
      +st2 = Lg.St.set(st1, Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f))
      +s1 = cl.same_set(st, r, f, ws, hr)
      +s2 = cl.same_set(st1, Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f), ws, hf)
      +s3 = cl.same_put(st2, f, Cr.Cir.Cell.zero(), ws)
      cl.same_trans(st, st2, R.Alloc.put(st2, f, Cr.Cir.Cell.zero()), ws,
        cl.same_trans(st, st1, st2, ws, s1, s2), s3))

def cl.same_release(+st: Cr.Cir.State, +c: U32, +ws: List<&2, Nat>, +hf: {K.Has(ws, Mc.R.free()) == True{} : Bool}) ->
  {R.Same(st, R.Release.st(st, c), ws) == True{} : Bool}:
  +st1 = Lg.St.store(st, 0n, c, Mc.K.free())
  +st2 = Lg.St.store(st1, 1n, c, Lg.St.reg(st, Mc.R.free()))
  cl.same_trans(st, st2, Lg.St.set(st2, Mc.R.free(), c), ws,
    cl.same_trans(st, st1, st2, ws, cl.same_store(st, 0n, c, Mc.K.free(), ws),
      cl.same_store(st1, 1n, c, Lg.St.reg(st, Mc.R.free()), ws)),
    cl.same_set(st2, Mc.R.free(), c, ws, hf))

def cl.hw_refl(+st: Cr.Cir.State, +fi: U32, +n: Nat) -> {R.Hw(st, st, fi, n) == True{} : Bool}:
  cl.le_max_l(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), n))

def cl.hw_trans(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +st3: Cr.Cir.State, +fi: U32, +n1: Nat, +n2: Nat, +n: Nat,
  +h1: {R.Hw(st1, st2, fi, n1) == True{} : Bool},
  +h2: {R.Hw(st2, st3, fi, n2) == True{} : Bool},
  +hn1: {Nat.is_le(n1, n) == True{} : Bool},
  +hn2: {Nat.is_le(n2, n) == True{} : Bool}) -> {R.Hw(st1, st3, fi, n) == True{} : Bool}:
  +m = Nat.max(U32.to_nat(Lg.St.next(st1)), Nat.add(U32.to_nat(fi), n))
  +h1m = cl.le_trans(U32.to_nat(Lg.St.next(st2)), Nat.max(U32.to_nat(Lg.St.next(st1)), Nat.add(U32.to_nat(fi), n1)), m, h1,
    cl.max_mono(U32.to_nat(Lg.St.next(st1)), Nat.add(U32.to_nat(fi), n1), U32.to_nat(Lg.St.next(st1)), Nat.add(U32.to_nat(fi), n),
      cl.le_refl(U32.to_nat(Lg.St.next(st1))), cl.le_add(U32.to_nat(fi), U32.to_nat(fi), n1, n, cl.le_refl(U32.to_nat(fi)), hn1)))
  +h2m = cl.le_trans(Nat.add(U32.to_nat(fi), n2), Nat.add(U32.to_nat(fi), n), m,
    cl.le_add(U32.to_nat(fi), U32.to_nat(fi), n2, n, cl.le_refl(U32.to_nat(fi)), hn2),
    cl.le_max_r(U32.to_nat(Lg.St.next(st1)), Nat.add(U32.to_nat(fi), n)))
  cl.le_trans(U32.to_nat(Lg.St.next(st3)), Nat.max(U32.to_nat(Lg.St.next(st2)), Nat.add(U32.to_nat(fi), n2)), m, h2,
    cl.max_le(U32.to_nat(Lg.St.next(st2)), Nat.add(U32.to_nat(fi), n2), m, h1m, h2m))

def cl.stat_go_set_nonstat(n: Nat, +m: Cr.Cir.Cells, +c: U32, +o: U32, +v: Cr.Cir.Cell,
  +hns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0) == False{} : Bool}) ->
  {Nat.is_le(R.Stat.go(n, Cr.Cir.Cells.set(m, o, v), c), R.Stat.go(n, m, c)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +m2 = Cr.Cir.Cells.set(m, o, v)
      +hhead = K.bool.case(U32.is_eq(o, c),
        {Nat.is_le(Bool.pick(Nat, Hp.Fl(m2, c, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)) == True{} : Bool},
        +heq =>
          +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), v, Cr.Cir.Cells.get(m, c)), v,
            Lg.cells.get_set(m, o, v, c),
            Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, v, Cr.Cir.Cells.get(m, c)), U32.is_eq(o, c), True{}, heq))
          +ef = Equal.trans(Bool, Hp.Fl(m2, c, Mc.F.static()), U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0), False{},
            Equal.cong(Cr.Cir.Cell, Bool, cell => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cell), Mc.F.static()), 0), Cr.Cir.Cells.get(m2, c), v, eg), hns)
          %Equal.sym(Bool, Hp.Fl(m2, c, Mc.F.static()), False{}, ef) :
            {Nat.is_le(Bool.pick(Nat, _, 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)) == True{} : Bool}
          cl.le_zero(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)),
        +hne =>
          +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), v, Cr.Cir.Cells.get(m, c)), Cr.Cir.Cells.get(m, c),
            Lg.cells.get_set(m, o, v, c),
            Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, v, Cr.Cir.Cells.get(m, c)), U32.is_eq(o, c), False{}, hne))
          +ef = Equal.cong(Cr.Cir.Cell, Bool, cell => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cell), Mc.F.static()), 0), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
          %Equal.sym(Bool, Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), ef) :
            {Nat.is_le(Bool.pick(Nat, _, 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)) == True{} : Bool}
          cl.le_refl(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)))
      cl.le_add(Bool.pick(Nat, Hp.Fl(m2, c, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n),
        R.Stat.go(p, m2, U32.inc(c)), R.Stat.go(p, m, U32.inc(c)), hhead, cl.stat_go_set_nonstat(p, m, U32.inc(c), o, v, hns))

def cl.stat_go_end(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +e: U32,
  +h0: {Hp.Fl(m, e, Mc.F.static()) == False{} : Bool},
  +he: {Nat.add(U32.to_nat(c), n) == U32.to_nat(e) : Nat}) ->
  {R.Stat.go(1n+n, m, c) == R.Stat.go(n, m, c) : Nat}:
  match n:
    case 0n:
      +ec = cl.u32_of_to_nat_eq(c, e, Equal.trans(Nat, U32.to_nat(c), Nat.add(U32.to_nat(c), 0n), U32.to_nat(e),
        Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), N.add_zero(U32.to_nat(c))), he))
      +hf = Equal.trans(Bool, Hp.Fl(m, c, Mc.F.static()), Hp.Fl(m, e, Mc.F.static()), False{},
        Equal.cong(U32, Bool, z => Hp.Fl(m, z, Mc.F.static()), c, e, ec), h0)
      %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.static()), False{}, hf) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), 0n) == 0n : Nat}
      {==}
    case 1n+p:
      +hle1 = N.le_rw_r(1n+U32.to_nat(c), Nat.add(U32.to_nat(c), 1n+p), U32.to_nat(e), he,
        N.le_rw_l(Nat.add(U32.to_nat(c), 1n), 1n+U32.to_nat(c), Nat.add(U32.to_nat(c), 1n+p),
          Equal.trans(Nat, Nat.add(U32.to_nat(c), 1n), 1n+Nat.add(U32.to_nat(c), 0n), 1n+U32.to_nat(c),
            N.add_succ_r(U32.to_nat(c), 0n), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), N.add_zero(U32.to_nat(c)))),
          cl.le_add_both(U32.to_nat(c), U32.to_nat(c), 1n, 1n+p, N.le_refl(U32.to_nat(c)), N.le_zero(p))))
      +hl = cl.lt_of_le_succ(U32.to_nat(c), U32.to_nat(e), cl.fromT(Nat.is_le(1n+U32.to_nat(c), U32.to_nat(e)), hle1))
      +hlt = cl.u32_lt_le(c, e, 4294967295, cl.nat_lt_u32(c, e, hl), cl.u32_le_max(e))
      +einc = cl.u32_inc_nat(c, hlt)
      +he2 = Equal.trans(Nat, Nat.add(U32.to_nat(U32.inc(c)), p), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(e),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc),
        Equal.trans(Nat, 1n+Nat.add(U32.to_nat(c), p), Nat.add(U32.to_nat(c), 1n+p), U32.to_nat(e),
          Equal.sym(Nat, Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p), N.add_succ_r(U32.to_nat(c), p)), he))
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z),
        R.Stat.go(1n+p, m, U32.inc(c)), R.Stat.go(p, m, U32.inc(c)), cl.stat_go_end(p, m, U32.inc(c), e, h0, he2))

# =============================================================================
# Section 3: Heap, View, Header & Free-list helpers
# =============================================================================

# Bit mask for F.known() = 2048
# -----------------------------

def cl.bit_word(n: Nat, k: Nat) -> Word(n):
  match n k:
    case 0n _:
      WNil{}
    case 1n+p 0n:
      WCon{True{}, Word.zero(p)}
    case 1n+p 1n+j:
      WCon{False{}, cl.bit_word(p, j)}

def cl.word_and_zero(+n: Nat, +w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p), cl.word_and_zero(p, t))
        case WCon{True{}, +t}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p), cl.word_and_zero(p, t))

def cl.word_and_bit(+n: Nat, +k: Nat, +w: Word(n), -G: Type,
  f0: @+e: {Word.and(n, w, cl.bit_word(n, k)) == Word.zero(n) : Word(n)} -> G,
  f1: @+e: {Word.and(n, w, cl.bit_word(n, k)) == cl.bit_word(n, k) : Word(n)} -> G) -> G:
  match n k:
    case 0n _:
      match w:
        case WNil{}:
          f0({==})
    case 1n+p 0n:
      match w:
        case WCon{False{}, +t}:
          f0(Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p), cl.word_and_zero(p, t)))
        case WCon{True{}, +t}:
          f1(Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.and(p, t, Word.zero(p)), Word.zero(p), cl.word_and_zero(p, t)))
    case 1n+p 1n+j:
      match w:
        case WCon{False{}, +t}:
          cl.word_and_bit(p, j, t, G,
            +e => f0(Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, cl.bit_word(p, j)), Word.zero(p), e)),
            +e => f1(Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, cl.bit_word(p, j)), cl.bit_word(p, j), e)))
        case WCon{True{}, +t}:
          cl.word_and_bit(p, j, t, G,
            +e => f0(Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, cl.bit_word(p, j)), Word.zero(p), e)),
            +e => f1(Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, t, cl.bit_word(p, j)), cl.bit_word(p, j), e)))

def cl.and_known(+h: U32) -> {U32.and(h, Mc.F.known()) == Bool.pick(U32, U32.is_ne(U32.and(h, Mc.F.known()), 0), Mc.F.known(), 0) : U32}:
  match h:
    case U32{+w}:
      cl.word_and_bit(32n, 11n, w,
        {U32.and(U32{w}, Mc.F.known()) == Bool.pick(U32, U32.is_ne(U32.and(U32{w}, Mc.F.known()), 0), Mc.F.known(), 0) : U32},
        +e =>
          +e1 = Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, cl.bit_word(32n, 11n)), Word.zero(32n), e)
          %Equal.sym(U32, U32.and(U32{w}, Mc.F.known()), 0, e1) : {_ == Bool.pick(U32, U32.is_ne(_, 0), Mc.F.known(), 0) : U32}
          {==},
        +e =>
          +e1 = Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, cl.bit_word(32n, 11n)), cl.bit_word(32n, 11n), e)
          %Equal.sym(U32, U32.and(U32{w}, Mc.F.known()), 2048, e1) : {_ == Bool.pick(U32, U32.is_ne(_, 0), Mc.F.known(), 0) : U32}
          {==})

# Header of AF{FK.val{}, q, k, t, t}
# ----------------------------------

def cl.hfr_tg(q: Bk.Quan, k: Bool) ->
  {U32.and(U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), 63) == 33 : U32}:
  match q k:
    case Bk.Quan.Q0{} False{}:
      {==}
    case Bk.Quan.Q0{} True{}:
      {==}
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q1{} True{}:
      {==}
    case Bk.Quan.Q2{} False{}:
      {==}
    case Bk.Quan.Q2{} True{}:
      {==}

def cl.hfr_qn(q: Bk.Quan, k: Bool) ->
  {U32.and(U32.shrn(U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), 6n), 3) == Mc.Img.quan(q) : U32}:
  match q k:
    case Bk.Quan.Q0{} False{}:
      {==}
    case Bk.Quan.Q0{} True{}:
      {==}
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q1{} True{}:
      {==}
    case Bk.Quan.Q2{} False{}:
      {==}
    case Bk.Quan.Q2{} True{}:
      {==}

def cl.hfr_static(q: Bk.Quan, k: Bool) ->
  {U32.is_ne(U32.and(U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), 1024), 0) == False{} : Bool}:
  match q k:
    case Bk.Quan.Q0{} False{}:
      {==}
    case Bk.Quan.Q0{} True{}:
      {==}
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q1{} True{}:
      {==}
    case Bk.Quan.Q2{} False{}:
      {==}
    case Bk.Quan.Q2{} True{}:
      {==}

def cl.hfr_build(q: Bk.Quan, k: Bool) ->
  {U32.is_ne(U32.and(U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), 4096), 0) == False{} : Bool}:
  match q k:
    case Bk.Quan.Q0{} False{}:
      {==}
    case Bk.Quan.Q0{} True{}:
      {==}
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q1{} True{}:
      {==}
    case Bk.Quan.Q2{} False{}:
      {==}
    case Bk.Quan.Q2{} True{}:
      {==}

def cl.hfr_known(q: Bk.Quan, k: Bool) ->
  {U32.is_ne(U32.and(U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), 2048), 0) == k : Bool}:
  match q k:
    case Bk.Quan.Q0{} False{}:
      {==}
    case Bk.Quan.Q0{} True{}:
      {==}
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q1{} True{}:
      {==}
    case Bk.Quan.Q2{} False{}:
      {==}
    case Bk.Quan.Q2{} True{}:
      {==}

# V.tm / V.cells / V.tag / V.kid helpers
# --------------------------------------

def cl.v_is_eq(r: Maybe<&2, Bk.Term>, +t: Bk.Term, +h: {Hp.V.is(r, t) == True{} : Bool}) ->
  {r == Some{t} : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+u}:
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h))
    case None{}:
      K.bool.ff({None{} == Some{t} : Maybe<&2, Bk.Term>}, h)

def cl.v_is_of_some(+r: Maybe<&2, Bk.Term>, +t: Bk.Term, +e: {r == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.is(r, t) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Bk.Term>, r, Some{t}, e) : {Hp.V.is(_, t) == True{} : Bool}
  C.term.is_eq_refl(t)

def cl.vtag_lt19(t: Bk.Term) -> {U32.is_lt(Hp.V.tag(t), 19) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def cl.vkid_some2(t: Bk.Term, +h: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 1)) == False{} : Bool}, -G: Type,
  fn: @+u: Bk.Term -> @+eu: {Hp.V.kid(t, 2n) == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G:
  match t:
    case Bk.Term.Var{_}:
      K.bool.tf(G, h)
    case Bk.Term.Ref{_}:
      K.bool.tf(G, h)
    case Bk.Term.Ann{+a, _}:
      fn(a, {==})
    case Bk.Term.Let{_, +a, _}:
      fn(a, {==})
    case Bk.Term.Typ{+a}:
      fn(a, {==})
    case Bk.Term.Min{+a, _}:
      fn(a, {==})
    case Bk.Term.All{_, +a, _}:
      fn(a, {==})
    case Bk.Term.Lam{_, +a}:
      fn(a, {==})
    case Bk.Term.App{_, +a, _}:
      fn(a, {==})
    case Bk.Term.Sig{_, +a, _}:
      fn(a, {==})
    case Bk.Term.Tup{_, +a, _}:
      fn(a, {==})
    case Bk.Term.Prj{+a}:
      fn(a, {==})
    case Bk.Term.Enu{_}:
      K.bool.tf(G, h)
    case Bk.Term.Lab{_}:
      K.bool.tf(G, h)
    case Bk.Term.Mat{_, _, _}:
      K.bool.tf(G, h)
    case Bk.Term.Efq{}:
      K.bool.tf(G, h)
    case Bk.Term.Eql{+a, _, _}:
      fn(a, {==})
    case Bk.Term.Rfl{}:
      K.bool.tf(G, h)
    case Bk.Term.Rwt{+a, _, _}:
      fn(a, {==})

def cl.vkid_some3(t: Bk.Term, +h: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 2)) == False{} : Bool}, -G: Type,
  fn: @+u: Bk.Term -> @+eu: {Hp.V.kid(t, 3n) == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G:
  match t:
    case Bk.Term.Var{_}:
      K.bool.tf(G, h)
    case Bk.Term.Ref{_}:
      K.bool.tf(G, h)
    case Bk.Term.Ann{_, +b}:
      fn(b, {==})
    case Bk.Term.Let{_, _, +b}:
      fn(b, {==})
    case Bk.Term.Typ{_}:
      K.bool.tf(G, h)
    case Bk.Term.Min{_, +b}:
      fn(b, {==})
    case Bk.Term.All{_, _, +b}:
      fn(b, {==})
    case Bk.Term.Lam{_, _}:
      K.bool.tf(G, h)
    case Bk.Term.App{_, _, +b}:
      fn(b, {==})
    case Bk.Term.Sig{_, _, +b}:
      fn(b, {==})
    case Bk.Term.Tup{_, _, +b}:
      fn(b, {==})
    case Bk.Term.Prj{_}:
      K.bool.tf(G, h)
    case Bk.Term.Enu{_}:
      K.bool.tf(G, h)
    case Bk.Term.Lab{_}:
      K.bool.tf(G, h)
    case Bk.Term.Mat{_, +a, _}:
      fn(a, {==})
    case Bk.Term.Efq{}:
      K.bool.tf(G, h)
    case Bk.Term.Eql{_, +b, _}:
      fn(b, {==})
    case Bk.Term.Rfl{}:
      K.bool.tf(G, h)
    case Bk.Term.Rwt{_, +b, _}:
      fn(b, {==})

def cl.vkid_some4(t: Bk.Term, +h: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 4)) == False{} : Bool}, -G: Type,
  fn: @+u: Bk.Term -> @+eu: {Hp.V.kid(t, 4n) == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G:
  match t:
    case Bk.Term.Var{_}:
      K.bool.tf(G, h)
    case Bk.Term.Ref{_}:
      K.bool.tf(G, h)
    case Bk.Term.Ann{_, _}:
      K.bool.tf(G, h)
    case Bk.Term.Let{_, _, _}:
      K.bool.tf(G, h)
    case Bk.Term.Typ{_}:
      K.bool.tf(G, h)
    case Bk.Term.Min{_, _}:
      K.bool.tf(G, h)
    case Bk.Term.All{_, _, _}:
      K.bool.tf(G, h)
    case Bk.Term.Lam{_, _}:
      K.bool.tf(G, h)
    case Bk.Term.App{_, _, _}:
      K.bool.tf(G, h)
    case Bk.Term.Sig{_, _, _}:
      K.bool.tf(G, h)
    case Bk.Term.Tup{_, _, _}:
      K.bool.tf(G, h)
    case Bk.Term.Prj{_}:
      K.bool.tf(G, h)
    case Bk.Term.Enu{_}:
      K.bool.tf(G, h)
    case Bk.Term.Lab{_}:
      K.bool.tf(G, h)
    case Bk.Term.Mat{_, _, +b}:
      fn(b, {==})
    case Bk.Term.Efq{}:
      K.bool.tf(G, h)
    case Bk.Term.Eql{_, _, +c}:
      fn(c, {==})
    case Bk.Term.Rfl{}:
      K.bool.tf(G, h)
    case Bk.Term.Rwt{_, _, +c}:
      fn(c, {==})

def cl.chk_not_build(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  +c6 = K.bool.and_l(_, Hp.V.st.ok(m, c), hc)
  +c5 = K.bool.and_l(_, Hp.V.fv.ok(m, c), c6)
  +c4 = K.bool.and_l(_, Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t), c5)
  +c3 = K.bool.and_l(_, Hp.V.q.ok(Hp.Qn(m, c), t), c4)
  +c2 = K.bool.and_l(_, Bool.or(Bool.not(Hp.Fl(m, c, Mc.F.value())), El.Eval.vals(Hp.Cx.ds(x), t, False{})), c3)
  K.bool.not_t(Hp.Fl(m, c, Mc.F.build()), K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)), c2))

def cl.chk_st_ok(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Hp.V.st.ok(m, c) == True{} : Bool}:
  K.bool.and_r(_, Hp.V.st.ok(m, c), hc)

def cl.vmask_of_not_build(+m: Cr.Cir.Cells, +c: U32, +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}) ->
  {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}:
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 57344), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}
  {==}

def cl.vapp_mem(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +q: U32,
  +h: {K.Mem(Hp.V.app(b, xs, rest), q) == True{} : Bool}, -G: Type,
  fx: @+hz: {U32.is_zero(b) == False{} : Bool} -> @+hm: {K.Mem(xs, q) == True{} : Bool} -> G,
  fr: @+hm: {K.Mem(rest, q) == True{} : Bool} -> G) -> G:
  K.bool.case(U32.is_zero(b), G,
    +ht =>
      +h1 = (%Equal.sym(Bool, U32.is_zero(b), True{}, ht) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), q) == True{} : Bool}; h)
      fr(h1),
    +hf =>
      +h1 = (%Equal.sym(Bool, U32.is_zero(b), False{}, hf) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), q) == True{} : Bool}; h)
      +h2 = Equal.trans(Bool, Bool.or(K.Mem(xs, q), K.Mem(rest, q)), K.Mem(List.append(&2, U32, xs, rest), q), True{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, xs, rest), q), Bool.or(K.Mem(xs, q), K.Mem(rest, q)), cl.mem_app(xs, rest, q)), h1)
      cl.or_elim(K.Mem(xs, q), K.Mem(rest, q), G, h2, +hx => fx(hf, hx), fr))

# Every cell in V.cells(g, m, c) of a valid term read has Tg < 19
def cl.vcells_lt19(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +q: U32, +hq: {K.Mem(Hp.V.cells(g, m, c), q) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool}:
  match g:
    case 0n:
      cl.none_ne_some(Bk.Term, {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool}, t, etm)
    case 1n+f:
      +etg = Hp.view.tag(1n+f, x, m, c, d, t, etm)
      +hltc = Equal.trans(Bool, U32.is_lt(Hp.Tg(m, c), 19), U32.is_lt(Hp.V.tag(t), 19), True{},
        Equal.cong(U32, Bool, z => U32.is_lt(z, 19), Hp.Tg(m, c), Hp.V.tag(t), etg), cl.vtag_lt19(t))
      +hnb = cl.chk_not_build(x, m, c, d, t, Hp.view.chk(1n+f, x, m, c, d, t, etm))
      +emk = cl.vmask_of_not_build(m, c, hnb)
      +tmk = Hs.Tbl.mask(Hp.Tg(m, c))
      +hq1 = {(%emk : {K.Mem(Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))}, q) == True{} : Bool}; hq) :
        {K.Mem(Con{c, Hp.V.app(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(tmk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))}, q) == True{} : Bool}}
      cl.or_elim(U32.is_eq(c, q),
        K.Mem(Hp.V.app(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(tmk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), q),
        {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool}, hq1,
        +ecq =>
          %cl.u32_eq_ok(c, q, ecq) : {U32.is_lt(Hp.Tg(m, _), 19) == True{} : Bool}
          hltc,
        +hr2 =>
          cl.vapp_mem(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
              Hp.V.app(U32.and(tmk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])),
            q, hr2, {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool},
            +hb2 => +hm2 =>
              +hk2 = Hp.view.kid(f, x, m, c, d, 2n, t, etm, hb2)
              +hb2t = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 1)), U32.is_zero(U32.and(tmk, 1)), False{},
                Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 1)), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hb2)
              cl.vkid_some2(t, hb2t, {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool}, +u => +eu =>
                cl.vcells_lt19(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u,
                  Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
                    Hp.V.kid(t, 2n), Some{u}, hk2, eu), q, hm2)),
            +hr3 =>
              cl.vapp_mem(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
                Hp.V.app(U32.and(tmk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []),
                q, hr3, {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool},
                +hb3 => +hm3 =>
                  +hk3 = Hp.view.kid(f, x, m, c, d, 3n, t, etm, hb3)
                  +hb3t = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 2)), U32.is_zero(U32.and(tmk, 2)), False{},
                    Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 2)), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hb3)
                  cl.vkid_some3(t, hb3t, {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool}, +u => +eu =>
                    cl.vcells_lt19(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u,
                      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
                        Hp.V.kid(t, 3n), Some{u}, hk3, eu), q, hm3)),
                +hr4 =>
                  cl.vapp_mem(U32.and(tmk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], q, hr4,
                    {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool},
                    +hb4 => +hm4 =>
                      +hk4 = Hp.view.kid(f, x, m, c, d, 4n, t, etm, hb4)
                      +hb4t = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 4)), U32.is_zero(U32.and(tmk, 4)), False{},
                        Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 4)), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hb4)
                      cl.vkid_some4(t, hb4t, {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool}, +u => +eu =>
                        cl.vcells_lt19(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), u,
                          Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))),
                            Hp.V.kid(t, 4n), Some{u}, hk4, eu), q, hm4)),
                    +hmnil => K.bool.ff({U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool}, hmnil)))))

# V.cells is unchanged when more fuel is given to a successful V.tm
def cl.vcells_more(+g: Nat, +h: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.cells(Nat.add(g, h), m, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      cl.none_ne_some(Bk.Term, {Hp.V.cells(h, m, c) == [] : List<&2, U32>}, t, etm)
    case 1n+f:
      +etg = Hp.view.tag(1n+f, x, m, c, d, t, etm)
      +hnb = cl.chk_not_build(x, m, c, d, t, Hp.view.chk(1n+f, x, m, c, d, t, etm))
      +emk = cl.vmask_of_not_build(m, c, hnb)
      +tmk = Hs.Tbl.mask(Hp.Tg(m, c))
      +ec4 = K.bool.case(U32.is_zero(U32.and(tmk, 4)),
        {Hp.V.app(U32.and(tmk, 4), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), []) == Hp.V.app(U32.and(tmk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []) : List<&2, U32>},
        +hz =>
          %Equal.sym(Bool, U32.is_zero(U32.and(tmk, 4)), True{}, hz) :
            {Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), [])) ==
             Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])) : List<&2, U32>}
          {==},
        +hnz =>
          +hk4 = Hp.view.kid(f, x, m, c, d, 4n, t, etm, hnz)
          +hb4t = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 4)), U32.is_zero(U32.and(tmk, 4)), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 4)), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hnz)
          cl.vkid_some4(t, hb4t,
            {Hp.V.app(U32.and(tmk, 4), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), []) == Hp.V.app(U32.and(tmk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []) : List<&2, U32>},
            +u => +eu =>
              +ec = cl.vcells_more(f, h, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), u,
                Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))), Hp.V.kid(t, 4n), Some{u}, hk4, eu))
              Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(tmk, 4), z, []),
                Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), ec)))
      +r4_a = Hp.V.app(U32.and(tmk, 4), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), [])
      +r4_b = Hp.V.app(U32.and(tmk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])
      +ec3 = K.bool.case(U32.is_zero(U32.and(tmk, 2)),
        {Hp.V.app(U32.and(tmk, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), r4_a) == Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_b) : List<&2, U32>},
        +hz =>
          %Equal.sym(Bool, U32.is_zero(U32.and(tmk, 2)), True{}, hz) :
            {Bool.pick(List<&2, U32>, _, r4_a, List.append(&2, U32, Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), r4_a)) ==
             Bool.pick(List<&2, U32>, _, r4_b, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_b)) : List<&2, U32>}
          ec4,
        +hnz =>
          +hk3 = Hp.view.kid(f, x, m, c, d, 3n, t, etm, hnz)
          +hb3t = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 2)), U32.is_zero(U32.and(tmk, 2)), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 2)), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hnz)
          cl.vkid_some3(t, hb3t,
            {Hp.V.app(U32.and(tmk, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), r4_a) == Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_b) : List<&2, U32>},
            +u => +eu =>
              +ec = cl.vcells_more(f, h, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u,
                Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), Hp.V.kid(t, 3n), Some{u}, hk3, eu))
              %ec : {Hp.V.app(U32.and(tmk, 2), _, r4_a) == Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_b) : List<&2, U32>}
              Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), z), r4_a, r4_b, ec4)))
      +r3_a = Hp.V.app(U32.and(tmk, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), r4_a)
      +r3_b = Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_b)
      +ec2 = K.bool.case(U32.is_zero(U32.and(tmk, 1)),
        {Hp.V.app(U32.and(tmk, 1), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)), r3_a) == Hp.V.app(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_b) : List<&2, U32>},
        +hz =>
          %Equal.sym(Bool, U32.is_zero(U32.and(tmk, 1)), True{}, hz) :
            {Bool.pick(List<&2, U32>, _, r3_a, List.append(&2, U32, Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)), r3_a)) ==
             Bool.pick(List<&2, U32>, _, r3_b, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_b)) : List<&2, U32>}
          ec3,
        +hnz =>
          +hk2 = Hp.view.kid(f, x, m, c, d, 2n, t, etm, hnz)
          +hb2t = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 1)), U32.is_zero(U32.and(tmk, 1)), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 1)), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hnz)
          cl.vkid_some2(t, hb2t,
            {Hp.V.app(U32.and(tmk, 1), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)), r3_a) == Hp.V.app(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_b) : List<&2, U32>},
            +u => +eu =>
              +ec = cl.vcells_more(f, h, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u,
                Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), Hp.V.kid(t, 2n), Some{u}, hk2, eu))
              %ec : {Hp.V.app(U32.and(tmk, 1), _, r3_a) == Hp.V.app(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_b) : List<&2, U32>}
              Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), z), r3_a, r3_b, ec3)))
      %Equal.sym(U32, Hp.V.mask(m, c), tmk, emk) :
        {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(_, 4), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), [])))} ==
         Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.V.app(U32.and(tmk, 1), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)), r3_a),
        Hp.V.app(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_b), ec2)

# Agree implies V.cells is identical
def cl.agree_mem(cs: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {Hp.Agree(cs, m, m2) == True{} : Bool}, +hm: {K.Mem(cs, c) == True{} : Bool}) ->
  {Hp.V.same(m, m2, c) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.V.same(m, m2, c) == True{} : Bool}, hm)
    case Con{+x, +rest}:
      +hs = K.bool.and_l(Hp.V.same(m, m2, x), Hp.Agree(rest, m, m2), ha)
      +hr = K.bool.and_r(Hp.V.same(m, m2, x), Hp.Agree(rest, m, m2), ha)
      cl.or_elim(U32.is_eq(x, c), K.Mem(rest, c), {Hp.V.same(m, m2, c) == True{} : Bool}, hm,
        +he =>
          %cl.u32_eq_ok(x, c, he) : {Hp.V.same(m, m2, _) == True{} : Bool}
          hs,
        +hmr => cl.agree_mem(rest, m, m2, c, hr, hmr))

def cl.agree_app_l(+xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(xs, m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.bool.and_i(Hp.V.same(m, m2, x), Hp.Agree(rest, m, m2),
        K.bool.and_l(Hp.V.same(m, m2, x), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), h),
        cl.agree_app_l(rest, ys, m, m2, K.bool.and_r(Hp.V.same(m, m2, x), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), h)))

def cl.agree_app_r(+xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(ys, m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      cl.agree_app_r(rest, ys, m, m2, K.bool.and_r(Hp.V.same(m, m2, x), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), h))

def cl.agree_vapp(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(Hp.V.app(b, xs, rest), m, m2) == True{} : Bool}) ->
  {Hp.Agree(rest, m, m2) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {Hp.Agree(rest, m, m2) == True{} : Bool},
    +hz =>
      %Equal.sym(Bool, U32.is_zero(b), True{}, hz) :
        {Hp.Agree(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), m, m2) == True{} : Bool}
      h,
    +hnz =>
      +h1 = (%Equal.sym(Bool, U32.is_zero(b), False{}, hnz) :
        {Hp.Agree(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), m, m2) == True{} : Bool}; h)
      cl.agree_app_r(xs, rest, m, m2, h1))

def cl.agree_vapp_l(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hz: {U32.is_zero(b) == False{} : Bool}, +h: {Hp.Agree(Hp.V.app(b, xs, rest), m, m2) == True{} : Bool}) ->
  {Hp.Agree(xs, m, m2) == True{} : Bool}:
  +h1 = {(%Equal.sym(Bool, U32.is_zero(b), False{}, hz) :
    {Hp.Agree(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), m, m2) == True{} : Bool}; h) :
    {Hp.Agree(List.append(&2, U32, xs, rest), m, m2) == True{} : Bool}}
  cl.agree_app_l(xs, rest, m, m2, h1)

def cl.vsame_f0(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}:
  +p3 = K.bool.and_l(_, U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h)
  +p2 = K.bool.and_l(_, U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), p3)
  cl.u32_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), p2))

def cl.vsame_f2(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32}:
  +p3 = K.bool.and_l(_, U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h)
  +p2 = K.bool.and_l(_, U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), p3)
  cl.u32_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), p2))

def cl.vsame_f3(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}:
  +p3 = K.bool.and_l(_, U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h)
  cl.u32_eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), K.bool.and_r(_, U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), p3))

def cl.vsame_f4(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(4n, m2, c) == Hp.Fd(4n, m, c) : U32}:
  cl.u32_eq_ok(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), K.bool.and_r(_, U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h))

def cl.vsame_mask(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.V.mask(m2, c) == Hp.V.mask(m, c) : U32}:
  +ef0 = cl.vsame_f0(m, m2, c, h)
  %ef0 : {Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
    U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 57344), 13n))), Hs.Tbl.mask(U32.and(_, 63))) ==
    Hp.V.mask(m, c) : U32}
  {==}

def cl.vcells_agree(+g: Nat, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {Hp.Agree(Hp.V.cells(g, m, c), m, m2) == True{} : Bool}) ->
  {Hp.V.cells(g, m2, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      {==}
    case 1n+f:
      +mk = Hp.V.mask(m, c)
      +hs = K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), m, m2), ha)
      +hrest = K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), m, m2), ha)
      +emk = cl.vsame_mask(m, m2, c, hs)
      +ef2 = cl.vsame_f2(m, m2, c, hs)
      +ef3 = cl.vsame_f3(m, m2, c, hs)
      +ef4 = cl.vsame_f4(m, m2, c, hs)
      +hr3 = cl.agree_vapp(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), m, m2, hrest)
      +hr4 = cl.agree_vapp(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
        Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), m, m2, hr3)
      +ec4 = K.bool.case(U32.is_zero(U32.and(mk, 4)),
        {Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), []) == Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []) : List<&2, U32>},
        +hz =>
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 4)), True{}, hz) :
            {Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), [])) ==
             Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])) : List<&2, U32>}
          {==},
        +hnz =>
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 4), z, []),
            Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), Hp.V.cells(f, m, Hp.Fd(4n, m, c)),
            cl.vcells_agree(f, m, m2, Hp.Fd(4n, m, c), cl.agree_vapp_l(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], m, m2, hnz, hr4))))
      +a4 = Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), [])
      +b4 = Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])
      +ec3 = K.bool.case(U32.is_zero(U32.and(mk, 2)),
        {Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), a4) == Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), b4) : List<&2, U32>},
        +hz =>
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, hz) :
            {Bool.pick(List<&2, U32>, _, a4, List.append(&2, U32, Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), a4)) ==
             Bool.pick(List<&2, U32>, _, b4, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), b4)) : List<&2, U32>}
          ec4,
        +hnz =>
          +e3 = cl.vcells_agree(f, m, m2, Hp.Fd(3n, m, c), cl.agree_vapp_l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), b4, m, m2, hnz, hr3))
          %e3 : {Hp.V.app(U32.and(mk, 2), _, a4) == Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), b4) : List<&2, U32>}
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), z), a4, b4, ec4))
      +a3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), a4)
      +b3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), b4)
      +ec2 = K.bool.case(U32.is_zero(U32.and(mk, 1)),
        {Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), a3) == Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), b3) : List<&2, U32>},
        +hz =>
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), True{}, hz) :
            {Bool.pick(List<&2, U32>, _, a3, List.append(&2, U32, Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), a3)) ==
             Bool.pick(List<&2, U32>, _, b3, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), b3)) : List<&2, U32>}
          ec3,
        +hnz =>
          +e2 = cl.vcells_agree(f, m, m2, Hp.Fd(2n, m, c), cl.agree_vapp_l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), b3, m, m2, hnz, hrest))
          %e2 : {Hp.V.app(U32.and(mk, 1), _, a3) == Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), b3) : List<&2, U32>}
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), z), a3, b3, ec3))
      %emk : {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, c)),
        Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)),
          Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} ==
        Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), b3)} : List<&2, U32>}
      %ef2 : {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, _),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} ==
        Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), b3)} : List<&2, U32>}
      %ef3 : {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, _),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} ==
        Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), b3)} : List<&2, U32>}
      %ef4 : {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, _), [])))} ==
        Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), b3)} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), a3),
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), b3), ec2)

# Every cell in V.cells of a STATIC valid term read is STATIC
def cl.all_static_mem(ps: List<&2, U32>, +m: Cr.Cir.Cells, +p: U32,
  +hs: {Hp.V.all.static(ps, m) == True{} : Bool}, +hm: {K.Mem(ps, p) == True{} : Bool}) ->
  {Hp.Fl(m, p, Mc.F.static()) == True{} : Bool}:
  match ps:
    case Nil{}:
      K.bool.ff({Hp.Fl(m, p, Mc.F.static()) == True{} : Bool}, hm)
    case Con{+x, +rest}:
      +hx = K.bool.and_l(Hp.Fl(m, x, Mc.F.static()), Hp.V.all.static(rest, m), hs)
      +hr = K.bool.and_r(Hp.Fl(m, x, Mc.F.static()), Hp.V.all.static(rest, m), hs)
      cl.or_elim(U32.is_eq(x, p), K.Mem(rest, p), {Hp.Fl(m, p, Mc.F.static()) == True{} : Bool}, hm,
        +he =>
          %cl.u32_eq_ok(x, p, he) : {Hp.Fl(m, _, Mc.F.static()) == True{} : Bool}
          hx,
        +hmr => cl.all_static_mem(rest, m, p, hr, hmr))

def cl.vopt_mem_hd(+b: U32, +v: U32, +rest: List<&2, U32>, +hz: {U32.is_zero(b) == False{} : Bool}) ->
  {K.Mem(Hp.V.opt(b, v, rest), v) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_zero(b), False{}, hz) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{v, rest}), v) == True{} : Bool}
  K.bool.or_l(U32.is_eq(v, v), K.Mem(rest, v), cl.u32_eq_refl(v))

def cl.vopt_mem_tl(+b: U32, +v: U32, +rest: List<&2, U32>, +p: U32, +hm: {K.Mem(rest, p) == True{} : Bool}) ->
  {K.Mem(Hp.V.opt(b, v, rest), p) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {K.Mem(Hp.V.opt(b, v, rest), p) == True{} : Bool},
    +ht =>
      %Equal.sym(Bool, U32.is_zero(b), True{}, ht) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{v, rest}), p) == True{} : Bool}
      hm,
    +hf =>
      %Equal.sym(Bool, U32.is_zero(b), False{}, hf) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{v, rest}), p) == True{} : Bool}
      K.bool.or_r(U32.is_eq(v, p), K.Mem(rest, p), hm))

def cl.vcells_static(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hst: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +q: U32, +hq: {K.Mem(Hp.V.cells(g, m, c), q) == True{} : Bool}) ->
  {Hp.Fl(m, q, Mc.F.static()) == True{} : Bool}:
  match g:
    case 0n:
      cl.none_ne_some(Bk.Term, {Hp.Fl(m, q, Mc.F.static()) == True{} : Bool}, t, etm)
    case 1n+f:
      +etg = Hp.view.tag(1n+f, x, m, c, d, t, etm)
      +hchk = Hp.view.chk(1n+f, x, m, c, d, t, etm)
      +hnb = cl.chk_not_build(x, m, c, d, t, hchk)
      +emk = cl.vmask_of_not_build(m, c, hnb)
      +hsok = cl.chk_st_ok(x, m, c, d, t, hchk)
      +hall = K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m, c), m), _,
        {(%Equal.sym(Bool, Hp.Fl(m, c, Mc.F.static()), True{}, hst) :
          {Bool.or(Bool.not(_), Bool.and(Hp.V.all.static(Hp.Ptrs(m, c), m), Bool.or(Bool.not(U32.is_zero(Hp.Tg(m, c))), Bool.not(U32.is_zero(Hp.Fv(m, c)))))) == True{} : Bool}; hsok) :
          {Bool.and(Hp.V.all.static(Hp.Ptrs(m, c), m), Bool.or(Bool.not(U32.is_zero(Hp.Tg(m, c))), Bool.not(U32.is_zero(Hp.Fv(m, c))))) == True{} : Bool}})
      +mk = Hp.V.mask(m, c)
      +tmk = Hs.Tbl.mask(Hp.Tg(m, c))
      +hq1 = {(%emk : {K.Mem(Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))}, q) == True{} : Bool}; hq) :
        {K.Mem(Con{c, Hp.V.app(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(tmk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))}, q) == True{} : Bool}}
      cl.or_elim(U32.is_eq(c, q),
        K.Mem(Hp.V.app(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(tmk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), q),
        {Hp.Fl(m, q, Mc.F.static()) == True{} : Bool}, hq1,
        +ecq =>
          %cl.u32_eq_ok(c, q, ecq) : {Hp.Fl(m, _, Mc.F.static()) == True{} : Bool}
          hst,
        +hr2 =>
          cl.vapp_mem(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
              Hp.V.app(U32.and(tmk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])),
            q, hr2, {Hp.Fl(m, q, Mc.F.static()) == True{} : Bool},
            +hb2 => +hm2 =>
              +hk2 = Hp.view.kid(f, x, m, c, d, 2n, t, etm, hb2)
              +hb2m = Equal.trans(Bool, U32.is_zero(U32.and(mk, 1)), U32.is_zero(U32.and(tmk, 1)), False{},
                Equal.cong(U32, Bool, z => U32.is_zero(U32.and(z, 1)), mk, tmk, emk), hb2)
              +hs2 = cl.all_static_mem(Hp.Ptrs(m, c), m, Hp.Fd(2n, m, c), hall,
                cl.vopt_mem_hd(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), hb2m))
              +hb2t = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 1)), U32.is_zero(U32.and(tmk, 1)), False{},
                Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 1)), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hb2)
              cl.vkid_some2(t, hb2t, {Hp.Fl(m, q, Mc.F.static()) == True{} : Bool}, +u => +eu =>
                cl.vcells_static(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u,
                  Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
                    Hp.V.kid(t, 2n), Some{u}, hk2, eu), hs2, q, hm2)),
            +hr3 =>
              cl.vapp_mem(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
                Hp.V.app(U32.and(tmk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []),
                q, hr3, {Hp.Fl(m, q, Mc.F.static()) == True{} : Bool},
                +hb3 => +hm3 =>
                  +hk3 = Hp.view.kid(f, x, m, c, d, 3n, t, etm, hb3)
                  +hb3m = Equal.trans(Bool, U32.is_zero(U32.and(mk, 2)), U32.is_zero(U32.and(tmk, 2)), False{},
                    Equal.cong(U32, Bool, z => U32.is_zero(U32.and(z, 2)), mk, tmk, emk), hb3)
                  +hs3 = cl.all_static_mem(Hp.Ptrs(m, c), m, Hp.Fd(3n, m, c), hall,
                    cl.vopt_mem_tl(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])),
                      Hp.Fd(3n, m, c), cl.vopt_mem_hd(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []), hb3m)))
                  +hb3t = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 2)), U32.is_zero(U32.and(tmk, 2)), False{},
                    Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 2)), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hb3)
                  cl.vkid_some3(t, hb3t, {Hp.Fl(m, q, Mc.F.static()) == True{} : Bool}, +u => +eu =>
                    cl.vcells_static(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u,
                      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
                        Hp.V.kid(t, 3n), Some{u}, hk3, eu), hs3, q, hm3)),
                +hr4 =>
                  cl.vapp_mem(U32.and(tmk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], q, hr4,
                    {Hp.Fl(m, q, Mc.F.static()) == True{} : Bool},
                    +hb4 => +hm4 =>
                      +hk4 = Hp.view.kid(f, x, m, c, d, 4n, t, etm, hb4)
                      +hb4m = Equal.trans(Bool, U32.is_zero(U32.and(mk, 4)), U32.is_zero(U32.and(tmk, 4)), False{},
                        Equal.cong(U32, Bool, z => U32.is_zero(U32.and(z, 4)), mk, tmk, emk), hb4)
                      +hs4 = cl.all_static_mem(Hp.Ptrs(m, c), m, Hp.Fd(4n, m, c), hall,
                        cl.vopt_mem_tl(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])),
                          Hp.Fd(4n, m, c), cl.vopt_mem_tl(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []),
                            Hp.Fd(4n, m, c), cl.vopt_mem_hd(U32.and(mk, 4), Hp.Fd(4n, m, c), [], hb4m))))
                      +hb4t = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 4)), U32.is_zero(U32.and(tmk, 4)), False{},
                        Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 4)), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hb4)
                      cl.vkid_some4(t, hb4t, {Hp.Fl(m, q, Mc.F.static()) == True{} : Bool}, +u => +eu =>
                        cl.vcells_static(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), u,
                          Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))),
                            Hp.V.kid(t, 4n), Some{u}, hk4, eu), hs4, q, hm4)),
                    +hmnil => K.bool.ff({Hp.Fl(m, q, Mc.F.static()) == True{} : Bool}, hmnil)))))

# Every pointer of every cell in V.cells(g, m, c) is also in V.cells(g, m, c) (hence Tg < 19)
def cl.vopt_mem_elim(+b: U32, +v: U32, +rest: List<&2, U32>, +p: U32,
  +hm: {K.Mem(Hp.V.opt(b, v, rest), p) == True{} : Bool}, -G: Type,
  fv: @+hz: {U32.is_zero(b) == False{} : Bool} -> @+he: {v == p : U32} -> G,
  fr: @+hr: {K.Mem(rest, p) == True{} : Bool} -> G) -> G:
  K.bool.case(U32.is_zero(b), G,
    +ht =>
      fr((%Equal.sym(Bool, U32.is_zero(b), True{}, ht) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{v, rest}), p) == True{} : Bool}; hm)),
    +hf =>
      +h1 = (%Equal.sym(Bool, U32.is_zero(b), False{}, hf) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{v, rest}), p) == True{} : Bool}; hm)
      cl.or_elim(U32.is_eq(v, p), K.Mem(rest, p), G, h1, +he => fv(hf, cl.u32_eq_ok(v, p, he)), fr))

def cl.vcells_ptrs_lt19(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +l: U32, +hl: {K.Mem(Hp.V.cells(g, m, c), l) == True{} : Bool},
  +p: U32, +hp: {K.Mem(Hp.Ptrs(m, l), p) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool}:
  match g:
    case 0n:
      cl.none_ne_some(Bk.Term, {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool}, t, etm)
    case 1n+f:
      +etg = Hp.view.tag(1n+f, x, m, c, d, t, etm)
      +hnb = cl.chk_not_build(x, m, c, d, t, Hp.view.chk(1n+f, x, m, c, d, t, etm))
      +emk = cl.vmask_of_not_build(m, c, hnb)
      +tmk = Hs.Tbl.mask(Hp.Tg(m, c))
      +hl1 = {(%emk : {K.Mem(Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))}, l) == True{} : Bool}; hl) :
        {K.Mem(Con{c, Hp.V.app(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(tmk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))}, l) == True{} : Bool}}
      cl.or_elim(U32.is_eq(c, l),
        K.Mem(Hp.V.app(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(tmk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), l),
        {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool}, hl1,
        +ecl =>
          +elc = Equal.sym(U32, c, l, cl.u32_eq_ok(c, l, ecl))
          +hpc = Equal.trans(Bool, K.Mem(Hp.Ptrs(m, c), p), K.Mem(Hp.Ptrs(m, l), p), True{},
            Equal.cong(U32, Bool, z => K.Mem(Hp.Ptrs(m, z), p), c, l, cl.u32_eq_ok(c, l, ecl)), hp)
          +hpc2 = {(%emk : {K.Mem(Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c),
            Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(_, 4), Hp.Fd(4n, m, c), []))), p) == True{} : Bool}; hpc) :
            {K.Mem(Hp.V.opt(U32.and(tmk, 1), Hp.Fd(2n, m, c),
              Hp.V.opt(U32.and(tmk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(tmk, 4), Hp.Fd(4n, m, c), []))), p) == True{} : Bool}}
          cl.vopt_mem_elim(U32.and(tmk, 1), Hp.Fd(2n, m, c),
            Hp.V.opt(U32.and(tmk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(tmk, 4), Hp.Fd(4n, m, c), [])),
            p, hpc2, {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool},
            +hb2 => +ep =>
              +hk2 = Hp.view.kid(f, x, m, c, d, 2n, t, etm, hb2)
              +hb2t = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 1)), U32.is_zero(U32.and(tmk, 1)), False{},
                Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 1)), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hb2)
              cl.vkid_some2(t, hb2t, {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool}, +u => +eu =>
                +et2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
                  Hp.V.kid(t, 2n), Some{u}, hk2, eu)
                +etg2 = Hp.view.tag(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u, et2)
                %ep : {U32.is_lt(Hp.Tg(m, _), 19) == True{} : Bool}
                %Equal.sym(U32, Hp.Tg(m, Hp.Fd(2n, m, c)), Hp.V.tag(u), etg2) : {U32.is_lt(_, 19) == True{} : Bool}
                cl.vtag_lt19(u)),
            +hr3 =>
              cl.vopt_mem_elim(U32.and(tmk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(tmk, 4), Hp.Fd(4n, m, c), []),
                p, hr3, {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool},
                +hb3 => +ep =>
                  +hk3 = Hp.view.kid(f, x, m, c, d, 3n, t, etm, hb3)
                  +hb3t = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 2)), U32.is_zero(U32.and(tmk, 2)), False{},
                    Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 2)), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hb3)
                  cl.vkid_some3(t, hb3t, {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool}, +u => +eu =>
                    +et3 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
                      Hp.V.kid(t, 3n), Some{u}, hk3, eu)
                    +etg3 = Hp.view.tag(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u, et3)
                    %ep : {U32.is_lt(Hp.Tg(m, _), 19) == True{} : Bool}
                    %Equal.sym(U32, Hp.Tg(m, Hp.Fd(3n, m, c)), Hp.V.tag(u), etg3) : {U32.is_lt(_, 19) == True{} : Bool}
                    cl.vtag_lt19(u)),
                +hr4 =>
                  cl.vopt_mem_elim(U32.and(tmk, 4), Hp.Fd(4n, m, c), [], p, hr4, {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool},
                    +hb4 => +ep =>
                      +hk4 = Hp.view.kid(f, x, m, c, d, 4n, t, etm, hb4)
                      +hb4t = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 4)), U32.is_zero(U32.and(tmk, 4)), False{},
                        Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 4)), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hb4)
                      cl.vkid_some4(t, hb4t, {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool}, +u => +eu =>
                        +et4 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))),
                          Hp.V.kid(t, 4n), Some{u}, hk4, eu)
                        +etg4 = Hp.view.tag(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), u, et4)
                        %ep : {U32.is_lt(Hp.Tg(m, _), 19) == True{} : Bool}
                        %Equal.sym(U32, Hp.Tg(m, Hp.Fd(4n, m, c)), Hp.V.tag(u), etg4) : {U32.is_lt(_, 19) == True{} : Bool}
                        cl.vtag_lt19(u)),
                    +hmnil => K.bool.ff({U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool}, hmnil)))),
        +hr2 =>
          cl.vapp_mem(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
              Hp.V.app(U32.and(tmk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])),
            l, hr2, {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool},
            +hb2 => +hm2 =>
              +hk2 = Hp.view.kid(f, x, m, c, d, 2n, t, etm, hb2)
              +hb2t = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 1)), U32.is_zero(U32.and(tmk, 1)), False{},
                Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 1)), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hb2)
              cl.vkid_some2(t, hb2t, {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool}, +u => +eu =>
                cl.vcells_ptrs_lt19(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u,
                  Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
                    Hp.V.kid(t, 2n), Some{u}, hk2, eu), l, hm2, p, hp)),
            +hr3 =>
              cl.vapp_mem(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
                Hp.V.app(U32.and(tmk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []),
                l, hr3, {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool},
                +hb3 => +hm3 =>
                  +hk3 = Hp.view.kid(f, x, m, c, d, 3n, t, etm, hb3)
                  +hb3t = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 2)), U32.is_zero(U32.and(tmk, 2)), False{},
                    Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 2)), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hb3)
                  cl.vkid_some3(t, hb3t, {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool}, +u => +eu =>
                    cl.vcells_ptrs_lt19(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u,
                      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
                        Hp.V.kid(t, 3n), Some{u}, hk3, eu), l, hm3, p, hp)),
                +hr4 =>
                  cl.vapp_mem(U32.and(tmk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], l, hr4,
                    {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool},
                    +hb4 => +hm4 =>
                      +hk4 = Hp.view.kid(f, x, m, c, d, 4n, t, etm, hb4)
                      +hb4t = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 4)), U32.is_zero(U32.and(tmk, 4)), False{},
                        Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 4)), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hb4)
                      cl.vkid_some4(t, hb4t, {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool}, +u => +eu =>
                        cl.vcells_ptrs_lt19(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), u,
                          Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))),
                            Hp.V.kid(t, 4n), Some{u}, hk4, eu), l, hm4, p, hp)),
                    +hmnil => K.bool.ff({U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool}, hmnil)))))

# Free list helpers
# -----------------

def cl.free_list_zero(n: Nat, +m: Cr.Cir.Cells) -> {Hp.Free.list(n, m, 0) == Some{[]} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def cl.free_list_cons_elim(r: Maybe<&2, List<&2, U32>>, +f: U32, +F: List<&2, U32>,
  +hc: {Hp.V.cons(f, r) == Some{F} : Maybe<&2, List<&2, U32>>}, -G: Type,
  fn: @+F1: List<&2, U32> -> @+er: {r == Some{F1} : Maybe<&2, List<&2, U32>>} -> @+eF: {Con{f, F1} == F : List<&2, U32>} -> G) -> G:
  match r:
    case None{}:
      cl.none_ne_some(List<&2, U32>, G, F, hc)
    case Some{+F1}:
      fn(F1, {==}, cl.some_eq(List<&2, U32>, Con{f, F1}, F, hc))

def cl.free_list_set(n: Nat, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, +f: U32, +F: List<&2, U32>,
  +hf: {Hp.Free.list(n, m, f) == Some{F} : Maybe<&2, List<&2, U32>>},
  +hnm: {K.Mem(F, o) == False{} : Bool}) ->
  {Hp.Free.list(n, Cr.Cir.Cells.set(m, o, v), f) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      +m2 = Cr.Cir.Cells.set(m, o, v)
      K.bool.case(U32.is_zero(f), {Hp.Free.list(0n, m2, f) == Some{F} : Maybe<&2, List<&2, U32>>},
        +hz =>
          +e0 = {(%Equal.sym(Bool, U32.is_zero(f), True{}, hz) : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) : {Some{[]} == Some{F} : Maybe<&2, List<&2, U32>>}}
          %Equal.sym(Bool, U32.is_zero(f), True{}, hz) : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}
          e0,
        +hnz =>
          +e0 = {(%Equal.sym(Bool, U32.is_zero(f), False{}, hnz) : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) : {None{} == Some{F} : Maybe<&2, List<&2, U32>>}}
          cl.none_ne_some(List<&2, U32>, {Hp.Free.list(0n, m2, f) == Some{F} : Maybe<&2, List<&2, U32>>}, F, e0))
    case 1n+k:
      +m2 = Cr.Cir.Cells.set(m, o, v)
      K.bool.case(U32.is_zero(f), {Hp.Free.list(1n+k, m2, f) == Some{F} : Maybe<&2, List<&2, U32>>},
        +hz =>
          +e0 = {(%Equal.sym(Bool, U32.is_zero(f), True{}, hz) :
            {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
            {Some{[]} == Some{F} : Maybe<&2, List<&2, U32>>}}
          %Equal.sym(Bool, U32.is_zero(f), True{}, hz) :
            {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m2, f), Mc.K.free()), f, Hp.Free.list(k, m2, Hp.Fd(1n, m2, f))) == Some{F} : Maybe<&2, List<&2, U32>>}
          e0,
        +hnz =>
          +hf1 = {(%Equal.sym(Bool, U32.is_zero(f), False{}, hnz) :
            {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
            {Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))) == Some{F} : Maybe<&2, List<&2, U32>>}}
          K.bool.case(U32.is_eq(Hp.Tg(m, f), Mc.K.free()), {Hp.Free.list(1n+k, m2, f) == Some{F} : Maybe<&2, List<&2, U32>>},
            +htg =>
              +hf2 = {(%Equal.sym(Bool, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), True{}, htg) :
                {Hp.V.free.step(False{}, _, f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf1) :
                {Hp.V.cons(f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))) == Some{F} : Maybe<&2, List<&2, U32>>}}
              cl.free_list_cons_elim(Hp.Free.list(k, m, Hp.Fd(1n, m, f)), f, F, hf2,
                {Hp.Free.list(1n+k, m2, f) == Some{F} : Maybe<&2, List<&2, U32>>},
                +F1 => +er => +eF =>
                  +hnm1 = Equal.trans(Bool, K.Mem(Con{f, F1}, o), K.Mem(F, o), False{},
                    Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, o), Con{f, F1}, F, eF), hnm)
                  +hne = Equal.trans(Bool, U32.is_eq(o, f), U32.is_eq(f, o), False{}, cl.u32_eq_sym(o, f), cl.or_fl(U32.is_eq(f, o), K.Mem(F1, o), hnm1))
                  +hnm2 = cl.or_fr(U32.is_eq(f, o), K.Mem(F1, o), hnm1)
                  +eqf = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, f), Bool.pick(Cr.Cir.Cell, U32.is_eq(o, f), v, Cr.Cir.Cells.get(m, f)), Cr.Cir.Cells.get(m, f),
                    Lg.cells.get_set(m, o, v, f),
                    Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, v, Cr.Cir.Cells.get(m, f)), U32.is_eq(o, f), False{}, hne))
                  +etg2 = Equal.trans(Bool, U32.is_eq(Hp.Tg(m2, f), Mc.K.free()), U32.is_eq(Hp.Tg(m, f), Mc.K.free()), True{},
                    Equal.cong(Cr.Cir.Cell, Bool, cell => U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, cell), 63), Mc.K.free()),
                      Cr.Cir.Cells.get(m2, f), Cr.Cir.Cells.get(m, f), eqf), htg)
                  +ef1 = Equal.cong(Cr.Cir.Cell, U32, cell => Cr.Cir.Cell.get(1n, cell), Cr.Cir.Cells.get(m2, f), Cr.Cir.Cells.get(m, f), eqf)
                  +erec = cl.free_list_set(k, m, o, v, Hp.Fd(1n, m, f), F1, er, hnm2)
                  %Equal.sym(Bool, U32.is_zero(f), False{}, hnz) :
                    {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m2, f), Mc.K.free()), f, Hp.Free.list(k, m2, Hp.Fd(1n, m2, f))) == Some{F} : Maybe<&2, List<&2, U32>>}
                  %Equal.sym(Bool, U32.is_eq(Hp.Tg(m2, f), Mc.K.free()), True{}, etg2) :
                    {Hp.V.free.step(False{}, _, f, Hp.Free.list(k, m2, Hp.Fd(1n, m2, f))) == Some{F} : Maybe<&2, List<&2, U32>>}
                  %ef1 : {Hp.V.cons(f, Hp.Free.list(k, m2, _)) == Some{F} : Maybe<&2, List<&2, U32>>}
                  %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(k, m2, Hp.Fd(1n, m, f)), Some{F1}, erec) :
                    {Hp.V.cons(f, _) == Some{F} : Maybe<&2, List<&2, U32>>}
                  Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, Con{f, F1}, F, eF)),
            +hftg =>
              +hf2 = {(%Equal.sym(Bool, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), False{}, hftg) :
                {Hp.V.free.step(False{}, _, f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf1) :
                {None{} == Some{F} : Maybe<&2, List<&2, U32>>}}
              cl.none_ne_some(List<&2, U32>, {Hp.Free.list(1n+k, m2, f) == Some{F} : Maybe<&2, List<&2, U32>>}, F, hf2)))

# Open laws (to be filled next)
# -----------------------------

def Mv.call.frames(x, st, L, rs, fs, chs, c, ys, hs, hw):
  ?TODO

def Mv.mv.ev.ref(x, st, k, fs, iv, ok, hv):
  ?TODO

def Mv.mv.ret.app.lam(x, st, p, f, kind, q, k, a, b, fs, iv, hk, hs):
  ?TODO

def Mv.mv.ret.app.prj(x, st, h, kind, q, k, a, b, fs, iv, hk, hs):
  ?TODO

def Mv.mv.ret.app.mat(x, st, j, h, m, kind, q, k, a, b, fs, iv, hk, hs):
  ?TODO

def Mv.mv.ret.app.call(x, st, v, kind, q, k, a, b, fs, iv, ok, hk, hs, hc):
  ?TODO

def Mv.mv.ret.fun.lam(x, st, v, q, k, p, f, b, fs, iv):
  ?TODO

def Mv.mv.ret.fun.prj(x, st, v, q, k, h, b, fs, iv):
  ?TODO

def Mv.mv.ret.fun.mat(x, st, v, q, k, j, h, m, b, fs, iv):
  ?TODO

def Mv.mv.ret.fun.call(x, st, v, q, k, g, b, fs, iv, ok, hc):
  ?TODO
