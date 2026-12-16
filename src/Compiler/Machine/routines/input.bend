# compiler: layer B4, the proof of input.spec
# ===========================================
#
# One def per law (M.input: its two loops (the bytes from the last, the bits
# of a new byte of the cache)).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../img_small.bend as PG
import ../../Cir/impl.bend as Cr
import ../../Cir/module_round_trip.bend as MO
import ../../Cir/instrs_round_trip.bend as PI
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_first_cell_division.bend as DIV
import ../../Cir/halt.bend as PH
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ./spec.bend as R
import ../logic/impl.bend as LgP
import ../header/impl.bend as HsP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC
import ../image/impl.bend as IP

# =============================================================================
# Section 1: Basic Bool, Nat, U32, List, Cells helpers
# =============================================================================

def in.fromT(b: Bool, h: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, h)

def in.or_fl(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      h

def in.or_fr(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.bool.tf({b == False{} : Bool}, h)

def in.or_elim(a: Bool, b: Bool, -G: Type, +h: {Bool.or(a, b) == True{} : Bool},
  fa: @+ha: {a == True{} : Bool} -> G, fb: @+hb: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      fa({==})
    case False{}:
      fb(h)

def in.not_f_inv(a: Bool, +h: {Bool.not(a) == False{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.bool.tf({False{} == True{} : Bool}, h)

def in.not_t_inv(a: Bool, +h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.bool.tf({True{} == False{} : Bool}, Equal.sym(Bool, False{}, True{}, h))
    case False{}:
      {==}

def in.some_eq(-A: Data, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, a), Some{a}, Some{b}, e)

def in.none_ne_some(-A: Data, -G: Type, +a: A, +e: {None{} == Some{a} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%e : K.maybe.T(A, _); Unit{}))

def in.nat_add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, N.add_zero(b))
    case 1n+p:
      %Equal.sym(Nat, Nat.add(p, b), Nat.add(b, p), in.nat_add_comm(p, b)) : {1n+_ == Nat.add(b, 1n+p) : Nat}
      Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), N.add_succ_r(b, p))

def in.nat_add_assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), in.nat_add_assoc(p, b, c))

def in.nat_mul_succ_r(+k: Nat, +p: Nat) -> {Nat.mul(k, 1n+p) == Nat.add(k, Nat.mul(k, p)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+q:
      %Equal.sym(Nat, Nat.mul(q, 1n+p), Nat.add(q, Nat.mul(q, p)), in.nat_mul_succ_r(q, p)) :
        {1n+Nat.add(p, _) == 1n+Nat.add(q, Nat.add(p, Nat.mul(q, p))) : Nat}
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, Nat.add(q, Nat.mul(q, p))), Nat.add(q, Nat.add(p, Nat.mul(q, p))),
        PG.add_swap(p, q, Nat.mul(q, p)))

def in.nat_sub_self(x: Nat) -> {Nat.sub(x, x) == 0n : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      in.nat_sub_self(p)

def in.nat_sub_succ_l(+a: Nat, +b: Nat, h: N.Le(a, b)) -> {Nat.sub(1n+b, a) == 1n+Nat.sub(b, a) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({Nat.sub(0n, p) == 1n+0n : Nat}, h)
    case 1n+p 1n+q:
      in.nat_sub_succ_l(p, q, h)

def in.nat_lt_of_le_succ(a: Nat, b: Nat, h: N.Le(1n+a, b)) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 1n+p 1n+q:
      in.nat_lt_of_le_succ(p, q, h)

def in.nat_le_succ_of_lt(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      K.bool.ff(N.Le(1n, 0n), h)
    case 0n 1n+q:
      N.le_zero(q)
    case 1n+p 0n:
      K.bool.ff(N.Le(2n+p, 0n), h)
    case 1n+p 1n+q:
      in.nat_le_succ_of_lt(p, q, h)

# U32 comparison and arithmetic
# -----------------------------

def in.cmp_eq_bit(ab: Bool, bb: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(ab, bb, c)) == True{} : Bool}) -> {ab == bb : Bool}:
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

def in.cmp_eq_tail(ab: Bool, bb: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(ab, bb, c)) == True{} : Bool}) -> {Cmp.is_eq(c) == True{} : Bool}:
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

def in.word_eq_ok(+n: Nat, +a: Word(n), +b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +eb = in.cmp_eq_bit(ab, bb, Word.cmp(p, at, bt), h)
          +et = in.word_eq_ok(p, at, bt, in.cmp_eq_tail(ab, bb, Word.cmp(p, at, bt), h))
          %eb : {WCon{ab, at} == WCon{_, bt} : Word(1n+p)}
          %et : {WCon{ab, at} == WCon{ab, _} : Word(1n+p)}
          {==}

def in.u32_eq_ok(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{aw} U32{bw}:
      Equal.cong(Word(32n), U32, w => U32{w}, aw, bw, in.word_eq_ok(32n, aw, bw, h))

def in.word_cmp_refl(+n: Nat, a: Word(n)) -> {Word.cmp(n, a, a) == EQ{} : Cmp}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          %Equal.sym(Cmp, Word.cmp(p, at, at), EQ{}, in.word_cmp_refl(p, at)) :
            {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
          {==}
        case WCon{True{}, +at}:
          %Equal.sym(Cmp, Word.cmp(p, at, at), EQ{}, in.word_cmp_refl(p, at)) :
            {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
          {==}

def in.u32_eq_refl(a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{w}:
      Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, w, w), EQ{}, in.word_cmp_refl(32n, w))

def in.u32_eq_of(+a: U32, +b: U32, e: {a == b : U32}) -> {U32.is_eq(a, b) == True{} : Bool}:
  %e : {U32.is_eq(a, _) == True{} : Bool}
  in.u32_eq_refl(a)

def in.u32_ne_of_lt(+a: U32, +b: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) -> {U32.is_eq(a, b) == False{} : Bool}:
  K.bool.case(U32.is_eq(a, b), {U32.is_eq(a, b) == False{} : Bool},
    ht =>
      +eab = in.u32_eq_ok(a, b, ht)
      +h2 = N.le_rw_r(1n+U32.to_nat(a), U32.to_nat(b), U32.to_nat(a),
        Equal.cong(U32, Nat, z => U32.to_nat(z), b, a, Equal.sym(U32, a, b, eab)), h)
      Empty.absurd({U32.is_eq(a, b) == False{} : Bool}, N.not_succ_le(U32.to_nat(a), h2)),
    hf => hf)

def in.u32_ne_of_gt(+a: U32, +b: U32, h: N.Le(1n+U32.to_nat(b), U32.to_nat(a))) -> {U32.is_eq(a, b) == False{} : Bool}:
  K.bool.case(U32.is_eq(a, b), {U32.is_eq(a, b) == False{} : Bool},
    ht =>
      +eab = in.u32_eq_ok(a, b, ht)
      +h2 = N.le_rw_r(1n+U32.to_nat(b), U32.to_nat(a), U32.to_nat(b),
        Equal.cong(U32, Nat, z => U32.to_nat(z), a, b, eab), h)
      Empty.absurd({U32.is_eq(a, b) == False{} : Bool}, N.not_succ_le(U32.to_nat(b), h2)),
    hf => hf)

def in.cmp_lt_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: N.T(Cmp.is_lt(c))) -> N.Le(1n+x, y):
  match c:
    case LT{}:
      h
    case EQ{}:
      Empty.absurd(N.Le(1n+x, y), e)
    case GT{}:
      Empty.absurd(N.Le(1n+x, y), e)

def in.u32_lt_nat(+a: U32, +b: U32, +e: {U32.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  in.cmp_lt_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_lt(a, b), e))

def in.u32_le_nat(+a: U32, +b: U32, +e: {U32.is_le(a, b) == True{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  N.rel_le(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_le(a, b), e))

def in.cmp_nlt_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), +e: {Cmp.is_lt(c) == False{} : Bool}) -> N.Le(y, x):
  match c:
    case LT{}:
      K.bool.tf(N.Le(y, x), e)
    case EQ{}:
      N.le_rw_r(y, y, x, Equal.sym(Nat, x, y, h), N.le_refl(y))
    case GT{}:
      N.weaken(y, x, h)

def in.u32_nlt_nat(+a: U32, +b: U32, +e: {U32.is_lt(a, b) == False{} : Bool}) -> N.Le(U32.to_nat(b), U32.to_nat(a)):
  in.cmp_nlt_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

def in.cmp_ngt_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), +e: {Cmp.is_gt(c) == False{} : Bool}) -> N.Le(x, y):
  match c:
    case LT{}:
      N.weaken(x, y, h)
    case EQ{}:
      N.le_rw_r(x, x, y, h, N.le_refl(x))
    case GT{}:
      K.bool.tf(N.Le(x, y), e)

def in.u32_ngt_nat(+a: U32, +b: U32, +e: {U32.is_gt(a, b) == False{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  in.cmp_ngt_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

def in.cmp_nge_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), +e: {Cmp.is_ge(c) == False{} : Bool}) -> N.Le(1n+x, y):
  match c:
    case LT{}:
      h
    case EQ{}:
      K.bool.tf(N.Le(1n+x, y), e)
    case GT{}:
      K.bool.tf(N.Le(1n+x, y), e)

def in.u32_nge_nat(+a: U32, +b: U32, +e: {U32.is_ge(a, b) == False{} : Bool}) -> N.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  in.cmp_nge_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

def in.cmp_le_of_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), le: N.Le(x, y)) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, h, le)))

def in.u32_le_of_nat(+a: U32, +b: U32, le: N.Le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_le(a, b) == True{} : Bool}:
  in.cmp_le_of_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), le)

def in.cmp_lt_of_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), lt: N.Le(1n+x, y)) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, h), lt)))
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, h, N.weaken(x, y, lt))))

def in.u32_lt_of_nat(+a: U32, +b: U32, lt: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) -> {U32.is_lt(a, b) == True{} : Bool}:
  in.cmp_lt_of_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), lt)

def in.le_double_inv(a: Nat, b: Nat, h: N.Le(Nat.double(a), Nat.double(b))) -> N.Le(a, b):
  match a b:
    case 0n _:
      N.le_zero(b)
    case 1n+p 0n:
      Empty.absurd(N.Le(1n+p, 0n), h)
    case 1n+p 1n+q:
      in.le_double_inv(p, q, h)

def in.le_odd_even_inv(a: Nat, b: Nat, h: N.Le(1n+Nat.double(a), Nat.double(b))) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      h
    case 0n 1n+q:
      N.le_zero(q)
    case 1n+p 0n:
      Empty.absurd(N.Le(2n+p, 0n), h)
    case 1n+p 1n+q:
      in.le_odd_even_inv(p, q, h)

def in.word_inc_nat(+n: Nat, w: Word(n), u: Word(n), h: N.Le(1n+Word.to_nat(n, w), Word.to_nat(n, u))) ->
  {Word.to_nat(n, Word.inc(n, w)) == 1n+Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w u:
        case WNil{} WNil{}:
          Empty.absurd({0n == 1n : Nat}, h)
    case 1n+p:
      match w u:
        case WCon{False{}, +wt} _:
          {==}
        case WCon{True{}, +wt} WCon{False{}, +ut}:
          +ht = in.le_double_inv(1n+Word.to_nat(p, wt), Word.to_nat(p, ut), h)
          %Equal.sym(Nat, Word.to_nat(p, Word.inc(p, wt)), 1n+Word.to_nat(p, wt), in.word_inc_nat(p, wt, ut, ht)) :
            {Nat.double(_) == 2n+Nat.double(Word.to_nat(p, wt)) : Nat}
          {==}
        case WCon{True{}, +wt} WCon{True{}, +ut}:
          +ht = in.le_odd_even_inv(Word.to_nat(p, wt), Word.to_nat(p, ut), h)
          %Equal.sym(Nat, Word.to_nat(p, Word.inc(p, wt)), 1n+Word.to_nat(p, wt), in.word_inc_nat(p, wt, ut, ht)) :
            {Nat.double(_) == 2n+Nat.double(Word.to_nat(p, wt)) : Nat}
          {==}

def in.u32_inc_nat(+a: U32, +u: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(u))) -> {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a u:
    case U32{aw} U32{uw}:
      in.word_inc_nat(32n, aw, uw, h)

def in.u32_zero_ok(+a: U32, +h: {U32.is_zero(a) == True{} : Bool}) -> {a == 0 : U32}:
  in.u32_eq_ok(a, 0, h)

def in.u32_zero_of_nat(+a: U32, +h: N.Le(1n, U32.to_nat(a))) -> {U32.is_zero(a) == False{} : Bool}:
  in.u32_ne_of_gt(a, 0, h)

def in.u32_ne_zero.go(c: Cmp, +a: U32, +ec: {U32.cmp(a, 0) == c : Cmp}, r: N.Rel(c, U32.to_nat(a), 0n),
  +h: {U32.is_zero(a) == False{} : Bool}) -> N.Le(1n, U32.to_nat(a)):
  match c:
    case LT{}:
      Empty.absurd(N.Le(1n, U32.to_nat(a)), r)
    case EQ{}:
      K.bool.tf2(N.Le(1n, U32.to_nat(a)), U32.is_zero(a),
        Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U32.cmp(a, 0), EQ{}, ec), h)
    case GT{}:
      r

def in.u32_ne_zero(+a: U32, +h: {U32.is_zero(a) == False{} : Bool}) -> N.Le(1n, U32.to_nat(a)):
  +c = U32.cmp(a, 0)
  in.u32_ne_zero.go(c, a, {==}, N.U32.rel(a, 0), h)

def in.nat_sub_0(n: Nat) -> {Nat.sub(n, 0n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def in.nat_add_1_sub_1(n: Nat, h: N.Le(1n, n)) -> {1n+Nat.sub(n, 1n) == n : Nat}:
  match n:
    case 0n:
      Empty.absurd({1n == 0n : Nat}, h)
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(p, 0n), p, in.nat_sub_0(p))

def in.u32_lt_of_le_ne.go(c: Cmp, +a: U32, +b: U32, +ec: {U32.cmp(a, b) == c : Cmp}, r: N.Rel(c, U32.to_nat(a), U32.to_nat(b)),
  hle: N.Le(U32.to_nat(a), U32.to_nat(b)), +hne: {U32.is_eq(a, b) == False{} : Bool}) -> N.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  match c:
    case LT{}:
      r
    case EQ{}:
      K.bool.tf2(N.Le(1n+U32.to_nat(a), U32.to_nat(b)), U32.is_eq(a, b),
        Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U32.cmp(a, b), EQ{}, ec), hne)
    case GT{}:
      Empty.absurd(N.Le(1n+U32.to_nat(a), U32.to_nat(b)), N.not_succ_le(U32.to_nat(b),
        N.le_trans(1n+U32.to_nat(b), U32.to_nat(a), U32.to_nat(b), r, hle)))

def in.u32_lt_of_le_ne(+a: U32, +b: U32, hle: N.Le(U32.to_nat(a), U32.to_nat(b)), +hne: {U32.is_eq(a, b) == False{} : Bool}) ->
  N.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  in.u32_lt_of_le_ne.go(U32.cmp(a, b), a, b, {==}, N.U32.rel(a, b), hle, hne)

# =============================================================================
# Section 2: Start, input length, and first cell bounds (k < first <= 214748364)
# =============================================================================

# Wasm.length32(i) == Some{len} gives U32.to_nat(len) == List.length(i) and Wasm.encode.len(i) == len
def in.wones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, in.wones(p)}

def in.cf_tt(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, True{}, c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def in.cf_ft(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, True{}, c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def in.wd_inc0(+n: Nat, w: Word(n)) -> {Cmp.is_eq(Word.cmp(n, w, in.wones(n))) == Cmp.is_eq(Word.cmp(n, Word.inc(n, w), Word.zero(n))) : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          Equal.trans(Bool, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, t, in.wones(p)))), False{},
            Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, t, Word.zero(p)))),
            in.cf_ft(Word.cmp(p, t, in.wones(p))),
            Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, t, Word.zero(p)))), False{},
              K.cmp.fin_tf(Word.cmp(p, t, Word.zero(p)))))
        case WCon{True{}, +t}:
          Equal.trans(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, t, in.wones(p)))), Cmp.is_eq(Word.cmp(p, t, in.wones(p))),
            Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, Word.inc(p, t), Word.zero(p)))),
            in.cf_tt(Word.cmp(p, t, in.wones(p))),
            Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, t, in.wones(p))), Cmp.is_eq(Word.cmp(p, Word.inc(p, t), Word.zero(p))),
              Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, Word.inc(p, t), Word.zero(p)))),
              in.wd_inc0(p, t),
              Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, Word.inc(p, t), Word.zero(p)))),
                Cmp.is_eq(Word.cmp(p, Word.inc(p, t), Word.zero(p))), K.cmp.fin_ff(Word.cmp(p, Word.inc(p, t), Word.zero(p))))))

def in.u32_inc0(n: U32) -> {U32.is_eq(n, 4294967295) == U32.is_zero(U32.inc(n)) : Bool}:
  match n:
    case U32{w}:
      in.wd_inc0(32n, w)

def in.len32_if(b: Bool, +n: U32, +rest: List<&2, Word(8n)>, +v: U32, eb: {U32.is_eq(n, 4294967295) == b : Bool},
  e: {Wa.Wasm.length32.if(b, u => Wa.Wasm.length32.go(rest, U32.inc(n))) == Some{v} : Maybe<&2, U32>},
  ih: {Wa.Wasm.length32.go(rest, U32.inc(n)) == Some{v} : Maybe<&2, U32>} ->
    {Nat.add(U32.to_nat(U32.inc(n)), List.length(&2, Word(8n), rest)) == U32.to_nat(v) : Nat}) ->
  {Nat.add(U32.to_nat(n), 1n+List.length(&2, Word(8n), rest)) == U32.to_nat(v) : Nat}:
  match b:
    case True{}:
      in.none_ne_some(U32, {Nat.add(U32.to_nat(n), 1n+List.length(&2, Word(8n), rest)) == U32.to_nat(v) : Nat}, v, e)
    case False{}:
      +ei = PI.U32.inc_nat(n, Equal.trans(Bool, False{}, U32.is_eq(n, 4294967295), U32.is_zero(U32.inc(n)),
        Equal.sym(Bool, U32.is_eq(n, 4294967295), False{}, eb), in.u32_inc0(n)))
      %Equal.sym(Nat, Nat.add(U32.to_nat(n), 1n+List.length(&2, Word(8n), rest)), 1n+Nat.add(U32.to_nat(n), List.length(&2, Word(8n), rest)),
        N.add_succ_r(U32.to_nat(n), List.length(&2, Word(8n), rest))) : {_ == U32.to_nat(v) : Nat}
      %ei : {Nat.add(_, List.length(&2, Word(8n), rest)) == U32.to_nat(v) : Nat}
      ih(e)

def in.len32_go(xs: List<&2, Word(8n)>, +n: U32, +v: U32, e: {Wa.Wasm.length32.go(xs, n) == Some{v} : Maybe<&2, U32>}) ->
  {Nat.add(U32.to_nat(n), List.length(&2, Word(8n), xs)) == U32.to_nat(v) : Nat}:
  match xs:
    case Nil{}:
      Equal.trans(Nat, Nat.add(U32.to_nat(n), 0n), U32.to_nat(n), U32.to_nat(v), N.add_zero(U32.to_nat(n)),
        Equal.cong(U32, Nat, z => U32.to_nat(z), n, v, in.some_eq(U32, n, v, e)))
    case Con{_, +rest}:
      in.len32_if(U32.is_eq(n, 4294967295), n, rest, v, {==}, e, y => in.len32_go(rest, U32.inc(n), v, y))

def in.len32_nat(+i: List<&2, Word(8n)>, +len: U32, e: {Wa.Wasm.length32(i) == Some{len} : Maybe<&2, U32>}) ->
  {List.length(&2, Word(8n), i) == U32.to_nat(len) : Nat}:
  Equal.trans(Nat, List.length(&2, Word(8n), i), Nat.add(U32.to_nat(0), List.length(&2, Word(8n), i)), U32.to_nat(len),
    Equal.sym(Nat, Nat.add(U32.to_nat(0), List.length(&2, Word(8n), i)), List.length(&2, Word(8n), i), N.zero_add(List.length(&2, Word(8n), i))),
    in.len32_go(i, 0, len, e))

def in.enc_len_from(-A: Data, xs: List<&2, A>) -> {U32.from_nat(List.length(&2, A, xs)) == Cr.Wasm.encode.len(A, xs) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +r}:
      Equal.cong(U32, U32, y => U32.inc(y), U32.from_nat(List.length(&2, A, r)), Cr.Wasm.encode.len(A, r), in.enc_len_from(A, r))

def in.len32_enc(+i: List<&2, Word(8n)>, +len: U32, e: {Wa.Wasm.length32(i) == Some{len} : Maybe<&2, U32>}) ->
  {Cr.Wasm.encode.len(Word(8n), i) == len : U32}:
  +en = in.len32_nat(i, len, e)
  Equal.trans(U32, Cr.Wasm.encode.len(Word(8n), i), U32.from_nat(List.length(&2, Word(8n), i)), len,
    Equal.sym(U32, U32.from_nat(List.length(&2, Word(8n), i)), Cr.Wasm.encode.len(Word(8n), i), in.enc_len_from(Word(8n), i)),
    Equal.trans(U32, U32.from_nat(List.length(&2, Word(8n), i)), U32.from_nat(U32.to_nat(len)), len,
      Equal.cong(Nat, U32, z => U32.from_nat(z), List.length(&2, Word(8n), i), U32.to_nat(len), en),
      Z.from.to(len)))

# Extract parts of I.Start
def in.mb_is_ok(r: Maybe<&2, U32>, +v: U32, +h: {I.Mb.is(r, v) == True{} : Bool}) -> {r == Some{v} : Maybe<&2, U32>}:
  match r:
    case None{}:
      K.bool.ff({None{} == Some{v} : Maybe<&2, U32>}, h)
    case Some{u}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, u, v, in.u32_eq_ok(u, v, h))

def in.start_k(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +s: {I.Start(cells, i, m, k, len, pg, lim, first) == True{} : Bool}) -> {k == Cr.Wasm.encode.len(Cr.Cir.Cell, cells) : U32}:
  +s1 = K.bool.and_l(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) && U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) &&
    U32.is_eq(lim, Wa.Wasm.min(m, 65536)) && I.Mb.is(Wa.Wasm.length32(i), len) &&
    I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg),
    U32.is_eq(first, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len))), s)
  +s2 = K.bool.and_l(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) && U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) &&
    U32.is_eq(lim, Wa.Wasm.min(m, 65536)) && I.Mb.is(Wa.Wasm.length32(i), len),
    I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg), s1)
  +s3 = K.bool.and_l(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) && U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) &&
    U32.is_eq(lim, Wa.Wasm.min(m, 65536)), I.Mb.is(Wa.Wasm.length32(i), len), s2)
  +s4 = K.bool.and_l(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) && U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m),
    U32.is_eq(lim, Wa.Wasm.min(m, 65536)), s3)
  in.u32_eq_ok(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells),
    K.bool.and_l(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)), U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m), s4))

def in.start_len(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +s: {I.Start(cells, i, m, k, len, pg, lim, first) == True{} : Bool}) -> {Wa.Wasm.length32(i) == Some{len} : Maybe<&2, U32>}:
  +s1 = K.bool.and_l(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) && U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) &&
    U32.is_eq(lim, Wa.Wasm.min(m, 65536)) && I.Mb.is(Wa.Wasm.length32(i), len) &&
    I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg),
    U32.is_eq(first, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len))), s)
  +s2 = K.bool.and_l(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) && U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) &&
    U32.is_eq(lim, Wa.Wasm.min(m, 65536)) && I.Mb.is(Wa.Wasm.length32(i), len),
    I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg), s1)
  in.mb_is_ok(Wa.Wasm.length32(i), len,
    K.bool.and_r(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) && U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) &&
      U32.is_eq(lim, Wa.Wasm.min(m, 65536)), I.Mb.is(Wa.Wasm.length32(i), len), s2))

def in.start_alloc(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +s: {I.Start(cells, i, m, k, len, pg, lim, first) == True{} : Bool}) ->
  {Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim) == Some{pg} : Maybe<&2, U32>}:
  +s1 = K.bool.and_l(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) && U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) &&
    U32.is_eq(lim, Wa.Wasm.min(m, 65536)) && I.Mb.is(Wa.Wasm.length32(i), len) &&
    I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg),
    U32.is_eq(first, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len))), s)
  in.mb_is_ok(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg,
    K.bool.and_r(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) && U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) &&
      U32.is_eq(lim, Wa.Wasm.min(m, 65536)) && I.Mb.is(Wa.Wasm.length32(i), len),
      I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg), s1))

def in.start_first(+cells: List<&2, Cr.Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32, +pg: U32, +lim: U32, +first: U32,
  +s: {I.Start(cells, i, m, k, len, pg, lim, first) == True{} : Bool}) ->
  {first == Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len)) : U32}:
  in.u32_eq_ok(first, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len)),
    K.bool.and_r(U32.is_eq(k, Cr.Wasm.encode.len(Cr.Cir.Cell, cells)) && U32.is_le(Cr.Cir.pages(Cr.Cir.input.at(k)), m) &&
      U32.is_eq(lim, Wa.Wasm.min(m, 65536)) && I.Mb.is(Wa.Wasm.length32(i), len) &&
      I.Mb.is(Cr.Cir.alloc.pages(k, len, Cr.Cir.pages(Cr.Cir.input.at(k)), lim), pg),
      U32.is_eq(first, Cr.Cir.first(k, U32.add(Cr.Cir.input.at(k), len))), s))

def in.alloc_end_ok(bad: Bool, +end: U32, +p: U32, +lim: U32, +pg: U32,
  +e: {Cr.Cir.alloc.end(bad, end, p, lim) == Some{pg} : Maybe<&2, U32>}) -> {bad == False{} : Bool}:
  match bad:
    case False{}:
      {==}
    case True{}:
      in.none_ne_some(U32, {True{} == False{} : Bool}, pg, e)

# 20 * x without big constants
def in.t20(+x: Nat) -> Nat:
  Nat.add(N.D(4n, x), N.D(2n, x))

def in.t20_mul(+x: Nat) -> {Nat.mul(x, 20n) == in.t20(x) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Nat, Nat.mul(p, 20n), in.t20(p), in.t20_mul(p)) : {20n+_ == Nat.add(N.D(4n, 1n+p), N.D(2n, 1n+p)) : Nat}
      Equal.trans(Nat, 20n+Nat.add(N.D(4n, p), N.D(2n, p)), Nat.add(16n+N.D(4n, p), 4n+N.D(2n, p)), Nat.add(N.D(4n, 1n+p), N.D(2n, 1n+p)),
        Equal.trans(Nat, 16n+(4n+Nat.add(N.D(4n, p), N.D(2n, p))), 16n+Nat.add(N.D(4n, p), 4n+N.D(2n, p)),
          Nat.add(16n+N.D(4n, p), 4n+N.D(2n, p)),
          Equal.cong(Nat, Nat, z => 16n+z, 4n+Nat.add(N.D(4n, p), N.D(2n, p)), Nat.add(N.D(4n, p), 4n+N.D(2n, p)),
            Equal.sym(Nat, Nat.add(N.D(4n, p), 4n+N.D(2n, p)), 4n+Nat.add(N.D(4n, p), N.D(2n, p)),
              Equal.trans(Nat, Nat.add(N.D(4n, p), 4n+N.D(2n, p)), Nat.add(4n+N.D(2n, p), N.D(4n, p)), 4n+Nat.add(N.D(4n, p), N.D(2n, p)),
                in.nat_add_comm(N.D(4n, p), 4n+N.D(2n, p)),
                Equal.cong(Nat, Nat, z => 4n+z, Nat.add(N.D(2n, p), N.D(4n, p)), Nat.add(N.D(4n, p), N.D(2n, p)),
                  in.nat_add_comm(N.D(2n, p), N.D(4n, p)))))),
          {==}),
        {==})

def in.t20_mono(+a: Nat, +b: Nat, +h: N.Le(a, b)) -> N.Le(in.t20(a), in.t20(b)):
  N.add_mono(N.D(4n, a), N.D(4n, b), N.D(2n, a), N.D(2n, b),
    N.double_mono(N.D(3n, a), N.D(3n, b), N.double_mono(N.D(2n, a), N.D(2n, b),
      N.double_mono(N.D(1n, a), N.D(1n, b), N.double_mono(a, b, h)))),
    N.double_mono(N.D(1n, a), N.D(1n, b), N.double_mono(a, b, h)))

def in.le_double(+a: Nat) -> N.Le(a, Nat.double(a)):
  match a:
    case 0n:
      Unit{}
    case 1n+p:
      N.le_succ(p, Nat.double(p), in.le_double(p))

def in.shl1_nat(+w: Word(32n), +T: Nat, +eT: {N.D(32n, PH.H.bn(True{})) == T : Nat}, +H: Nat, +eH: {Nat.double(H) == T : Nat},
  h: N.Le(1n+Nat.double(Word.to_nat(32n, w)), T)) ->
  {Word.to_nat(32n, Word.shl.put(32n, False{}, w)) == Nat.double(Word.to_nat(32n, w)) : Nat}:
  +ep = PH.H.put(32n, False{}, w)
  +h2 = N.le_rw_r(1n+Nat.double(Word.to_nat(32n, w)), T, Nat.double(H), Equal.sym(Nat, Nat.double(H), T, eH), h)
  +pf = DIV.pout.f(PH.H.pout(32n, False{}, w), False{}, w, T, eT, H, eH,
    in.le_odd_even_inv(Word.to_nat(32n, w), H, h2), {==})
  +ep0 = {(%pf : {Nat.add(Word.to_nat(32n, Word.shl.put(32n, False{}, w)), N.D(32n, PH.H.bn(_))) == Nat.double(Word.to_nat(32n, w)) : Nat}; ep) :
    {Nat.add(Word.to_nat(32n, Word.shl.put(32n, False{}, w)), 0n) == Nat.double(Word.to_nat(32n, w)) : Nat}}
  Equal.trans(Nat, Word.to_nat(32n, Word.shl.put(32n, False{}, w)), Nat.add(Word.to_nat(32n, Word.shl.put(32n, False{}, w)), 0n),
    Nat.double(Word.to_nat(32n, w)),
    Equal.sym(Nat, Nat.add(Word.to_nat(32n, Word.shl.put(32n, False{}, w)), 0n), Word.to_nat(32n, Word.shl.put(32n, False{}, w)),
      N.add_zero(Word.to_nat(32n, Word.shl.put(32n, False{}, w)))),
    ep0)

def in.u32_shl1(+x: U32, +T: Nat, +eT: {N.D(32n, PH.H.bn(True{})) == T : Nat}, +H: Nat, +eH: {Nat.double(H) == T : Nat},
  h: N.Le(1n+Nat.double(U32.to_nat(x)), T)) ->
  {U32.to_nat(U32.shl(x)) == Nat.double(U32.to_nat(x)) : Nat}:
  match x:
    case U32{w}:
      match w:
        case WCon{+b, +t}:
          in.shl1_nat(WCon{b, t}, T, eT, H, eH, h)

def in.shln_nat(+s: Nat, +x: U32, +T: Nat, +eT: {N.D(32n, PH.H.bn(True{})) == T : Nat}, +H: Nat, +eH: {Nat.double(H) == T : Nat},
  +h: N.Le(1n+N.D(s, U32.to_nat(x)), T)) ->
  {U32.to_nat(U32.shln(x, s)) == N.D(s, U32.to_nat(x)) : Nat}:
  match s:
    case 0n:
      {==}
    case 1n+p:
      +ih = in.shln_nat(p, x, T, eT, H, eH, N.le_trans(1n+N.D(p, U32.to_nat(x)), 1n+Nat.double(N.D(p, U32.to_nat(x))), T,
        in.le_double(N.D(p, U32.to_nat(x))), h))
      +h2 = N.le_rw_l(1n+Nat.double(N.D(p, U32.to_nat(x))), 1n+Nat.double(U32.to_nat(U32.shln(x, p))), T,
        Equal.cong(Nat, Nat, z => 1n+Nat.double(z), N.D(p, U32.to_nat(x)), U32.to_nat(U32.shln(x, p)),
          Equal.sym(Nat, U32.to_nat(U32.shln(x, p)), N.D(p, U32.to_nat(x)), ih)), h)
      Equal.trans(Nat, U32.to_nat(U32.shl(U32.shln(x, p))), Nat.double(U32.to_nat(U32.shln(x, p))), Nat.double(N.D(p, U32.to_nat(x))),
        in.u32_shl1(U32.shln(x, p), T, eT, H, eH, h2),
        Equal.cong(Nat, Nat, z => Nat.double(z), U32.to_nat(U32.shln(x, p)), N.D(p, U32.to_nat(x)), ih))

def in.u32_add_nat.go(c: Bool, +A: Nat, +B: Nat, +S: Nat, +T: Nat, eT: {N.D(32n, PH.H.bn(True{})) == T : Nat},
  h: N.Le(1n+Nat.add(A, B), T), e: {Nat.add(S, N.D(32n, PH.H.bn(c))) == Nat.add(A, B) : Nat}) -> {S == Nat.add(A, B) : Nat}:
  match c:
    case False{}:
      Equal.trans(Nat, S, Nat.add(S, 0n), Nat.add(A, B), Equal.sym(Nat, Nat.add(S, 0n), S, N.add_zero(S)), e)
    case True{}:
      +e1 = {(%eT : {Nat.add(S, _) == Nat.add(A, B) : Nat}; e) : {Nat.add(S, T) == Nat.add(A, B) : Nat}}
      +l1 = N.le_rw_r(T, Nat.add(S, T), Nat.add(A, B), e1, N.le_add_l(S, T))
      Empty.absurd({S == Nat.add(A, B) : Nat}, N.not_succ_le(Nat.add(A, B), N.le_trans(1n+Nat.add(A, B), T, Nat.add(A, B), h, l1)))

def in.u32_add_nat(+a: U32, +b: U32, +T: Nat, +eT: {N.D(32n, PH.H.bn(True{})) == T : Nat},
  h: N.Le(1n+Nat.add(U32.to_nat(a), U32.to_nat(b)), T)) ->
  {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match a b:
    case U32{+aw} U32{+bw}:
      in.u32_add_nat.go(PH.H.cout(32n, aw, bw, False{}), Word.to_nat(32n, aw), Word.to_nat(32n, bw),
        Word.to_nat(32n, Word.adc(32n, aw, bw, False{}, False{})), T, eT, h, PH.H.adc(32n, aw, bw, False{}))

def in.word_lt_pow(+n: Nat, w: Word(n)) -> N.Le(1n+Word.to_nat(n, w), N.D(n, 1n)):
  match n:
    case 0n:
      match w:
        case WNil{}:
          Unit{}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          N.weaken(1n+Nat.double(Word.to_nat(p, t)), N.D(1n+p, 1n),
            N.double_mono(1n+Word.to_nat(p, t), N.D(p, 1n), in.word_lt_pow(p, t)))
        case WCon{True{}, +t}:
          N.double_mono(1n+Word.to_nat(p, t), N.D(p, 1n), in.word_lt_pow(p, t))

def in.u32_lt_pow(+x: U32, +T: Nat, +eT: {N.D(32n, 1n) == T : Nat}) -> N.Le(1n+U32.to_nat(x), T):
  match x:
    case U32{w}:
      N.le_rw_r(1n+Word.to_nat(32n, w), N.D(32n, 1n), T, eT, in.word_lt_pow(32n, w))

def in.d_le_exp(+a: Nat, +b: Nat, +x: Nat, h: N.Le(a, b)) -> N.Le(N.D(a, x), N.D(b, x)):
  match a b:
    case 0n 0n:
      N.le_refl(x)
    case 0n 1n+q:
      N.le_trans(x, N.D(q, x), Nat.double(N.D(q, x)), in.d_le_exp(0n, q, x, N.le_zero(q)), in.le_double(N.D(q, x)))
    case 1n+p 0n:
      Empty.absurd(N.Le(N.D(1n+p, x), x), h)
    case 1n+p 1n+q:
      N.double_mono(N.D(p, x), N.D(q, x), in.d_le_exp(p, q, x, h))

def in.u32_w(x: U32) -> Word(32n):
  match x:
    case U32{w}:
      w

def in.shl1_nc(+w: Word(32n), +h: {PH.H.pout(32n, False{}, w) == False{} : Bool}) ->
  {Word.to_nat(32n, Word.shl.put(32n, False{}, w)) == Nat.double(Word.to_nat(32n, w)) : Nat}:
  +ep = PH.H.put(32n, False{}, w)
  +ep0 = {(%h : {Nat.add(Word.to_nat(32n, Word.shl.put(32n, False{}, w)), N.D(32n, PH.H.bn(_))) == Nat.double(Word.to_nat(32n, w)) : Nat}; ep) :
    {Nat.add(Word.to_nat(32n, Word.shl.put(32n, False{}, w)), 0n) == Nat.double(Word.to_nat(32n, w)) : Nat}}
  Equal.trans(Nat, Word.to_nat(32n, Word.shl.put(32n, False{}, w)), Nat.add(Word.to_nat(32n, Word.shl.put(32n, False{}, w)), 0n),
    Nat.double(Word.to_nat(32n, w)),
    Equal.sym(Nat, Nat.add(Word.to_nat(32n, Word.shl.put(32n, False{}, w)), 0n), Word.to_nat(32n, Word.shl.put(32n, False{}, w)),
      N.add_zero(Word.to_nat(32n, Word.shl.put(32n, False{}, w)))),
    ep0)

def in.u32_shl1_nc(+x: U32, +h: {PH.H.pout(32n, False{}, in.u32_w(x)) == False{} : Bool}) ->
  {U32.to_nat(U32.shl(x)) == Nat.double(U32.to_nat(x)) : Nat}:
  match x:
    case U32{w}:
      match w:
        case WCon{+b, +t}:
          in.shl1_nc(WCon{b, t}, h)

def in.u32_add_nc(+a: U32, +b: U32, +h: {PH.H.cout(32n, in.u32_w(a), in.u32_w(b), False{}) == False{} : Bool}) ->
  {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match a b:
    case U32{+aw} U32{+bw}:
      +ea = PH.H.adc(32n, aw, bw, False{})
      +ea0 = {(%h : {Nat.add(Word.to_nat(32n, Word.adc(32n, aw, bw, False{}, False{})), N.D(32n, PH.H.bn(_))) == Nat.add(Word.to_nat(32n, aw), Word.to_nat(32n, bw)) : Nat}; ea) :
        {Nat.add(Word.to_nat(32n, Word.adc(32n, aw, bw, False{}, False{})), 0n) == Nat.add(Word.to_nat(32n, aw), Word.to_nat(32n, bw)) : Nat}}
      Equal.trans(Nat, Word.to_nat(32n, Word.adc(32n, aw, bw, False{}, False{})),
        Nat.add(Word.to_nat(32n, Word.adc(32n, aw, bw, False{}, False{})), 0n),
        Nat.add(Word.to_nat(32n, aw), Word.to_nat(32n, bw)),
        Equal.sym(Nat, Nat.add(Word.to_nat(32n, Word.adc(32n, aw, bw, False{}, False{})), 0n),
          Word.to_nat(32n, Word.adc(32n, aw, bw, False{}, False{})),
          N.add_zero(Word.to_nat(32n, Word.adc(32n, aw, bw, False{}, False{})))),
        ea0)

def in.t20_eq(+a: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +s: U32,
  +p0: {PH.H.pout(32n, False{}, in.u32_w(a)) == False{} : Bool},
  +e01: {U32.shl(a) == a1 : U32},
  +p1: {PH.H.pout(32n, False{}, in.u32_w(a1)) == False{} : Bool},
  +e12: {U32.shl(a1) == a2 : U32},
  +p2: {PH.H.pout(32n, False{}, in.u32_w(a2)) == False{} : Bool},
  +e23: {U32.shl(a2) == a3 : U32},
  +p3: {PH.H.pout(32n, False{}, in.u32_w(a3)) == False{} : Bool},
  +e34: {U32.shl(a3) == a4 : U32},
  +pc: {PH.H.cout(32n, in.u32_w(a4), in.u32_w(a2), False{}) == False{} : Bool},
  +es: {U32.add(a4, a2) == s : U32}) -> {in.t20(U32.to_nat(a)) == U32.to_nat(s) : Nat}:
  +e1 = Equal.trans(Nat, U32.to_nat(a1), U32.to_nat(U32.shl(a)), Nat.double(U32.to_nat(a)),
    Equal.cong(U32, Nat, z => U32.to_nat(z), a1, U32.shl(a), Equal.sym(U32, U32.shl(a), a1, e01)),
    in.u32_shl1_nc(a, p0))
  +e2 = Equal.trans(Nat, U32.to_nat(a2), Nat.double(U32.to_nat(a1)), N.D(2n, U32.to_nat(a)),
    Equal.trans(Nat, U32.to_nat(a2), U32.to_nat(U32.shl(a1)), Nat.double(U32.to_nat(a1)),
      Equal.cong(U32, Nat, z => U32.to_nat(z), a2, U32.shl(a1), Equal.sym(U32, U32.shl(a1), a2, e12)),
      in.u32_shl1_nc(a1, p1)),
    Equal.cong(Nat, Nat, z => Nat.double(z), U32.to_nat(a1), Nat.double(U32.to_nat(a)), e1))
  +e3 = Equal.trans(Nat, U32.to_nat(a3), Nat.double(U32.to_nat(a2)), N.D(3n, U32.to_nat(a)),
    Equal.trans(Nat, U32.to_nat(a3), U32.to_nat(U32.shl(a2)), Nat.double(U32.to_nat(a2)),
      Equal.cong(U32, Nat, z => U32.to_nat(z), a3, U32.shl(a2), Equal.sym(U32, U32.shl(a2), a3, e23)),
      in.u32_shl1_nc(a2, p2)),
    Equal.cong(Nat, Nat, z => Nat.double(z), U32.to_nat(a2), N.D(2n, U32.to_nat(a)), e2))
  +e4 = Equal.trans(Nat, U32.to_nat(a4), Nat.double(U32.to_nat(a3)), N.D(4n, U32.to_nat(a)),
    Equal.trans(Nat, U32.to_nat(a4), U32.to_nat(U32.shl(a3)), Nat.double(U32.to_nat(a3)),
      Equal.cong(U32, Nat, z => U32.to_nat(z), a4, U32.shl(a3), Equal.sym(U32, U32.shl(a3), a4, e34)),
      in.u32_shl1_nc(a3, p3)),
    Equal.cong(Nat, Nat, z => Nat.double(z), U32.to_nat(a3), N.D(3n, U32.to_nat(a)), e3))
  +eadd = Equal.trans(Nat, U32.to_nat(s), U32.to_nat(U32.add(a4, a2)), Nat.add(U32.to_nat(a4), U32.to_nat(a2)),
    Equal.cong(U32, Nat, z => U32.to_nat(z), s, U32.add(a4, a2), Equal.sym(U32, U32.add(a4, a2), s, es)),
    in.u32_add_nc(a4, a2, pc))
  Equal.sym(Nat, U32.to_nat(s), in.t20(U32.to_nat(a)),
    Equal.trans(Nat, U32.to_nat(s), Nat.add(U32.to_nat(a4), U32.to_nat(a2)), in.t20(U32.to_nat(a)),
      eadd,
      Equal.trans(Nat, Nat.add(U32.to_nat(a4), U32.to_nat(a2)),
        Nat.add(N.D(4n, U32.to_nat(a)), U32.to_nat(a2)), in.t20(U32.to_nat(a)),
        Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(a2)), U32.to_nat(a4), N.D(4n, U32.to_nat(a)), e4),
        Equal.cong(Nat, Nat, z => Nat.add(N.D(4n, U32.to_nat(a)), z), U32.to_nat(a2), N.D(2n, U32.to_nat(a)), e2))))

def in.le_u32_trans(+a: Nat, +x: U32, +y: U32, h1: N.Le(a, U32.to_nat(x)), +e: {U32.is_le(x, y) == True{} : Bool}) -> N.Le(a, U32.to_nat(y)):
  N.le_trans(a, U32.to_nat(x), U32.to_nat(y), h1, in.u32_le_nat(x, y, e))

def in.t20_lt_pow(+c: U32, +u: U32, +v: U32, +T: Nat, +eT1: {N.D(32n, 1n) == T : Nat},
  +e: {in.t20(U32.to_nat(u)) == U32.to_nat(v) : Nat},
  h: N.Le(U32.to_nat(c), U32.to_nat(u))) -> N.Le(1n+in.t20(U32.to_nat(c)), T):
  N.le_trans(1n+in.t20(U32.to_nat(c)), 1n+in.t20(U32.to_nat(u)), T,
    in.t20_mono(U32.to_nat(c), U32.to_nat(u), h),
    N.le_rw_l(1n+U32.to_nat(v), 1n+in.t20(U32.to_nat(u)), T,
      Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(v), in.t20(U32.to_nat(u)), Equal.sym(Nat, in.t20(U32.to_nat(u)), U32.to_nat(v), e)),
      in.u32_lt_pow(v, T, eT1)))

# Cir.at(c) == 20 * c for c <= M214 (where 20 * M214 = M4294 < 2^32)
def in.cir_at_nat.go(+c: U32, +u: U32, +v: U32, +T: Nat, +eT1: {N.D(32n, 1n) == T : Nat},
  +eT: {N.D(32n, PH.H.bn(True{})) == T : Nat}, +H: Nat, +eH: {Nat.double(H) == T : Nat},
  +et: {in.t20(U32.to_nat(u)) == U32.to_nat(v) : Nat},
  h: N.Le(U32.to_nat(c), U32.to_nat(u))) -> {U32.to_nat(Cr.Cir.at(c)) == in.t20(U32.to_nat(c)) : Nat}:
  +h20 = in.t20_lt_pow(c, u, v, T, eT1, et, h)
  +h4 = N.le_trans(1n+N.D(4n, U32.to_nat(c)), 1n+in.t20(U32.to_nat(c)), T, N.le_add_r(N.D(4n, U32.to_nat(c)), N.D(2n, U32.to_nat(c))), h20)
  +h2 = N.le_trans(1n+N.D(2n, U32.to_nat(c)), 1n+in.t20(U32.to_nat(c)), T, N.le_add_l(N.D(4n, U32.to_nat(c)), N.D(2n, U32.to_nat(c))), h20)
  +e4 = in.shln_nat(4n, c, T, eT, H, eH, h4)
  +e2 = in.shln_nat(2n, c, T, eT, H, eH, h2)
  +ha = N.le_rw_l(1n+in.t20(U32.to_nat(c)), 1n+Nat.add(U32.to_nat(U32.shln(c, 4n)), U32.to_nat(U32.shln(c, 2n))), T,
    Equal.cong(Nat, Nat, z => 1n+z, in.t20(U32.to_nat(c)), Nat.add(U32.to_nat(U32.shln(c, 4n)), U32.to_nat(U32.shln(c, 2n))),
      Equal.trans(Nat, Nat.add(N.D(4n, U32.to_nat(c)), N.D(2n, U32.to_nat(c))),
        Nat.add(U32.to_nat(U32.shln(c, 4n)), N.D(2n, U32.to_nat(c))),
        Nat.add(U32.to_nat(U32.shln(c, 4n)), U32.to_nat(U32.shln(c, 2n))),
        Equal.cong(Nat, Nat, z => Nat.add(z, N.D(2n, U32.to_nat(c))), N.D(4n, U32.to_nat(c)), U32.to_nat(U32.shln(c, 4n)),
          Equal.sym(Nat, U32.to_nat(U32.shln(c, 4n)), N.D(4n, U32.to_nat(c)), e4)),
        Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(U32.shln(c, 4n)), z), N.D(2n, U32.to_nat(c)), U32.to_nat(U32.shln(c, 2n)),
          Equal.sym(Nat, U32.to_nat(U32.shln(c, 2n)), N.D(2n, U32.to_nat(c)), e2)))), h20)
  Equal.trans(Nat, U32.to_nat(Cr.Cir.at(c)), Nat.add(U32.to_nat(U32.shln(c, 4n)), U32.to_nat(U32.shln(c, 2n))), in.t20(U32.to_nat(c)),
    in.u32_add_nat(U32.shln(c, 4n), U32.shln(c, 2n), T, eT, ha),
    Equal.trans(Nat, Nat.add(U32.to_nat(U32.shln(c, 4n)), U32.to_nat(U32.shln(c, 2n))),
      Nat.add(N.D(4n, U32.to_nat(c)), U32.to_nat(U32.shln(c, 2n))), in.t20(U32.to_nat(c)),
      Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(U32.shln(c, 2n))), U32.to_nat(U32.shln(c, 4n)), N.D(4n, U32.to_nat(c)), e4),
      Equal.cong(Nat, Nat, z => Nat.add(N.D(4n, U32.to_nat(c)), z), U32.to_nat(U32.shln(c, 2n)), N.D(2n, U32.to_nat(c)), e2)))

def in.cir_at_nat(+c: U32, +u: U32, +v: U32,
  +et: {in.t20(U32.to_nat(u)) == U32.to_nat(v) : Nat},
  h: N.Le(U32.to_nat(c), U32.to_nat(u))) -> {U32.to_nat(Cr.Cir.at(c)) == in.t20(U32.to_nat(c)) : Nat}:
  in.cir_at_nat.go(c, u, v, N.D(32n, 1n), {==},
    Equal.cong(Nat, Nat, z => N.D(32n, z), PH.H.bn(True{}), 1n, {==}),
    N.D(31n, 1n), Equal.sym(Nat, N.D(32n, 1n), Nat.double(N.D(31n, 1n)), DIV.dsucc(31n, 1n)), et, h)

# Div by 20: q = U32.div(x, 20) satisfies q * 20 + r = x with r < 20
def in.mul20_lt_inv(+a: Nat, +b: Nat, h: N.Le(1n+Nat.mul(a, 20n), Nat.mul(b, 20n))) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      Empty.absurd(N.Le(1n, 0n), h)
    case 0n 1n+q:
      N.le_zero(q)
    case 1n+p 0n:
      Empty.absurd(N.Le(2n+p, 0n), h)
    case 1n+p 1n+q:
      in.mul20_lt_inv(p, q, DIV.le.cancel.l(20n, 1n+Nat.mul(p, 20n), Nat.mul(q, 20n), h))

def in.div20_bounds.of(+xw: Word(32n),
  dmr: DIV.DM(32n, U32.divmod.go(32n, xw, 20), U32.to_nat(20), Word.to_nat(32n, xw))) ->
  &r:Nat -> {Nat.add(Nat.mul(U32.to_nat(U32.div(U32{xw}, 20)), 20n), r) == Word.to_nat(32n, xw) : Nat} & N.Le(1n+r, 20n):
  (+eq, +lt) = dmr
  +edq = Equal.cong(U32, Nat, z => U32.to_nat(z), U32.div.fin(U32.divmod.go(32n, xw, 20)),
    U32{DIV.dq(32n, U32.divmod.go(32n, xw, 20))}, DIV.div.dq(U32.divmod.go(32n, xw, 20)))
  +eq2 = Equal.trans(Nat, Nat.add(Nat.mul(U32.to_nat(U32.div(U32{xw}, 20)), 20n), U32.to_nat(DIV.dr(32n, U32.divmod.go(32n, xw, 20)))),
    Nat.add(Nat.mul(Word.to_nat(32n, DIV.dq(32n, U32.divmod.go(32n, xw, 20))), 20n), U32.to_nat(DIV.dr(32n, U32.divmod.go(32n, xw, 20)))),
    Word.to_nat(32n, xw),
    Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(z, 20n), U32.to_nat(DIV.dr(32n, U32.divmod.go(32n, xw, 20)))),
      U32.to_nat(U32.div(U32{xw}, 20)), Word.to_nat(32n, DIV.dq(32n, U32.divmod.go(32n, xw, 20))),
      Equal.trans(Nat, U32.to_nat(U32.div(U32{xw}, 20)), U32.to_nat(U32{DIV.dq(32n, U32.divmod.go(32n, xw, 20))}),
        Word.to_nat(32n, DIV.dq(32n, U32.divmod.go(32n, xw, 20))), edq,
        N.u32_to_nat(DIV.dq(32n, U32.divmod.go(32n, xw, 20))))),
    eq)
  (U32.to_nat(DIV.dr(32n, U32.divmod.go(32n, xw, 20))), (eq2, lt))

def in.div20_dm31(+xw: Word(32n), +b: U32, +e: Nat, +e31: {e == 31n : Nat},
  +hb: N.Le(U32.to_nat(b), N.D(5n, 1n)), +he: N.Le(5n, e), +hb1: N.Le(1n, U32.to_nat(b))) ->
  DIV.DM(32n, U32.divmod.go(32n, xw, b), U32.to_nat(b), Word.to_nat(32n, xw)):
  +eH = Equal.trans(Nat, Nat.double(N.D(e, 1n)), N.D(1n+e, 1n), N.D(32n, 1n),
    Equal.sym(Nat, N.D(1n+e, 1n), Nat.double(N.D(e, 1n)), DIV.dsucc(e, 1n)),
    Equal.cong(Nat, Nat, z => N.D(1n+z, 1n), e, 31n, e31))
  DIV.dm(32n, xw, b, N.D(32n, 1n), Equal.cong(Nat, Nat, z => N.D(32n, z), PH.H.bn(True{}), 1n, {==}),
    N.D(e, 1n), eH, N.le_trans(U32.to_nat(b), N.D(5n, 1n), N.D(e, 1n), hb, in.d_le_exp(5n, e, 1n, he)), hb1)

def in.div20_bounds(+x: U32) ->
  &r:Nat -> {Nat.add(Nat.mul(U32.to_nat(U32.div(x, 20)), 20n), r) == U32.to_nat(x) : Nat} & N.Le(1n+r, 20n):
  match x:
    case U32{+xw}:
      in.div20_bounds.of(xw, in.div20_dm31(xw, 20, 31n, {==}, Unit{}, Unit{}, Unit{}))

# first bounds: k < first and first <= M214
def in.first_bounds.f(+k: U32, +E: U32, +first: U32, +M214: U32, +M4294: U32,
  +et20: {in.t20(U32.to_nat(M214)) == U32.to_nat(M4294) : Nat},
  +hk214: N.Le(1n+U32.to_nat(k), U32.to_nat(M214)),
  +einc_k: {U32.to_nat(U32.inc(k)) == 1n+U32.to_nat(k) : Nat},
  +hEmax: N.Le(U32.to_nat(E), U32.to_nat(M4294)),
  +eb: {U32.is_ge(Cr.Cir.at(U32.inc(k)), E) == False{} : Bool},
  +ef: {first == U32.inc(U32.div(U32.sub(E, 1), 20)) : U32},
  db: &r:Nat -> {Nat.add(Nat.mul(U32.to_nat(U32.div(U32.sub(E, 1), 20)), 20n), r) == U32.to_nat(U32.sub(E, 1)) : Nat} & N.Le(1n+r, 20n)) ->
  N.Le(1n+U32.to_nat(k), U32.to_nat(first)) & N.Le(U32.to_nat(first), U32.to_nat(M214)):
  (+r, (+eqr, +hr20)) = db
  +hlt = in.u32_nge_nat(Cr.Cir.at(U32.inc(k)), E, eb)
  +h1E = N.le_trans(1n, 1n+U32.to_nat(Cr.Cir.at(U32.inc(k))), U32.to_nat(E), N.le_zero(U32.to_nat(Cr.Cir.at(U32.inc(k)))), hlt)
  +esub = DIV.sub.nat(E, 1, h1E)
  +q = U32.div(U32.sub(E, 1), 20)
  +eqE1 = Equal.trans(Nat, Nat.add(Nat.mul(U32.to_nat(q), 20n), r), U32.to_nat(U32.sub(E, 1)), Nat.sub(U32.to_nat(E), 1n), eqr, esub)
  +eE = Equal.trans(Nat, 1n+Nat.add(Nat.mul(U32.to_nat(q), 20n), r), 1n+Nat.sub(U32.to_nat(E), 1n), U32.to_nat(E),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.mul(U32.to_nat(q), 20n), r), Nat.sub(U32.to_nat(E), 1n), eqE1),
    in.nat_add_1_sub_1(U32.to_nat(E), h1E))
  +h_q20_lt = N.le_trans(1n+Nat.mul(U32.to_nat(q), 20n), 1n+Nat.add(Nat.mul(U32.to_nat(q), 20n), r), Nat.mul(U32.to_nat(M214), 20n),
    N.le_add_r(Nat.mul(U32.to_nat(q), 20n), r),
    N.le_rw_l(U32.to_nat(E), 1n+Nat.add(Nat.mul(U32.to_nat(q), 20n), r), Nat.mul(U32.to_nat(M214), 20n),
      Equal.sym(Nat, 1n+Nat.add(Nat.mul(U32.to_nat(q), 20n), r), U32.to_nat(E), eE),
      N.le_rw_r(U32.to_nat(E), U32.to_nat(M4294), Nat.mul(U32.to_nat(M214), 20n),
        Equal.sym(Nat, Nat.mul(U32.to_nat(M214), 20n), U32.to_nat(M4294),
          Equal.trans(Nat, Nat.mul(U32.to_nat(M214), 20n), in.t20(U32.to_nat(M214)), U32.to_nat(M4294),
            in.t20_mul(U32.to_nat(M214)), et20)),
        hEmax)))
  +hq_lt = in.mul20_lt_inv(U32.to_nat(q), U32.to_nat(M214), h_q20_lt)
  +einc_q = in.u32_inc_nat(q, M214, hq_lt)
  +ef_q = Equal.trans(Nat, U32.to_nat(first), U32.to_nat(U32.inc(q)), 1n+U32.to_nat(q),
    Equal.cong(U32, Nat, z => U32.to_nat(z), first, U32.inc(q), ef), einc_q)
  +eat = Equal.trans(Nat, U32.to_nat(Cr.Cir.at(U32.inc(k))), in.t20(U32.to_nat(U32.inc(k))), Nat.mul(1n+U32.to_nat(k), 20n),
    in.cir_at_nat(U32.inc(k), M214, M4294, et20, N.le_rw_l(1n+U32.to_nat(k), U32.to_nat(U32.inc(k)), U32.to_nat(M214),
      Equal.sym(Nat, U32.to_nat(U32.inc(k)), 1n+U32.to_nat(k), einc_k), hk214)),
    Equal.trans(Nat, in.t20(U32.to_nat(U32.inc(k))), Nat.mul(U32.to_nat(U32.inc(k)), 20n), Nat.mul(1n+U32.to_nat(k), 20n),
      Equal.sym(Nat, Nat.mul(U32.to_nat(U32.inc(k)), 20n), in.t20(U32.to_nat(U32.inc(k))), in.t20_mul(U32.to_nat(U32.inc(k)))),
      Equal.cong(Nat, Nat, z => Nat.mul(z, 20n), U32.to_nat(U32.inc(k)), 1n+U32.to_nat(k), einc_k)))
  +h_k1_lt_q1 = N.le_trans(1n+Nat.mul(1n+U32.to_nat(k), 20n), U32.to_nat(E), Nat.mul(1n+U32.to_nat(q), 20n),
    N.le_rw_l(1n+U32.to_nat(Cr.Cir.at(U32.inc(k))), 1n+Nat.mul(1n+U32.to_nat(k), 20n), U32.to_nat(E),
      Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(Cr.Cir.at(U32.inc(k))), Nat.mul(1n+U32.to_nat(k), 20n), eat), hlt),
    N.le_rw_l(1n+Nat.add(Nat.mul(U32.to_nat(q), 20n), r), U32.to_nat(E), Nat.mul(1n+U32.to_nat(q), 20n), eE,
      N.le_rw_r(1n+Nat.add(Nat.mul(U32.to_nat(q), 20n), r), Nat.add(Nat.mul(U32.to_nat(q), 20n), 20n), 20n+Nat.mul(U32.to_nat(q), 20n),
        in.nat_add_comm(Nat.mul(U32.to_nat(q), 20n), 20n),
        N.le_rw_l(Nat.add(Nat.mul(U32.to_nat(q), 20n), 1n+r), 1n+Nat.add(Nat.mul(U32.to_nat(q), 20n), r),
          Nat.add(Nat.mul(U32.to_nat(q), 20n), 20n), N.add_succ_r(Nat.mul(U32.to_nat(q), 20n), r),
          N.add_mono(Nat.mul(U32.to_nat(q), 20n), Nat.mul(U32.to_nat(q), 20n), 1n+r, 20n,
            N.le_refl(Nat.mul(U32.to_nat(q), 20n)), hr20)))))
  +hk_le_q = in.mul20_lt_inv(1n+U32.to_nat(k), 1n+U32.to_nat(q), h_k1_lt_q1)
  (N.le_rw_r(1n+U32.to_nat(k), 1n+U32.to_nat(q), U32.to_nat(first), Equal.sym(Nat, U32.to_nat(first), 1n+U32.to_nat(q), ef_q),
     N.weaken(1n+U32.to_nat(k), 1n+U32.to_nat(q), hk_le_q)),
   N.le_rw_l(1n+U32.to_nat(q), U32.to_nat(first), U32.to_nat(M214), Equal.sym(Nat, U32.to_nat(first), 1n+U32.to_nat(q), ef_q), hq_lt))

def in.first_bounds.of(b: Bool, +k: U32, +E: U32, +first: U32, +M67: U32, +M214: U32, +M4294: U32,
  +a1: U32, +a2: U32, +a3: U32, +a4: U32,
  +h67_214: {U32.is_le(M67, M214) == True{} : Bool},
  +p0: {PH.H.pout(32n, False{}, in.u32_w(M214)) == False{} : Bool},
  +e01: {U32.shl(M214) == a1 : U32},
  +p1: {PH.H.pout(32n, False{}, in.u32_w(a1)) == False{} : Bool},
  +e12: {U32.shl(a1) == a2 : U32},
  +p2: {PH.H.pout(32n, False{}, in.u32_w(a2)) == False{} : Bool},
  +e23: {U32.shl(a2) == a3 : U32},
  +p3: {PH.H.pout(32n, False{}, in.u32_w(a3)) == False{} : Bool},
  +e34: {U32.shl(a3) == a4 : U32},
  +pc: {PH.H.cout(32n, in.u32_w(a4), in.u32_w(a2), False{}) == False{} : Bool},
  +es: {U32.add(a4, a2) == M4294 : U32},
  +hkM: N.Le(1n+U32.to_nat(k), U32.to_nat(M67)),
  +hEmax: N.Le(U32.to_nat(E), U32.to_nat(M4294)),
  +eb: {U32.is_ge(Cr.Cir.at(U32.inc(k)), E) == b : Bool},
  +ef: {first == Bool.pick(U32, b, U32.inc(k), U32.inc(U32.div(U32.sub(E, 1), 20))) : U32}) ->
  N.Le(1n+U32.to_nat(k), U32.to_nat(first)) & N.Le(U32.to_nat(first), U32.to_nat(M214)):
  match b:
    case True{}:
      +hk214 = in.le_u32_trans(1n+U32.to_nat(k), M67, M214, hkM, h67_214)
      +einc_k = in.u32_inc_nat(k, M214, hk214)
      +ef2 = Equal.trans(Nat, U32.to_nat(first), U32.to_nat(U32.inc(k)), 1n+U32.to_nat(k),
        Equal.cong(U32, Nat, z => U32.to_nat(z), first, U32.inc(k), ef), einc_k)
      (N.le_rw_r(1n+U32.to_nat(k), 1n+U32.to_nat(k), U32.to_nat(first), Equal.sym(Nat, U32.to_nat(first), 1n+U32.to_nat(k), ef2),
         N.le_refl(1n+U32.to_nat(k))),
       N.le_rw_l(1n+U32.to_nat(k), U32.to_nat(first), U32.to_nat(M214), Equal.sym(Nat, U32.to_nat(first), 1n+U32.to_nat(k), ef2), hk214))
    case False{}:
      +hk214 = in.le_u32_trans(1n+U32.to_nat(k), M67, M214, hkM, h67_214)
      +einc_k = in.u32_inc_nat(k, M214, hk214)
      +et20 = in.t20_eq(M214, a1, a2, a3, a4, M4294, p0, e01, p1, e12, p2, e23, p3, e34, pc, es)
      in.first_bounds.f(k, E, first, M214, M4294, et20, hk214, einc_k, hEmax, eb, ef, in.div20_bounds(U32.sub(E, 1)))

def in.start_first_bounds(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32,
  +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}) ->
  N.Le(1n+U32.to_nat(k), U32.to_nat(first)) & N.Le(U32.to_nat(first), U32.to_nat(214748364)):
  +ek = in.start_k(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, s)
  +ea = in.start_alloc(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, s)
  +ef = in.start_first(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, s)
  +hsm = MO.lt_le(List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(67108864), PG.img.small.nat(p, ds, rd, small))
  +n = List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds))
  +ekn = Equal.trans(Nat, U32.to_nat(k), U32.to_nat(U32.from_nat(n)), n,
    Equal.cong(U32, Nat, z => U32.to_nat(z), k, U32.from_nat(n),
      Equal.trans(U32, k, Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)), U32.from_nat(n), ek,
        Equal.sym(U32, U32.from_nat(n), Cr.Wasm.encode.len(Cr.Cir.Cell, Mc.Img.cells(ds)), in.enc_len_from(Cr.Cir.Cell, Mc.Img.cells(ds))))),
    MO.tofrom(n, 67108864, N.weaken(n, U32.to_nat(67108864), hsm)))
  +hkM = N.le_rw_l(1n+n, 1n+U32.to_nat(k), U32.to_nat(67108864),
    Equal.cong(Nat, Nat, z => 1n+z, n, U32.to_nat(k), Equal.sym(Nat, U32.to_nat(k), n, ekn)), hsm)
  +E = U32.add(Cr.Cir.input.at(k), len)
  +hbad = in.alloc_end_ok(U32.is_lt(E, Cr.Cir.input.at(k)) || U32.is_gt(E, 4294967280), E, Cr.Cir.pages(Cr.Cir.input.at(k)), lim, pg, ea)
  +hEmax = in.u32_ngt_nat(E, 4294967280, in.or_fr(U32.is_lt(E, Cr.Cir.input.at(k)), U32.is_gt(E, 4294967280), hbad))
  in.first_bounds.of(U32.is_ge(Cr.Cir.at(U32.inc(k)), E), k, E, first,
    67108864, 214748364, 4294967280, 429496728, 858993456, 1717986912, 3435973824,
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==},
    hkM, hEmax, {==}, ef)

# =============================================================================
# Section 3: Initial state H and blank cache 16..271
# =============================================================================

def in.free_list_zero(n: Nat, +m: Cr.Cir.Cells) -> {Hp.Free.list(n, m, 0) == Some{[]} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def in.start_H.of(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +k: U32, +pg: U32, +lim: U32, +first: U32,
  +himg: {Hp.ImgOK(I.Cx.of(ds, k, first), Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})) == True{} : Bool},
  fb: N.Le(1n+U32.to_nat(k), U32.to_nat(first)) & N.Le(U32.to_nat(first), U32.to_nat(214748364))) ->
  {Hp.H(I.Cx.of(ds, k, first), I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i), [], [], [], []) == True{} : Bool}:
  (+hkf, +hf214) = fb
  +x = I.Cx.of(ds, k, first)
  +st0 = I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i)
  +hfree = I.st0.reg(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i, Mc.R.free(), {==})
  +hsp = I.st0.reg(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i, Mc.R.sp(), {==})
  +hfr0 = Equal.cong(Maybe<&2, U32>, U32, r => Maybe.default(&2, U32, r, 0), Lg.Reg(st0, Mc.R.free()), Some{0}, hfree)
  +hsp0 = Equal.cong(Maybe<&2, U32>, U32, r => Maybe.default(&2, U32, r, 0), Lg.Reg(st0, Mc.R.sp()), Some{0}, hsp)
  +hvfree = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(st0), Hp.Free.list(U32.to_nat(first), Lg.St.cells(st0), 0), Some{[]},
    Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(first), Lg.St.cells(st0), z), Lg.St.reg(st0, Mc.R.free()), 0, hfr0),
    in.free_list_zero(U32.to_nat(first), Lg.St.cells(st0)))
  +hpart = {(%Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(st0), Some{[]}, hvfree) : {Hp.Part.of(_, x, st0, []) == True{} : Bool};
    %Equal.sym(Nat, Nat.sub(U32.to_nat(first), U32.to_nat(first)), 0n, in.nat_sub_self(U32.to_nat(first))) :
      {Nat.is_eq(0n, _) == True{} : Bool};
    {==}) : {Hp.Part(x, st0, []) == True{} : Bool}}
  +hfix1 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st0)), U32.is_eq(k, k), himg, in.u32_eq_refl(k))
  +hfix2 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st0)) && U32.is_eq(k, k), U32.is_eq(first, first), hfix1, in.u32_eq_refl(first))
  +hfix3 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st0)) && U32.is_eq(k, k) && U32.is_eq(first, first), U32.is_lt(k, first), hfix2,
    in.u32_lt_of_nat(k, first, hkf))
  +hfix4 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st0)) && U32.is_eq(k, k) && U32.is_eq(first, first) && U32.is_lt(k, first),
    U32.is_le(first, first), hfix3, in.u32_le_of_nat(first, first, N.le_refl(U32.to_nat(first))))
  +hfix5 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st0)) && U32.is_eq(k, k) && U32.is_eq(first, first) && U32.is_lt(k, first) &&
    U32.is_le(first, first), U32.is_le(first, 214748364), hfix4, in.u32_le_of_nat(first, 214748364, hf214))
  +hnregs = Equal.trans(Bool, Nat.is_eq(Lg.St.nregs(st0), Mc.Mach.regs()), Nat.is_eq(Mc.Mach.regs(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_eq(z, Mc.Mach.regs()), Lg.St.nregs(st0), Mc.Mach.regs(),
      I.st0.nregs(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i)), {==})
  +hfix6 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st0)) && U32.is_eq(k, k) && U32.is_eq(first, first) && U32.is_lt(k, first) &&
    U32.is_le(first, first) && U32.is_le(first, 214748364), Nat.is_eq(Lg.St.nregs(st0), Mc.Mach.regs()), hfix5, hnregs)
  +hfix7 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st0)) && U32.is_eq(k, k) && U32.is_eq(first, first) && U32.is_lt(k, first) &&
    U32.is_le(first, first) && U32.is_le(first, 214748364) && Nat.is_eq(Lg.St.nregs(st0), Mc.Mach.regs()),
    U32.is_zero(Lg.St.outn(st0)), hfix6, {==})
  +hfix8 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st0)) && U32.is_eq(k, k) && U32.is_eq(first, first) && U32.is_lt(k, first) &&
    U32.is_le(first, first) && U32.is_le(first, 214748364) && Nat.is_eq(Lg.St.nregs(st0), Mc.Mach.regs()) &&
    U32.is_zero(Lg.St.outn(st0)), Hp.V.no_out(Lg.St.out(st0)), hfix7, {==})
  +hfrz = Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.reg(st0, Mc.R.free()), 0, hfr0)
  +hfix = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st0)) && U32.is_eq(k, k) && U32.is_eq(first, first) && U32.is_lt(k, first) &&
    U32.is_le(first, first) && U32.is_le(first, 214748364) && Nat.is_eq(Lg.St.nregs(st0), Mc.Mach.regs()) &&
    U32.is_zero(Lg.St.outn(st0)) && Hp.V.no_out(Lg.St.out(st0)),
    U32.is_zero(Lg.St.reg(st0, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st0, Mc.R.free()), k, first, first),
    hfix8, K.bool.or_l(U32.is_zero(Lg.St.reg(st0, Mc.R.free())), Cr.Cir.is_cell(Lg.St.reg(st0, Mc.R.free()), k, first, first), hfrz))
  +hroom = K.bool.and_i(Hp.Part(x, st0, []), Hp.Fix(x, st0), hpart, hfix)
  +hfrs = Equal.cong(U32, Bool, z => U32.is_zero(z) && True{}, Lg.St.reg(st0, Mc.R.sp()), 0, hsp0)
  +h1 = K.bool.and_i(Hp.Room(x, st0, []), True{}, hroom, {==})
  +h2 = K.bool.and_i(Hp.Room(x, st0, []) && True{}, True{}, h1, {==})
  +h3 = K.bool.and_i(Hp.Room(x, st0, []) && True{} && True{}, True{}, h2, {==})
  +h4 = K.bool.and_i(Hp.Room(x, st0, []) && True{} && True{} && True{}, Hp.Frs([], x, st0), h3, hfrs)
  +h5 = K.bool.and_i(Hp.Room(x, st0, []) && True{} && True{} && True{} && Hp.Frs([], x, st0), True{}, h4, {==})
  K.bool.and_i(Hp.Room(x, st0, []) && True{} && True{} && True{} && Hp.Frs([], x, st0) && True{}, True{}, h5, {==})

def in.start_H(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32,
  +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool}) ->
  {Hp.H(I.Cx.of(ds, k, first), I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i), [], [], [], []) == True{} : Bool}:
  in.start_H.of(ds, i, k, pg, lim, first, I.img.start(p, ds, i, m, k, len, pg, lim, first, rd, small, s),
    in.start_first_bounds(p, ds, i, m, k, len, pg, lim, first, rd, small, s))

# Cells 16..271 in m0 = Cir.load(Img.cells(ds), 1, none) are all Cell.zero()
def in.load_before(cs: List<&2, Cr.Cir.Cell>, +idx: U32, +m: Cr.Cir.Cells, +c: U32, +M: U32,
  +hb: N.Le(Nat.add(U32.to_nat(idx), List.length(&2, Cr.Cir.Cell, cs)), U32.to_nat(M)),
  +hlt: N.Le(1n+U32.to_nat(c), U32.to_nat(idx))) ->
  {Cr.Cir.Cells.get(Cr.Cir.load(cs, idx, m), c) == Cr.Cir.Cells.get(m, c) : Cr.Cir.Cell}:
  match cs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hsum = N.le_rw_l(Nat.add(U32.to_nat(idx), 1n+List.length(&2, Cr.Cir.Cell, rest)),
        1n+Nat.add(U32.to_nat(idx), List.length(&2, Cr.Cir.Cell, rest)), U32.to_nat(M),
        N.add_succ_r(U32.to_nat(idx), List.length(&2, Cr.Cir.Cell, rest)), hb)
      +hidx = N.le_trans(1n+U32.to_nat(idx), 1n+Nat.add(U32.to_nat(idx), List.length(&2, Cr.Cir.Cell, rest)), U32.to_nat(M),
        N.le_add_r(U32.to_nat(idx), List.length(&2, Cr.Cir.Cell, rest)), hsum)
      +einc = in.u32_inc_nat(idx, M, hidx)
      +hb2 = N.le_rw_l(1n+Nat.add(U32.to_nat(idx), List.length(&2, Cr.Cir.Cell, rest)),
        Nat.add(U32.to_nat(U32.inc(idx)), List.length(&2, Cr.Cir.Cell, rest)), U32.to_nat(M),
        Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, Cr.Cir.Cell, rest)), 1n+U32.to_nat(idx), U32.to_nat(U32.inc(idx)),
          Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), einc)), hsum)
      +hlt2 = N.le_rw_r(1n+U32.to_nat(c), 1n+U32.to_nat(idx), U32.to_nat(U32.inc(idx)),
        Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), einc), N.le_succ(1n+U32.to_nat(c), U32.to_nat(idx), hlt))
      +hne = in.u32_ne_of_gt(idx, c, hlt)
      Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.load(rest, U32.inc(idx), Cr.Cir.Cells.set(m, idx, x)), c),
        Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, idx, x), c), Cr.Cir.Cells.get(m, c),
        in.load_before(rest, U32.inc(idx), Cr.Cir.Cells.set(m, idx, x), c, M, hb2, hlt2),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, idx, x), c),
          Bool.pick(Cr.Cir.Cell, U32.is_eq(idx, c), x, Cr.Cir.Cells.get(m, c)), Cr.Cir.Cells.get(m, c),
          Lg.cells.get_set(m, idx, x, c),
          Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, x, Cr.Cir.Cells.get(m, c)), U32.is_eq(idx, c), False{}, hne)))

def in.blank_len(+n: Nat, +acc: List<&2, Cr.Cir.Cell>) ->
  {List.length(&2, Cr.Cir.Cell, Mc.Img.blank(n, acc)) == Nat.add(n, List.length(&2, Cr.Cir.Cell, acc)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.blank(p, acc)), Nat.add(p, List.length(&2, Cr.Cir.Cell, acc)),
        in.blank_len(p, acc))

def in.load_blank_go(+n: Nat, +idx: U32, +rest: List<&2, Cr.Cir.Cell>, +m: Cr.Cir.Cells, +c: U32, +M: U32,
  +hb: N.Le(Nat.add(U32.to_nat(idx), Nat.add(n, List.length(&2, Cr.Cir.Cell, rest))), U32.to_nat(M)),
  +hlo: N.Le(U32.to_nat(idx), U32.to_nat(c)),
  +hhi: N.Le(1n+U32.to_nat(c), Nat.add(U32.to_nat(idx), n))) ->
  {Cr.Cir.Cells.get(Cr.Cir.load(Mc.Img.blank(n, rest), idx, m), c) == Cr.Cir.Cell.zero() : Cr.Cir.Cell}:
  match n:
    case 0n:
      +hbad = N.le_rw_r(1n+U32.to_nat(c), Nat.add(U32.to_nat(idx), 0n), U32.to_nat(idx), N.add_zero(U32.to_nat(idx)), hhi)
      Empty.absurd({Cr.Cir.Cells.get(Cr.Cir.load(rest, idx, m), c) == Cr.Cir.Cell.zero() : Cr.Cir.Cell},
        N.not_succ_le(U32.to_nat(c), N.le_trans(1n+U32.to_nat(c), U32.to_nat(idx), U32.to_nat(c), hbad, hlo)))
    case 1n+p:
      +hsum = N.le_rw_l(Nat.add(U32.to_nat(idx), 1n+Nat.add(p, List.length(&2, Cr.Cir.Cell, rest))),
        1n+Nat.add(U32.to_nat(idx), Nat.add(p, List.length(&2, Cr.Cir.Cell, rest))), U32.to_nat(M),
        N.add_succ_r(U32.to_nat(idx), Nat.add(p, List.length(&2, Cr.Cir.Cell, rest))), hb)
      +hidx = N.le_trans(1n+U32.to_nat(idx), 1n+Nat.add(U32.to_nat(idx), Nat.add(p, List.length(&2, Cr.Cir.Cell, rest))), U32.to_nat(M),
        N.le_add_r(U32.to_nat(idx), Nat.add(p, List.length(&2, Cr.Cir.Cell, rest))), hsum)
      +einc = in.u32_inc_nat(idx, M, hidx)
      +hb2 = N.le_rw_l(1n+Nat.add(U32.to_nat(idx), Nat.add(p, List.length(&2, Cr.Cir.Cell, rest))),
        Nat.add(U32.to_nat(U32.inc(idx)), Nat.add(p, List.length(&2, Cr.Cir.Cell, rest))), U32.to_nat(M),
        Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(p, List.length(&2, Cr.Cir.Cell, rest))), 1n+U32.to_nat(idx), U32.to_nat(U32.inc(idx)),
          Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), einc)), hsum)
      K.bool.case(U32.is_eq(idx, c), {Cr.Cir.Cells.get(Cr.Cir.load(Mc.Img.blank(p, rest), U32.inc(idx), Cr.Cir.Cells.set(m, idx, Cr.Cir.Cell.zero())), c) == Cr.Cir.Cell.zero() : Cr.Cir.Cell},
        heq =>
          +eic = in.u32_eq_ok(idx, c, heq)
          +hclt = N.le_rw_r(1n+U32.to_nat(c), 1n+U32.to_nat(idx), U32.to_nat(U32.inc(idx)),
            Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), einc),
            N.le_rw_l(1n+U32.to_nat(idx), 1n+U32.to_nat(c), 1n+U32.to_nat(idx),
              Equal.cong(U32, Nat, z => 1n+U32.to_nat(z), idx, c, eic), N.le_refl(1n+U32.to_nat(idx))))
          +hb_bl = N.le_rw_l(Nat.add(U32.to_nat(U32.inc(idx)), Nat.add(p, List.length(&2, Cr.Cir.Cell, rest))),
            Nat.add(U32.to_nat(U32.inc(idx)), List.length(&2, Cr.Cir.Cell, Mc.Img.blank(p, rest))), U32.to_nat(M),
            Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(U32.inc(idx)), z), Nat.add(p, List.length(&2, Cr.Cir.Cell, rest)),
              List.length(&2, Cr.Cir.Cell, Mc.Img.blank(p, rest)),
              Equal.sym(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.blank(p, rest)), Nat.add(p, List.length(&2, Cr.Cir.Cell, rest)),
                in.blank_len(p, rest))), hb2)
          Equal.trans(Cr.Cir.Cell,
            Cr.Cir.Cells.get(Cr.Cir.load(Mc.Img.blank(p, rest), U32.inc(idx), Cr.Cir.Cells.set(m, idx, Cr.Cir.Cell.zero())), c),
            Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, idx, Cr.Cir.Cell.zero()), c), Cr.Cir.Cell.zero(),
            in.load_before(Mc.Img.blank(p, rest), U32.inc(idx), Cr.Cir.Cells.set(m, idx, Cr.Cir.Cell.zero()), c, M, hb_bl, hclt),
            Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, idx, Cr.Cir.Cell.zero()), c),
              Bool.pick(Cr.Cir.Cell, U32.is_eq(idx, c), Cr.Cir.Cell.zero(), Cr.Cir.Cells.get(m, c)), Cr.Cir.Cell.zero(),
              Lg.cells.get_set(m, idx, Cr.Cir.Cell.zero(), c),
              Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, Cr.Cir.Cell.zero(), Cr.Cir.Cells.get(m, c)),
                U32.is_eq(idx, c), True{}, heq))),
        hne =>
          +hgt = in.u32_lt_of_le_ne(idx, c, hlo, hne)
          +hlo2 = N.le_rw_l(1n+U32.to_nat(idx), U32.to_nat(U32.inc(idx)), U32.to_nat(c),
            Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), einc), hgt)
          +hhi2 = N.le_rw_r(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(idx), p), Nat.add(U32.to_nat(U32.inc(idx)), p),
            Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+U32.to_nat(idx), U32.to_nat(U32.inc(idx)),
              Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), einc)),
            N.le_rw_r(1n+U32.to_nat(c), Nat.add(U32.to_nat(idx), 1n+p), 1n+Nat.add(U32.to_nat(idx), p),
              N.add_succ_r(U32.to_nat(idx), p), hhi))
          in.load_blank_go(p, U32.inc(idx), rest, Cr.Cir.Cells.set(m, idx, Cr.Cir.Cell.zero()), c, M, hb2, hlo2, hhi2))

def in.load_blank.of(+ds: List<&2, Bk.Def>, +c: U32, +M67: U32, +M214: U32,
  +h67: {U32.is_le(M67, M214) == True{} : Bool},
  +hsm: N.Le(1n+List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(M67)),
  +hlo: N.Le(16n, U32.to_nat(c)), +hhi: N.Le(1n+U32.to_nat(c), 272n)) ->
  {Cr.Cir.Cells.get(Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{}), c) == Cr.Cir.Cell.zero() : Cr.Cir.Cell}:
  +es = Mc.Img.defs(ds, Mc.I.book())
  +ids = Mc.Img.ids(Mc.Img.known(Mc.Img.names.defs(ds)), 0, Mc.Img.Trie.none{})
  +bds = Mc.Img.bodies(ds, ids, Mc.Img.refs(es, Mc.Img.Trie.none{}), Mc.I.book())
  +elen = Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)),
    15n+List.length(&2, Cr.Cir.Cell, Mc.Img.blank(256n, Mc.Img.table(bds))),
    15n+Nat.add(256n, List.length(&2, Cr.Cir.Cell, Mc.Img.table(bds))),
    {==},
    Equal.cong(Nat, Nat, z => 15n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.blank(256n, Mc.Img.table(bds))),
      Nat.add(256n, List.length(&2, Cr.Cir.Cell, Mc.Img.table(bds))), in.blank_len(256n, Mc.Img.table(bds))))
  +hb = in.le_u32_trans(Nat.add(16n, Nat.add(256n, List.length(&2, Cr.Cir.Cell, Mc.Img.table(bds)))),
    M67, M214,
    N.le_rw_l(1n+List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)),
      16n+Nat.add(256n, List.length(&2, Cr.Cir.Cell, Mc.Img.table(bds))), U32.to_nat(M67),
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)),
        15n+Nat.add(256n, List.length(&2, Cr.Cir.Cell, Mc.Img.table(bds))), elen), hsm),
    h67)
  in.load_blank_go(256n, 16, Mc.Img.table(bds),
    Cr.Cir.Cells.set(Cr.Cir.Cells.set(Cr.Cir.Cells.set(Cr.Cir.Cells.set(Cr.Cir.Cells.set(
      Cr.Cir.Cells.set(Cr.Cir.Cells.set(Cr.Cir.Cells.set(Cr.Cir.Cells.set(Cr.Cir.Cells.set(
      Cr.Cir.Cells.set(Cr.Cir.Cells.set(Cr.Cir.Cells.set(Cr.Cir.Cells.set(Cr.Cir.Cells.set(
        Cr.Cir.Cells.none{},
        1, Cr.Cir.Cell{1549, 0, 0, 0, 0}),
        2, Cr.Cir.Cell{1549, 0, 1, 0, 0}),
        3, Cr.Cir.Cell{1549, 0, 2, 0, 0}),
        4, Cr.Cir.Cell{1549, 0, 3, 0, 0}),
        5, Cr.Cir.Cell{1549, 0, 4, 0, 0}),
        6, Cr.Cir.Cell{1549, 0, 5, 0, 0}),
        7, Cr.Cir.Cell{1549, 0, 6, 0, 0}),
        8, Cr.Cir.Cell{1549, 0, 7, 0, 0}),
        9, Cr.Cir.Cell{1549, 0, 8, 0, 0}),
        10, Cr.Cir.Cell{1549, 0, 9, 0, 0}),
        11, Cr.Cir.Cell{1866, 0, 2, 1, 0}),
        12, Cr.Cir.Cell{1866, 0, 6, 1, 0}),
        13, Cr.Cir.Cell{1866, 0, 7, 1, 0}),
        14, Cr.Cir.Cell{1866, 0, 4, 1, 0}),
        15, Cr.Cir.Cell{1025, 0, Mc.Img.ref(es, Pg.Program.name.main()), 10, 0}),
    c, M214, hb, hlo, hhi)

def in.load_blank(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +c: U32, +hlo: N.Le(16n, U32.to_nat(c)), +hhi: N.Le(1n+U32.to_nat(c), 272n)) ->
  {Cr.Cir.Cells.get(Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{}), c) == Cr.Cir.Cell.zero() : Cr.Cir.Cell}:
  in.load_blank.of(ds, c, 67108864, 214748364, {==},
    MO.lt_le(List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(67108864), PG.img.small.nat(p, ds, rd, small)), hlo, hhi)

# =============================================================================
# Section 4: Byte, Bit, List.drop, Cache-slot, and State/Cell helpers
# =============================================================================

def in.word_to_nat_zero(n: Nat) -> {Word.to_nat(n, Word.zero(n)) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(p, Word.zero(p)), 0n, in.word_to_nat_zero(p))

def in.word_pad_nat(+n: Nat, +m: Nat, w: Word(n)) -> {Word.to_nat(Nat.add(n, m), Sd.Word.pad(n, m, w)) == Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          in.word_to_nat_zero(m)
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(Nat.add(p, m), Sd.Word.pad(p, m, t)), Word.to_nat(p, t),
            in.word_pad_nat(p, m, t))
        case WCon{True{}, +t}:
          Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(Nat.add(p, m), Sd.Word.pad(p, m, t)), Word.to_nat(p, t),
            in.word_pad_nat(p, m, t))

def in.byte_to_nat(+b: Word(8n)) -> {U32.to_nat(Sd.Byte.to_u32(b)) == Word.to_nat(8n, b) : Nat}:
  in.word_pad_nat(8n, 24n, b)

def in.byte_lt_256(+b: Word(8n)) -> N.Le(1n+U32.to_nat(Sd.Byte.to_u32(b)), 256n):
  N.le_rw_l(1n+Word.to_nat(8n, b), 1n+U32.to_nat(Sd.Byte.to_u32(b)), 256n,
    Equal.cong(Nat, Nat, z => 1n+z, Word.to_nat(8n, b), U32.to_nat(Sd.Byte.to_u32(b)),
      Equal.sym(Nat, U32.to_nat(Sd.Byte.to_u32(b)), Word.to_nat(8n, b), in.byte_to_nat(b))),
    in.word_lt_pow(8n, b))

def in.cache_slot_nat.go(+b: Word(8n), +T: Nat, +eT: {N.D(32n, PH.H.bn(True{})) == T : Nat}, +h272: N.Le(272n, T)) ->
  {U32.to_nat(U32.add(16, Sd.Byte.to_u32(b))) == 16n+U32.to_nat(Sd.Byte.to_u32(b)) : Nat}:
  +h = N.le_trans(1n+(16n+U32.to_nat(Sd.Byte.to_u32(b))), 272n, T,
    N.le_rw_l(16n+(1n+U32.to_nat(Sd.Byte.to_u32(b))), 1n+(16n+U32.to_nat(Sd.Byte.to_u32(b))), 272n,
      N.add_succ_r(16n, U32.to_nat(Sd.Byte.to_u32(b))),
      N.add_mono(16n, 16n, 1n+U32.to_nat(Sd.Byte.to_u32(b)), 256n, N.le_refl(16n), in.byte_lt_256(b))),
    h272)
  in.u32_add_nat(16, Sd.Byte.to_u32(b), T, eT, h)

def in.cache_slot_nat(+b: Word(8n)) ->
  {U32.to_nat(U32.add(16, Sd.Byte.to_u32(b))) == 16n+U32.to_nat(Sd.Byte.to_u32(b)) : Nat}:
  in.cache_slot_nat.go(b, N.D(32n, 1n), Equal.cong(Nat, Nat, z => N.D(32n, z), PH.H.bn(True{}), 1n, {==}),
    in.d_le_exp(9n, 32n, 1n, Unit{}))

def in.cache_slot_bounds(+b: Word(8n)) ->
  N.Le(16n, U32.to_nat(U32.add(16, Sd.Byte.to_u32(b)))) & N.Le(1n+U32.to_nat(U32.add(16, Sd.Byte.to_u32(b))), 272n):
  +e = in.cache_slot_nat(b)
  +hlo = N.le_rw_r(16n, 16n+U32.to_nat(Sd.Byte.to_u32(b)), U32.to_nat(U32.add(16, Sd.Byte.to_u32(b))),
    Equal.sym(Nat, U32.to_nat(U32.add(16, Sd.Byte.to_u32(b))), 16n+U32.to_nat(Sd.Byte.to_u32(b)), e),
    N.le_add_r(16n, U32.to_nat(Sd.Byte.to_u32(b))))
  +hhi = N.le_rw_l(1n+(16n+U32.to_nat(Sd.Byte.to_u32(b))), 1n+U32.to_nat(U32.add(16, Sd.Byte.to_u32(b))), 272n,
    Equal.cong(Nat, Nat, z => 1n+z, 16n+U32.to_nat(Sd.Byte.to_u32(b)), U32.to_nat(U32.add(16, Sd.Byte.to_u32(b))),
      Equal.sym(Nat, U32.to_nat(U32.add(16, Sd.Byte.to_u32(b))), 16n+U32.to_nat(Sd.Byte.to_u32(b)), e)),
    N.le_rw_l(16n+(1n+U32.to_nat(Sd.Byte.to_u32(b))), 1n+(16n+U32.to_nat(Sd.Byte.to_u32(b))), 272n,
      N.add_succ_r(16n, U32.to_nat(Sd.Byte.to_u32(b))),
      N.add_mono(16n, 16n, 1n+U32.to_nat(Sd.Byte.to_u32(b)), 256n, N.le_refl(16n), in.byte_lt_256(b))))
  (hlo, hhi)

# Bit extraction for the 8-bit inner loop
def in.word_and_zero(+n: Nat, w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, t}:
          Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, Word.and(p, t, Word.zero(p)), Word.zero(p), in.word_and_zero(p, t))
        case WCon{True{}, t}:
          Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, Word.and(p, t, Word.zero(p)), Word.zero(p), in.word_and_zero(p, t))

def in.u32_and1(bit: Bool, rest: Word(31n)) -> {U32.and(U32{WCon{bit, rest}}, 1) == Bool.pick(U32, bit, 1, 0) : U32}:
  match bit:
    case True{}:
      Equal.cong(Word(31n), U32, r => U32{WCon{True{}, r}}, Word.and(31n, rest, Word.zero(31n)), Word.zero(31n),
        in.word_and_zero(31n, rest))
    case False{}:
      Equal.cong(Word(31n), U32, r => U32{WCon{False{}, r}}, Word.and(31n, rest, Word.zero(31n)), Word.zero(31n),
        in.word_and_zero(31n, rest))

def in.pick_bit(bit: Bool) ->
  {Wa.Wasm.op(Wa.Wasm.Op.or{},
    Wa.Wasm.op(Wa.Wasm.Op.and{}, 12, Wa.Wasm.op(Wa.Wasm.Op.sub{}, 0, Bool.pick(U32, bit, 1, 0))),
    Wa.Wasm.op(Wa.Wasm.Op.and{}, 13, Wa.Wasm.op(Wa.Wasm.Op.sub{}, Bool.pick(U32, bit, 1, 0), 1)))
   == Bool.pick(U32, bit, 12, 13) : U32}:
  match bit:
    case True{}:
      {==}
    case False{}:
      {==}

def in.eval_pick_bit(+bit: Bool, +rest: Word(31n)) ->
  {Wa.Wasm.op(Wa.Wasm.Op.or{},
    Wa.Wasm.op(Wa.Wasm.Op.and{}, 12, Wa.Wasm.op(Wa.Wasm.Op.sub{}, 0, U32.and(U32{WCon{bit, rest}}, 1))),
    Wa.Wasm.op(Wa.Wasm.Op.and{}, 13, Wa.Wasm.op(Wa.Wasm.Op.sub{}, U32.and(U32{WCon{bit, rest}}, 1), 1)))
   == Bool.pick(U32, bit, 12, 13) : U32}:
  +e = in.u32_and1(bit, rest)
  %Equal.sym(U32, U32.and(U32{WCon{bit, rest}}, 1), Bool.pick(U32, bit, 1, 0), e) :
    {Wa.Wasm.op(Wa.Wasm.Op.or{},
      Wa.Wasm.op(Wa.Wasm.Op.and{}, 12, Wa.Wasm.op(Wa.Wasm.Op.sub{}, 0, _)),
      Wa.Wasm.op(Wa.Wasm.Op.and{}, 13, Wa.Wasm.op(Wa.Wasm.Op.sub{}, _, 1)))
     == Bool.pick(U32, bit, 12, 13) : U32}
  in.pick_bit(bit)

# List.drop and indexing into input bytes
def in.drop(n: Nat, xs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n xs:
    case 0n _:
      xs
    case 1n+_ Nil{}:
      Nil{}
    case 1n+p Con{_, rest}:
      in.drop(p, rest)

def in.drop_len(xs: List<&2, Word(8n)>) -> {in.drop(List.length(&2, Word(8n), xs), xs) == [] : List<&2, Word(8n)>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      in.drop_len(rest)

def in.drop_get(n: Nat, xs: List<&2, Word(8n)>, h: N.Le(1n+n, List.length(&2, Word(8n), xs))) ->
  &b:Word(8n) -> {List.get(&2, Word(8n), xs, n) == Some{b} : Maybe<&2, Word(8n)>} &
    {in.drop(n, xs) == Con{b, in.drop(1n+n, xs)} : List<&2, Word(8n)>}:
  match n xs:
    case 0n Nil{}:
      Empty.absurd(&b:Word(8n) -> {List.get(&2, Word(8n), Nil{}, 0n) == Some{b} : Maybe<&2, Word(8n)>} &
        {in.drop(0n, Nil{}) == Con{b, in.drop(1n, Nil{})} : List<&2, Word(8n)>}, h)
    case 0n Con{b, _}:
      (b, ({==}, {==}))
    case 1n+p Nil{}:
      Empty.absurd(&b:Word(8n) -> {List.get(&2, Word(8n), Nil{}, 1n+p) == Some{b} : Maybe<&2, Word(8n)>} &
        {in.drop(1n+p, Nil{}) == Con{b, in.drop(2n+p, Nil{})} : List<&2, Word(8n)>}, h)
    case 1n+p Con{_, rest}:
      in.drop_get(p, rest, h)

# State & R.Alloc.put accessors
def in.put_regs(st: Cr.Cir.State, +c: U32, v: Cr.Cir.Cell) -> {Lg.St.regs(R.Alloc.put(st, c, v)) == Lg.St.regs(st) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.put_reg(st: Cr.Cir.State, +c: U32, v: Cr.Cir.Cell, +q: Nat) -> {Lg.Reg(R.Alloc.put(st, c, v), q) == Lg.Reg(st, q) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.put_nregs(st: Cr.Cir.State, +c: U32, v: Cr.Cir.Cell) -> {Lg.St.nregs(R.Alloc.put(st, c, v)) == Lg.St.nregs(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.put_cells(st: Cr.Cir.State, +c: U32, v: Cr.Cir.Cell) -> {Lg.St.cells(R.Alloc.put(st, c, v)) == Cr.Cir.Cells.set(Lg.St.cells(st), c, v) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.put_next(st: Cr.Cir.State, +c: U32, v: Cr.Cir.Cell) -> {Lg.St.next(R.Alloc.put(st, c, v)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.put_first(st: Cr.Cir.State, +c: U32, v: Cr.Cir.Cell) -> {Lg.St.first(R.Alloc.put(st, c, v)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.put_image(st: Cr.Cir.State, +c: U32, v: Cr.Cir.Cell) -> {Lg.St.image(R.Alloc.put(st, c, v)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.put_out(st: Cr.Cir.State, +c: U32, v: Cr.Cir.Cell) -> {Lg.St.out(R.Alloc.put(st, c, v)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.put_outn(st: Cr.Cir.State, +c: U32, v: Cr.Cir.Cell) -> {Lg.St.outn(R.Alloc.put(st, c, v)) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.put_input(st: Cr.Cir.State, +c: U32, v: Cr.Cir.Cell) -> {Lg.St.input(R.Alloc.put(st, c, v)) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.store_regs(st: Cr.Cir.State, +k: Nat, +c: U32, v: U32) -> {Lg.St.regs(Lg.St.store(st, k, c, v)) == Lg.St.regs(st) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.store_first(st: Cr.Cir.State, +k: Nat, +c: U32, v: U32) -> {Lg.St.first(Lg.St.store(st, k, c, v)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.store_image(st: Cr.Cir.State, +k: Nat, +c: U32, v: U32) -> {Lg.St.image(Lg.St.store(st, k, c, v)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.store_input(st: Cr.Cir.State, +k: Nat, +c: U32, v: U32) -> {Lg.St.input(Lg.St.store(st, k, c, v)) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.store_out(st: Cr.Cir.State, +k: Nat, +c: U32, v: U32) -> {Lg.St.out(Lg.St.store(st, k, c, v)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.alloc_regs(st: Cr.Cir.State, +r: Nat, p: U32) -> {Lg.St.regs(Lg.St.alloc(st, r, p)) == List.set(&2, U32, Lg.St.regs(st), r, Lg.St.next(st)) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.alloc_first(st: Cr.Cir.State, +r: Nat, p: U32) -> {Lg.St.first(Lg.St.alloc(st, r, p)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.alloc_image(st: Cr.Cir.State, +r: Nat, p: U32) -> {Lg.St.image(Lg.St.alloc(st, r, p)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.alloc_input(st: Cr.Cir.State, +r: Nat, p: U32) -> {Lg.St.input(Lg.St.alloc(st, r, p)) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.alloc_out(st: Cr.Cir.State, +r: Nat, p: U32) -> {Lg.St.out(Lg.St.alloc(st, r, p)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.set_first(st: Cr.Cir.State, +r: Nat, v: U32) -> {Lg.St.first(Lg.St.set(st, r, v)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.set_image(st: Cr.Cir.State, +r: Nat, v: U32) -> {Lg.St.image(Lg.St.set(st, r, v)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.set_input(st: Cr.Cir.State, +r: Nat, v: U32) -> {Lg.St.input(Lg.St.set(st, r, v)) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.set_out(st: Cr.Cir.State, +r: Nat, v: U32) -> {Lg.St.out(Lg.St.set(st, r, v)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.fd_set_eq(+k: Nat, +m: Cr.Cir.Cells, +c: U32, +v: Cr.Cir.Cell) ->
  {Hp.Fd(k, Cr.Cir.Cells.set(m, c, v), c) == Cr.Cir.Cell.get(k, v) : U32}:
  Equal.cong(Cr.Cir.Cell, U32, cl => Cr.Cir.Cell.get(k, cl),
    Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), c), v,
    Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), c),
      Bool.pick(Cr.Cir.Cell, U32.is_eq(c, c), v, Cr.Cir.Cells.get(m, c)), v,
      Lg.cells.get_set(m, c, v, c),
      Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, v, Cr.Cir.Cells.get(m, c)),
        U32.is_eq(c, c), True{}, in.u32_eq_refl(c))))

def in.fd_set_ne(+k: Nat, +m: Cr.Cir.Cells, +c: U32, +v: Cr.Cir.Cell, +d: U32, +hne: {U32.is_eq(c, d) == False{} : Bool}) ->
  {Hp.Fd(k, Cr.Cir.Cells.set(m, c, v), d) == Hp.Fd(k, m, d) : U32}:
  Equal.cong(Cr.Cir.Cell, U32, cl => Cr.Cir.Cell.get(k, cl),
    Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), d), Cr.Cir.Cells.get(m, d),
    Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), d),
      Bool.pick(Cr.Cir.Cell, U32.is_eq(c, d), v, Cr.Cir.Cells.get(m, d)), Cr.Cir.Cells.get(m, d),
      Lg.cells.get_set(m, c, v, d),
      Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, v, Cr.Cir.Cells.get(m, d)),
        U32.is_eq(c, d), False{}, hne)))

def in.st_reg_of(+st: Cr.Cir.State, +r: Nat, +v: U32, +e: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {Lg.St.reg(st, r) == v : U32}:
  Equal.cong(Maybe<&2, U32>, U32, x => Maybe.default(&2, U32, x, 0), Lg.Reg(st, r), Some{v}, e)

def in.cells_set_same_at(+n: Nat, w: Word(n), m: Cr.Cir.Cells, +v1: Cr.Cir.Cell, +v2: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.set.at(n, w, Cr.Cir.Cells.set.at(n, w, m, v1), v2) == Cr.Cir.Cells.set.at(n, w, m, v2) : Cr.Cir.Cells}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          match m:
            case Cr.Cir.Cells.node{+lo, +hi}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, r => Cr.Cir.Cells.node{r, hi},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, lo, v1), v2),
                Cr.Cir.Cells.set.at(p, t, lo, v2), in.cells_set_same_at(p, t, lo, v1, v2))
            case Cr.Cir.Cells.none{}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, r => Cr.Cir.Cells.node{r, Cr.Cir.Cells.none{}},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, v1), v2),
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, v2), in.cells_set_same_at(p, t, Cr.Cir.Cells.none{}, v1, v2))
            case Cr.Cir.Cells.one{_}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, r => Cr.Cir.Cells.node{r, Cr.Cir.Cells.none{}},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, v1), v2),
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, v2), in.cells_set_same_at(p, t, Cr.Cir.Cells.none{}, v1, v2))
        case WCon{True{}, +t}:
          match m:
            case Cr.Cir.Cells.node{+lo, +hi}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, r => Cr.Cir.Cells.node{lo, r},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, hi, v1), v2),
                Cr.Cir.Cells.set.at(p, t, hi, v2), in.cells_set_same_at(p, t, hi, v1, v2))
            case Cr.Cir.Cells.none{}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, r => Cr.Cir.Cells.node{Cr.Cir.Cells.none{}, r},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, v1), v2),
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, v2), in.cells_set_same_at(p, t, Cr.Cir.Cells.none{}, v1, v2))
            case Cr.Cir.Cells.one{_}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, r => Cr.Cir.Cells.node{Cr.Cir.Cells.none{}, r},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, v1), v2),
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, v2), in.cells_set_same_at(p, t, Cr.Cir.Cells.none{}, v1, v2))

def in.cells_set_same(+m: Cr.Cir.Cells, +c: U32, +v1: Cr.Cir.Cell, +v2: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, c, v1), c, v2) == Cr.Cir.Cells.set(m, c, v2) : Cr.Cir.Cells}:
  match c:
    case U32{w}:
      in.cells_set_same_at(32n, w, m, v1, v2)

def in.store_put(+st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell, +k: Nat, +x: U32) ->
  {Lg.St.store(R.Alloc.put(st, c, v), k, c, x) == R.Alloc.put(st, c, Cr.Cir.Cell.set(k, v, x)) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(cells, c, v), c),
        Bool.pick(Cr.Cir.Cell, U32.is_eq(c, c), v, Cr.Cir.Cells.get(cells, c)), v,
        Lg.cells.get_set(cells, c, v, c),
        Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, v, Cr.Cir.Cells.get(cells, c)),
          U32.is_eq(c, c), True{}, in.u32_eq_refl(c)))
      +ec = Equal.trans(Cr.Cir.Cells,
        Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, c, v), c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Cr.Cir.Cells.set(cells, c, v), c), x)),
        Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, c, v), c, Cr.Cir.Cell.set(k, v, x)),
        Cr.Cir.Cells.set(cells, c, Cr.Cir.Cell.set(k, v, x)),
        Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, u => Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, c, v), c, Cr.Cir.Cell.set(k, u, x)),
          Cr.Cir.Cells.get(Cr.Cir.Cells.set(cells, c, v), c), v, eg),
        in.cells_set_same(cells, c, v, Cr.Cir.Cell.set(k, v, x)))
      Equal.cong(Cr.Cir.Cells, Cr.Cir.State,
        m => Cr.Cir.State{regs, m, next, first, image, pages, limit, input, out, outn},
        Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, c, v), c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Cr.Cir.Cells.set(cells, c, v), c), x)),
        Cr.Cir.Cells.set(cells, c, Cr.Cir.Cell.set(k, v, x)), ec)

# =============================================================================
# Section 5: Cache count (in.cached), R.Stat, Hp.V.stat, and OOM/budget bounds
# =============================================================================

def in.nat_le_of_N(+a: Nat, +b: Nat, h: N.Le(a, b)) -> {Nat.is_le(a, b) == True{} : Bool}:
  in.fromT(Nat.is_le(a, b), h)

def in.N_of_nat_le(+a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> N.Le(a, b):
  N.toT(Nat.is_le(a, b), h)

def in.nat_mul_le_r(+k: Nat, +a: Nat, +b: Nat, +h: N.Le(a, b)) -> N.Le(Nat.mul(k, a), Nat.mul(k, b)):
  match k:
    case 0n:
      Unit{}
    case 1n+p:
      N.add_mono(a, b, Nat.mul(p, a), Nat.mul(p, b), h, in.nat_mul_le_r(p, a, b, h))

def in.nat_mul_zero_r(a: Nat) -> {Nat.mul(a, 0n) == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      in.nat_mul_zero_r(p)

def in.nat_mul_comm(+a: Nat, +b: Nat) -> {Nat.mul(a, b) == Nat.mul(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.mul(b, 0n), 0n, in.nat_mul_zero_r(b))
    case 1n+p:
      Equal.trans(Nat, Nat.add(b, Nat.mul(p, b)), Nat.add(b, Nat.mul(b, p)), Nat.mul(b, 1n+p),
        Equal.cong(Nat, Nat, z => Nat.add(b, z), Nat.mul(p, b), Nat.mul(b, p), in.nat_mul_comm(p, b)),
        Equal.sym(Nat, Nat.mul(b, 1n+p), Nat.add(b, Nat.mul(b, p)), in.nat_mul_succ_r(b, p)))

def in.u32_eq_of_nat(+a: U32, +b: U32, e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  Equal.trans(U32, a, U32.from_nat(U32.to_nat(a)), b,
    Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, Z.from.to(a)),
    Equal.trans(U32, U32.from_nat(U32.to_nat(a)), U32.from_nat(U32.to_nat(b)), b,
      Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(a), U32.to_nat(b), e),
      Z.from.to(b)))

# Count of populated cache slots in [c, c + n)
def in.cached(n: Nat, +m: Cr.Cir.Cells, +c: U32) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      Nat.add(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), in.cached(p, m, U32.inc(c)))

def in.cached_le(+n: Nat, +m: Cr.Cir.Cells, +c: U32) -> N.Le(in.cached(n, m, c), n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      +hb = K.bool.case(U32.is_zero(Hp.Fd(2n, m, c)), N.Le(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), 1n),
        ht => (%Equal.sym(Bool, U32.is_zero(Hp.Fd(2n, m, c)), True{}, ht) : N.Le(Bool.pick(Nat, _, 0n, 1n), 1n); Unit{}),
        hf => (%Equal.sym(Bool, U32.is_zero(Hp.Fd(2n, m, c)), False{}, hf) : N.Le(Bool.pick(Nat, _, 0n, 1n), 1n); Unit{}))
      N.add_mono(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), 1n, in.cached(p, m, U32.inc(c)), p, hb,
        in.cached_le(p, m, U32.inc(c)))

def in.cached_zero(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +n: Nat, +c: U32, +M: U32,
  +hb: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(M)),
  +hlo: N.Le(16n, U32.to_nat(c)),
  +hhi: N.Le(Nat.add(U32.to_nat(c), n), 272n)) ->
  {in.cached(n, Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{}), c) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+q:
      +m = Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})
      +hsum = N.le_rw_l(Nat.add(U32.to_nat(c), 1n+q), 1n+Nat.add(U32.to_nat(c), q), U32.to_nat(M),
        N.add_succ_r(U32.to_nat(c), q), hb)
      +hcM = N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), q), U32.to_nat(M), N.le_add_r(U32.to_nat(c), q), hsum)
      +einc = in.u32_inc_nat(c, M, hcM)
      +hb2 = N.le_rw_l(1n+Nat.add(U32.to_nat(c), q), Nat.add(U32.to_nat(U32.inc(c)), q), U32.to_nat(M),
        Equal.cong(Nat, Nat, z => Nat.add(z, q), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
          Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc)), hsum)
      +hhi1 = N.le_rw_l(Nat.add(U32.to_nat(c), 1n+q), 1n+Nat.add(U32.to_nat(c), q), 272n, N.add_succ_r(U32.to_nat(c), q), hhi)
      +hc272 = N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), q), 272n, N.le_add_r(U32.to_nat(c), q), hhi1)
      +ec = in.load_blank(p, ds, rd, small, c, hlo, hc272)
      +efd = Equal.cong(Cr.Cir.Cell, U32, cl => Cr.Cir.Cell.get(2n, cl), Cr.Cir.Cells.get(m, c), Cr.Cir.Cell.zero(), ec)
      +ehd = Equal.cong(U32, Nat, z => Bool.pick(Nat, U32.is_zero(z), 0n, 1n), Hp.Fd(2n, m, c), 0, efd)
      +hlo2 = N.le_rw_r(16n, 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)), Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc),
        N.le_succ(16n, U32.to_nat(c), hlo))
      +hhi2 = N.le_rw_l(1n+Nat.add(U32.to_nat(c), q), Nat.add(U32.to_nat(U32.inc(c)), q), 272n,
        Equal.cong(Nat, Nat, z => Nat.add(z, q), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
          Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc)), hhi1)
      +etl = in.cached_zero(p, ds, rd, small, q, U32.inc(c), M, hb2, hlo2, hhi2)
      %Equal.sym(Nat, Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), 0n, ehd) : {Nat.add(_, in.cached(q, m, U32.inc(c))) == 0n : Nat}
      etl

def in.cached_set_out(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +o: U32, +v: Cr.Cir.Cell, +M: U32,
  +hb: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(M)),
  +hout: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(o))) ->
  {in.cached(n, Cr.Cir.Cells.set(m, o, v), c) == in.cached(n, m, c) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +hsum = N.le_rw_l(Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(M),
        N.add_succ_r(U32.to_nat(c), p), hb)
      +hcM = N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(M), N.le_add_r(U32.to_nat(c), p), hsum)
      +einc = in.u32_inc_nat(c, M, hcM)
      +hb2 = N.le_rw_l(1n+Nat.add(U32.to_nat(c), p), Nat.add(U32.to_nat(U32.inc(c)), p), U32.to_nat(M),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
          Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc)), hsum)
      +hout1 = N.le_rw_l(Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(o),
        N.add_succ_r(U32.to_nat(c), p), hout)
      +hout2 = N.le_rw_l(1n+Nat.add(U32.to_nat(c), p), Nat.add(U32.to_nat(U32.inc(c)), p), U32.to_nat(o),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
          Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc)), hout1)
      +hne = in.u32_ne_of_gt(o, c, N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(o), N.le_add_r(U32.to_nat(c), p), hout1))
      +ehd = in.fd_set_ne(2n, m, o, v, c, hne)
      +etl = in.cached_set_out(p, m, U32.inc(c), o, v, M, hb2, hout2)
      %Equal.sym(U32, Hp.Fd(2n, Cr.Cir.Cells.set(m, o, v), c), Hp.Fd(2n, m, c), ehd) :
        {Nat.add(Bool.pick(Nat, U32.is_zero(_), 0n, 1n), in.cached(p, Cr.Cir.Cells.set(m, o, v), U32.inc(c))) ==
         Nat.add(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), in.cached(p, m, U32.inc(c))) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), z),
        in.cached(p, Cr.Cir.Cells.set(m, o, v), U32.inc(c)), in.cached(p, m, U32.inc(c)), etl)

def in.cached_set_below(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +o: U32, +v: Cr.Cir.Cell, +M: U32,
  +hb: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(M)),
  +hlo: N.Le(1n+U32.to_nat(o), U32.to_nat(c))) ->
  {in.cached(n, Cr.Cir.Cells.set(m, o, v), c) == in.cached(n, m, c) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +hsum = N.le_rw_l(Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(M),
        N.add_succ_r(U32.to_nat(c), p), hb)
      +hcM = N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(M), N.le_add_r(U32.to_nat(c), p), hsum)
      +einc = in.u32_inc_nat(c, M, hcM)
      +hb2 = N.le_rw_l(1n+Nat.add(U32.to_nat(c), p), Nat.add(U32.to_nat(U32.inc(c)), p), U32.to_nat(M),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
          Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc)), hsum)
      +hlo2 = N.le_rw_r(1n+U32.to_nat(o), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
        Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc), N.le_succ(1n+U32.to_nat(o), U32.to_nat(c), hlo))
      +ehd = in.fd_set_ne(2n, m, o, v, c, in.u32_ne_of_lt(o, c, hlo))
      +etl = in.cached_set_below(p, m, U32.inc(c), o, v, M, hb2, hlo2)
      %Equal.sym(U32, Hp.Fd(2n, Cr.Cir.Cells.set(m, o, v), c), Hp.Fd(2n, m, c), ehd) :
        {Nat.add(Bool.pick(Nat, U32.is_zero(_), 0n, 1n), in.cached(p, Cr.Cir.Cells.set(m, o, v), U32.inc(c))) ==
         Nat.add(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), in.cached(p, m, U32.inc(c))) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), z),
        in.cached(p, Cr.Cir.Cells.set(m, o, v), U32.inc(c)), in.cached(p, m, U32.inc(c)), etl)

def in.cached_zero_lt(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +s: U32, +M: U32,
  +hb: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(M)),
  +hlo: N.Le(U32.to_nat(c), U32.to_nat(s)),
  +hhi: N.Le(1n+U32.to_nat(s), Nat.add(U32.to_nat(c), n)),
  +hz: {U32.is_zero(Hp.Fd(2n, m, s)) == True{} : Bool}) -> N.Le(1n+in.cached(n, m, c), n):
  match n:
    case 0n:
      +hbad = N.le_rw_r(1n+U32.to_nat(s), Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), N.add_zero(U32.to_nat(c)), hhi)
      Empty.absurd(N.Le(1n, 0n), N.not_succ_le(U32.to_nat(s), N.le_trans(1n+U32.to_nat(s), U32.to_nat(c), U32.to_nat(s), hbad, hlo)))
    case 1n+p:
      +hsum = N.le_rw_l(Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(M),
        N.add_succ_r(U32.to_nat(c), p), hb)
      +hcM = N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(M), N.le_add_r(U32.to_nat(c), p), hsum)
      +einc = in.u32_inc_nat(c, M, hcM)
      +hb2 = N.le_rw_l(1n+Nat.add(U32.to_nat(c), p), Nat.add(U32.to_nat(U32.inc(c)), p), U32.to_nat(M),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
          Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc)), hsum)
      K.bool.case(U32.is_eq(c, s), N.Le(1n+Nat.add(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), in.cached(p, m, U32.inc(c))), 1n+p),
        heq =>
          +ecs = in.u32_eq_ok(c, s, heq)
          +hzc = Equal.trans(Bool, U32.is_zero(Hp.Fd(2n, m, c)), U32.is_zero(Hp.Fd(2n, m, s)), True{},
            Equal.cong(U32, Bool, z => U32.is_zero(Hp.Fd(2n, m, z)), c, s, ecs), hz)
          %Equal.sym(Bool, U32.is_zero(Hp.Fd(2n, m, c)), True{}, hzc) :
            N.Le(1n+Nat.add(Bool.pick(Nat, _, 0n, 1n), in.cached(p, m, U32.inc(c))), 1n+p)
          in.cached_le(p, m, U32.inc(c)),
        hne =>
          +hgt = in.u32_lt_of_le_ne(c, s, hlo, hne)
          +hlo2 = N.le_rw_l(1n+U32.to_nat(c), U32.to_nat(U32.inc(c)), U32.to_nat(s),
            Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc), hgt)
          +hhi2 = N.le_rw_r(1n+U32.to_nat(s), 1n+Nat.add(U32.to_nat(c), p), Nat.add(U32.to_nat(U32.inc(c)), p),
            Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
              Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc)),
            N.le_rw_r(1n+U32.to_nat(s), Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p),
              N.add_succ_r(U32.to_nat(c), p), hhi))
          +ih = in.cached_zero_lt(p, m, U32.inc(c), s, M, hb2, hlo2, hhi2, hz)
          +hbit = K.bool.case(U32.is_zero(Hp.Fd(2n, m, c)), N.Le(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), 1n),
            ht => (%Equal.sym(Bool, U32.is_zero(Hp.Fd(2n, m, c)), True{}, ht) : N.Le(Bool.pick(Nat, _, 0n, 1n), 1n); Unit{}),
            hf => (%Equal.sym(Bool, U32.is_zero(Hp.Fd(2n, m, c)), False{}, hf) : N.Le(Bool.pick(Nat, _, 0n, 1n), 1n); Unit{}))
          N.le_rw_l(Nat.add(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), 1n+in.cached(p, m, U32.inc(c))),
            1n+Nat.add(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), in.cached(p, m, U32.inc(c))), 1n+p,
            N.add_succ_r(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), in.cached(p, m, U32.inc(c))),
            N.add_mono(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), 1n, 1n+in.cached(p, m, U32.inc(c)), p, hbit, ih)))

def in.cached_set(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +s: U32, +v: U32, +M: U32,
  +hb: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(M)),
  +hlo: N.Le(U32.to_nat(c), U32.to_nat(s)),
  +hhi: N.Le(1n+U32.to_nat(s), Nat.add(U32.to_nat(c), n)),
  +hz: {U32.is_zero(Hp.Fd(2n, m, s)) == True{} : Bool},
  +hv: {U32.is_zero(v) == False{} : Bool}) ->
  {in.cached(n, Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v)), c) == 1n+in.cached(n, m, c) : Nat}:
  match n:
    case 0n:
      +hbad = N.le_rw_r(1n+U32.to_nat(s), Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), N.add_zero(U32.to_nat(c)), hhi)
      Empty.absurd({0n == 1n : Nat}, N.not_succ_le(U32.to_nat(s), N.le_trans(1n+U32.to_nat(s), U32.to_nat(c), U32.to_nat(s), hbad, hlo)))
    case 1n+p:
      +m2 = Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v))
      +hsum = N.le_rw_l(Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(M),
        N.add_succ_r(U32.to_nat(c), p), hb)
      +hcM = N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(M), N.le_add_r(U32.to_nat(c), p), hsum)
      +einc = in.u32_inc_nat(c, M, hcM)
      +hb2 = N.le_rw_l(1n+Nat.add(U32.to_nat(c), p), Nat.add(U32.to_nat(U32.inc(c)), p), U32.to_nat(M),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
          Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc)), hsum)
      K.bool.case(U32.is_eq(s, c), {in.cached(1n+p, m2, c) == 1n+in.cached(1n+p, m, c) : Nat},
        heq =>
          +esc = in.u32_eq_ok(s, c, heq)
          +efd2 = Equal.trans(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m2, s), v,
            Equal.cong(U32, U32, z => Hp.Fd(2n, m2, z), c, s, Equal.sym(U32, s, c, esc)),
            Equal.trans(U32, Hp.Fd(2n, m2, s), Cr.Cir.Cell.get(2n, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v)), v,
              in.fd_set_eq(2n, m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v)),
              Lg.cell.get_set(2n, Cr.Cir.Cells.get(m, s), v, 2n, {==}, {==})))
          +ehz2 = Equal.trans(Bool, U32.is_zero(Hp.Fd(2n, m2, c)), U32.is_zero(v), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(z), Hp.Fd(2n, m2, c), v, efd2), hv)
          +ehz1 = Equal.trans(Bool, U32.is_zero(Hp.Fd(2n, m, c)), U32.is_zero(Hp.Fd(2n, m, s)), True{},
            Equal.cong(U32, Bool, z => U32.is_zero(Hp.Fd(2n, m, z)), c, s, Equal.sym(U32, s, c, esc)), hz)
          +hslo = N.le_rw_r(1n+U32.to_nat(s), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
            Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc),
            N.le_rw_l(1n+U32.to_nat(c), 1n+U32.to_nat(s), 1n+U32.to_nat(c),
              Equal.cong(U32, Nat, z => 1n+U32.to_nat(z), c, s, Equal.sym(U32, s, c, esc)), N.le_refl(1n+U32.to_nat(c))))
          +efr = in.cached_set_below(p, m, U32.inc(c), s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v), M, hb2, hslo)
          %Equal.sym(Bool, U32.is_zero(Hp.Fd(2n, m2, c)), False{}, ehz2) :
            {Nat.add(Bool.pick(Nat, _, 0n, 1n), in.cached(p, m2, U32.inc(c))) ==
             1n+Nat.add(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), in.cached(p, m, U32.inc(c))) : Nat}
          %Equal.sym(Bool, U32.is_zero(Hp.Fd(2n, m, c)), True{}, ehz1) :
            {1n+in.cached(p, m2, U32.inc(c)) == 1n+Nat.add(Bool.pick(Nat, _, 0n, 1n), in.cached(p, m, U32.inc(c))) : Nat}
          Equal.cong(Nat, Nat, z => 1n+z, in.cached(p, m2, U32.inc(c)), in.cached(p, m, U32.inc(c)), efr),
        hne =>
          +hne2 = K.bool.case(U32.is_eq(c, s), {U32.is_eq(c, s) == False{} : Bool},
            ht => K.bool.tf2({U32.is_eq(c, s) == False{} : Bool}, U32.is_eq(s, c),
              in.u32_eq_of(s, c, Equal.sym(U32, c, s, in.u32_eq_ok(c, s, ht))), hne),
            hf => hf)
          +hgt = in.u32_lt_of_le_ne(c, s, hlo, hne2)
          +hlo2 = N.le_rw_l(1n+U32.to_nat(c), U32.to_nat(U32.inc(c)), U32.to_nat(s),
            Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc), hgt)
          +hhi2 = N.le_rw_r(1n+U32.to_nat(s), 1n+Nat.add(U32.to_nat(c), p), Nat.add(U32.to_nat(U32.inc(c)), p),
            Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
              Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc)),
            N.le_rw_r(1n+U32.to_nat(s), Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p),
              N.add_succ_r(U32.to_nat(c), p), hhi))
          +efd = in.fd_set_ne(2n, m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v), c, hne)
          +ih = in.cached_set(p, m, U32.inc(c), s, v, M, hb2, hlo2, hhi2, hz, hv)
          %Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), efd) :
            {Nat.add(Bool.pick(Nat, U32.is_zero(_), 0n, 1n), in.cached(p, m2, U32.inc(c))) ==
             1n+Nat.add(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), in.cached(p, m, U32.inc(c))) : Nat}
          Equal.trans(Nat,
            Nat.add(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), in.cached(p, m2, U32.inc(c))),
            Nat.add(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), 1n+in.cached(p, m, U32.inc(c))),
            1n+Nat.add(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), in.cached(p, m, U32.inc(c))),
            Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), z),
              in.cached(p, m2, U32.inc(c)), 1n+in.cached(p, m, U32.inc(c)), ih),
            N.add_succ_r(Bool.pick(Nat, U32.is_zero(Hp.Fd(2n, m, c)), 0n, 1n), in.cached(p, m, U32.inc(c)))))

# R.Stat.go and Hp.V.stat helpers
def in.fd0_store2(+m: Cr.Cir.Cells, +s: U32, +v: U32, +j: U32) ->
  {Hp.Fd(0n, Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v)), j) == Hp.Fd(0n, m, j) : U32}:
  K.bool.case(U32.is_eq(s, j),
    {Hp.Fd(0n, Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v)), j) == Hp.Fd(0n, m, j) : U32},
    heq =>
      +esj = in.u32_eq_ok(s, j, heq)
      %esj :
        {Hp.Fd(0n, Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v)), _) == Hp.Fd(0n, m, _) : U32}
      Equal.trans(U32, Hp.Fd(0n, Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v)), s),
        Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v)), Hp.Fd(0n, m, s),
        in.fd_set_eq(0n, m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v)),
        Lg.cell.get_set(2n, Cr.Cir.Cells.get(m, s), v, 0n, {==}, {==})),
    hne => in.fd_set_ne(0n, m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v), j, hne))

def in.stat_go_store2(n: Nat, +m: Cr.Cir.Cells, +c: U32, +s: U32, +v: U32) ->
  {R.Stat.go(n, Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v)), c) == R.Stat.go(n, m, c) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +m2 = Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v))
      +ehd = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c),
        in.fd0_store2(m, s, v, c))
      +etl = in.stat_go_store2(p, m, U32.inc(c), s, v)
      %Equal.sym(Bool, Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), ehd) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), R.Stat.go(p, m2, U32.inc(c))) ==
         Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), R.Stat.go(p, m, U32.inc(c))) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z),
        R.Stat.go(p, m2, U32.inc(c)), R.Stat.go(p, m, U32.inc(c)), etl)

def in.stat_go_set_above(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +o: U32, +v: Cr.Cir.Cell, +M: U32,
  +hb: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(M)),
  +hout: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(o))) ->
  {R.Stat.go(n, Cr.Cir.Cells.set(m, o, v), c) == R.Stat.go(n, m, c) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +m2 = Cr.Cir.Cells.set(m, o, v)
      +hsum = N.le_rw_l(Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(M),
        N.add_succ_r(U32.to_nat(c), p), hb)
      +hcM = N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(M), N.le_add_r(U32.to_nat(c), p), hsum)
      +einc = in.u32_inc_nat(c, M, hcM)
      +hb2 = N.le_rw_l(1n+Nat.add(U32.to_nat(c), p), Nat.add(U32.to_nat(U32.inc(c)), p), U32.to_nat(M),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
          Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc)), hsum)
      +hout1 = N.le_rw_l(Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(o),
        N.add_succ_r(U32.to_nat(c), p), hout)
      +hout2 = N.le_rw_l(1n+Nat.add(U32.to_nat(c), p), Nat.add(U32.to_nat(U32.inc(c)), p), U32.to_nat(o),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
          Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc)), hout1)
      +hne = in.u32_ne_of_gt(o, c, N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(o), N.le_add_r(U32.to_nat(c), p), hout1))
      +ehd = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c),
        in.fd_set_ne(0n, m, o, v, c, hne))
      +etl = in.stat_go_set_above(p, m, U32.inc(c), o, v, M, hb2, hout2)
      %Equal.sym(Bool, Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), ehd) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), R.Stat.go(p, m2, U32.inc(c))) ==
         Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), R.Stat.go(p, m, U32.inc(c))) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z),
        R.Stat.go(p, m2, U32.inc(c)), R.Stat.go(p, m, U32.inc(c)), etl)

def in.stat_go_snoc(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +end: U32, +M: U32,
  +hb: N.Le(U32.to_nat(end), U32.to_nat(M)),
  +ee: {Nat.add(U32.to_nat(c), n) == U32.to_nat(end) : Nat}) ->
  {R.Stat.go(1n+n, m, c) == Nat.add(R.Stat.go(n, m, c), Bool.pick(Nat, Hp.Fl(m, end, Mc.F.static()), 1n, 0n)) : Nat}:
  match n:
    case 0n:
      +ece = in.u32_eq_of_nat(c, end, Equal.trans(Nat, U32.to_nat(c), Nat.add(U32.to_nat(c), 0n), U32.to_nat(end),
        Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), N.add_zero(U32.to_nat(c))), ee))
      %ece : {Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), 0n) == Bool.pick(Nat, Hp.Fl(m, _, Mc.F.static()), 1n, 0n) : Nat}
      N.add_zero(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n))
    case 1n+p:
      +ee2 = Equal.trans(Nat, 1n+Nat.add(U32.to_nat(c), p), Nat.add(U32.to_nat(c), 1n+p), U32.to_nat(end),
        Equal.sym(Nat, Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p), N.add_succ_r(U32.to_nat(c), p)), ee)
      +hcM = N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(M), N.le_add_r(U32.to_nat(c), p),
        N.le_rw_l(U32.to_nat(end), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(M), Equal.sym(Nat, 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(end), ee2), hb))
      +einc = in.u32_inc_nat(c, M, hcM)
      +ee3 = Equal.trans(Nat, Nat.add(U32.to_nat(U32.inc(c)), p), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(end),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc), ee2)
      +ih = in.stat_go_snoc(p, m, U32.inc(c), end, M, hb, ee3)
      Equal.trans(Nat,
        Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), R.Stat.go(1n+p, m, U32.inc(c))),
        Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), Nat.add(R.Stat.go(p, m, U32.inc(c)), Bool.pick(Nat, Hp.Fl(m, end, Mc.F.static()), 1n, 0n))),
        Nat.add(Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), R.Stat.go(p, m, U32.inc(c))), Bool.pick(Nat, Hp.Fl(m, end, Mc.F.static()), 1n, 0n)),
        Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z),
          R.Stat.go(1n+p, m, U32.inc(c)), Nat.add(R.Stat.go(p, m, U32.inc(c)), Bool.pick(Nat, Hp.Fl(m, end, Mc.F.static()), 1n, 0n)), ih),
        Equal.sym(Nat,
          Nat.add(Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), R.Stat.go(p, m, U32.inc(c))), Bool.pick(Nat, Hp.Fl(m, end, Mc.F.static()), 1n, 0n)),
          Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), Nat.add(R.Stat.go(p, m, U32.inc(c)), Bool.pick(Nat, Hp.Fl(m, end, Mc.F.static()), 1n, 0n))),
          in.nat_add_assoc(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), R.Stat.go(p, m, U32.inc(c)), Bool.pick(Nat, Hp.Fl(m, end, Mc.F.static()), 1n, 0n))))

def in.stat_set_reg(st: Cr.Cir.State, +r: Nat, v: U32) -> {R.Stat(Lg.St.set(st, r, v)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.vstat_store2(L: List<&2, U32>, +m: Cr.Cir.Cells, +s: U32, +v: U32) ->
  {Hp.V.stat(L, Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v))) == Hp.V.stat(L, m) : Nat}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m2 = Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v))
      +ehd = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c),
        in.fd0_store2(m, s, v, c))
      +etl = in.vstat_store2(rest, m, s, v)
      %Equal.sym(Bool, Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), ehd) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.V.stat(rest, m2)) ==
         Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z),
        Hp.V.stat(rest, m2), Hp.V.stat(rest, m), etl)

def in.vstat_set_out(L: List<&2, U32>, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell,
  +hnm: {K.Mem(L, o) == False{} : Bool}) ->
  {Hp.V.stat(L, Cr.Cir.Cells.set(m, o, v)) == Hp.V.stat(L, m) : Nat}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m2 = Cr.Cir.Cells.set(m, o, v)
      +hne1 = in.or_fl(U32.is_eq(c, o), K.Mem(rest, o), hnm)
      +hne = K.bool.case(U32.is_eq(o, c), {U32.is_eq(o, c) == False{} : Bool},
        ht => K.bool.tf2({U32.is_eq(o, c) == False{} : Bool}, U32.is_eq(c, o),
          in.u32_eq_of(c, o, Equal.sym(U32, o, c, in.u32_eq_ok(o, c, ht))), hne1),
        hf => hf)
      +ehd = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c),
        in.fd_set_ne(0n, m, o, v, c, hne))
      +etl = in.vstat_set_out(rest, m, o, v, in.or_fr(U32.is_eq(c, o), K.Mem(rest, o), hnm))
      %Equal.sym(Bool, Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), ehd) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.V.stat(rest, m2)) ==
         Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z),
        Hp.V.stat(rest, m2), Hp.V.stat(rest, m), etl)

# Symbolic OOM bound when U32.is_lt(next, 214748364) == False
def in.d_add(+a: Nat, +b: Nat, +x: Nat) -> {N.D(Nat.add(a, b), x) == N.D(a, N.D(b, x)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => Nat.double(z), N.D(Nat.add(p, b), x), N.D(p, N.D(b, x)), in.d_add(p, b, x))

def in.d_mono(+k: Nat, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(N.D(k, a), N.D(k, b)):
  match k:
    case 0n:
      h
    case 1n+p:
      N.double_mono(N.D(p, a), N.D(p, b), in.d_mono(p, a, b, h))

def in.min_le_r(+a: U32, +b: U32) -> N.Le(U32.to_nat(Wa.Wasm.min(a, b)), U32.to_nat(b)):
  K.bool.case(U32.is_le(a, b), N.Le(U32.to_nat(Wa.Wasm.min.if(U32.is_le(a, b), a, b)), U32.to_nat(b)),
    ht => (%Equal.sym(Bool, U32.is_le(a, b), True{}, ht) : N.Le(U32.to_nat(Wa.Wasm.min.if(_, a, b)), U32.to_nat(b)); in.u32_le_nat(a, b, ht)),
    hf => (%Equal.sym(Bool, U32.is_le(a, b), False{}, hf) : N.Le(U32.to_nat(Wa.Wasm.min.if(_, a, b)), U32.to_nat(b)); N.le_refl(U32.to_nat(b))))

def in.shl_pow_eq(+k: Nat, +x: U32, +y: U32, +T: Nat, +eT: {N.D(k, 1n) == U32.to_nat(x) : Nat},
  +p: {PH.H.pout(32n, False{}, in.u32_w(x)) == False{} : Bool}, +es: {U32.shl(x) == y : U32}) ->
  {N.D(1n+k, 1n) == U32.to_nat(y) : Nat}:
  Equal.trans(Nat, Nat.double(N.D(k, 1n)), Nat.double(U32.to_nat(x)), U32.to_nat(y),
    Equal.cong(Nat, Nat, z => Nat.double(z), N.D(k, 1n), U32.to_nat(x), eT),
    Equal.trans(Nat, Nat.double(U32.to_nat(x)), U32.to_nat(U32.shl(x)), U32.to_nat(y),
      Equal.sym(Nat, U32.to_nat(U32.shl(x)), Nat.double(U32.to_nat(x)), in.u32_shl1_nc(x, p)),
      Equal.cong(U32, Nat, z => U32.to_nat(z), U32.shl(x), y, es)))

def in.u32_65536_d16.of(+c8: U32, +c9: U32, +c10: U32, +c11: U32, +c12: U32, +c13: U32, +c14: U32, +c15: U32, +c16: U32,
  +e8: {N.D(8n, 1n) == U32.to_nat(c8) : Nat},
  +p8: {PH.H.pout(32n, False{}, in.u32_w(c8)) == False{} : Bool}, +s8: {U32.shl(c8) == c9 : U32},
  +p9: {PH.H.pout(32n, False{}, in.u32_w(c9)) == False{} : Bool}, +s9: {U32.shl(c9) == c10 : U32},
  +p10: {PH.H.pout(32n, False{}, in.u32_w(c10)) == False{} : Bool}, +s10: {U32.shl(c10) == c11 : U32},
  +p11: {PH.H.pout(32n, False{}, in.u32_w(c11)) == False{} : Bool}, +s11: {U32.shl(c11) == c12 : U32},
  +p12: {PH.H.pout(32n, False{}, in.u32_w(c12)) == False{} : Bool}, +s12: {U32.shl(c12) == c13 : U32},
  +p13: {PH.H.pout(32n, False{}, in.u32_w(c13)) == False{} : Bool}, +s13: {U32.shl(c13) == c14 : U32},
  +p14: {PH.H.pout(32n, False{}, in.u32_w(c14)) == False{} : Bool}, +s14: {U32.shl(c14) == c15 : U32},
  +p15: {PH.H.pout(32n, False{}, in.u32_w(c15)) == False{} : Bool}, +s15: {U32.shl(c15) == c16 : U32}) ->
  {U32.to_nat(c16) == N.D(16n, 1n) : Nat}:
  +e9 = in.shl_pow_eq(8n, c8, c9, 0n, e8, p8, s8)
  +e10 = in.shl_pow_eq(9n, c9, c10, 0n, e9, p9, s9)
  +e11 = in.shl_pow_eq(10n, c10, c11, 0n, e10, p10, s10)
  +e12 = in.shl_pow_eq(11n, c11, c12, 0n, e11, p11, s11)
  +e13 = in.shl_pow_eq(12n, c12, c13, 0n, e12, p12, s12)
  +e14 = in.shl_pow_eq(13n, c13, c14, 0n, e13, p13, s13)
  +e15 = in.shl_pow_eq(14n, c14, c15, 0n, e14, p14, s14)
  Equal.sym(Nat, N.D(16n, 1n), U32.to_nat(c16), in.shl_pow_eq(15n, c15, c16, 0n, e15, p15, s15))

def in.u32_65536_d16() -> {U32.to_nat(65536) == N.D(16n, 1n) : Nat}:
  in.u32_65536_d16.of(256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536,
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

def in.u32_to_nat_w(x: U32) -> {Word.to_nat(32n, in.u32_w(x)) == U32.to_nat(x) : Nat}:
  match x:
    case U32{_}:
      {==}

def in.u32_add_w(x: U32, y: U32) -> {U32.to_nat(U32.add(x, y)) == Word.to_nat(32n, Word.adc(32n, in.u32_w(x), in.u32_w(y), False{}, False{})) : Nat}:
  match x y:
    case U32{_} U32{_}:
      {==}

def in.oom_of_ge_max.go(+st: Cr.Cir.State, +b: Nat, +M214: U32, +M4294: U32, +S65: U32, +D16: Nat, +T: Nat,
  +eS65: {S65 == 65536 : U32},
  +eD16: {U32.to_nat(S65) == D16 : Nat},
  +e16T: {N.D(16n, D16) == T : Nat},
  +eT: {N.D(32n, PH.H.bn(True{})) == T : Nat},
  +et20: {in.t20(U32.to_nat(M214)) == U32.to_nat(M4294) : Nat},
  +ecout: {PH.H.cout(32n, in.u32_w(M4294), in.u32_w(20), False{}) == True{} : Bool},
  +esum: {U32.add(M4294, 20) == 4 : U32},
  +hb: {Nat.is_le(Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), b) == True{} : Bool},
  +hge: {U32.is_lt(Lg.St.next(st), M214) == False{} : Bool}) -> {Nat.is_lt(Lg.Lim(st), b) == True{} : Bool}:
  # 1) Lim(st) <= T (= 2^32)
  +hlim0 = in.d_mono(16n, U32.to_nat(Wa.Wasm.min(Lg.St.limit(st), S65)), U32.to_nat(S65), in.min_le_r(Lg.St.limit(st), S65))
  +hlim = N.le_rw_r(Lg.Lim(st), N.D(16n, D16), T, e16T,
    N.le_rw_r(Lg.Lim(st), N.D(16n, U32.to_nat(S65)), N.D(16n, D16),
      Equal.cong(Nat, Nat, z => N.D(16n, z), U32.to_nat(S65), D16, eD16),
      N.le_rw_l(N.D(16n, U32.to_nat(Wa.Wasm.min(Lg.St.limit(st), S65))), Lg.Lim(st), N.D(16n, U32.to_nat(S65)),
        Equal.cong(U32, Nat, z => N.D(16n, U32.to_nat(Wa.Wasm.min(Lg.St.limit(st), z))), S65, 65536, eS65),
        hlim0)))
  # 2) 4 + T == U32.to_nat(M4294) + 20
  +eadc = PH.H.adc(32n, in.u32_w(M4294), in.u32_w(20), False{})
  +e4T = Equal.trans(Nat, Nat.add(4n, T),
    Nat.add(Word.to_nat(32n, Word.adc(32n, in.u32_w(M4294), in.u32_w(20), False{}, False{})), N.D(32n, PH.H.bn(PH.H.cout(32n, in.u32_w(M4294), in.u32_w(20), False{})))),
    Nat.add(U32.to_nat(M4294), 20n),
    Equal.trans(Nat, Nat.add(4n, T),
      Nat.add(U32.to_nat(U32.add(M4294, 20)), T),
      Nat.add(Word.to_nat(32n, Word.adc(32n, in.u32_w(M4294), in.u32_w(20), False{}, False{})), N.D(32n, PH.H.bn(PH.H.cout(32n, in.u32_w(M4294), in.u32_w(20), False{})))),
      Equal.cong(Nat, Nat, z => Nat.add(z, T), 4n, U32.to_nat(U32.add(M4294, 20)),
        Equal.cong(U32, Nat, z => U32.to_nat(z), 4, U32.add(M4294, 20), Equal.sym(U32, U32.add(M4294, 20), 4, esum))),
      Equal.trans(Nat, Nat.add(U32.to_nat(U32.add(M4294, 20)), T),
        Nat.add(Word.to_nat(32n, Word.adc(32n, in.u32_w(M4294), in.u32_w(20), False{}, False{})), T),
        Nat.add(Word.to_nat(32n, Word.adc(32n, in.u32_w(M4294), in.u32_w(20), False{}, False{})), N.D(32n, PH.H.bn(PH.H.cout(32n, in.u32_w(M4294), in.u32_w(20), False{})))),
        Equal.cong(Nat, Nat, z => Nat.add(z, T), U32.to_nat(U32.add(M4294, 20)),
          Word.to_nat(32n, Word.adc(32n, in.u32_w(M4294), in.u32_w(20), False{}, False{})),
          in.u32_add_w(M4294, 20)),
        Equal.cong(Nat, Nat, z => Nat.add(Word.to_nat(32n, Word.adc(32n, in.u32_w(M4294), in.u32_w(20), False{}, False{})), z),
          T, N.D(32n, PH.H.bn(PH.H.cout(32n, in.u32_w(M4294), in.u32_w(20), False{}))),
          Equal.trans(Nat, T, N.D(32n, PH.H.bn(True{})), N.D(32n, PH.H.bn(PH.H.cout(32n, in.u32_w(M4294), in.u32_w(20), False{}))),
            Equal.sym(Nat, N.D(32n, PH.H.bn(True{})), T, eT),
            Equal.cong(Bool, Nat, z => N.D(32n, PH.H.bn(z)), True{}, PH.H.cout(32n, in.u32_w(M4294), in.u32_w(20), False{}),
              Equal.sym(Bool, PH.H.cout(32n, in.u32_w(M4294), in.u32_w(20), False{}), True{}, ecout)))))),
    Equal.trans(Nat,
      Nat.add(Word.to_nat(32n, Word.adc(32n, in.u32_w(M4294), in.u32_w(20), False{}, False{})), N.D(32n, PH.H.bn(PH.H.cout(32n, in.u32_w(M4294), in.u32_w(20), False{})))),
      Nat.add(Word.to_nat(32n, in.u32_w(M4294)), 20n),
      Nat.add(U32.to_nat(M4294), 20n),
      eadc,
      Equal.cong(Nat, Nat, z => Nat.add(z, 20n), Word.to_nat(32n, in.u32_w(M4294)), U32.to_nat(M4294),
        in.u32_to_nat_w(M4294))))
  # 3) U32.to_nat(M4294) + 20 == 20 * (M214 + 1) <= 20 * (next + 1) <= b
  +e20_m = Equal.trans(Nat, Nat.add(U32.to_nat(M4294), 20n), Nat.add(Nat.mul(U32.to_nat(M214), 20n), 20n), Nat.mul(20n, Nat.add(U32.to_nat(M214), 1n)),
    Equal.cong(Nat, Nat, z => Nat.add(z, 20n), U32.to_nat(M4294), Nat.mul(U32.to_nat(M214), 20n),
      Equal.sym(Nat, Nat.mul(U32.to_nat(M214), 20n), U32.to_nat(M4294),
        Equal.trans(Nat, Nat.mul(U32.to_nat(M214), 20n), in.t20(U32.to_nat(M214)), U32.to_nat(M4294), in.t20_mul(U32.to_nat(M214)), et20))),
    Equal.trans(Nat, Nat.add(Nat.mul(U32.to_nat(M214), 20n), 20n), Nat.add(20n, Nat.mul(20n, U32.to_nat(M214))), Nat.mul(20n, Nat.add(U32.to_nat(M214), 1n)),
      Equal.trans(Nat, Nat.add(Nat.mul(U32.to_nat(M214), 20n), 20n), Nat.add(20n, Nat.mul(U32.to_nat(M214), 20n)), Nat.add(20n, Nat.mul(20n, U32.to_nat(M214))),
        in.nat_add_comm(Nat.mul(U32.to_nat(M214), 20n), 20n),
        Equal.cong(Nat, Nat, z => Nat.add(20n, z), Nat.mul(U32.to_nat(M214), 20n), Nat.mul(20n, U32.to_nat(M214)), in.nat_mul_comm(U32.to_nat(M214), 20n))),
      Equal.trans(Nat, Nat.add(20n, Nat.mul(20n, U32.to_nat(M214))), Nat.mul(20n, 1n+U32.to_nat(M214)), Nat.mul(20n, Nat.add(U32.to_nat(M214), 1n)),
        Equal.sym(Nat, Nat.mul(20n, 1n+U32.to_nat(M214)), Nat.add(20n, Nat.mul(20n, U32.to_nat(M214))), in.nat_mul_succ_r(20n, U32.to_nat(M214))),
        Equal.cong(Nat, Nat, z => Nat.mul(20n, z), 1n+U32.to_nat(M214), Nat.add(U32.to_nat(M214), 1n), in.nat_add_comm(1n, U32.to_nat(M214))))))
  +hle_n = N.add_mono(U32.to_nat(M214), U32.to_nat(Lg.St.next(st)), 1n, 1n, in.u32_nlt_nat(Lg.St.next(st), M214, hge), Unit{})
  +h1Tb = N.le_trans(1n+T, Nat.add(4n, T), b,
    N.le_succ(T, 2n+T, N.le_succ(T, 1n+T, N.le_succ(T, T, N.le_refl(T)))),
    N.le_rw_l(Nat.mul(20n, Nat.add(U32.to_nat(M214), 1n)), Nat.add(4n, T), b,
      Equal.sym(Nat, Nat.add(4n, T), Nat.mul(20n, Nat.add(U32.to_nat(M214), 1n)),
        Equal.trans(Nat, Nat.add(4n, T), Nat.add(U32.to_nat(M4294), 20n), Nat.mul(20n, Nat.add(U32.to_nat(M214), 1n)), e4T, e20_m)),
      N.le_trans(Nat.mul(20n, Nat.add(U32.to_nat(M214), 1n)), Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), b,
        in.nat_mul_le_r(20n, Nat.add(U32.to_nat(M214), 1n), Nat.add(U32.to_nat(Lg.St.next(st)), 1n), hle_n),
        in.N_of_nat_le(Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), b, hb))))
  in.nat_lt_of_le_succ(Lg.Lim(st), b, N.le_trans(1n+Lg.Lim(st), 1n+T, b, hlim, h1Tb))

def in.oom_of_ge_max(+st: Cr.Cir.State, +b: Nat,
  +hb: {Nat.is_le(Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), b) == True{} : Bool},
  +hge: {U32.is_lt(Lg.St.next(st), 214748364) == False{} : Bool}) -> {Nat.is_lt(Lg.Lim(st), b) == True{} : Bool}:
  in.oom_of_ge_max.go(st, b, 214748364, 4294967280, 65536, N.D(16n, 1n), N.D(32n, 1n),
    {==}, in.u32_65536_d16(),
    Equal.trans(Nat, N.D(16n, N.D(16n, 1n)), N.D(Nat.add(16n, 16n), 1n), N.D(32n, 1n),
      Equal.sym(Nat, N.D(Nat.add(16n, 16n), 1n), N.D(16n, N.D(16n, 1n)), in.d_add(16n, 16n, 1n)),
      Equal.cong(Nat, Nat, k => N.D(k, 1n), Nat.add(16n, 16n), 32n, {==})),
    Equal.cong(Nat, Nat, z => N.D(32n, z), PH.H.bn(True{}), 1n, {==}),
    in.t20_eq(214748364, 429496728, 858993456, 1717986912, 3435973824, 4294967280,
      {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}),
    {==}, {==}, hb, hge)

# =============================================================================
# Section 6: Bump-only WP for M.alloc / M.make and Image Fixed-Cell Helpers
# =============================================================================

# WP for Cir.Stmt.alloc{r} that also exposes U32.is_lt(next, 214748364) == True
def in.exec_alloc_oom(r: Nat, st: Cr.Cir.State, +ho: {Lg.St.outn(st) == 0 : U32},
  +hge: {U32.is_lt(Lg.St.next(st), 214748364) == False{} : Bool}) ->
  {Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}:
  match st:
    case Cr.Cir.State{regs, cells, +next, first, image, +pages, +lim, input, out, +outn}:
      +hz = Equal.cong(U32, Bool, z => U32.is_zero(z), outn, 0, ho)
      %Equal.sym(Bool, U32.is_zero(outn), True{}, hz) :
        {Cr.Cir.exec.alloc.if(_, r, Cr.Cir.State{regs, cells, next, first, image, pages, lim, input, out, outn}) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}
      %Equal.sym(Bool, U32.is_lt(next, 214748364), False{}, hge) :
        {Cr.Cir.exec.bump.if(_, r, next, pages, lim, Cr.Cir.State{regs, cells, next, first, image, pages, lim, input, out, outn}) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}
      {==}

def in.wp_alloc_bump.go(ok: Bool, +r: Nat, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type,
  +eok: {U32.is_lt(Lg.St.next(st), 214748364) == ok : Bool},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +ho: {Lg.St.outn(st) == 0 : U32},
  +hb: {Nat.is_le(Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), b) == True{} : Bool},
  q: @+p: U32 -> @+hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool} -> K(H, Lg.St.alloc(st, r, p))) ->
  Lg.WP(Cr.Cir.Stmt.alloc{r}, b, K, H, st):
  match ok:
    case True{}:
      Lg.wp.alloc(r, st, b, K, H, hr, ho, hb, p => q(p, eok))
    case False{}:
      +eoom = in.exec_alloc_oom(r, st, ho, eok)
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st), Cr.Cir.Out.out_of_memory{}, eoom) :
        Lg.WP.ok(_, Lg.Lim(st), b, K, H)
      in.oom_of_ge_max(st, b, hb, eok)

def in.wp_alloc_bump(+r: Nat, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +ho: {Lg.St.outn(st) == 0 : U32},
  +hb: {Nat.is_le(Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), b) == True{} : Bool},
  q: @+p: U32 -> @+hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool} -> K(H, Lg.St.alloc(st, r, p))) ->
  Lg.WP(Cr.Cir.Stmt.alloc{r}, b, K, H, st):
  in.wp_alloc_bump.go(U32.is_lt(Lg.St.next(st), 214748364), r, st, b, K, H, {==}, hr, ho, hb, q)

# Next is a valid cell in St.alloc(st, r, p) when first <= next < 214748364
def in.alloc_next_is_cell(+st: Cr.Cir.State, +r: Nat, +p: U32,
  +hfn: {U32.is_le(Lg.St.first(st), Lg.St.next(st)) == True{} : Bool},
  +hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool}) ->
  {Lg.St.is_cell(Lg.St.alloc(st, r, p), Lg.St.next(st)) == True{} : Bool}:
  +s0 = Lg.St.alloc(st, r, p)
  +nx = Lg.St.next(st)
  +einc = in.u32_inc_nat(nx, 214748364, in.u32_lt_nat(nx, 214748364, hlt))
  +hlt2 = in.u32_lt_of_nat(nx, U32.inc(nx),
    N.le_rw_r(1n+U32.to_nat(nx), 1n+U32.to_nat(nx), U32.to_nat(U32.inc(nx)),
      Equal.sym(Nat, U32.to_nat(U32.inc(nx)), 1n+U32.to_nat(nx), einc), N.le_refl(1n+U32.to_nat(nx))))
  +h2 = K.bool.and_i(U32.is_le(Lg.St.first(st), nx), U32.is_lt(nx, U32.inc(nx)), hfn, hlt2)
  +h3 = K.bool.or_r(Bool.not(U32.is_zero(nx)) && U32.is_le(nx, Lg.St.image(st)),
    U32.is_le(Lg.St.first(st), nx) && U32.is_lt(nx, U32.inc(nx)), h2)
  %Equal.sym(U32, Lg.St.image(s0), Lg.St.image(st), in.alloc_image(st, r, p)) :
    {Cr.Cir.is_cell(nx, _, Lg.St.first(s0), Lg.St.next(s0)) == True{} : Bool}
  %Equal.sym(U32, Lg.St.first(s0), Lg.St.first(st), in.alloc_first(st, r, p)) :
    {Cr.Cir.is_cell(nx, Lg.St.image(st), _, Lg.St.next(s0)) == True{} : Bool}
  %Equal.sym(U32, Lg.St.next(s0), U32.inc(nx), Lg.next.alloc(st, r, p)) :
    {Cr.Cir.is_cell(nx, Lg.St.image(st), Lg.St.first(st), _) == True{} : Bool}
  h3

def in.alloc_put_zero(st: Cr.Cir.State, +r: Nat, +p: U32) ->
  {Lg.St.alloc(st, r, p) == R.Alloc.put(Lg.St.alloc(st, r, p), Lg.St.next(st), Cr.Cir.Cell.zero()) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, _, +limit, +input, +out, +outn}:
      Equal.cong(Cr.Cir.Cells, Cr.Cir.State,
        m => Cr.Cir.State{List.set(&2, U32, regs, r, next), m, U32.inc(next), first, image, p, limit, input, out, outn},
        Cr.Cir.Cells.set(cells, next, Cr.Cir.Cell.zero()),
        Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, next, Cr.Cir.Cell.zero()), next, Cr.Cir.Cell.zero()),
        Equal.sym(Cr.Cir.Cells,
          Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, next, Cr.Cir.Cell.zero()), next, Cr.Cir.Cell.zero()),
          Cr.Cir.Cells.set(cells, next, Cr.Cir.Cell.zero()),
          in.cells_set_same(cells, next, Cr.Cir.Cell.zero(), Cr.Cir.Cell.zero())))

def in.hic_put(+s0: Cr.Cir.State, +nx: U32, +v: Cr.Cir.Cell, +hic0: {Lg.St.is_cell(s0, nx) == True{} : Bool}) ->
  {Lg.St.is_cell(R.Alloc.put(s0, nx, v), nx) == True{} : Bool}:
  %Equal.sym(U32, Lg.St.image(R.Alloc.put(s0, nx, v)), Lg.St.image(s0), in.put_image(s0, nx, v)) :
    {Cr.Cir.is_cell(nx, _, Lg.St.first(R.Alloc.put(s0, nx, v)), Lg.St.next(R.Alloc.put(s0, nx, v))) == True{} : Bool}
  %Equal.sym(U32, Lg.St.first(R.Alloc.put(s0, nx, v)), Lg.St.first(s0), in.put_first(s0, nx, v)) :
    {Cr.Cir.is_cell(nx, Lg.St.image(s0), _, Lg.St.next(R.Alloc.put(s0, nx, v))) == True{} : Bool}
  %Equal.sym(U32, Lg.St.next(R.Alloc.put(s0, nx, v)), Lg.St.next(s0), in.put_next(s0, nx, v)) :
    {Cr.Cir.is_cell(nx, Lg.St.image(s0), Lg.St.first(s0), _) == True{} : Bool}
  hic0

# WP for M.make(r, he, ae, be, ce) when R.free() == 0
def in.wp_make_bump(+r: Nat, +he: Cr.Cir.Expr, +ae: Cr.Cir.Expr, +be: Cr.Cir.Expr, +ce: Cr.Cir.Expr,
  +hv: U32, +av: U32, +bv: U32, +cv: U32, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +ho: {Lg.St.outn(st) == 0 : U32},
  +hfn: {U32.is_le(Lg.St.first(st), Lg.St.next(st)) == True{} : Bool},
  +hb: {Nat.is_le(Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), b) == True{} : Bool},
  eh: @+s: Cr.Cir.State -> {Lg.St.regs(s) == List.set(&2, U32, Lg.St.regs(st), r, Lg.St.next(st)) : List<&2, U32>} ->
    {Cr.Cir.eval(he, s) == Some{hv} : Maybe<&2, U32>},
  ea: @+s: Cr.Cir.State -> {Lg.St.regs(s) == List.set(&2, U32, Lg.St.regs(st), r, Lg.St.next(st)) : List<&2, U32>} ->
    {Cr.Cir.eval(ae, s) == Some{av} : Maybe<&2, U32>},
  eb: @+s: Cr.Cir.State -> {Lg.St.regs(s) == List.set(&2, U32, Lg.St.regs(st), r, Lg.St.next(st)) : List<&2, U32>} ->
    {Cr.Cir.eval(be, s) == Some{bv} : Maybe<&2, U32>},
  ec: @+s: Cr.Cir.State -> {Lg.St.regs(s) == List.set(&2, U32, Lg.St.regs(st), r, Lg.St.next(st)) : List<&2, U32>} ->
    {Cr.Cir.eval(ce, s) == Some{cv} : Maybe<&2, U32>},
  q: @+p: U32 -> @+hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool} ->
    K(H, R.Alloc.put(Lg.St.alloc(st, r, p), Lg.St.next(st), Cr.Cir.Cell{hv, 1, av, bv, cv}))) ->
  Lg.WP(Mc.M.make(r, he, ae, be, ce), b, K, H, st):
  +ecnd = Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.op(Wa.Wasm.Op.ne{}, z, Some{0}),
    Lg.Reg(st, Mc.R.free()), Some{0}, hfr)
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.g(Mc.R.free()), Mc.M.c(0)), st), Some{0}, ecnd) :
    Lg.WP.if(_,
      k => h => Lg.WP(Mc.M.do([
        Mc.M.set(r, Mc.M.g(Mc.R.free())),
        Mc.M.set(Mc.R.free(), Mc.M.f(1n, Mc.M.g(r))),
        Mc.M.st(0n, Mc.M.g(r), Mc.M.c(0)),
        Mc.M.st(1n, Mc.M.g(r), Mc.M.c(0)),
        Mc.M.st(2n, Mc.M.g(r), Mc.M.c(0)),
        Mc.M.st(3n, Mc.M.g(r), Mc.M.c(0)),
        Mc.M.st(4n, Mc.M.g(r), Mc.M.c(0))]), b, k2 => x => k(k2, x), j => y => h(j, y), st),
      k => h => Lg.WP(Cr.Cir.Stmt.alloc{r}, b, k2 => x => k(k2, x), j => y => h(j, y), st),
      h => t => Lg.WP(Mc.M.do([
        Mc.M.st(0n, Mc.M.g(r), he),
        Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)),
        Mc.M.st(2n, Mc.M.g(r), ae),
        Mc.M.st(3n, Mc.M.g(r), be),
        Mc.M.st(4n, Mc.M.g(r), ce)]), b, k2 => x => K(k2, x), j => y => h(j, y), t),
      j => y => H(j, y))
  in.wp_alloc_bump(r, st, b,
    h => t => Lg.WP(Mc.M.do([
      Mc.M.st(0n, Mc.M.g(r), he),
      Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)),
      Mc.M.st(2n, Mc.M.g(r), ae),
      Mc.M.st(3n, Mc.M.g(r), be),
      Mc.M.st(4n, Mc.M.g(r), ce)]), b, k2 => x => K(k2, x), j => y => h(j, y), t),
    j => y => H(j, y), hr, ho, hb,
    p => hlt =>
      +nx = Lg.St.next(st)
      +s0 = Lg.St.alloc(st, r, p)
      +er0 = in.alloc_regs(st, r, p)
      +erg0 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s0, r),
        Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, r), Some{nx}, Lg.Reg(st, r)), Some{nx},
        Lg.reg.alloc(st, r, p, r, hr),
        Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{nx}, Lg.Reg(st, r)),
          Nat.is_eq(r, r), True{}, K.nat.is_eq_refl(r)))
      +hic0 = in.alloc_next_is_cell(st, r, p, hfn, hlt)
      +v0 = {Cr.Cir.Cell.zero() : Cr.Cir.Cell}
      +v1 = {Cr.Cir.Cell{hv, 0, 0, 0, 0} : Cr.Cir.Cell}
      +v2 = {Cr.Cir.Cell{hv, 1, 0, 0, 0} : Cr.Cir.Cell}
      +v3 = {Cr.Cir.Cell{hv, 1, av, 0, 0} : Cr.Cir.Cell}
      +v4 = {Cr.Cir.Cell{hv, 1, av, bv, 0} : Cr.Cir.Cell}
      +v5 = {Cr.Cir.Cell{hv, 1, av, bv, cv} : Cr.Cir.Cell}
      +es0 = in.alloc_put_zero(st, r, p)
      +s1 = R.Alloc.put(s0, nx, v1)
      +s2 = R.Alloc.put(s0, nx, v2)
      +s3 = R.Alloc.put(s0, nx, v3)
      +s4 = R.Alloc.put(s0, nx, v4)
      +s5 = R.Alloc.put(s0, nx, v5)
      +st01 = Equal.trans(Cr.Cir.State, Lg.St.store(s0, 0n, nx, hv), Lg.St.store(R.Alloc.put(s0, nx, v0), 0n, nx, hv), s1,
        Equal.cong(Cr.Cir.State, Cr.Cir.State, w => Lg.St.store(w, 0n, nx, hv), s0, R.Alloc.put(s0, nx, v0), es0),
        in.store_put(s0, nx, v0, 0n, hv))
      +st12 = in.store_put(s0, nx, v1, 1n, 1)
      +st23 = in.store_put(s0, nx, v2, 2n, av)
      +st34 = in.store_put(s0, nx, v3, 3n, bv)
      +st45 = in.store_put(s0, nx, v4, 4n, cv)
      +er1 = Equal.trans(List<&2, U32>, Lg.St.regs(s1), Lg.St.regs(s0), List.set(&2, U32, Lg.St.regs(st), r, nx), in.put_regs(s0, nx, v1), er0)
      +er2 = Equal.trans(List<&2, U32>, Lg.St.regs(s2), Lg.St.regs(s0), List.set(&2, U32, Lg.St.regs(st), r, nx), in.put_regs(s0, nx, v2), er0)
      +er3 = Equal.trans(List<&2, U32>, Lg.St.regs(s3), Lg.St.regs(s0), List.set(&2, U32, Lg.St.regs(st), r, nx), in.put_regs(s0, nx, v3), er0)
      +er4 = Equal.trans(List<&2, U32>, Lg.St.regs(s4), Lg.St.regs(s0), List.set(&2, U32, Lg.St.regs(st), r, nx), in.put_regs(s0, nx, v4), er0)
      +erg1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, r), Lg.Reg(s0, r), Some{nx}, in.put_reg(s0, nx, v1, r), erg0)
      +erg2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, r), Lg.Reg(s0, r), Some{nx}, in.put_reg(s0, nx, v2, r), erg0)
      +erg3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, r), Lg.Reg(s0, r), Some{nx}, in.put_reg(s0, nx, v3, r), erg0)
      +erg4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, r), Lg.Reg(s0, r), Some{nx}, in.put_reg(s0, nx, v4, r), erg0)
      Lg.wp.store(0n, Mc.M.g(r), he, s0, b,
        h => t => Lg.WP(Mc.M.do([
          Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)),
          Mc.M.st(2n, Mc.M.g(r), ae),
          Mc.M.st(3n, Mc.M.g(r), be),
          Mc.M.st(4n, Mc.M.g(r), ce)]), b, k2 => x => K(k2, x), j => y => h(j, y), t),
        j => y => H(j, y), nx, hv, erg0, eh(s0, er0), hic0,
        (%Equal.sym(Cr.Cir.State, Lg.St.store(s0, 0n, nx, hv), s1, st01) :
          Lg.WP(Mc.M.do([
            Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)),
            Mc.M.st(2n, Mc.M.g(r), ae),
            Mc.M.st(3n, Mc.M.g(r), be),
            Mc.M.st(4n, Mc.M.g(r), ce)]), b, k2 => x => K(k2, x), j => y => H(j, y), _);
         Lg.wp.store(1n, Mc.M.g(r), Mc.M.c(1), s1, b,
           h => t => Lg.WP(Mc.M.do([
             Mc.M.st(2n, Mc.M.g(r), ae),
             Mc.M.st(3n, Mc.M.g(r), be),
             Mc.M.st(4n, Mc.M.g(r), ce)]), b, k2 => x => K(k2, x), j => y => h(j, y), t),
           j => y => H(j, y), nx, 1, erg1, {==}, in.hic_put(s0, nx, v1, hic0),
           (%Equal.sym(Cr.Cir.State, Lg.St.store(s1, 1n, nx, 1), s2, st12) :
             Lg.WP(Mc.M.do([
               Mc.M.st(2n, Mc.M.g(r), ae),
               Mc.M.st(3n, Mc.M.g(r), be),
               Mc.M.st(4n, Mc.M.g(r), ce)]), b, k2 => x => K(k2, x), j => y => H(j, y), _);
            Lg.wp.store(2n, Mc.M.g(r), ae, s2, b,
              h => t => Lg.WP(Mc.M.do([
                Mc.M.st(3n, Mc.M.g(r), be),
                Mc.M.st(4n, Mc.M.g(r), ce)]), b, k2 => x => K(k2, x), j => y => h(j, y), t),
              j => y => H(j, y), nx, av, erg2, ea(s2, er2), in.hic_put(s0, nx, v2, hic0),
              (%Equal.sym(Cr.Cir.State, Lg.St.store(s2, 2n, nx, av), s3, st23) :
                Lg.WP(Mc.M.do([
                  Mc.M.st(3n, Mc.M.g(r), be),
                  Mc.M.st(4n, Mc.M.g(r), ce)]), b, k2 => x => K(k2, x), j => y => H(j, y), _);
               Lg.wp.store(3n, Mc.M.g(r), be, s3, b,
                 h => t => Lg.WP(Mc.M.do([Mc.M.st(4n, Mc.M.g(r), ce)]), b, k2 => x => K(k2, x), j => y => h(j, y), t),
                 j => y => H(j, y), nx, bv, erg3, eb(s3, er3), in.hic_put(s0, nx, v3, hic0),
                 (%Equal.sym(Cr.Cir.State, Lg.St.store(s3, 3n, nx, bv), s4, st34) :
                   Lg.WP(Mc.M.do([Mc.M.st(4n, Mc.M.g(r), ce)]), b, k2 => x => K(k2, x), j => y => H(j, y), _);
                  Lg.wp.store(4n, Mc.M.g(r), ce, s4, b,
                    h => t => K(h, t), j => y => H(j, y), nx, cv, erg4, ec(s4, er4), in.hic_put(s0, nx, v4, hic0),
                    (%Equal.sym(Cr.Cir.State, Lg.St.store(s4, 4n, nx, cv), s5, st45) : K(H, _);
                     q(p, hlt))))))))))))

# Eval helpers for arguments of in.wp_make_bump
def in.reg_of_regs(s: Cr.Cir.State, +q: Nat) -> {Lg.Reg(s, q) == List.get(&2, U32, Lg.St.regs(s), q) : Maybe<&2, U32>}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.set_regs(s: Cr.Cir.State, +r: Nat, v: U32) -> {Lg.St.regs(Lg.St.set(s, r, v)) == List.set(&2, U32, Lg.St.regs(s), r, v) : List<&2, U32>}:
  match s:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.ev_get_after_alloc(+q: Nat, +r: Nat, +v: U32, +st: Cr.Cir.State, +s: Cr.Cir.State,
  +hne: {Nat.is_eq(r, q) == False{} : Bool},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hq: {Lg.Reg(st, q) == Some{v} : Maybe<&2, U32>},
  +eqr: {Lg.St.regs(s) == List.set(&2, U32, Lg.St.regs(st), r, Lg.St.next(st)) : List<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.g(q), s) == Some{v} : Maybe<&2, U32>}:
  +e1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s, q), List.get(&2, U32, Lg.St.regs(s), q),
    List.get(&2, U32, List.set(&2, U32, Lg.St.regs(st), r, Lg.St.next(st)), q),
    in.reg_of_regs(s, q),
    Equal.cong(List<&2, U32>, Maybe<&2, U32>, xs => List.get(&2, U32, xs, q),
      Lg.St.regs(s), List.set(&2, U32, Lg.St.regs(st), r, Lg.St.next(st)), eqr))
  +e2 = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, List.set(&2, U32, Lg.St.regs(st), r, Lg.St.next(st)), q),
    Lg.Reg(Lg.St.set(st, r, Lg.St.next(st)), q), Some{v},
    Equal.sym(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, Lg.St.next(st)), q),
      List.get(&2, U32, List.set(&2, U32, Lg.St.regs(st), r, Lg.St.next(st)), q),
      Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, Lg.St.next(st)), q),
        List.get(&2, U32, Lg.St.regs(Lg.St.set(st, r, Lg.St.next(st))), q),
        List.get(&2, U32, List.set(&2, U32, Lg.St.regs(st), r, Lg.St.next(st)), q),
        in.reg_of_regs(Lg.St.set(st, r, Lg.St.next(st)), q),
        Equal.cong(List<&2, U32>, Maybe<&2, U32>, xs => List.get(&2, U32, xs, q),
          Lg.St.regs(Lg.St.set(st, r, Lg.St.next(st))), List.set(&2, U32, Lg.St.regs(st), r, Lg.St.next(st)),
          in.set_regs(st, r, Lg.St.next(st))))),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, Lg.St.next(st)), q),
      Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{Lg.St.next(st)}, Lg.Reg(st, q)), Some{v},
      Lg.reg.set(st, r, Lg.St.next(st), q, hr),
      Equal.trans(Maybe<&2, U32>, Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{Lg.St.next(st)}, Lg.Reg(st, q)),
        Lg.Reg(st, q), Some{v},
        Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{Lg.St.next(st)}, Lg.Reg(st, q)),
          Nat.is_eq(r, q), False{}, hne), hq)))
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.g(q), s),
    List.get(&2, U32, List.set(&2, U32, Lg.St.regs(st), r, Lg.St.next(st)), q), Some{v}, e1, e2)

# Image fixed-cell helpers
# ------------------------

def in.v_is_ok(r: Maybe<&2, Bk.Term>, +t: Bk.Term, +h: {Hp.V.is(r, t) == True{} : Bool}) ->
  {r == Some{t} : Maybe<&2, Bk.Term>}:
  match r:
    case None{}:
      K.bool.ff({None{} == Some{t} : Maybe<&2, Bk.Term>}, h)
    case Some{u}:
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h))

def in.v_is_of(r: Maybe<&2, Bk.Term>, +t: Bk.Term, +e: {r == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.is(r, t) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Bk.Term>, r, Some{t}, e) : {Hp.V.is(_, t) == True{} : Bool}
  C.term.is_eq_refl(t)

def in.img_le_290(+x: Hp.Cx, +m: Cr.Cir.Cells, +himg: {Hp.ImgOK(x, m) == True{} : Bool}) ->
  {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool}:
  +a1 = K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) &&
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book()), himg)
  +a2 = K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), a1)
  K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)), Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m), a2)

def in.img_fixed_of(+x: Hp.Cx, +m: Cr.Cir.Cells, +himg: {Hp.ImgOK(x, m) == True{} : Bool}) ->
  {Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) == True{} : Bool}:
  +a1 = K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) &&
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book()), himg)
  +a2 = K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), a1)
  K.bool.and_r(U32.is_le(290, Hp.Cx.im(x)), Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m), a2)

def in.nat_sub_add(+a: Nat, +b: Nat, h: N.Le(a, b)) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  Equal.trans(Nat, Nat.add(a, Nat.sub(b, a)), Nat.add(Nat.sub(b, a), a), b,
    in.nat_add_comm(a, Nat.sub(b, a)), Z.sub.add(b, a, h))

def in.vtm_lift(+g1: Nat, +g2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  h: N.Le(g1, g2), +e: {Hp.V.tm(g1, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tm(g2, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  %in.nat_sub_add(g1, g2, h) : {Hp.V.tm(_, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  Hp.view.more(g1, Nat.sub(g2, g1), x, m, c, d, t, e)

def in.leaf_cells(g: Nat, +m: Cr.Cir.Cells, +c: U32, hg: N.Le(1n, g), +evmk: {Hp.V.mask(m, c) == 0 : U32}) ->
  {Hp.V.cells(g, m, c) == [c] : List<&2, U32>}:
  match g:
    case 0n:
      Empty.absurd({Hp.V.cells(0n, m, c) == [c] : List<&2, U32>}, hg)
    case 1n+f:
      %Equal.sym(U32, Hp.V.mask(m, c), 0, evmk) :
        {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))} == [c] : List<&2, U32>}
      {==}

def in.chk_nb(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  hchk: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, c, Mc.F.build())) == True{} : Bool}:
  +a = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +b = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +p = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +q = Hp.V.q.ok(Hp.Qn(m, c), t)
  +lf = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t)
  +fv = Hp.V.fv.ok(m, c)
  +st = Hp.V.st.ok(m, c)
  +h6 = K.bool.and_l(a && b && p && q && lf && fv, st, hchk)
  +h5 = K.bool.and_l(a && b && p && q && lf, fv, h6)
  +h4 = K.bool.and_l(a && b && p && q, lf, h5)
  +h3 = K.bool.and_l(a && b && p, q, h4)
  +h2 = K.bool.and_l(a && b, p, h3)
  K.bool.and_l(a, b, h2)

def in.chk_fv(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  hchk: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Hp.V.fv.ok(m, c) == True{} : Bool}:
  +a = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +b = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +p = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +q = Hp.V.q.ok(Hp.Qn(m, c), t)
  +lf = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t)
  +fv = Hp.V.fv.ok(m, c)
  +st = Hp.V.st.ok(m, c)
  +h6 = K.bool.and_l(a && b && p && q && lf && fv, st, hchk)
  K.bool.and_r(a && b && p && q && lf, fv, h6)

def in.chk_st(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  hchk: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Hp.V.st.ok(m, c) == True{} : Bool}:
  +a = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +b = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +p = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +q = Hp.V.q.ok(Hp.Qn(m, c), t)
  +lf = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t)
  +fv = Hp.V.fv.ok(m, c)
  +st = Hp.V.st.ok(m, c)
  K.bool.and_r(a && b && p && q && lf && fv, st, hchk)

type in.LeafInfo<-g: Nat, -m: Cr.Cir.Cells, -c: U32> is Data:
  in.LeafInfo{
    fv: {Hp.Fv(m, c) == 0 : U32},
    rc: {Hp.V.rc(g, m, c, 0n) == True{} : Bool},
    cs: {Hp.V.cells(g, m, c) == [c] : List<&2, U32>}
  }

def in.leaf_info(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +hg: N.Le(1n, g),
  +etz: {U32.is_zero(Hp.V.tag(t)) == False{} : Bool},
  +emk: {Hs.Tbl.mask(Hp.V.tag(t)) == 0 : U32},
  +ev: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}) ->
  in.LeafInfo<g, m, c>:
  +hchk = Hp.view.chk(g, x, m, c, 0n, t, ev)
  +htag = Hp.view.tag(g, x, m, c, 0n, t, ev)
  +hnb = in.chk_nb(x, m, c, 0n, t, hchk)
  +hfvok = in.chk_fv(x, m, c, 0n, t, hchk)
  +hbf = in.not_t_inv(Hp.Fl(m, c, Mc.F.build()), hnb)
  +etz_m = Equal.trans(Bool, U32.is_zero(Hp.Tg(m, c)), U32.is_zero(Hp.V.tag(t)), False{},
    Equal.cong(U32, Bool, z => U32.is_zero(z), Hp.Tg(m, c), Hp.V.tag(t), htag), etz)
  +emk_m = Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m, c)), Hs.Tbl.mask(Hp.V.tag(t)), 0,
    Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), Hp.V.tag(t), htag), emk)
  +efvk = {(%Equal.sym(U32, Hs.Tbl.mask(Hp.Tg(m, c)), 0, emk_m) :
      {U32.max(Bool.pick(U32, U32.is_zero(U32.and(_, 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
        U32.max(Bool.pick(U32, U32.is_zero(U32.and(_, 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
          Bool.pick(U32, U32.is_zero(U32.and(_, 4)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(4n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 4n)))))) == 0 : U32};
    {==}) : {Hp.V.fv.kids(m, c) == 0 : U32}}
  +hfv0 = {(%etz_m : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c))), U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c))) == True{} : Bool}; hfvok) :
    {U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c)) == True{} : Bool}}
  +efv = Equal.trans(U32, Hp.Fv(m, c), Hp.V.fv.kids(m, c), 0, in.u32_eq_ok(Hp.Fv(m, c), Hp.V.fv.kids(m, c), hfv0), efvk)
  +hrc = Hp.view.rc_fv(g, x, m, c, 0n, 0n, t,
    Equal.cong(U32, Bool, z => U32.is_lt(z, 524287), Hp.Fv(m, c), 0, efv),
    Equal.cong(U32, Bool, z => Nat.is_le(U32.to_nat(z), 0n), Hp.Fv(m, c), 0, efv), ev)
  +evmk = {(%Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hbf) :
      {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 57344), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == 0 : U32}; emk_m) :
    {Hp.V.mask(m, c) == 0 : U32}}
  in.LeafInfo{efv, hrc, in.leaf_cells(g, m, c, hg, evmk)}

type in.Ctor0Info<-g: Nat, -m: Cr.Cir.Cells, -c: U32> is Data:
  in.Ctor0Info{
    fv: {Hp.Fv(m, c) == 0 : U32},
    rc: {Hp.V.rc(g, m, c, 0n) == True{} : Bool},
    cs: {Hp.V.cells(g, m, c) == [c, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)] : List<&2, U32>},
    sa: {Hp.Fl(m, Hp.Fd(2n, m, c), Mc.F.static()) == True{} : Bool},
    sb: {Hp.Fl(m, Hp.Fd(3n, m, c), Mc.F.static()) == True{} : Bool}
  }

def in.ctor0_info.of(+g: Nat, +f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>,
  +eg1: {1n+f == g : Nat},
  +htag: {Hp.Tg(m, c) == 10 : U32},
  +hfvok: {Hp.V.fv.ok(m, c) == True{} : Bool},
  +evmk: {Hp.V.mask(m, c) == 3 : U32},
  +hst_a: {Hp.Fl(m, Hp.Fd(2n, m, c), Mc.F.static()) == True{} : Bool},
  +hst_b: {Hp.Fl(m, Hp.Fd(3n, m, c), Mc.F.static()) == True{} : Bool},
  +ev: {Hp.V.tm(g, x, m, c, 0n) == Some{Pg.Program.ctor(k, [])} : Maybe<&2, Bk.Term>},
  la: in.LeafInfo<f, m, Hp.Fd(2n, m, c)>,
  lb: in.LeafInfo<f, m, Hp.Fd(3n, m, c)>) -> in.Ctor0Info<g, m, c>:
  match la lb:
    case in.LeafInfo{+efva, _, +eca} in.LeafInfo{+efvb, _, +ecb}:
      +t = Pg.Program.ctor(k, [])
      +efvk = {(%Equal.sym(U32, Hp.Tg(m, c), 10, htag) :
          {U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(_, 2n)))),
            U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(_, 3n)))),
              Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(4n, m, c)), U32.from_nat(Hs.Tbl.bind(_, 4n)))))) == 0 : U32};
         %Equal.sym(U32, Hp.Fv(m, Hp.Fd(2n, m, c)), 0, efva) :
          {U32.max(Mc.Img.down(_, 0), U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), 0), 0)) == 0 : U32};
         %Equal.sym(U32, Hp.Fv(m, Hp.Fd(3n, m, c)), 0, efvb) :
          {U32.max(Mc.Img.down(0, 0), U32.max(Mc.Img.down(_, 0), 0)) == 0 : U32}; {==}) :
        {Hp.V.fv.kids(m, c) == 0 : U32}}
      +hfv0 = {(%htag :
          {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c))), U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c))) == True{} : Bool}; hfvok) :
        {U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c)) == True{} : Bool}}
      +efv = Equal.trans(U32, Hp.Fv(m, c), Hp.V.fv.kids(m, c), 0, in.u32_eq_ok(Hp.Fv(m, c), Hp.V.fv.kids(m, c), hfv0), efvk)
      +hrc = Hp.view.rc_fv(g, x, m, c, 0n, 0n, t,
        Equal.cong(U32, Bool, z => U32.is_lt(z, 524287), Hp.Fv(m, c), 0, efv),
        Equal.cong(U32, Bool, z => Nat.is_le(U32.to_nat(z), 0n), Hp.Fv(m, c), 0, efv), ev)
      +ecells = {(%eg1 : {Hp.V.cells(_, m, c) == [c, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)] : List<&2, U32>};
        %Equal.sym(U32, Hp.V.mask(m, c), 3, evmk) :
          {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
              Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))} == [c, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)] : List<&2, U32>};
        %Equal.sym(List<&2, U32>, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), [Hp.Fd(2n, m, c)], eca) :
          {Con{c, List.append(&2, U32, _, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))} == [c, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)] : List<&2, U32>};
        %Equal.sym(List<&2, U32>, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [Hp.Fd(3n, m, c)], ecb) :
          {Con{c, Con{Hp.Fd(2n, m, c), List.append(&2, U32, _, [])}} == [c, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)] : List<&2, U32>};
        {==}) : {Hp.V.cells(g, m, c) == [c, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)] : List<&2, U32>}}
      in.Ctor0Info{efv, hrc, ecells, hst_a, hst_b}

def in.ctor0_info(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>,
  +hg: N.Le(2n, g),
  +hst: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +ev: {Hp.V.tm(g, x, m, c, 0n) == Some{Pg.Program.ctor(k, [])} : Maybe<&2, Bk.Term>}) ->
  in.Ctor0Info<g, m, c>:
  +t = Pg.Program.ctor(k, [])
  +hchk = Hp.view.chk(g, x, m, c, 0n, t, ev)
  +htag = Hp.view.tag(g, x, m, c, 0n, t, ev)
  +hnb = in.chk_nb(x, m, c, 0n, t, hchk)
  +hfvok = in.chk_fv(x, m, c, 0n, t, hchk)
  +hstok = in.chk_st(x, m, c, 0n, t, hchk)
  +hbf = in.not_t_inv(Hp.Fl(m, c, Mc.F.build()), hnb)
  +evmk = {(%Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hbf) :
      {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 57344), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == 3 : U32};
     %Equal.sym(U32, Hp.Tg(m, c), 10, htag) : {Hs.Tbl.mask(_) == 3 : U32}; {==}) :
    {Hp.V.mask(m, c) == 3 : U32}}
  +hptrs = {(%Equal.sym(U32, Hp.V.mask(m, c), 3, evmk) :
      {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(_, 4), Hp.Fd(4n, m, c), []))) ==
       [Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)] : List<&2, U32>}; {==}) :
    {Hp.Ptrs(m, c) == [Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)] : List<&2, U32>}}
  +hst1 = {(%hst :
      {Bool.not(_) || (Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))))) == True{} : Bool}; hstok) :
    {Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c)))) == True{} : Bool}}
  +hst2 = {(%hptrs :
      {Hp.V.all.static(_, m) == True{} : Bool};
      K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m, c), m), Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))), hst1)) :
    {Hp.Fl(m, Hp.Fd(2n, m, c), Mc.F.static()) && (Hp.Fl(m, Hp.Fd(3n, m, c), Mc.F.static()) && True{}) == True{} : Bool}}
  +hst_a = K.bool.and_l(Hp.Fl(m, Hp.Fd(2n, m, c), Mc.F.static()), Hp.Fl(m, Hp.Fd(3n, m, c), Mc.F.static()) && True{}, hst2)
  +hst_b = K.bool.and_l(Hp.Fl(m, Hp.Fd(3n, m, c), Mc.F.static()), True{},
    K.bool.and_r(Hp.Fl(m, Hp.Fd(2n, m, c), Mc.F.static()), Hp.Fl(m, Hp.Fd(3n, m, c), Mc.F.static()) && True{}, hst2))
  +f = Nat.sub(g, 1n)
  +eg1 = in.nat_add_1_sub_1(g, N.le_trans(1n, 2n, g, Unit{}, hg))
  +hf1 = N.le_rw_r(1n, f, f, {==}, N.le_rw_r(2n, 1n+f, 1n+f, {==}, N.le_rw_r(2n, g, 1n+f, Equal.sym(Nat, 1n+f, g, eg1), hg)))
  +ev1 = {(%Equal.sym(Nat, 1n+f, g, eg1) : {Hp.V.tm(_, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}; ev) : {Hp.V.tm(1n+f, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}}
  +hk2 = Hp.view.kid(f, x, m, c, 0n, 2n, t, ev1,
    {(%Equal.sym(U32, Hp.Tg(m, c), 10, htag) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}) :
      {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool}})
  +hk3 = Hp.view.kid(f, x, m, c, 0n, 3n, t, ev1,
    {(%Equal.sym(U32, Hp.Tg(m, c), 10, htag) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}) :
      {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool}})
  +eva = {(%htag : {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(0n, Hs.Tbl.bind(_, 2n))) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}; hk2) :
    {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), 0n) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}}
  +evb = {(%htag : {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(0n, Hs.Tbl.bind(_, 3n))) == Some{Bk.Term.Lab{Pg.Program.name.unit()}} : Maybe<&2, Bk.Term>}; hk3) :
    {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 0n) == Some{Bk.Term.Lab{Pg.Program.name.unit()}} : Maybe<&2, Bk.Term>}}
  in.ctor0_info.of(g, f, x, m, c, k, eg1, htag, hfvok, evmk, hst_a, hst_b, ev,
    in.leaf_info(f, x, m, Hp.Fd(2n, m, c), Bk.Term.Lab{k}, hf1, {==}, {==}, eva),
    in.leaf_info(f, x, m, Hp.Fd(3n, m, c), Bk.Term.Lab{Pg.Program.name.unit()}, hf1, {==}, {==}, evb))

# Bundle of what M.input needs about a static cell c holding closed data/ref term t:
type in.StatCell<-x: Hp.Cx, -st: Cr.Cir.State, -L: List<&2, U32>, -c: U32, -t: Bk.Term> is Data:
  in.StatCell{
    vin: {Hp.V.in(x, st, L, c) == True{} : Bool},
    stc: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == True{} : Bool},
    fv:  {Hp.Fv(Lg.St.cells(st), c) == 0 : U32},
    tm:  {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
    rc:  {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) == True{} : Bool},
    all: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}
  }

def in.img_in_le(+x: Hp.Cx, +c: U32, +h290: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +hin: {Hp.ImgOK.in(x, c) == True{} : Bool}) ->
  {Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}:
  in.or_elim(U32.is_le(1, c) && U32.is_le(c, 15), U32.is_le(Mc.I.book(), c) && U32.is_le(c, Hp.Cx.im(x)),
    {Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}, hin,
    h1 =>
      +h1c = in.u32_le_nat(1, c, K.bool.and_l(U32.is_le(1, c), U32.is_le(c, 15), h1))
      +hc15 = in.u32_le_nat(c, 15, K.bool.and_r(U32.is_le(1, c), U32.is_le(c, 15), h1))
      +h290n = in.u32_le_nat(290, Hp.Cx.im(x), h290)
      +hnz = Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_zero(c), False{}, in.u32_zero_of_nat(c, h1c))
      +hle = in.u32_le_of_nat(c, Hp.Cx.im(x), N.le_trans(U32.to_nat(c), 15n, U32.to_nat(Hp.Cx.im(x)), hc15,
        N.le_trans(15n, 290n, U32.to_nat(Hp.Cx.im(x)), Unit{}, h290n)))
      K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), hnz, hle),
    h2 =>
      +hbc = in.u32_le_nat(Mc.I.book(), c, K.bool.and_l(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), h2))
      +h1c = N.le_trans(1n, U32.to_nat(Mc.I.book()), U32.to_nat(c), Unit{}, hbc)
      +hnz = Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_zero(c), False{}, in.u32_zero_of_nat(c, h1c))
      K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), hnz,
        K.bool.and_r(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), h2)))

def in.stat_of_img_leaf.of(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term,
  +h290: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +hc1: N.Le(1n, U32.to_nat(c)), +hc15: N.Le(U32.to_nat(c), 15n),
  +hst: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == True{} : Bool},
  +ev: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  li: in.LeafInfo<U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c>) ->
  in.StatCell<x, st, L, c, t>:
  match li:
    case in.LeafInfo{+efv, +hrc, +ecells}:
      +m = Lg.St.cells(st)
      +g = U32.to_nat(Lg.St.next(st))
      +hnz = Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_zero(c), False{}, in.u32_zero_of_nat(c, hc1))
      +hcim = in.u32_le_of_nat(c, Hp.Cx.im(x), N.le_trans(U32.to_nat(c), 15n, U32.to_nat(Hp.Cx.im(x)), hc15,
        N.le_trans(15n, 290n, U32.to_nat(Hp.Cx.im(x)), Unit{}, in.u32_le_nat(290, Hp.Cx.im(x), h290))))
      +hvimg = K.bool.and_i(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()),
        K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), hnz, hcim), hst)
      +hvin = K.bool.or_r(K.Mem(L, c), Hp.V.img(x, m, c), hvimg)
      +hall = {(%Equal.sym(List<&2, U32>, Hp.V.cells(g, m, c), [c], ecells) : {Hp.V.all.in(_, x, st, L) == True{} : Bool};
        K.bool.and_i(Hp.V.in(x, st, L, c), True{}, hvin, {==})) : {Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L) == True{} : Bool}}
      in.StatCell{hvin, hst, efv, ev, hrc, hall}

def in.stat_of_img_leaf(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term,
  +h290: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +himn: N.Le(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st))),
  +hc1: N.Le(1n, U32.to_nat(c)), +hc15: N.Le(U32.to_nat(c), 15n),
  +etz: {U32.is_zero(Hp.V.tag(t)) == False{} : Bool},
  +emk: {Hs.Tbl.mask(Hp.V.tag(t)) == 0 : U32},
  +hat: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st), c, t) == True{} : Bool}) ->
  in.StatCell<x, st, L, c, t>:
  +m = Lg.St.cells(st)
  +g = U32.to_nat(Lg.St.next(st))
  +hst = K.bool.and_l(Hp.Fl(m, c, Mc.F.static()),
    Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n), t),
    K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n), t),
      Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), m, c), x), hat))
  +his = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()),
    Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n), t),
    K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n), t),
      Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), m, c), x), hat))
  +ev0 = in.v_is_ok(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n), t, his)
  +ev = in.vtm_lift(U32.to_nat(Hp.Cx.im(x)), g, x, m, c, 0n, t, himn, ev0)
  +hg1 = N.le_trans(1n, 290n, g, Unit{}, N.le_trans(290n, U32.to_nat(Hp.Cx.im(x)), g, in.u32_le_nat(290, Hp.Cx.im(x), h290), himn))
  in.stat_of_img_leaf.of(x, st, L, c, t, h290, hc1, hc15, hst, ev, in.leaf_info(g, x, m, c, t, hg1, etz, emk, ev))

def in.stat_of_img_ctor0.of(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +k: List<&2, Word(8n)>,
  +h290: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +hst: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == True{} : Bool},
  +hwi: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), Lg.St.cells(st), c), x) == True{} : Bool},
  +ev: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n) == Some{Pg.Program.ctor(k, [])} : Maybe<&2, Bk.Term>},
  ci0: in.Ctor0Info<U32.to_nat(Hp.Cx.im(x)), Lg.St.cells(st), c>,
  ci: in.Ctor0Info<U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c>) ->
  in.StatCell<x, st, L, c, Pg.Program.ctor(k, [])>:
  match ci0 ci:
    case in.Ctor0Info{_, _, +ecells0, _, _} in.Ctor0Info{+efv, +hrc, +ecells, +hsta, +hstb}:
      +m = Lg.St.cells(st)
      +gim = U32.to_nat(Hp.Cx.im(x))
      +g = U32.to_nat(Lg.St.next(st))
      +hwi3 = {(%ecells0 :
          {Hp.ImgOK.within(_, x) == True{} : Bool}; hwi) :
        {Hp.ImgOK.in(x, c) && (Hp.ImgOK.in(x, Hp.Fd(2n, m, c)) && (Hp.ImgOK.in(x, Hp.Fd(3n, m, c)) && True{})) == True{} : Bool}}
      +hwc = K.bool.and_l(Hp.ImgOK.in(x, c), Hp.ImgOK.in(x, Hp.Fd(2n, m, c)) && (Hp.ImgOK.in(x, Hp.Fd(3n, m, c)) && True{}), hwi3)
      +hwab = K.bool.and_r(Hp.ImgOK.in(x, c), Hp.ImgOK.in(x, Hp.Fd(2n, m, c)) && (Hp.ImgOK.in(x, Hp.Fd(3n, m, c)) && True{}), hwi3)
      +hwa = K.bool.and_l(Hp.ImgOK.in(x, Hp.Fd(2n, m, c)), Hp.ImgOK.in(x, Hp.Fd(3n, m, c)) && True{}, hwab)
      +hwb = K.bool.and_l(Hp.ImgOK.in(x, Hp.Fd(3n, m, c)), True{}, K.bool.and_r(Hp.ImgOK.in(x, Hp.Fd(2n, m, c)), Hp.ImgOK.in(x, Hp.Fd(3n, m, c)) && True{}, hwab))
      +hvinc = K.bool.or_r(K.Mem(L, c), Hp.V.img(x, m, c),
        K.bool.and_i(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), in.img_in_le(x, c, h290, hwc), hst))
      +hvina = K.bool.or_r(K.Mem(L, Hp.Fd(2n, m, c)), Hp.V.img(x, m, Hp.Fd(2n, m, c)),
        K.bool.and_i(Bool.not(U32.is_zero(Hp.Fd(2n, m, c))) && U32.is_le(Hp.Fd(2n, m, c), Hp.Cx.im(x)), Hp.Fl(m, Hp.Fd(2n, m, c), Mc.F.static()),
          in.img_in_le(x, Hp.Fd(2n, m, c), h290, hwa), hsta))
      +hvinb = K.bool.or_r(K.Mem(L, Hp.Fd(3n, m, c)), Hp.V.img(x, m, Hp.Fd(3n, m, c)),
        K.bool.and_i(Bool.not(U32.is_zero(Hp.Fd(3n, m, c))) && U32.is_le(Hp.Fd(3n, m, c), Hp.Cx.im(x)), Hp.Fl(m, Hp.Fd(3n, m, c), Mc.F.static()),
          in.img_in_le(x, Hp.Fd(3n, m, c), h290, hwb), hstb))
      +hall = {(%Equal.sym(List<&2, U32>, Hp.V.cells(g, m, c), [c, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)], ecells) :
          {Hp.V.all.in(_, x, st, L) == True{} : Bool};
        K.bool.and_i(Hp.V.in(x, st, L, c), Hp.V.in(x, st, L, Hp.Fd(2n, m, c)) && (Hp.V.in(x, st, L, Hp.Fd(3n, m, c)) && True{}), hvinc,
          K.bool.and_i(Hp.V.in(x, st, L, Hp.Fd(2n, m, c)), Hp.V.in(x, st, L, Hp.Fd(3n, m, c)) && True{}, hvina,
            K.bool.and_i(Hp.V.in(x, st, L, Hp.Fd(3n, m, c)), True{}, hvinb, {==})))) :
        {Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L) == True{} : Bool}}
      in.StatCell{hvinc, hst, efv, ev, hrc, hall}

def in.stat_of_img_ctor0(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +k: List<&2, Word(8n)>,
  +h290: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +himn: N.Le(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st))),
  +hat: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st), c, Pg.Program.ctor(k, [])) == True{} : Bool}) ->
  in.StatCell<x, st, L, c, Pg.Program.ctor(k, [])>:
  +m = Lg.St.cells(st)
  +gim = U32.to_nat(Hp.Cx.im(x))
  +g = U32.to_nat(Lg.St.next(st))
  +t = Pg.Program.ctor(k, [])
  +hst = K.bool.and_l(Hp.Fl(m, c, Mc.F.static()),
    Hp.V.is(Hp.V.tm(gim, x, m, c, 0n), t),
    K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(gim, x, m, c, 0n), t),
      Hp.ImgOK.within(Hp.V.cells(gim, m, c), x), hat))
  +his = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()),
    Hp.V.is(Hp.V.tm(gim, x, m, c, 0n), t),
    K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(gim, x, m, c, 0n), t),
      Hp.ImgOK.within(Hp.V.cells(gim, m, c), x), hat))
  +hwi = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(gim, x, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(gim, m, c), x), hat)
  +ev0 = in.v_is_ok(Hp.V.tm(gim, x, m, c, 0n), t, his)
  +hgim2 = N.le_trans(2n, 290n, gim, Unit{}, in.u32_le_nat(290, Hp.Cx.im(x), h290))
  +hg2 = N.le_trans(2n, gim, g, hgim2, himn)
  +ev = in.vtm_lift(gim, g, x, m, c, 0n, t, himn, ev0)
  in.stat_of_img_ctor0.of(x, st, L, c, k, h290, hst, hwi, ev,
    in.ctor0_info(gim, x, m, c, k, hgim2, hst, ev0),
    in.ctor0_info(g, x, m, c, k, hg2, hst, ev))

# Extract the 8 fixed cells from Hp.ImgOK(x, m)
type in.ImgFixed<-g: Nat, -x: Hp.Cx, -m: Cr.Cir.Cells> is Data:
  in.ImgFixed{
    c1:  {Hp.ImgOK.at(g, x, m, 1, Bk.Term.Lab{Pg.Program.name.unit()}) == True{} : Bool},
    c3:  {Hp.ImgOK.at(g, x, m, 3, Bk.Term.Lab{Pg.Program.name.con()}) == True{} : Bool},
    c5:  {Hp.ImgOK.at(g, x, m, 5, Bk.Term.Lab{Pg.Program.name.wcon()}) == True{} : Bool},
    c11: {Hp.ImgOK.at(g, x, m, 11, Pg.Program.bytes([])) == True{} : Bool},
    c12: {Hp.ImgOK.at(g, x, m, 12, Pg.Program.bit(True{})) == True{} : Bool},
    c13: {Hp.ImgOK.at(g, x, m, 13, Pg.Program.bit(False{})) == True{} : Bool},
    c14: {Hp.ImgOK.at(g, x, m, 14, Pg.Program.word(0n, WNil{})) == True{} : Bool},
    c15: {Hp.ImgOK.at(g, x, m, 15, Bk.Term.Ref{Pg.Program.name.main()}) == True{} : Bool}
  }

def in.img_fixed_parts(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +hf: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  in.ImgFixed<g, x, m>:
  +f14 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) &&
    Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})) && Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})) &&
    Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})),
    Hp.ImgOK.at(g, x, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +c15 = K.bool.and_r(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) &&
    Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})) && Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})) &&
    Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})),
    Hp.ImgOK.at(g, x, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +f13 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) &&
    Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})) && Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})),
    Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), f14)
  +c14 = K.bool.and_r(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) &&
    Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})) && Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})),
    Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), f14)
  +f12 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) &&
    Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})),
    Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})), f13)
  +c13 = K.bool.and_r(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) &&
    Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})),
    Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})), f13)
  +f11 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])),
    Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})), f12)
  +c12 = K.bool.and_r(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])),
    Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})), f12)
  +f10 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})),
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])), f11)
  +c11 = K.bool.and_r(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})),
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])), f11)
  +f9 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})),
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), f10)
  +f8 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})),
    Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), f9)
  +f7 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()),
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), f8)
  +f6 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()),
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()), f7)
  +f5 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()),
    Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()), f6)
  +f4 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()),
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()), f5)
  +c5 = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, 5), 4), Hp.ImgOK.at(g, x, m, 5, Bk.Term.Lab{Pg.Program.name.wcon()}),
    K.bool.and_r(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
      Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()),
      Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()), f5))
  +f3 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()),
    Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()), f4)
  +f2 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()),
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()), f3)
  +c3 = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, 3), 2), Hp.ImgOK.at(g, x, m, 3, Bk.Term.Lab{Pg.Program.name.con()}),
    K.bool.and_r(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()),
      Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()), f3))
  +c1 = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, 1), 0), Hp.ImgOK.at(g, x, m, 1, Bk.Term.Lab{Pg.Program.name.unit()}),
    K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()), Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()), f2))
  in.ImgFixed{c1, c3, c5, c11, c12, c13, c14, c15}

def in.img_bit_stat(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, bit: Bool,
  +h290: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +himn: N.Le(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st))),
  +h12: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st), 12, Pg.Program.bit(True{})) == True{} : Bool},
  +h13: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st), 13, Pg.Program.bit(False{})) == True{} : Bool}) ->
  in.StatCell<x, st, L, Bool.pick(U32, bit, 12, 13), Pg.Program.bit(bit)>:
  match bit:
    case True{}:
      in.stat_of_img_ctor0(x, st, L, 12, Pg.Program.name.true(), h290, himn, h12)
    case False{}:
      in.stat_of_img_ctor0(x, st, L, 13, Pg.Program.name.false(), h290, himn, h13)

# =============================================================================
# Section 7: V.cells Frame/More, List Helpers, HParts, StatCell Lifting
# =============================================================================

def in.append_nil(xs: List<&2, U32>) -> {List.append(&2, U32, xs, []) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, List.append(&2, U32, rest, []), rest, in.append_nil(rest))

def in.mem_append_l(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +h: {K.Mem(xs, c) == True{} : Bool}) -> {K.Mem(List.append(&2, U32, xs, ys), c) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Mem(ys, c) == True{} : Bool}, h)
    case Con{+x, +rest}:
      in.or_elim(U32.is_eq(x, c), K.Mem(rest, c), {K.Mem(Con{x, List.append(&2, U32, rest, ys)}, c) == True{} : Bool}, h,
        heq => K.bool.or_l(U32.is_eq(x, c), K.Mem(List.append(&2, U32, rest, ys), c), heq),
        hrm => K.bool.or_r(U32.is_eq(x, c), K.Mem(List.append(&2, U32, rest, ys), c), in.mem_append_l(rest, ys, c, hrm)))

def in.mem_append_r(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +h: {K.Mem(ys, c) == True{} : Bool}) -> {K.Mem(List.append(&2, U32, xs, ys), c) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      K.bool.or_r(U32.is_eq(x, c), K.Mem(List.append(&2, U32, rest, ys), c), in.mem_append_r(rest, ys, c, h))

def in.all_in_append(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hx: {Hp.V.all.in(xs, x, st, L) == True{} : Bool},
  +hy: {Hp.V.all.in(ys, x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L),
        K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), hx),
        in.all_in_append(rest, ys, x, st, L, K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), hx), hy))

def in.all_in_not_mem(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +o: U32,
  +ha: {Hp.V.all.in(cs, x, st, L) == True{} : Bool},
  +ho: {Hp.V.in(x, st, L, o) == False{} : Bool}) -> {K.Mem(cs, o) == False{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +hc = K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), ha)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), ha)
      +hne = K.bool.case(U32.is_eq(c, o), {U32.is_eq(c, o) == False{} : Bool},
        ht =>
          +eco = in.u32_eq_ok(c, o, ht)
          +h1 = Equal.trans(Bool, Hp.V.in(x, st, L, c), Hp.V.in(x, st, L, o), False{},
            Equal.cong(U32, Bool, z => Hp.V.in(x, st, L, z), c, o, eco), ho)
          K.bool.tf2({U32.is_eq(c, o) == False{} : Bool}, Hp.V.in(x, st, L, c), hc, h1),
        hf => hf)
      +htl = in.all_in_not_mem(rest, x, st, L, o, hr, ho)
      %Equal.sym(Bool, U32.is_eq(c, o), False{}, hne) : {Bool.or(_, K.Mem(rest, o)) == False{} : Bool}
      htl

def in.agree_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha: {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(xs, m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2),
        K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), ha),
        in.agree_app_l(rest, ys, m, m2, K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), ha)))

def in.agree_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha: {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(ys, m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      ha
    case Con{+c, +rest}:
      in.agree_app_r(rest, ys, m, m2, K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), ha))

def in.v_same_f0(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}:
  +a = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) &&
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h)
  +b = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), a)
  in.u32_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)),
    U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), b))

def in.v_same_f2(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32}:
  +a = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) &&
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h)
  +b = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), a)
  in.u32_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)),
    U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), b))

def in.v_same_f3(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}:
  +a = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) &&
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h)
  in.u32_eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) &&
    U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), a))

def in.v_same_f4(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(4n, m2, c) == Hp.Fd(4n, m, c) : U32}:
  in.u32_eq_ok(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) &&
    U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) && U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)),
    U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h))

def in.v_same_mask(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.V.mask(m2, c) == Hp.V.mask(m, c) : U32}:
  Equal.cong(U32, U32, f0 => Bool.pick(U32, U32.is_ne(U32.and(f0, Mc.F.build()), 0),
    U32.and(Hs.Tbl.mask(U32.and(f0, 63)), U32.not(U32.shrn(U32.and(f0, 57344), 13n))),
    Hs.Tbl.mask(U32.and(f0, 63))), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), in.v_same_f0(m, m2, c, h))

def in.vcells_app_eq.go(z: Bool, +b: U32, +xs1: List<&2, U32>, +xs2: List<&2, U32>, +r1: List<&2, U32>, +r2: List<&2, U32>,
  +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +ez: {U32.is_zero(b) == z : Bool},
  +ha: {Hp.Agree(Hp.V.app(b, xs1, r1), m, m2) == True{} : Bool},
  fx: @+hx: {Hp.Agree(xs1, m, m2) == True{} : Bool} -> {xs2 == xs1 : List<&2, U32>},
  fr: @+hr: {Hp.Agree(r1, m, m2) == True{} : Bool} -> {r2 == r1 : List<&2, U32>}) ->
  {Hp.V.app(b, xs2, r2) == Hp.V.app(b, xs1, r1) : List<&2, U32>}:
  match z:
    case True{}:
      +hr = Equal.trans(Bool, Hp.Agree(r1, m, m2), Hp.Agree(Hp.V.app(b, xs1, r1), m, m2), True{},
        Equal.cong(Bool, Bool, w => Hp.Agree(Bool.pick(List<&2, U32>, w, r1, List.append(&2, U32, xs1, r1)), m, m2),
          True{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), True{}, ez)), ha)
      %Equal.sym(Bool, U32.is_zero(b), True{}, ez) :
        {Bool.pick(List<&2, U32>, _, r2, List.append(&2, U32, xs2, r2)) == Bool.pick(List<&2, U32>, _, r1, List.append(&2, U32, xs1, r1)) : List<&2, U32>}
      fr(hr)
    case False{}:
      +happ = Equal.trans(Bool, Hp.Agree(List.append(&2, U32, xs1, r1), m, m2), Hp.Agree(Hp.V.app(b, xs1, r1), m, m2), True{},
        Equal.cong(Bool, Bool, w => Hp.Agree(Bool.pick(List<&2, U32>, w, r1, List.append(&2, U32, xs1, r1)), m, m2),
          False{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), False{}, ez)), ha)
      +ex = fx(in.agree_app_l(xs1, r1, m, m2, happ))
      +er = fr(in.agree_app_r(xs1, r1, m, m2, happ))
      %Equal.sym(Bool, U32.is_zero(b), False{}, ez) :
        {Bool.pick(List<&2, U32>, _, r2, List.append(&2, U32, xs2, r2)) == Bool.pick(List<&2, U32>, _, r1, List.append(&2, U32, xs1, r1)) : List<&2, U32>}
      %Equal.sym(List<&2, U32>, xs2, xs1, ex) : {List.append(&2, U32, _, r2) == List.append(&2, U32, xs1, r1) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, w => List.append(&2, U32, xs1, w), r2, r1, er)

def in.vcells_app_eq(+b: U32, +xs1: List<&2, U32>, +xs2: List<&2, U32>, +r1: List<&2, U32>, +r2: List<&2, U32>,
  +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha: {Hp.Agree(Hp.V.app(b, xs1, r1), m, m2) == True{} : Bool},
  fx: @+hx: {Hp.Agree(xs1, m, m2) == True{} : Bool} -> {xs2 == xs1 : List<&2, U32>},
  fr: @+hr: {Hp.Agree(r1, m, m2) == True{} : Bool} -> {r2 == r1 : List<&2, U32>}) ->
  {Hp.V.app(b, xs2, r2) == Hp.V.app(b, xs1, r1) : List<&2, U32>}:
  in.vcells_app_eq.go(U32.is_zero(b), b, xs1, xs2, r1, r2, m, m2, {==}, ha, fx, fr)

def in.vcells_frame(g: Nat, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {Hp.Agree(Hp.V.cells(g, m, c), m, m2) == True{} : Bool}) ->
  {Hp.V.cells(g, m2, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      {==}
    case 1n++f:
      +mk = Hp.V.mask(m, c)
      +t4 = Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])
      +t3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), t4)
      +t2 = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), t3)
      +hc = K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(t2, m, m2), ha)
      +hr = K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(t2, m, m2), ha)
      +em = in.v_same_mask(m, m2, c, hc)
      +e2 = in.v_same_f2(m, m2, c, hc)
      +e3 = in.v_same_f3(m, m2, c, hc)
      +e4 = in.v_same_f4(m, m2, c, hc)
      %Equal.sym(U32, Hp.V.mask(m2, c), mk, em) :
        {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)),
            Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} == Con{c, t2} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2) :
        {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, _),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} == Con{c, t2} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), e3) :
        {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, _),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} == Con{c, t2} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), e4) :
        {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, _), [])))} == Con{c, t2} : List<&2, U32>}
      +s4 = Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), [])
      +s3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), s4)
      +s2 = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), s3)
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z}, s2, t2,
        in.vcells_app_eq(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
          t3, s3, m, m2, hr,
          hx2 => in.vcells_frame(f, m, m2, Hp.Fd(2n, m, c), hx2),
          hr3 => in.vcells_app_eq(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)),
            t4, s4, m, m2, hr3,
            hx3 => in.vcells_frame(f, m, m2, Hp.Fd(3n, m, c), hx3),
            hr4 => in.vcells_app_eq(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)),
              [], [], m, m2, hr4,
              hx4 => in.vcells_frame(f, m, m2, Hp.Fd(4n, m, c), hx4),
              _ => {==}))))

def in.ex_elim(-A: Data, -B: A -> Type, -G: Type, q: &a:A -> B(a), k: @+a: A -> B(a) -> G) -> G:
  match q:
    case Tuple{+a, b}:
      k(a, b)

def in.vcells_kid_use(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +t: Bk.Term, -G: Type,
  +ekid: {Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Hp.V.kid(t, k) : Maybe<&2, Bk.Term>},
  p: &u:Bk.Term -> {Hp.V.kid(t, k) == Some{u} : Maybe<&2, Bk.Term>},
  cont: @+u: Bk.Term -> @+eu: {Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G:
  in.ex_elim(Bk.Term, u => {Hp.V.kid(t, k) == Some{u} : Maybe<&2, Bk.Term>}, G, p, u => eu =>
    cont(u, Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))),
      Hp.V.kid(t, k), Some{u}, ekid, eu)))

def in.vcells_kid_elim(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +t: Bk.Term, -G: Type,
  +he: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))) == False{} : Bool},
  cont: @+u: Bk.Term -> @+eu: {Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G:
  +etg = Hp.view.tag(1n+f, x, m, c, d, t, he)
  +hkt = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))),
    U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))), False{},
    Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), Hp.V.bit(k))), Hp.V.tag(t), Hp.Tg(m, c),
      Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hk)
  in.vcells_kid_use(f, x, m, c, d, k, t, G, Hp.view.kid(f, x, m, c, d, k, t, he, hk), HpV.view.kid.some(k, t, hkt), cont)

def in.vcells_more_app(+b: U32, +xs1: List<&2, U32>, +xs2: List<&2, U32>, +r1: List<&2, U32>, +r2: List<&2, U32>,
  fx: @+hnz: {U32.is_zero(b) == False{} : Bool} -> {xs1 == xs2 : List<&2, U32>},
  +er: {r1 == r2 : List<&2, U32>}) ->
  {Hp.V.app(b, xs1, r1) == Hp.V.app(b, xs2, r2) : List<&2, U32>}:
  K.bool.case(U32.is_zero(b), {Hp.V.app(b, xs1, r1) == Hp.V.app(b, xs2, r2) : List<&2, U32>},
    hz => (
      %Equal.sym(Bool, U32.is_zero(b), True{}, hz) :
        {Bool.pick(List<&2, U32>, _, r1, List.append(&2, U32, xs1, r1)) == Bool.pick(List<&2, U32>, _, r2, List.append(&2, U32, xs2, r2)) : List<&2, U32>}
      er),
    hnz => (
      +ex = fx(hnz)
      %Equal.sym(Bool, U32.is_zero(b), False{}, hnz) :
        {Bool.pick(List<&2, U32>, _, r1, List.append(&2, U32, xs1, r1)) == Bool.pick(List<&2, U32>, _, r2, List.append(&2, U32, xs2, r2)) : List<&2, U32>}
      %Equal.sym(List<&2, U32>, xs1, xs2, ex) : {List.append(&2, U32, _, r1) == List.append(&2, U32, xs2, r2) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, xs2, z), r1, r2, er)))

def in.vcells_more(g: Nat, +h: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +he: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.cells(Nat.add(g, h), m, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      in.none_ne_some(Bk.Term, {Hp.V.cells(h, m, c) == [] : List<&2, U32>}, t, he)
    case 1n++f:
      +hnb = in.not_t_inv(Hp.Fl(m, c, Mc.F.build()), in.chk_nb(x, m, c, d, t, Hp.view.chk(1n+f, x, m, c, d, t, he)))
      +emk = Equal.cong(Bool, U32, z => Bool.pick(U32, z,
        U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 57344), 13n))),
        Hs.Tbl.mask(Hp.Tg(m, c))), Hp.Fl(m, c, Mc.F.build()), False{}, hnb)
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      %Equal.sym(U32, Hp.V.mask(m, c), mk, emk) :
        {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(_, 4), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), [])))} ==
          Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
              Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))} : List<&2, U32>}
      +e4 = in.vcells_more_app(U32.and(mk, 4), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], [],
        hnz => in.vcells_kid_elim(f, x, m, c, d, 4n, t, {Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)) == Hp.V.cells(f, m, Hp.Fd(4n, m, c)) : List<&2, U32>},
          he, hnz, u => eu => in.vcells_more(f, h, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), u, eu)),
        {==})
      +e3 = in.vcells_more_app(U32.and(mk, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
        Hp.V.app(U32.and(mk, 4), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), []),
        Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []),
        hnz => in.vcells_kid_elim(f, x, m, c, d, 3n, t, {Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)) == Hp.V.cells(f, m, Hp.Fd(3n, m, c)) : List<&2, U32>},
          he, hnz, u => eu => in.vcells_more(f, h, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u, eu)),
        e4)
      +e2 = in.vcells_more_app(U32.and(mk, 1), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), [])),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])),
        hnz => in.vcells_kid_elim(f, x, m, c, d, 2n, t, {Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)) == Hp.V.cells(f, m, Hp.Fd(2n, m, c)) : List<&2, U32>},
          he, hnz, u => eu => in.vcells_more(f, h, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u, eu)),
        e3)
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), []))),
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), e2)

# Unpacked Fix and H1 (single root, no frames, no chains, free == 0)
type in.FixParts<-x: Hp.Cx, -st: Cr.Cir.State> is Data:
  in.FixParts{
    img:   {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool},
    eim:   {Hp.Cx.im(x) == Lg.St.image(st) : U32},
    efi:   {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
    imfi:  {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
    finx:  {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
    nx214: {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool},
    nregs: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
    outn:  {Lg.St.outn(st) == 0 : U32},
    noout: {Hp.V.no_out(Lg.St.out(st)) == True{} : Bool}
  }

def in.unpack_fix(+x: Hp.Cx, +st: Cr.Cir.State, +hfix: {Hp.Fix(x, st) == True{} : Bool}) -> in.FixParts<x, st>:
  +a = Hp.ImgOK(x, Lg.St.cells(st))
  +b = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +c = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +d = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +e = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +f = U32.is_le(Lg.St.next(st), 214748364)
  +g = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +h = U32.is_zero(Lg.St.outn(st))
  +i = Hp.V.no_out(Lg.St.out(st))
  +j = U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +h9 = K.bool.and_l(a && b && c && d && e && f && g && h && i, j, hfix)
  +h8 = K.bool.and_l(a && b && c && d && e && f && g && h, i, h9)
  +h7 = K.bool.and_l(a && b && c && d && e && f && g, h, h8)
  +h6 = K.bool.and_l(a && b && c && d && e && f, g, h7)
  +h5 = K.bool.and_l(a && b && c && d && e, f, h6)
  +h4 = K.bool.and_l(a && b && c && d, e, h5)
  +h3 = K.bool.and_l(a && b && c, d, h4)
  +h2 = K.bool.and_l(a && b, c, h3)
  in.FixParts{
    K.bool.and_l(a, b, h2),
    in.u32_eq_ok(Hp.Cx.im(x), Lg.St.image(st), K.bool.and_r(a, b, h2)),
    in.u32_eq_ok(Hp.Cx.fi(x), Lg.St.first(st), K.bool.and_r(a && b, c, h3)),
    K.bool.and_r(a && b && c, d, h4),
    K.bool.and_r(a && b && c && d, e, h5),
    K.bool.and_r(a && b && c && d && e, f, h6),
    K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(), K.bool.and_r(a && b && c && d && e && f, g, h7)),
    in.u32_zero_ok(Lg.St.outn(st), K.bool.and_r(a && b && c && d && e && f && g, h, h8)),
    K.bool.and_r(a && b && c && d && e && f && g && h, i, h9)
  }

def in.pack_fix(+x: Hp.Cx, +st: Cr.Cir.State,
  +himg: {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool},
  +eim: {Hp.Cx.im(x) == Lg.St.image(st) : U32},
  +efi: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +imfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +finx: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +nx214: {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool},
  +nregs: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +outn: {Lg.St.outn(st) == 0 : U32},
  +noout: {Hp.V.no_out(Lg.St.out(st)) == True{} : Bool},
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>}) ->
  {Hp.Fix(x, st) == True{} : Bool}:
  +a = Hp.ImgOK(x, Lg.St.cells(st))
  +b = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +c = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +d = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +e = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +f = U32.is_le(Lg.St.next(st), 214748364)
  +g = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +h = U32.is_zero(Lg.St.outn(st))
  +i = Hp.V.no_out(Lg.St.out(st))
  +j = U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +h2 = K.bool.and_i(a, b, himg, in.u32_eq_of(Hp.Cx.im(x), Lg.St.image(st), eim))
  +h3 = K.bool.and_i(a && b, c, h2, in.u32_eq_of(Hp.Cx.fi(x), Lg.St.first(st), efi))
  +h4 = K.bool.and_i(a && b && c, d, h3, imfi)
  +h5 = K.bool.and_i(a && b && c && d, e, h4, finx)
  +h6 = K.bool.and_i(a && b && c && d && e, f, h5, nx214)
  +h7 = K.bool.and_i(a && b && c && d && e && f, g, h6,
    Equal.cong(Nat, Bool, z => Nat.is_eq(z, Mc.Mach.regs()), Lg.St.nregs(st), Mc.Mach.regs(), nregs))
  +h8 = K.bool.and_i(a && b && c && d && e && f && g, h, h7,
    Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.outn(st), 0, outn))
  +h9 = K.bool.and_i(a && b && c && d && e && f && g && h, i, h8, noout)
  +hfr0 = Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.reg(st, Mc.R.free()), 0, in.st_reg_of(st, Mc.R.free(), 0, hfr))
  K.bool.and_i(a && b && c && d && e && f && g && h && i, j, h9,
    K.bool.or_l(U32.is_zero(Lg.St.reg(st, Mc.R.free())), Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hfr0))

def in.held_1(+st: Cr.Cir.State, +cl: U32, +tl: Bk.Term) ->
  {Hp.V.held(st, [Hp.Rt{cl, 0n, tl}], [], []) == Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl) : List<&2, U32>}:
  Equal.trans(List<&2, U32>,
    List.append(&2, U32, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl), []), []),
    List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl), []),
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl),
    in.append_nil(List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl), [])),
    in.append_nil(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl)))

type in.H1Parts<-x: Hp.Cx, -st: Cr.Cir.State, -L: List<&2, U32>, -cl: U32, -tl: Bk.Term> is Data:
  in.H1Parts{
    nodup: {Hp.V.nodup(L) == True{} : Bool},
    aown:  {Hp.V.all.own(L, x, st) == True{} : Bool},
    len:   {List.length(&2, U32, L) == Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))) : Nat},
    fix:   in.FixParts<x, st>,
    cnt:   {Hp.Cnt(Lg.St.cells(st), L, [Hp.Rt{cl, 0n, tl}]) == True{} : Bool},
    clo:   {Hp.Clo(x, st, L) == True{} : Bool},
    r_oi:  {Hp.V.own(x, st, cl) || Hp.V.img(x, Lg.St.cells(st), cl) == True{} : Bool},
    r_ic:  {Lg.St.is_cell(st, cl) == True{} : Bool},
    r_tm:  {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), cl, 0n) == Some{tl} : Maybe<&2, Bk.Term>},
    r_rc:  {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl, 0n) == True{} : Bool},
    sp0:   {Lg.St.reg(st, Mc.R.sp()) == 0 : U32},
    covg:  {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl)) == True{} : Bool},
    cova:  {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl), x, st, L) == True{} : Bool},
    stat:  {Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n) == True{} : Bool}
  }

def in.unpack_H1(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hh: {Hp.H(x, st, L, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool}) ->
  in.H1Parts<x, st, L, cl, tl>:
  +rs = {[Hp.Rt{cl, 0n, tl}] : List<&2, Hp.Rt>}
  +r1 = Hp.Room(x, st, L)
  +r2 = Hp.Cnt(Lg.St.cells(st), L, rs)
  +r3 = Hp.Clo(x, st, L)
  +r4 = Hp.Rts(rs, x, st)
  +r5 = Hp.Frs([], x, st)
  +r6 = Hp.Chs([], x, st)
  +r7 = Hp.Cov(x, st, L, rs, [], [])
  +h6 = K.bool.and_l(r1 && r2 && r3 && r4 && r5 && r6, r7, hh)
  +hcov = K.bool.and_r(r1 && r2 && r3 && r4 && r5 && r6, r7, hh)
  +h5 = K.bool.and_l(r1 && r2 && r3 && r4 && r5, r6, h6)
  +h4 = K.bool.and_l(r1 && r2 && r3 && r4, r5, h5)
  +hfrs = K.bool.and_r(r1 && r2 && r3 && r4, r5, h5)
  +h3 = K.bool.and_l(r1 && r2 && r3, r4, h4)
  +hrts = K.bool.and_r(r1 && r2 && r3, r4, h4)
  +h2 = K.bool.and_l(r1 && r2, r3, h3)
  +hclo = K.bool.and_r(r1 && r2, r3, h3)
  +hrm = K.bool.and_l(r1, r2, h2)
  +hcnt = K.bool.and_r(r1, r2, h2)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  +hvf = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(st), Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), 0), Some{[]},
    Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), z),
      Lg.St.reg(st, Mc.R.free()), 0, in.st_reg_of(st, Mc.R.free(), 0, hfr)),
    in.free_list_zero(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st)))
  +hp1 = {(%hvf : {Hp.Part.of(_, x, st, L) == True{} : Bool}; hpart) :
    {Hp.V.nodup(List.append(&2, U32, L, [])) && Hp.V.all.own(List.append(&2, U32, L, []), x, st) &&
     Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, [])), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}}
  +hp2 = {(%in.append_nil(L) :
    {Hp.V.nodup(_) && Hp.V.all.own(_, x, st) && Nat.is_eq(List.length(&2, U32, _), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}; hp1) :
    {Hp.V.nodup(L) && Hp.V.all.own(L, x, st) && Nat.is_eq(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}}
  +hp12 = K.bool.and_l(Hp.V.nodup(L) && Hp.V.all.own(L, x, st), Nat.is_eq(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp2)
  +hnod = K.bool.and_l(Hp.V.nodup(L), Hp.V.all.own(L, x, st), hp12)
  +haow = K.bool.and_r(Hp.V.nodup(L), Hp.V.all.own(L, x, st), hp12)
  +hlen = K.nat.is_eq_ok(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
    K.bool.and_r(Hp.V.nodup(L) && Hp.V.all.own(L, x, st), Nat.is_eq(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp2))
  +hr0 = K.bool.and_l((Hp.V.own(x, st, cl) || Hp.V.img(x, Lg.St.cells(st), cl)) && Lg.St.is_cell(st, cl) && Hp.V.held.at(x, st, cl, 0n, tl), True{}, hrts)
  +hr01 = K.bool.and_l((Hp.V.own(x, st, cl) || Hp.V.img(x, Lg.St.cells(st), cl)) && Lg.St.is_cell(st, cl), Hp.V.held.at(x, st, cl, 0n, tl), hr0)
  +hroi = K.bool.and_l(Hp.V.own(x, st, cl) || Hp.V.img(x, Lg.St.cells(st), cl), Lg.St.is_cell(st, cl), hr01)
  +hric = K.bool.and_r(Hp.V.own(x, st, cl) || Hp.V.img(x, Lg.St.cells(st), cl), Lg.St.is_cell(st, cl), hr01)
  +hrha = K.bool.and_r((Hp.V.own(x, st, cl) || Hp.V.img(x, Lg.St.cells(st), cl)) && Lg.St.is_cell(st, cl), Hp.V.held.at(x, st, cl, 0n, tl), hr0)
  +hrtm = in.v_is_ok(Hp.V.at(x, st, cl, 0n), tl, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, cl, 0n), tl), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl, 0n), hrha))
  +hrrc = K.bool.and_r(Hp.V.is(Hp.V.at(x, st, cl, 0n), tl), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl, 0n), hrha)
  +hsp0 = in.u32_zero_ok(Lg.St.reg(st, Mc.R.sp()), K.bool.and_l(U32.is_zero(Lg.St.reg(st, Mc.R.sp())), True{}, hfrs))
  +hc12 = K.bool.and_l(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, [], [])) && Hp.V.all.in(Hp.V.held(st, rs, [], []), x, st, L),
    Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov)
  +hstat = K.bool.and_r(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, [], [])) && Hp.V.all.in(Hp.V.held(st, rs, [], []), x, st, L),
    Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov)
  +ehd = in.held_1(st, cl, tl)
  +hcovg = {(%ehd : {Hp.Cov.go(L, Lg.St.cells(st), _) == True{} : Bool};
    K.bool.and_l(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, [], [])), Hp.V.all.in(Hp.V.held(st, rs, [], []), x, st, L), hc12)) :
    {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl)) == True{} : Bool}}
  +hcova = {(%ehd : {Hp.V.all.in(_, x, st, L) == True{} : Bool};
    K.bool.and_r(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, [], [])), Hp.V.all.in(Hp.V.held(st, rs, [], []), x, st, L), hc12)) :
    {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl), x, st, L) == True{} : Bool}}
  in.H1Parts{hnod, haow, hlen, in.unpack_fix(x, st, hfix), hcnt, hclo, hroi, hric, hrtm, hrrc, hsp0, hcovg, hcova, hstat}

def in.pack_H1(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hnod: {Hp.V.nodup(L) == True{} : Bool},
  +haow: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +hlen: {List.length(&2, U32, L) == Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))) : Nat},
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hcnt: {Hp.Cnt(Lg.St.cells(st), L, [Hp.Rt{cl, 0n, tl}]) == True{} : Bool},
  +hclo: {Hp.Clo(x, st, L) == True{} : Bool},
  +hroi: {Hp.V.own(x, st, cl) || Hp.V.img(x, Lg.St.cells(st), cl) == True{} : Bool},
  +hric: {Lg.St.is_cell(st, cl) == True{} : Bool},
  +hrtm: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), cl, 0n) == Some{tl} : Maybe<&2, Bk.Term>},
  +hrrc: {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl, 0n) == True{} : Bool},
  +hsp0: {Lg.St.reg(st, Mc.R.sp()) == 0 : U32},
  +hcovg: {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl)) == True{} : Bool},
  +hcova: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl), x, st, L) == True{} : Bool},
  +hstat: {Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n) == True{} : Bool}) ->
  {Hp.H(x, st, L, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool}:
  +rs = {[Hp.Rt{cl, 0n, tl}] : List<&2, Hp.Rt>}
  +hvf = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(st), Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), 0), Some{[]},
    Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), z),
      Lg.St.reg(st, Mc.R.free()), 0, in.st_reg_of(st, Mc.R.free(), 0, hfr)),
    in.free_list_zero(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st)))
  +hleq = Equal.trans(Bool, Nat.is_eq(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))),
    Nat.is_eq(List.length(&2, U32, L), List.length(&2, U32, L)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_eq(List.length(&2, U32, L), z),
      Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), List.length(&2, U32, L),
      Equal.sym(Nat, List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), hlen)),
    K.nat.is_eq_refl(List.length(&2, U32, L)))
  +hp0 = K.bool.and_i(Hp.V.nodup(L) && Hp.V.all.own(L, x, st),
    Nat.is_eq(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))),
    K.bool.and_i(Hp.V.nodup(L), Hp.V.all.own(L, x, st), hnod, haow), hleq)
  +hpart = {(%Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(st), Some{[]}, hvf) : {Hp.Part.of(_, x, st, L) == True{} : Bool};
    %Equal.sym(List<&2, U32>, List.append(&2, U32, L, []), L, in.append_nil(L)) :
      {Hp.V.nodup(_) && Hp.V.all.own(_, x, st) && Nat.is_eq(List.length(&2, U32, _), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool};
    hp0) : {Hp.Part(x, st, L) == True{} : Bool}}
  +hrm = K.bool.and_i(Hp.Part(x, st, L), Hp.Fix(x, st), hpart, hfix)
  +hrha = K.bool.and_i(Hp.V.is(Hp.V.at(x, st, cl, 0n), tl), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl, 0n),
    in.v_is_of(Hp.V.at(x, st, cl, 0n), tl, hrtm), hrrc)
  +hrts = K.bool.and_i((Hp.V.own(x, st, cl) || Hp.V.img(x, Lg.St.cells(st), cl)) && Lg.St.is_cell(st, cl) && Hp.V.held.at(x, st, cl, 0n, tl),
    True{}, K.bool.and_i((Hp.V.own(x, st, cl) || Hp.V.img(x, Lg.St.cells(st), cl)) && Lg.St.is_cell(st, cl),
      Hp.V.held.at(x, st, cl, 0n, tl), K.bool.and_i(Hp.V.own(x, st, cl) || Hp.V.img(x, Lg.St.cells(st), cl), Lg.St.is_cell(st, cl), hroi, hric), hrha), {==})
  +hfrs = Equal.cong(U32, Bool, z => U32.is_zero(z) && True{}, Lg.St.reg(st, Mc.R.sp()), 0, hsp0)
  +ehd = in.held_1(st, cl, tl)
  +hcg = {(%Equal.sym(List<&2, U32>, Hp.V.held(st, rs, [], []), Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl), ehd) :
    {Hp.Cov.go(L, Lg.St.cells(st), _) == True{} : Bool}; hcovg) : {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, [], [])) == True{} : Bool}}
  +hca = {(%Equal.sym(List<&2, U32>, Hp.V.held(st, rs, [], []), Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), cl), ehd) :
    {Hp.V.all.in(_, x, st, L) == True{} : Bool}; hcova) : {Hp.V.all.in(Hp.V.held(st, rs, [], []), x, st, L) == True{} : Bool}}
  +hcov = K.bool.and_i(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, [], [])) && Hp.V.all.in(Hp.V.held(st, rs, [], []), x, st, L),
    Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n),
    K.bool.and_i(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, [], [])), Hp.V.all.in(Hp.V.held(st, rs, [], []), x, st, L), hcg, hca), hstat)
  +h2 = K.bool.and_i(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), hrm, hcnt)
  +h3 = K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), h2, hclo)
  +h4 = K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), h3, hrts)
  +h5 = K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st), Hp.Frs([], x, st), h4, hfrs)
  +h6 = K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs([], x, st),
    Hp.Chs([], x, st), h5, {==})
  K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs([], x, st) && Hp.Chs([], x, st),
    Hp.Cov(x, st, L, rs, [], []), h6, hcov)

# Fresh cell and cache cell non-membership
def in.all_own_mem(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +ho: {Hp.V.all.own(cs, x, st) == True{} : Bool},
  +hm: {K.Mem(cs, c) == True{} : Bool}) -> {Hp.V.own(x, st, c) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.V.own(x, st, c) == True{} : Bool}, hm)
    case Con{+y, +rest}:
      +hy = K.bool.and_l(Hp.V.own(x, st, y), Hp.V.all.own(rest, x, st), ho)
      +hr = K.bool.and_r(Hp.V.own(x, st, y), Hp.V.all.own(rest, x, st), ho)
      in.or_elim(U32.is_eq(y, c), K.Mem(rest, c), {Hp.V.own(x, st, c) == True{} : Bool}, hm,
        heq => Equal.trans(Bool, Hp.V.own(x, st, c), Hp.V.own(x, st, y), True{},
          Equal.cong(U32, Bool, z => Hp.V.own(x, st, z), c, y, Equal.sym(U32, y, c, in.u32_eq_ok(y, c, heq))), hy),
        hrm => in.all_own_mem(rest, x, st, c, hr, hrm))

def in.not_mem_fresh(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +haow: {Hp.V.all.own(L, x, st) == True{} : Bool}) -> {K.Mem(L, Lg.St.next(st)) == False{} : Bool}:
  +nx = Lg.St.next(st)
  K.bool.case(K.Mem(L, nx), {K.Mem(L, nx) == False{} : Bool},
    hm =>
      +ho = in.all_own_mem(L, x, st, nx, haow, hm)
      +hlt = in.u32_lt_nat(nx, nx, K.bool.and_r(U32.is_le(Hp.Cx.fi(x), nx), U32.is_lt(nx, nx), ho))
      Empty.absurd({K.Mem(L, nx) == False{} : Bool}, N.not_succ_le(U32.to_nat(nx), hlt)),
    hf => hf)

def in.vin_fresh_false(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +haow: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfinx: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool}) ->
  {Hp.V.in(x, st, L, Lg.St.next(st)) == False{} : Bool}:
  +nx = Lg.St.next(st)
  +hnm = in.not_mem_fresh(x, st, L, haow)
  +himlt = N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(nx),
    in.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), himfi), in.u32_le_nat(Hp.Cx.fi(x), nx, hfinx))
  +hle = HpC.cnt.u32.le_false_of_lt(nx, Hp.Cx.im(x), himlt)
  %Equal.sym(Bool, K.Mem(L, nx), False{}, hnm) : {Bool.or(_, Hp.V.img(x, Lg.St.cells(st), nx)) == False{} : Bool}
  %Equal.sym(Bool, U32.is_le(nx, Hp.Cx.im(x)), False{}, hle) :
    {Bool.and(Bool.and(Bool.not(U32.is_zero(nx)), _), Hp.Fl(Lg.St.cells(st), nx, Mc.F.static())) == False{} : Bool}
  K.bool.case(Bool.not(U32.is_zero(nx)),
    {Bool.and(Bool.and(Bool.not(U32.is_zero(nx)), False{}), Hp.Fl(Lg.St.cells(st), nx, Mc.F.static())) == False{} : Bool},
    ht => (%Equal.sym(Bool, Bool.not(U32.is_zero(nx)), True{}, ht) : {Bool.and(Bool.and(_, False{}), Hp.Fl(Lg.St.cells(st), nx, Mc.F.static())) == False{} : Bool}; {==}),
    hf => (%Equal.sym(Bool, Bool.not(U32.is_zero(nx)), False{}, hf) : {Bool.and(Bool.and(_, False{}), Hp.Fl(Lg.St.cells(st), nx, Mc.F.static())) == False{} : Bool}; {==}))

def in.not_mem_lt_first(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +s: U32,
  +haow: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +hlt: N.Le(1n+U32.to_nat(s), U32.to_nat(Hp.Cx.fi(x)))) -> {K.Mem(L, s) == False{} : Bool}:
  K.bool.case(K.Mem(L, s), {K.Mem(L, s) == False{} : Bool},
    hm =>
      +ho = in.all_own_mem(L, x, st, s, haow, hm)
      +hge = in.u32_le_nat(Hp.Cx.fi(x), s, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), s), U32.is_lt(s, Lg.St.next(st)), ho))
      Empty.absurd({K.Mem(L, s) == False{} : Bool}, N.not_succ_le(U32.to_nat(s), N.le_trans(1n+U32.to_nat(s), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(s), hlt, hge))),
    hf => hf)

def in.vin_cache_false(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +s: U32,
  +haow: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +h290: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hs272: N.Le(1n+U32.to_nat(s), 272n),
  +hf0: {Hp.Fd(0n, Lg.St.cells(st), s) == 0 : U32}) ->
  {Hp.V.in(x, st, L, s) == False{} : Bool}:
  +hsfi = N.le_trans(1n+U32.to_nat(s), 272n, U32.to_nat(Hp.Cx.fi(x)), hs272,
    N.le_trans(272n, 290n, U32.to_nat(Hp.Cx.fi(x)), Unit{},
      N.le_trans(290n, U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), in.u32_le_nat(290, Hp.Cx.im(x), h290),
        N.weaken(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), in.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), himfi)))))
  +hnm = in.not_mem_lt_first(x, st, L, s, haow, hsfi)
  +hfl = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, Lg.St.cells(st), s), 0, hf0)
  %Equal.sym(Bool, K.Mem(L, s), False{}, hnm) : {Bool.or(_, Hp.V.img(x, Lg.St.cells(st), s)) == False{} : Bool}
  %Equal.sym(Bool, Hp.Fl(Lg.St.cells(st), s, Mc.F.static()), False{}, hfl) :
    {Bool.and(Bool.and(Bool.not(U32.is_zero(s)), U32.is_le(s, Hp.Cx.im(x))), _) == False{} : Bool}
  K.bool.case(Bool.not(U32.is_zero(s)) && U32.is_le(s, Hp.Cx.im(x)),
    {Bool.and(Bool.not(U32.is_zero(s)) && U32.is_le(s, Hp.Cx.im(x)), False{}) == False{} : Bool},
    ht => (%Equal.sym(Bool, Bool.not(U32.is_zero(s)) && U32.is_le(s, Hp.Cx.im(x)), True{}, ht) : {Bool.and(_, False{}) == False{} : Bool}; {==}),
    hf => (%Equal.sym(Bool, Bool.not(U32.is_zero(s)) && U32.is_le(s, Hp.Cx.im(x)), False{}, hf) : {Bool.and(_, False{}) == False{} : Bool}; {==}))

# V.in monotonicity under bump and store2
def in.bump_cells_eq(st: Cr.Cir.State, +r: Nat, +p: U32, +v: Cr.Cir.Cell) ->
  {Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, p), Lg.St.next(st), v)) == Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, cells, +next, _, _, _, _, _, _, _}:
      in.cells_set_same(cells, next, Cr.Cir.Cell.zero(), v)

def in.bump_next_eq(st: Cr.Cir.State, +r: Nat, +p: U32, +v: Cr.Cir.Cell) ->
  {Lg.St.next(R.Alloc.put(Lg.St.alloc(st, r, p), Lg.St.next(st), v)) == U32.inc(Lg.St.next(st)) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.vin_bump_mono(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +pg: U32, +v: Cr.Cir.Cell, +c: U32,
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfinx: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +h: {Hp.V.in(x, st, L, c) == True{} : Bool}) ->
  {Hp.V.in(x, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v), Con{Lg.St.next(st), L}, c) == True{} : Bool}:
  +nx = Lg.St.next(st)
  +s2 = R.Alloc.put(Lg.St.alloc(st, r, pg), nx, v)
  +ec = in.bump_cells_eq(st, r, pg, v)
  in.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {Hp.V.in(x, s2, Con{nx, L}, c) == True{} : Bool}, h,
    hm => K.bool.or_l(K.Mem(Con{nx, L}, c), Hp.V.img(x, Lg.St.cells(s2), c), K.bool.or_r(U32.is_eq(nx, c), K.Mem(L, c), hm)),
    himg =>
      +hcim = in.u32_le_nat(c, Hp.Cx.im(x), K.bool.and_r(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)),
        K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), himg)))
      +hclt = N.le_trans(1n+U32.to_nat(c), 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(nx), hcim,
        N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(nx),
          in.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), himfi), in.u32_le_nat(Hp.Cx.fi(x), nx, hfinx)))
      +efd = Equal.trans(U32, Hp.Fd(0n, Lg.St.cells(s2), c), Hp.Fd(0n, Cr.Cir.Cells.set(Lg.St.cells(st), nx, v), c), Hp.Fd(0n, Lg.St.cells(st), c),
        Equal.cong(Cr.Cir.Cells, U32, m => Hp.Fd(0n, m, c), Lg.St.cells(s2), Cr.Cir.Cells.set(Lg.St.cells(st), nx, v), ec),
        in.fd_set_ne(0n, Lg.St.cells(st), nx, v, c, in.u32_ne_of_gt(nx, c, hclt)))
      +himg2 = Equal.trans(Bool, Hp.V.img(x, Lg.St.cells(s2), c), Hp.V.img(x, Lg.St.cells(st), c), True{},
        Equal.cong(U32, Bool, z => Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) && U32.is_ne(U32.and(z, Mc.F.static()), 0),
          Hp.Fd(0n, Lg.St.cells(s2), c), Hp.Fd(0n, Lg.St.cells(st), c), efd), himg)
      K.bool.or_r(K.Mem(Con{nx, L}, c), Hp.V.img(x, Lg.St.cells(s2), c), himg2))

def in.vin_store2_eq(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +s: U32, +v: U32, +c: U32) ->
  {Hp.V.in(x, Lg.St.store(st, 2n, s, v), L, c) == Hp.V.in(x, st, L, c) : Bool}:
  +efd = Equal.trans(U32, Hp.Fd(0n, Lg.St.cells(Lg.St.store(st, 2n, s, v)), c),
    Hp.Fd(0n, Cr.Cir.Cells.set(Lg.St.cells(st), s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(Lg.St.cells(st), s), v)), c),
    Hp.Fd(0n, Lg.St.cells(st), c),
    Equal.cong(Cr.Cir.Cells, U32, m => Hp.Fd(0n, m, c), Lg.St.cells(Lg.St.store(st, 2n, s, v)),
      Cr.Cir.Cells.set(Lg.St.cells(st), s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(Lg.St.cells(st), s), v)),
      Lg.cells.store(st, 2n, s, v)),
    in.fd0_store2(Lg.St.cells(st), s, v, c))
  Equal.cong(U32, Bool, z => K.Mem(L, c) || (Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) && U32.is_ne(U32.and(z, Mc.F.static()), 0)),
    Hp.Fd(0n, Lg.St.cells(Lg.St.store(st, 2n, s, v)), c), Hp.Fd(0n, Lg.St.cells(st), c), efd)

def in.all_in_bump(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +pg: U32, +v: Cr.Cir.Cell,
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfinx: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +ha: {Hp.V.all.in(cs, x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(cs, x, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v), Con{Lg.St.next(st), L}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +s2 = R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v)
      K.bool.and_i(Hp.V.in(x, s2, Con{Lg.St.next(st), L}, c), Hp.V.all.in(rest, x, s2, Con{Lg.St.next(st), L}),
        in.vin_bump_mono(x, st, L, r, pg, v, c, himfi, hfinx, K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), ha)),
        in.all_in_bump(rest, x, st, L, r, pg, v, himfi, hfinx, K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), ha)))

def in.all_in_store2(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +s: U32, +v: U32,
  +ha: {Hp.V.all.in(cs, x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(cs, x, Lg.St.store(st, 2n, s, v), L) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +s2 = Lg.St.store(st, 2n, s, v)
      K.bool.and_i(Hp.V.in(x, s2, L, c), Hp.V.all.in(rest, x, s2, L),
        Equal.trans(Bool, Hp.V.in(x, s2, L, c), Hp.V.in(x, st, L, c), True{}, in.vin_store2_eq(x, st, L, s, v, c),
          K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), ha)),
        in.all_in_store2(rest, x, st, L, s, v, K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), ha)))

# StatCell lifting lemmas and Bool form
def in.StatCell.ok(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term) -> Bool:
  Hp.V.in(x, st, L, c) && Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) && U32.is_zero(Hp.Fv(Lg.St.cells(st), c)) &&
    Hp.V.is(Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n), t) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)

def in.statcell_to_ok(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term,
  sc: in.StatCell<x, st, L, c, t>) -> {in.StatCell.ok(x, st, L, c, t) == True{} : Bool}:
  match sc:
    case in.StatCell{+hvin, +hstc, +hfv, +htm, +hrc, +hall}:
      +a = Hp.V.in(x, st, L, c)
      +b = Hp.Fl(Lg.St.cells(st), c, Mc.F.static())
      +f = U32.is_zero(Hp.Fv(Lg.St.cells(st), c))
      +d = Hp.V.is(Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n), t)
      +e = Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n)
      +g = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
      +h2 = K.bool.and_i(a, b, hvin, hstc)
      +h3 = K.bool.and_i(a && b, f, h2, Equal.cong(U32, Bool, z => U32.is_zero(z), Hp.Fv(Lg.St.cells(st), c), 0, hfv))
      +h4 = K.bool.and_i(a && b && f, d, h3, in.v_is_of(Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n), t, htm))
      +h5 = K.bool.and_i(a && b && f && d, e, h4, hrc)
      K.bool.and_i(a && b && f && d && e, g, h5, hall)

def in.statcell_of_ok(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term,
  +h: {in.StatCell.ok(x, st, L, c, t) == True{} : Bool}) -> in.StatCell<x, st, L, c, t>:
  +a = Hp.V.in(x, st, L, c)
  +b = Hp.Fl(Lg.St.cells(st), c, Mc.F.static())
  +f = U32.is_zero(Hp.Fv(Lg.St.cells(st), c))
  +d = Hp.V.is(Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n), t)
  +e = Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n)
  +g = Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L)
  +h5 = K.bool.and_l(a && b && f && d && e, g, h)
  +h4 = K.bool.and_l(a && b && f && d, e, h5)
  +h3 = K.bool.and_l(a && b && f, d, h4)
  +h2 = K.bool.and_l(a && b, f, h3)
  in.StatCell{
    K.bool.and_l(a, b, h2),
    K.bool.and_r(a, b, h2),
    in.u32_zero_ok(Hp.Fv(Lg.St.cells(st), c), K.bool.and_r(a && b, f, h3)),
    in.v_is_ok(Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n), t, K.bool.and_r(a && b && f, d, h4)),
    K.bool.and_r(a && b && f && d, e, h5),
    K.bool.and_r(a && b && f && d && e, g, h)
  }

def in.all_in_set_reg(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: U32) ->
  {Hp.V.all.in(cs, x, Lg.St.set(st, r, v), L) == Hp.V.all.in(cs, x, st, L) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +ehd = Equal.cong(Cr.Cir.Cells, Bool, m => K.Mem(L, c) || Hp.V.img(x, m, c),
        Lg.St.cells(Lg.St.set(st, r, v)), Lg.St.cells(st), Lg.cells.set(st, r, v))
      %Equal.sym(Bool, Hp.V.in(x, Lg.St.set(st, r, v), L, c), Hp.V.in(x, st, L, c), ehd) :
        {Bool.and(_, Hp.V.all.in(rest, x, Lg.St.set(st, r, v), L)) == Bool.and(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L)) : Bool}
      Equal.cong(Bool, Bool, z => Hp.V.in(x, st, L, c) && z,
        Hp.V.all.in(rest, x, Lg.St.set(st, r, v), L), Hp.V.all.in(rest, x, st, L),
        in.all_in_set_reg(rest, x, st, L, r, v))

def in.statcell_set_reg(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term, +r: Nat, +v: U32,
  sc: in.StatCell<x, st, L, c, t>) -> in.StatCell<x, Lg.St.set(st, r, v), L, c, t>:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +lim, +inp, +out, +outn}:
      match sc:
        case in.StatCell{hvin, hstc, hfv, htm, hrc, hall}:
          +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, lim, inp, out, outn} : Cr.Cir.State}
          +hall2 = Equal.trans(Bool, Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, c), x, Lg.St.set(s0, r, v), L),
            Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, c), x, s0, L), True{},
            in.all_in_set_reg(Hp.V.cells(U32.to_nat(next), cells, c), x, s0, L, r, v), hall)
          in.StatCell{hvin, hstc, hfv, htm, hrc, hall2}

def in.statcell_bump(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term,
  +r: Nat, +pg: U32, +v: Cr.Cir.Cell,
  +haow: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfinx: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool},
  sc: in.StatCell<x, st, L, c, t>) ->
  in.StatCell<x, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v), Con{Lg.St.next(st), L}, c, t>:
  match sc:
    case in.StatCell{+hvin, +hstc, +hfv, +htm, +hrc, +hall}:
      +nx = Lg.St.next(st)
      +m = Lg.St.cells(st)
      +g = U32.to_nat(nx)
      +s2 = R.Alloc.put(Lg.St.alloc(st, r, pg), nx, v)
      +m2 = Lg.St.cells(s2)
      +ec = in.bump_cells_eq(st, r, pg, v)
      +en = in.bump_next_eq(st, r, pg, v)
      +einc = in.u32_inc_nat(nx, 214748364, in.u32_lt_nat(nx, 214748364, hlt))
      +eg2 = Equal.trans(Nat, U32.to_nat(Lg.St.next(s2)), U32.to_nat(U32.inc(nx)), 1n+g,
        Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(s2), U32.inc(nx), en), einc)
      +eg2r = Equal.trans(Nat, U32.to_nat(Lg.St.next(s2)), 1n+g, Nat.add(g, 1n), eg2,
        Equal.sym(Nat, Nat.add(g, 1n), 1n+g, in.nat_add_comm(g, 1n)))
      +hvf = in.vin_fresh_false(x, st, L, haow, himfi, hfinx)
      +hne = K.bool.case(U32.is_eq(nx, c), {U32.is_eq(nx, c) == False{} : Bool},
        ht =>
          +h1 = Equal.trans(Bool, Hp.V.in(x, st, L, nx), Hp.V.in(x, st, L, c), True{},
            Equal.cong(U32, Bool, z => Hp.V.in(x, st, L, z), nx, c, in.u32_eq_ok(nx, c, ht)), hvin)
          K.bool.tf2({U32.is_eq(nx, c) == False{} : Bool}, Hp.V.in(x, st, L, nx), h1, hvf),
        hf => hf)
      +efd0 = Equal.trans(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, Cr.Cir.Cells.set(m, nx, v), c), Hp.Fd(0n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(0n, z, c), m2, Cr.Cir.Cells.set(m, nx, v), ec),
        in.fd_set_ne(0n, m, nx, v, c, hne))
      +hstc2 = Equal.trans(Bool, Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), True{},
        Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), efd0), hstc)
      +hfv2 = Equal.trans(U32, Hp.Fv(m2, c), Hp.Fv(m, c), 0,
        Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), efd0), hfv)
      +hnmc = in.all_in_not_mem(Hp.V.cells(g, m, c), x, st, L, nx, hall, hvf)
      +hag = Equal.trans(Bool, Hp.Agree(Hp.V.cells(g, m, c), m, m2),
        Hp.Agree(Hp.V.cells(g, m, c), m, Cr.Cir.Cells.set(m, nx, v)), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Hp.V.cells(g, m, c), m, z), m2, Cr.Cir.Cells.set(m, nx, v), ec),
        Hp.agree.put(Hp.V.cells(g, m, c), m, nx, v, hnmc))
      +htm0 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m2, c, 0n), Hp.V.tm(g, x, m, c, 0n), Some{t},
        Hp.view.frame(g, x, m, m2, c, 0n, hag), htm)
      +htm2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(Lg.St.next(s2)), x, m2, c, 0n),
        Hp.V.tm(Nat.add(g, 1n), x, m2, c, 0n), Some{t},
        Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m2, c, 0n), U32.to_nat(Lg.St.next(s2)), Nat.add(g, 1n), eg2r),
        Hp.view.more(g, 1n, x, m2, c, 0n, t, htm0))
      +hrc0 = Equal.trans(Bool, Hp.V.rc(g, m2, c, 0n), Hp.V.rc(g, m, c, 0n), True{},
        Hp.view.rc_frame(g, m, m2, c, 0n, hag), hrc)
      +hrc2 = Equal.trans(Bool, Hp.V.rc(U32.to_nat(Lg.St.next(s2)), m2, c, 0n), Hp.V.rc(Nat.add(g, 1n), m2, c, 0n), True{},
        Equal.cong(Nat, Bool, z => Hp.V.rc(z, m2, c, 0n), U32.to_nat(Lg.St.next(s2)), Nat.add(g, 1n), eg2r),
        Hp.view.rc_more(g, 1n, m2, c, 0n, hrc0))
      +ecs = Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(s2)), m2, c),
        Hp.V.cells(Nat.add(g, 1n), m2, c), Hp.V.cells(g, m, c),
        Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, m2, c), U32.to_nat(Lg.St.next(s2)), Nat.add(g, 1n), eg2r),
        Equal.trans(List<&2, U32>, Hp.V.cells(Nat.add(g, 1n), m2, c), Hp.V.cells(g, m2, c), Hp.V.cells(g, m, c),
          in.vcells_more(g, 1n, x, m2, c, 0n, t, htm0), in.vcells_frame(g, m, m2, c, hag)))
      +hall2 = Equal.trans(Bool, Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s2)), m2, c), x, s2, Con{nx, L}),
        Hp.V.all.in(Hp.V.cells(g, m, c), x, s2, Con{nx, L}), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s2, Con{nx, L}),
          Hp.V.cells(U32.to_nat(Lg.St.next(s2)), m2, c), Hp.V.cells(g, m, c), ecs),
        in.all_in_bump(Hp.V.cells(g, m, c), x, st, L, r, pg, v, himfi, hfinx, hall))
      in.StatCell{in.vin_bump_mono(x, st, L, r, pg, v, c, himfi, hfinx, hvin), hstc2, hfv2, htm2, hrc2, hall2}

def in.statcell_store2(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term, +s: U32, +v: U32,
  +haow: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +h290: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hs272: N.Le(1n+U32.to_nat(s), 272n),
  +hf0: {Hp.Fd(0n, Lg.St.cells(st), s) == 0 : U32},
  sc: in.StatCell<x, st, L, c, t>) ->
  in.StatCell<x, Lg.St.store(st, 2n, s, v), L, c, t>:
  match sc:
    case in.StatCell{+hvin, +hstc, +hfv, +htm, +hrc, +hall}:
      +m = Lg.St.cells(st)
      +g = U32.to_nat(Lg.St.next(st))
      +s2 = Lg.St.store(st, 2n, s, v)
      +m2 = Lg.St.cells(s2)
      +ec = Lg.cells.store(st, 2n, s, v)
      +en = Lg.next.store(st, 2n, s, v)
      +eg = Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(s2), Lg.St.next(st), en)
      +hvin2 = Equal.trans(Bool, Hp.V.in(x, s2, L, c), Hp.V.in(x, st, L, c), True{},
        in.vin_store2_eq(x, st, L, s, v, c), hvin)
      +efd0 = Equal.trans(U32, Hp.Fd(0n, m2, c),
        Hp.Fd(0n, Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v)), c), Hp.Fd(0n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(0n, z, c), m2, Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v)), ec),
        in.fd0_store2(m, s, v, c))
      +hstc2 = Equal.trans(Bool, Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), True{},
        Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), efd0), hstc)
      +hfv2 = Equal.trans(U32, Hp.Fv(m2, c), Hp.Fv(m, c), 0,
        Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), efd0), hfv)
      +hnm = in.all_in_not_mem(Hp.V.cells(g, m, c), x, st, L, s, hall, in.vin_cache_false(x, st, L, s, haow, h290, himfi, hs272, hf0))
      +hag = Equal.trans(Bool, Hp.Agree(Hp.V.cells(g, m, c), m, m2),
        Hp.Agree(Hp.V.cells(g, m, c), m, Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v))), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Hp.V.cells(g, m, c), m, z), m2,
          Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v)), ec),
        Hp.agree.store(Hp.V.cells(g, m, c), m, s, 2n, v, hnm))
      +htm2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(Lg.St.next(s2)), x, m2, c, 0n),
        Hp.V.tm(g, x, m2, c, 0n), Some{t},
        Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m2, c, 0n), U32.to_nat(Lg.St.next(s2)), g, eg),
        Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m2, c, 0n), Hp.V.tm(g, x, m, c, 0n), Some{t},
          Hp.view.frame(g, x, m, m2, c, 0n, hag), htm))
      +hrc2 = Equal.trans(Bool, Hp.V.rc(U32.to_nat(Lg.St.next(s2)), m2, c, 0n), Hp.V.rc(g, m2, c, 0n), True{},
        Equal.cong(Nat, Bool, z => Hp.V.rc(z, m2, c, 0n), U32.to_nat(Lg.St.next(s2)), g, eg),
        Equal.trans(Bool, Hp.V.rc(g, m2, c, 0n), Hp.V.rc(g, m, c, 0n), True{},
          Hp.view.rc_frame(g, m, m2, c, 0n, hag), hrc))
      +ecs = Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(s2)), m2, c),
        Hp.V.cells(g, m2, c), Hp.V.cells(g, m, c),
        Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, m2, c), U32.to_nat(Lg.St.next(s2)), g, eg),
        in.vcells_frame(g, m, m2, c, hag))
      +hall2 = Equal.trans(Bool, Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s2)), m2, c), x, s2, L),
        Hp.V.all.in(Hp.V.cells(g, m, c), x, s2, L), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s2, L),
          Hp.V.cells(U32.to_nat(Lg.St.next(s2)), m2, c), Hp.V.cells(g, m, c), ecs),
        in.all_in_store2(Hp.V.cells(g, m, c), x, st, L, s, v, hall))
      in.StatCell{hvin2, hstc2, hfv2, htm2, hrc2, hall2}

# =============================================================================
# Section 8: Cloneable CacheZero0 and CacheOK Predicates
# =============================================================================

def in.pair_fst(-A: Type, -B: Type, p: A & B) -> A:
  match p:
    case Tuple{a, _}:
      a

def in.pair_snd(-A: Type, -B: Type, p: A & B) -> B:
  match p:
    case Tuple{_, b}:
      b

def in.cache_slot_lo(+bv: Word(8n)) -> N.Le(16n, U32.to_nat(U32.add(16, Sd.Byte.to_u32(bv)))):
  in.pair_fst(N.Le(16n, U32.to_nat(U32.add(16, Sd.Byte.to_u32(bv)))),
    N.Le(1n+U32.to_nat(U32.add(16, Sd.Byte.to_u32(bv))), 272n), in.cache_slot_bounds(bv))

def in.cache_slot_hi(+bv: Word(8n)) -> N.Le(1n+U32.to_nat(U32.add(16, Sd.Byte.to_u32(bv))), 272n):
  in.pair_snd(N.Le(16n, U32.to_nat(U32.add(16, Sd.Byte.to_u32(bv)))),
    N.Le(1n+U32.to_nat(U32.add(16, Sd.Byte.to_u32(bv))), 272n), in.cache_slot_bounds(bv))

def in.nat_pred(z: Nat) -> Nat:
  match z:
    case 0n:
      0n
    case 1n+p:
      p

def in.nat_pred_eq(+a: Nat, +b: Nat, e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, z => in.nat_pred(z), 1n+a, 1n+b, e)

def in.add_l_inj(+k: Nat, +a: Nat, +b: Nat, e: {Nat.add(k, a) == Nat.add(k, b) : Nat}) -> {a == b : Nat}:
  match k:
    case 0n:
      e
    case 1n+p:
      in.add_l_inj(p, a, b, in.nat_pred_eq(Nat.add(p, a), Nat.add(p, b), e))

def in.word_low_pad(+n: Nat, +m: Nat, w: Word(n)) -> {Sd.Word.low(n, m, Sd.Word.pad(n, m, w)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{b, t}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{b, z}, Sd.Word.low(p, m, Sd.Word.pad(p, m, t)), t, in.word_low_pad(p, m, t))

def in.byte_from_to(bv: Word(8n)) -> {Sd.Byte.from_u32(Sd.Byte.to_u32(bv)) == bv : Word(8n)}:
  in.word_low_pad(8n, 24n, bv)

def in.idx_slot_nat.go(+idx: U32, +T: Nat, +eT: {N.D(32n, PH.H.bn(True{})) == T : Nat}, +h272: N.Le(272n, T),
  +hidx: N.Le(1n+U32.to_nat(idx), 256n)) ->
  {U32.to_nat(U32.add(16, idx)) == 16n+U32.to_nat(idx) : Nat}:
  +h = N.le_trans(1n+(16n+U32.to_nat(idx)), 272n, T,
    N.le_rw_l(16n+(1n+U32.to_nat(idx)), 1n+(16n+U32.to_nat(idx)), 272n,
      N.add_succ_r(16n, U32.to_nat(idx)),
      N.add_mono(16n, 16n, 1n+U32.to_nat(idx), 256n, N.le_refl(16n), hidx)), h272)
  in.u32_add_nat(16, idx, T, eT, h)

def in.idx_slot_nat(+idx: U32, +hidx: N.Le(1n+U32.to_nat(idx), 256n)) ->
  {U32.to_nat(U32.add(16, idx)) == 16n+U32.to_nat(idx) : Nat}:
  in.idx_slot_nat.go(idx, N.D(32n, 1n), Equal.cong(Nat, Nat, z => N.D(32n, z), PH.H.bn(True{}), 1n, {==}),
    in.d_le_exp(9n, 32n, 1n, Unit{}), hidx)

def in.idx_slot_hi(+idx: U32, +hidx: N.Le(1n+U32.to_nat(idx), 256n)) ->
  N.Le(1n+U32.to_nat(U32.add(16, idx)), 272n):
  +e = in.idx_slot_nat(idx, hidx)
  N.le_rw_l(1n+(16n+U32.to_nat(idx)), 1n+U32.to_nat(U32.add(16, idx)), 272n,
    Equal.cong(Nat, Nat, z => 1n+z, 16n+U32.to_nat(idx), U32.to_nat(U32.add(16, idx)),
      Equal.sym(Nat, U32.to_nat(U32.add(16, idx)), 16n+U32.to_nat(idx), e)),
    N.le_rw_l(16n+(1n+U32.to_nat(idx)), 1n+(16n+U32.to_nat(idx)), 272n,
      N.add_succ_r(16n, U32.to_nat(idx)),
      N.add_mono(16n, 16n, 1n+U32.to_nat(idx), 256n, N.le_refl(16n), hidx)))

def in.idx_slot_lo(+idx: U32, +hidx: N.Le(1n+U32.to_nat(idx), 256n)) ->
  N.Le(16n, U32.to_nat(U32.add(16, idx))):
  +e = in.idx_slot_nat(idx, hidx)
  N.le_rw_r(16n, 16n+U32.to_nat(idx), U32.to_nat(U32.add(16, idx)),
    Equal.sym(Nat, U32.to_nat(U32.add(16, idx)), 16n+U32.to_nat(idx), e),
    N.le_add_r(16n, U32.to_nat(idx)))

# Bool-valued CacheZero0 (field 0 of cells 16..271 is 0)
def in.CacheZero0.go(n: Nat, +m: Cr.Cir.Cells, +c: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      U32.is_zero(Hp.Fd(0n, m, c)) && in.CacheZero0.go(p, m, U32.inc(c))

def in.CacheZero0(+m: Cr.Cir.Cells) -> Bool:
  in.CacheZero0.go(256n, m, 16)

def in.cz0_start_go(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +n: Nat, +c: U32, +hlo: N.Le(16n, U32.to_nat(c)), +hhi: N.Le(Nat.add(U32.to_nat(c), n), 272n)) ->
  {in.CacheZero0.go(n, Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{}), c) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+q:
      +m = Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})
      +hhi1 = N.le_rw_l(Nat.add(U32.to_nat(c), 1n+q), 1n+Nat.add(U32.to_nat(c), q), 272n, N.add_succ_r(U32.to_nat(c), q), hhi)
      +hc272 = N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), q), 272n, N.le_add_r(U32.to_nat(c), q), hhi1)
      +einc = in.u32_inc_nat(c, 272, hc272)
      +ec = in.load_blank(p, ds, rd, small, c, hlo, hc272)
      +hz = Equal.cong(Cr.Cir.Cell, Bool, cl => U32.is_zero(Cr.Cir.Cell.get(0n, cl)), Cr.Cir.Cells.get(m, c), Cr.Cir.Cell.zero(), ec)
      +hlo2 = N.le_rw_r(16n, 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)), Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc),
        N.le_succ(16n, U32.to_nat(c), hlo))
      +hhi2 = N.le_rw_l(1n+Nat.add(U32.to_nat(c), q), Nat.add(U32.to_nat(U32.inc(c)), q), 272n,
        Equal.cong(Nat, Nat, z => Nat.add(z, q), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
          Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc)), hhi1)
      K.bool.and_i(U32.is_zero(Hp.Fd(0n, m, c)), in.CacheZero0.go(q, m, U32.inc(c)), hz,
        in.cz0_start_go(p, ds, rd, small, q, U32.inc(c), hlo2, hhi2))

def in.cz0_start(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool}) ->
  {in.CacheZero0(Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{})) == True{} : Bool}:
  in.cz0_start_go(p, ds, rd, small, 256n, 16, Unit{}, Unit{})

def in.cz0_get_go(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +s: U32,
  +hlo: N.Le(U32.to_nat(c), U32.to_nat(s)),
  +hhi: N.Le(1n+U32.to_nat(s), Nat.add(U32.to_nat(c), n)),
  +hb: N.Le(Nat.add(U32.to_nat(c), n), 272n),
  +hz0: {in.CacheZero0.go(n, m, c) == True{} : Bool}) -> {Hp.Fd(0n, m, s) == 0 : U32}:
  match n:
    case 0n:
      +hbad = N.le_rw_r(1n+U32.to_nat(s), Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), N.add_zero(U32.to_nat(c)), hhi)
      Empty.absurd({Hp.Fd(0n, m, s) == 0 : U32}, N.not_succ_le(U32.to_nat(s), N.le_trans(1n+U32.to_nat(s), U32.to_nat(c), U32.to_nat(s), hbad, hlo)))
    case 1n+q:
      +hd = K.bool.and_l(U32.is_zero(Hp.Fd(0n, m, c)), in.CacheZero0.go(q, m, U32.inc(c)), hz0)
      +tl = K.bool.and_r(U32.is_zero(Hp.Fd(0n, m, c)), in.CacheZero0.go(q, m, U32.inc(c)), hz0)
      K.bool.case(U32.is_eq(c, s), {Hp.Fd(0n, m, s) == 0 : U32},
        heq =>
          +ecs = in.u32_eq_ok(c, s, heq)
          Equal.trans(U32, Hp.Fd(0n, m, s), Hp.Fd(0n, m, c), 0,
            Equal.cong(U32, U32, z => Hp.Fd(0n, m, z), s, c, Equal.sym(U32, c, s, ecs)),
            in.u32_zero_ok(Hp.Fd(0n, m, c), hd)),
        hne =>
          +hb1 = N.le_rw_l(Nat.add(U32.to_nat(c), 1n+q), 1n+Nat.add(U32.to_nat(c), q), 272n, N.add_succ_r(U32.to_nat(c), q), hb)
          +einc = in.u32_inc_nat(c, 272, N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), q), 272n, N.le_add_r(U32.to_nat(c), q), hb1))
          +hgt = in.u32_lt_of_le_ne(c, s, hlo, hne)
          +hlo2 = N.le_rw_l(1n+U32.to_nat(c), U32.to_nat(U32.inc(c)), U32.to_nat(s),
            Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc), hgt)
          +hhi2 = N.le_rw_r(1n+U32.to_nat(s), 1n+Nat.add(U32.to_nat(c), q), Nat.add(U32.to_nat(U32.inc(c)), q),
            Equal.cong(Nat, Nat, z => Nat.add(z, q), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
              Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc)),
            N.le_rw_r(1n+U32.to_nat(s), Nat.add(U32.to_nat(c), 1n+q), 1n+Nat.add(U32.to_nat(c), q),
              N.add_succ_r(U32.to_nat(c), q), hhi))
          +hb2 = N.le_rw_l(1n+Nat.add(U32.to_nat(c), q), Nat.add(U32.to_nat(U32.inc(c)), q), 272n,
            Equal.cong(Nat, Nat, z => Nat.add(z, q), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
              Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc)), hb1)
          in.cz0_get_go(q, m, U32.inc(c), s, hlo2, hhi2, hb2, tl))

def in.cz0_get(+m: Cr.Cir.Cells, +bv: Word(8n), +hz0: {in.CacheZero0(m) == True{} : Bool}) ->
  {Hp.Fd(0n, m, U32.add(16, Sd.Byte.to_u32(bv))) == 0 : U32}:
  in.cz0_get_go(256n, m, 16, U32.add(16, Sd.Byte.to_u32(bv)), in.cache_slot_lo(bv), in.cache_slot_hi(bv), Unit{}, hz0)

def in.cz0_set_above(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +o: U32, +v: Cr.Cir.Cell,
  +hb: N.Le(Nat.add(U32.to_nat(c), n), 272n),
  +ho: N.Le(272n, U32.to_nat(o)),
  +hz0: {in.CacheZero0.go(n, m, c) == True{} : Bool}) ->
  {in.CacheZero0.go(n, Cr.Cir.Cells.set(m, o, v), c) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+q:
      +hb1 = N.le_rw_l(Nat.add(U32.to_nat(c), 1n+q), 1n+Nat.add(U32.to_nat(c), q), 272n, N.add_succ_r(U32.to_nat(c), q), hb)
      +hc272 = N.le_trans(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), q), 272n, N.le_add_r(U32.to_nat(c), q), hb1)
      +einc = in.u32_inc_nat(c, 272, hc272)
      +hb2 = N.le_rw_l(1n+Nat.add(U32.to_nat(c), q), Nat.add(U32.to_nat(U32.inc(c)), q), 272n,
        Equal.cong(Nat, Nat, z => Nat.add(z, q), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)),
          Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc)), hb1)
      +hne = in.u32_ne_of_gt(o, c, N.le_trans(1n+U32.to_nat(c), 272n, U32.to_nat(o), hc272, ho))
      +hd = K.bool.and_l(U32.is_zero(Hp.Fd(0n, m, c)), in.CacheZero0.go(q, m, U32.inc(c)), hz0)
      +tl = K.bool.and_r(U32.is_zero(Hp.Fd(0n, m, c)), in.CacheZero0.go(q, m, U32.inc(c)), hz0)
      +hd2 = Equal.trans(Bool, U32.is_zero(Hp.Fd(0n, Cr.Cir.Cells.set(m, o, v), c)), U32.is_zero(Hp.Fd(0n, m, c)), True{},
        Equal.cong(U32, Bool, z => U32.is_zero(z), Hp.Fd(0n, Cr.Cir.Cells.set(m, o, v), c), Hp.Fd(0n, m, c), in.fd_set_ne(0n, m, o, v, c, hne)), hd)
      K.bool.and_i(U32.is_zero(Hp.Fd(0n, Cr.Cir.Cells.set(m, o, v), c)), in.CacheZero0.go(q, Cr.Cir.Cells.set(m, o, v), U32.inc(c)),
        hd2, in.cz0_set_above(q, m, U32.inc(c), o, v, hb2, ho, tl))

def in.cz0_bump(+x: Hp.Cx, +st: Cr.Cir.State, +r: Nat, +pg: U32, +v: Cr.Cir.Cell,
  +h290: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfinx: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +hz0: {in.CacheZero0(Lg.St.cells(st)) == True{} : Bool}) ->
  {in.CacheZero0(Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v))) == True{} : Bool}:
  +nx = Lg.St.next(st)
  +ho = N.le_trans(272n, 290n, U32.to_nat(nx), Unit{},
    N.le_trans(290n, U32.to_nat(Hp.Cx.im(x)), U32.to_nat(nx), in.u32_le_nat(290, Hp.Cx.im(x), h290),
      N.le_trans(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(nx),
        N.weaken(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), in.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), himfi)),
        in.u32_le_nat(Hp.Cx.fi(x), nx, hfinx))))
  Equal.trans(Bool, in.CacheZero0(Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), nx, v))),
    in.CacheZero0(Cr.Cir.Cells.set(Lg.St.cells(st), nx, v)), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => in.CacheZero0(z),
      Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), nx, v)), Cr.Cir.Cells.set(Lg.St.cells(st), nx, v), in.bump_cells_eq(st, r, pg, v)),
    in.cz0_set_above(256n, Lg.St.cells(st), 16, nx, v, Unit{}, ho, hz0))

def in.cz0_store2_go(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +s: U32, +v: U32,
  +hz0: {in.CacheZero0.go(n, m, c) == True{} : Bool}) ->
  {in.CacheZero0.go(n, Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v)), c) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+q:
      +m2 = Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v))
      +hd = K.bool.and_l(U32.is_zero(Hp.Fd(0n, m, c)), in.CacheZero0.go(q, m, U32.inc(c)), hz0)
      +tl = K.bool.and_r(U32.is_zero(Hp.Fd(0n, m, c)), in.CacheZero0.go(q, m, U32.inc(c)), hz0)
      +hd2 = Equal.trans(Bool, U32.is_zero(Hp.Fd(0n, m2, c)), U32.is_zero(Hp.Fd(0n, m, c)), True{},
        Equal.cong(U32, Bool, z => U32.is_zero(z), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), in.fd0_store2(m, s, v, c)), hd)
      K.bool.and_i(U32.is_zero(Hp.Fd(0n, m2, c)), in.CacheZero0.go(q, m2, U32.inc(c)), hd2, in.cz0_store2_go(q, m, U32.inc(c), s, v, tl))

def in.cz0_store2(+st: Cr.Cir.State, +s: U32, +v: U32, +hz0: {in.CacheZero0(Lg.St.cells(st)) == True{} : Bool}) ->
  {in.CacheZero0(Lg.St.cells(Lg.St.store(st, 2n, s, v))) == True{} : Bool}:
  +m = Lg.St.cells(st)
  Equal.trans(Bool, in.CacheZero0(Lg.St.cells(Lg.St.store(st, 2n, s, v))),
    in.CacheZero0(Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v))), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => in.CacheZero0(z), Lg.St.cells(Lg.St.store(st, 2n, s, v)),
      Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), v)), Lg.cells.store(st, 2n, s, v)),
    in.cz0_store2_go(256n, m, 16, s, v, hz0))

# Bool-valued CacheOK (every non-zero slot 16+idx holds StatCell for word(8, from_u32(idx)))
def in.CacheOK.go(n: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +idx: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+q:
      +cu = Hp.Fd(2n, Lg.St.cells(st), U32.add(16, idx))
      (U32.is_zero(cu) || in.StatCell.ok(x, st, L, cu, Pg.Program.word(8n, Sd.Byte.from_u32(idx)))) &&
        in.CacheOK.go(q, x, st, L, U32.inc(idx))

def in.CacheOK(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>) -> Bool:
  in.CacheOK.go(256n, x, st, L, 0)

def in.cok_start_go(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +k: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +n: Nat, +idx: U32, +hhi: N.Le(Nat.add(U32.to_nat(idx), n), 256n)) ->
  {in.CacheOK.go(n, I.Cx.of(ds, k, first), I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i), [], idx) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+q:
      +x = I.Cx.of(ds, k, first)
      +st0 = I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i)
      +hhi1 = N.le_rw_l(Nat.add(U32.to_nat(idx), 1n+q), 1n+Nat.add(U32.to_nat(idx), q), 256n, N.add_succ_r(U32.to_nat(idx), q), hhi)
      +hidx = N.le_trans(1n+U32.to_nat(idx), 1n+Nat.add(U32.to_nat(idx), q), 256n, N.le_add_r(U32.to_nat(idx), q), hhi1)
      +einc = in.u32_inc_nat(idx, 256, hidx)
      +hhi2 = N.le_rw_l(1n+Nat.add(U32.to_nat(idx), q), Nat.add(U32.to_nat(U32.inc(idx)), q), 256n,
        Equal.cong(Nat, Nat, z => Nat.add(z, q), 1n+U32.to_nat(idx), U32.to_nat(U32.inc(idx)),
          Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), einc)), hhi1)
      +s = U32.add(16, idx)
      +cu = Hp.Fd(2n, Lg.St.cells(st0), s)
      +ec = in.load_blank(p, ds, rd, small, s, in.idx_slot_lo(idx, hidx), in.idx_slot_hi(idx, hidx))
      +hz = Equal.cong(Cr.Cir.Cell, Bool, cl => U32.is_zero(Cr.Cir.Cell.get(2n, cl)), Cr.Cir.Cells.get(Lg.St.cells(st0), s), Cr.Cir.Cell.zero(), ec)
      K.bool.and_i(U32.is_zero(cu) || in.StatCell.ok(x, st0, [], cu, Pg.Program.word(8n, Sd.Byte.from_u32(idx))),
        in.CacheOK.go(q, x, st0, [], U32.inc(idx)),
        K.bool.or_l(U32.is_zero(cu), in.StatCell.ok(x, st0, [], cu, Pg.Program.word(8n, Sd.Byte.from_u32(idx))), hz),
        in.cok_start_go(p, ds, i, k, pg, lim, first, rd, small, q, U32.inc(idx), hhi2))

def in.cok_start(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>,
  +k: U32, +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool}) ->
  {in.CacheOK(I.Cx.of(ds, k, first), I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i), []) == True{} : Bool}:
  in.cok_start_go(p, ds, i, k, pg, lim, first, rd, small, 256n, 0, Unit{})

def in.cok_set_reg_go(+n: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: U32, +idx: U32,
  +hok: {in.CacheOK.go(n, x, st, L, idx) == True{} : Bool}) ->
  {in.CacheOK.go(n, x, Lg.St.set(st, r, v), L, idx) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+q:
      +s2 = Lg.St.set(st, r, v)
      +cu = Hp.Fd(2n, Lg.St.cells(st), U32.add(16, idx))
      +ecu = Equal.cong(Cr.Cir.Cells, U32, m => Hp.Fd(2n, m, U32.add(16, idx)), Lg.St.cells(s2), Lg.St.cells(st), Lg.cells.set(st, r, v))
      +cu2 = Hp.Fd(2n, Lg.St.cells(s2), U32.add(16, idx))
      +t = Pg.Program.word(8n, Sd.Byte.from_u32(idx))
      +hd = K.bool.and_l(U32.is_zero(cu) || in.StatCell.ok(x, st, L, cu, t), in.CacheOK.go(q, x, st, L, U32.inc(idx)), hok)
      +tl = K.bool.and_r(U32.is_zero(cu) || in.StatCell.ok(x, st, L, cu, t), in.CacheOK.go(q, x, st, L, U32.inc(idx)), hok)
      +hd2 = in.or_elim(U32.is_zero(cu), in.StatCell.ok(x, st, L, cu, t),
        {U32.is_zero(cu2) || in.StatCell.ok(x, s2, L, cu2, t) == True{} : Bool}, hd,
        hz => K.bool.or_l(U32.is_zero(cu2), in.StatCell.ok(x, s2, L, cu2, t),
          Equal.trans(Bool, U32.is_zero(cu2), U32.is_zero(cu), True{}, Equal.cong(U32, Bool, z => U32.is_zero(z), cu2, cu, ecu), hz)),
        hsc => K.bool.or_r(U32.is_zero(cu2), in.StatCell.ok(x, s2, L, cu2, t),
          Equal.trans(Bool, in.StatCell.ok(x, s2, L, cu2, t), in.StatCell.ok(x, s2, L, cu, t), True{},
            Equal.cong(U32, Bool, z => in.StatCell.ok(x, s2, L, z, t), cu2, cu, ecu),
            in.statcell_to_ok(x, s2, L, cu, t, in.statcell_set_reg(x, st, L, cu, t, r, v, in.statcell_of_ok(x, st, L, cu, t, hsc))))))
      K.bool.and_i(U32.is_zero(cu2) || in.StatCell.ok(x, s2, L, cu2, t), in.CacheOK.go(q, x, s2, L, U32.inc(idx)),
        hd2, in.cok_set_reg_go(q, x, st, L, r, v, U32.inc(idx), tl))

def in.cok_set_reg(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: U32,
  +hok: {in.CacheOK(x, st, L) == True{} : Bool}) -> {in.CacheOK(x, Lg.St.set(st, r, v), L) == True{} : Bool}:
  in.cok_set_reg_go(256n, x, st, L, r, v, 0, hok)

def in.cok_get_go(+n: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +idx: U32, +bv: Word(8n),
  +hlo: N.Le(U32.to_nat(idx), U32.to_nat(Sd.Byte.to_u32(bv))),
  +hhi: N.Le(1n+U32.to_nat(Sd.Byte.to_u32(bv)), Nat.add(U32.to_nat(idx), n)),
  +hb: N.Le(Nat.add(U32.to_nat(idx), n), 256n),
  +hok: {in.CacheOK.go(n, x, st, L, idx) == True{} : Bool},
  +hnz: {U32.is_zero(Hp.Fd(2n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(bv)))) == False{} : Bool}) ->
  in.StatCell<x, st, L, Hp.Fd(2n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(bv))), Pg.Program.word(8n, bv)>:
  match n:
    case 0n:
      +bu = Sd.Byte.to_u32(bv)
      +hbad = N.le_rw_r(1n+U32.to_nat(bu), Nat.add(U32.to_nat(idx), 0n), U32.to_nat(idx), N.add_zero(U32.to_nat(idx)), hhi)
      Empty.absurd(in.StatCell<x, st, L, Hp.Fd(2n, Lg.St.cells(st), U32.add(16, bu)), Pg.Program.word(8n, bv)>,
        N.not_succ_le(U32.to_nat(bu), N.le_trans(1n+U32.to_nat(bu), U32.to_nat(idx), U32.to_nat(bu), hbad, hlo)))
    case 1n+q:
      +bu = Sd.Byte.to_u32(bv)
      +cu0 = Hp.Fd(2n, Lg.St.cells(st), U32.add(16, idx))
      +hd = K.bool.and_l(U32.is_zero(cu0) || in.StatCell.ok(x, st, L, cu0, Pg.Program.word(8n, Sd.Byte.from_u32(idx))),
        in.CacheOK.go(q, x, st, L, U32.inc(idx)), hok)
      +tl = K.bool.and_r(U32.is_zero(cu0) || in.StatCell.ok(x, st, L, cu0, Pg.Program.word(8n, Sd.Byte.from_u32(idx))),
        in.CacheOK.go(q, x, st, L, U32.inc(idx)), hok)
      K.bool.case(U32.is_eq(idx, bu),
        in.StatCell<x, st, L, Hp.Fd(2n, Lg.St.cells(st), U32.add(16, bu)), Pg.Program.word(8n, bv)>,
        heq =>
          +eib = in.u32_eq_ok(idx, bu, heq)
          +eb = Equal.trans(Word(8n), Sd.Byte.from_u32(idx), Sd.Byte.from_u32(bu), bv,
            Equal.cong(U32, Word(8n), z => Sd.Byte.from_u32(z), idx, bu, eib), in.byte_from_to(bv))
          +ecu = Equal.cong(U32, U32, z => Hp.Fd(2n, Lg.St.cells(st), U32.add(16, z)), idx, bu, eib)
          +hnz0 = Equal.trans(Bool, U32.is_zero(cu0), U32.is_zero(Hp.Fd(2n, Lg.St.cells(st), U32.add(16, bu))), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(z), cu0, Hp.Fd(2n, Lg.St.cells(st), U32.add(16, bu)), ecu), hnz)
          +hok1 = {(%hnz0 : {Bool.or(_, in.StatCell.ok(x, st, L, cu0, Pg.Program.word(8n, Sd.Byte.from_u32(idx)))) == True{} : Bool}; hd) :
            {in.StatCell.ok(x, st, L, cu0, Pg.Program.word(8n, Sd.Byte.from_u32(idx))) == True{} : Bool}}
          %ecu : in.StatCell<x, st, L, _, Pg.Program.word(8n, bv)>
          %eb : in.StatCell<x, st, L, cu0, Pg.Program.word(8n, _)>
          in.statcell_of_ok(x, st, L, cu0, Pg.Program.word(8n, Sd.Byte.from_u32(idx)), hok1),
        hne =>
          +hb1 = N.le_rw_l(Nat.add(U32.to_nat(idx), 1n+q), 1n+Nat.add(U32.to_nat(idx), q), 256n, N.add_succ_r(U32.to_nat(idx), q), hb)
          +einc = in.u32_inc_nat(idx, 256, N.le_trans(1n+U32.to_nat(idx), 1n+Nat.add(U32.to_nat(idx), q), 256n, N.le_add_r(U32.to_nat(idx), q), hb1))
          +hgt = in.u32_lt_of_le_ne(idx, bu, hlo, hne)
          +hlo2 = N.le_rw_l(1n+U32.to_nat(idx), U32.to_nat(U32.inc(idx)), U32.to_nat(bu),
            Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), einc), hgt)
          +hhi2 = N.le_rw_r(1n+U32.to_nat(bu), 1n+Nat.add(U32.to_nat(idx), q), Nat.add(U32.to_nat(U32.inc(idx)), q),
            Equal.cong(Nat, Nat, z => Nat.add(z, q), 1n+U32.to_nat(idx), U32.to_nat(U32.inc(idx)),
              Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), einc)),
            N.le_rw_r(1n+U32.to_nat(bu), Nat.add(U32.to_nat(idx), 1n+q), 1n+Nat.add(U32.to_nat(idx), q),
              N.add_succ_r(U32.to_nat(idx), q), hhi))
          +hb2 = N.le_rw_l(1n+Nat.add(U32.to_nat(idx), q), Nat.add(U32.to_nat(U32.inc(idx)), q), 256n,
            Equal.cong(Nat, Nat, z => Nat.add(z, q), 1n+U32.to_nat(idx), U32.to_nat(U32.inc(idx)),
              Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), einc)), hb1)
          in.cok_get_go(q, x, st, L, U32.inc(idx), bv, hlo2, hhi2, hb2, tl, hnz))

def in.cok_get(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +bv: Word(8n),
  +hok: {in.CacheOK(x, st, L) == True{} : Bool},
  +hnz: {U32.is_zero(Hp.Fd(2n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(bv)))) == False{} : Bool}) ->
  in.StatCell<x, st, L, Hp.Fd(2n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(bv))), Pg.Program.word(8n, bv)>:
  in.cok_get_go(256n, x, st, L, 0, bv, N.le_zero(U32.to_nat(Sd.Byte.to_u32(bv))), in.byte_lt_256(bv), Unit{}, hok, hnz)

def in.cok_bump_go(+n: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +pg: U32, +v: Cr.Cir.Cell, +idx: U32,
  +haow: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +h290: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfinx: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool},
  +hb: N.Le(Nat.add(U32.to_nat(idx), n), 256n),
  +hok: {in.CacheOK.go(n, x, st, L, idx) == True{} : Bool}) ->
  {in.CacheOK.go(n, x, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v), Con{Lg.St.next(st), L}, idx) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+q:
      +nx = Lg.St.next(st)
      +s2 = R.Alloc.put(Lg.St.alloc(st, r, pg), nx, v)
      +slot = U32.add(16, idx)
      +cu = Hp.Fd(2n, Lg.St.cells(st), slot)
      +cu2 = Hp.Fd(2n, Lg.St.cells(s2), slot)
      +hb1 = N.le_rw_l(Nat.add(U32.to_nat(idx), 1n+q), 1n+Nat.add(U32.to_nat(idx), q), 256n, N.add_succ_r(U32.to_nat(idx), q), hb)
      +hidx = N.le_trans(1n+U32.to_nat(idx), 1n+Nat.add(U32.to_nat(idx), q), 256n, N.le_add_r(U32.to_nat(idx), q), hb1)
      +einc = in.u32_inc_nat(idx, 256, hidx)
      +hb2 = N.le_rw_l(1n+Nat.add(U32.to_nat(idx), q), Nat.add(U32.to_nat(U32.inc(idx)), q), 256n,
        Equal.cong(Nat, Nat, z => Nat.add(z, q), 1n+U32.to_nat(idx), U32.to_nat(U32.inc(idx)),
          Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), einc)), hb1)
      +hsnx = N.le_trans(1n+U32.to_nat(slot), 272n, U32.to_nat(nx), in.idx_slot_hi(idx, hidx),
        N.le_trans(272n, 290n, U32.to_nat(nx), Unit{},
          N.le_trans(290n, U32.to_nat(Hp.Cx.im(x)), U32.to_nat(nx), in.u32_le_nat(290, Hp.Cx.im(x), h290),
            N.le_trans(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(nx),
              N.weaken(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), in.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), himfi)),
              in.u32_le_nat(Hp.Cx.fi(x), nx, hfinx)))))
      +ecu = Equal.trans(U32, cu2, Hp.Fd(2n, Cr.Cir.Cells.set(Lg.St.cells(st), nx, v), slot), cu,
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, slot), Lg.St.cells(s2), Cr.Cir.Cells.set(Lg.St.cells(st), nx, v), in.bump_cells_eq(st, r, pg, v)),
        in.fd_set_ne(2n, Lg.St.cells(st), nx, v, slot, in.u32_ne_of_gt(nx, slot, hsnx)))
      +hd = K.bool.and_l(U32.is_zero(cu) || in.StatCell.ok(x, st, L, cu, Pg.Program.word(8n, Sd.Byte.from_u32(idx))),
        in.CacheOK.go(q, x, st, L, U32.inc(idx)), hok)
      +tl = K.bool.and_r(U32.is_zero(cu) || in.StatCell.ok(x, st, L, cu, Pg.Program.word(8n, Sd.Byte.from_u32(idx))),
        in.CacheOK.go(q, x, st, L, U32.inc(idx)), hok)
      +hd2 = in.or_elim(U32.is_zero(cu), in.StatCell.ok(x, st, L, cu, Pg.Program.word(8n, Sd.Byte.from_u32(idx))),
        {U32.is_zero(cu2) || in.StatCell.ok(x, s2, Con{nx, L}, cu2, Pg.Program.word(8n, Sd.Byte.from_u32(idx))) == True{} : Bool}, hd,
        hz => K.bool.or_l(U32.is_zero(cu2), in.StatCell.ok(x, s2, Con{nx, L}, cu2, Pg.Program.word(8n, Sd.Byte.from_u32(idx))),
          Equal.trans(Bool, U32.is_zero(cu2), U32.is_zero(cu), True{}, Equal.cong(U32, Bool, z => U32.is_zero(z), cu2, cu, ecu), hz)),
        hsc =>
          +sc2 = in.statcell_bump(x, st, L, cu, Pg.Program.word(8n, Sd.Byte.from_u32(idx)), r, pg, v, haow, himfi, hfinx, hlt,
            in.statcell_of_ok(x, st, L, cu, Pg.Program.word(8n, Sd.Byte.from_u32(idx)), hsc))
          +hs2 = Equal.trans(Bool, in.StatCell.ok(x, s2, Con{nx, L}, cu2, Pg.Program.word(8n, Sd.Byte.from_u32(idx))),
            in.StatCell.ok(x, s2, Con{nx, L}, cu, Pg.Program.word(8n, Sd.Byte.from_u32(idx))), True{},
            Equal.cong(U32, Bool, z => in.StatCell.ok(x, s2, Con{nx, L}, z, Pg.Program.word(8n, Sd.Byte.from_u32(idx))), cu2, cu, ecu),
            in.statcell_to_ok(x, s2, Con{nx, L}, cu, Pg.Program.word(8n, Sd.Byte.from_u32(idx)), sc2))
          K.bool.or_r(U32.is_zero(cu2), in.StatCell.ok(x, s2, Con{nx, L}, cu2, Pg.Program.word(8n, Sd.Byte.from_u32(idx))), hs2))
      K.bool.and_i(U32.is_zero(cu2) || in.StatCell.ok(x, s2, Con{nx, L}, cu2, Pg.Program.word(8n, Sd.Byte.from_u32(idx))),
        in.CacheOK.go(q, x, s2, Con{nx, L}, U32.inc(idx)),
        hd2, in.cok_bump_go(q, x, st, L, r, pg, v, U32.inc(idx), haow, h290, himfi, hfinx, hlt, hb2, tl))

def in.cok_bump(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +pg: U32, +v: Cr.Cir.Cell,
  +haow: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +h290: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfinx: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool},
  +hok: {in.CacheOK(x, st, L) == True{} : Bool}) ->
  {in.CacheOK(x, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v), Con{Lg.St.next(st), L}) == True{} : Bool}:
  in.cok_bump_go(256n, x, st, L, r, pg, v, 0, haow, h290, himfi, hfinx, hlt, Unit{}, hok)

def in.cok_store2_go(+n: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +b0: Word(8n), +cu: U32, +idx: U32,
  +haow: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +h290: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hf0: {Hp.Fd(0n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(b0))) == 0 : U32},
  +hb: N.Le(Nat.add(U32.to_nat(idx), n), 256n),
  +scu: in.StatCell<x, st, L, cu, Pg.Program.word(8n, b0)>,
  +hok: {in.CacheOK.go(n, x, st, L, idx) == True{} : Bool}) ->
  {in.CacheOK.go(n, x, Lg.St.store(st, 2n, U32.add(16, Sd.Byte.to_u32(b0)), cu), L, idx) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+q:
      +s0 = U32.add(16, Sd.Byte.to_u32(b0))
      +slot = U32.add(16, idx)
      +s2 = Lg.St.store(st, 2n, s0, cu)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(s2)
      +ec = Lg.cells.store(st, 2n, s0, cu)
      +hhi0 = in.cache_slot_hi(b0)
      +c1 = Hp.Fd(2n, m, slot)
      +c2 = Hp.Fd(2n, m2, slot)
      +hb1 = N.le_rw_l(Nat.add(U32.to_nat(idx), 1n+q), 1n+Nat.add(U32.to_nat(idx), q), 256n, N.add_succ_r(U32.to_nat(idx), q), hb)
      +hidx = N.le_trans(1n+U32.to_nat(idx), 1n+Nat.add(U32.to_nat(idx), q), 256n, N.le_add_r(U32.to_nat(idx), q), hb1)
      +einc = in.u32_inc_nat(idx, 256, hidx)
      +hb2 = N.le_rw_l(1n+Nat.add(U32.to_nat(idx), q), Nat.add(U32.to_nat(U32.inc(idx)), q), 256n,
        Equal.cong(Nat, Nat, z => Nat.add(z, q), 1n+U32.to_nat(idx), U32.to_nat(U32.inc(idx)),
          Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), einc)), hb1)
      +hd = K.bool.and_l(U32.is_zero(c1) || in.StatCell.ok(x, st, L, c1, Pg.Program.word(8n, Sd.Byte.from_u32(idx))),
        in.CacheOK.go(q, x, st, L, U32.inc(idx)), hok)
      +tl = K.bool.and_r(U32.is_zero(c1) || in.StatCell.ok(x, st, L, c1, Pg.Program.word(8n, Sd.Byte.from_u32(idx))),
        in.CacheOK.go(q, x, st, L, U32.inc(idx)), hok)
      +hd2 = K.bool.case(U32.is_eq(s0, slot),
        {U32.is_zero(c2) || in.StatCell.ok(x, s2, L, c2, Pg.Program.word(8n, Sd.Byte.from_u32(idx))) == True{} : Bool},
        heq =>
          +es = in.u32_eq_ok(s0, slot, heq)
          +enat = Equal.trans(Nat, Nat.add(16n, U32.to_nat(Sd.Byte.to_u32(b0))), U32.to_nat(s0), Nat.add(16n, U32.to_nat(idx)),
            Equal.sym(Nat, U32.to_nat(s0), Nat.add(16n, U32.to_nat(Sd.Byte.to_u32(b0))), in.cache_slot_nat(b0)),
            Equal.trans(Nat, U32.to_nat(s0), U32.to_nat(slot), Nat.add(16n, U32.to_nat(idx)),
              Equal.cong(U32, Nat, z => U32.to_nat(z), s0, slot, es), in.idx_slot_nat(idx, hidx)))
          +eu = in.u32_eq_of_nat(Sd.Byte.to_u32(b0), idx, in.add_l_inj(16n, U32.to_nat(Sd.Byte.to_u32(b0)), U32.to_nat(idx), enat))
          +eb = Equal.trans(Word(8n), Sd.Byte.from_u32(idx), Sd.Byte.from_u32(Sd.Byte.to_u32(b0)), b0,
            Equal.cong(U32, Word(8n), z => Sd.Byte.from_u32(z), idx, Sd.Byte.to_u32(b0), Equal.sym(U32, Sd.Byte.to_u32(b0), idx, eu)),
            in.byte_from_to(b0))
          +ec2 = Equal.trans(U32, c2, Hp.Fd(2n, m2, s0), cu,
            Equal.cong(U32, U32, z => Hp.Fd(2n, m2, z), slot, s0, Equal.sym(U32, s0, slot, es)),
            Equal.trans(U32, Hp.Fd(2n, m2, s0),
              Hp.Fd(2n, Cr.Cir.Cells.set(m, s0, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s0), cu)), s0), cu,
              Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, s0), m2, Cr.Cir.Cells.set(m, s0, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s0), cu)), ec),
              Equal.trans(U32, Hp.Fd(2n, Cr.Cir.Cells.set(m, s0, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s0), cu)), s0),
                Cr.Cir.Cell.get(2n, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s0), cu)), cu,
                in.fd_set_eq(2n, m, s0, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s0), cu)),
                Lg.cell.get_set(2n, Cr.Cir.Cells.get(m, s0), cu, 2n, {==}, {==}))))
          +sc2 = in.statcell_store2(x, st, L, cu, Pg.Program.word(8n, b0), s0, cu, haow, h290, himfi, hhi0, hf0, scu)
          +hok_cu = in.statcell_to_ok(x, s2, L, cu, Pg.Program.word(8n, b0), sc2)
          +hok_c2 = Equal.trans(Bool, in.StatCell.ok(x, s2, L, c2, Pg.Program.word(8n, Sd.Byte.from_u32(idx))),
            in.StatCell.ok(x, s2, L, cu, Pg.Program.word(8n, b0)), True{},
            Equal.trans(Bool, in.StatCell.ok(x, s2, L, c2, Pg.Program.word(8n, Sd.Byte.from_u32(idx))),
              in.StatCell.ok(x, s2, L, cu, Pg.Program.word(8n, Sd.Byte.from_u32(idx))),
              in.StatCell.ok(x, s2, L, cu, Pg.Program.word(8n, b0)),
              Equal.cong(U32, Bool, z => in.StatCell.ok(x, s2, L, z, Pg.Program.word(8n, Sd.Byte.from_u32(idx))), c2, cu, ec2),
              Equal.cong(Word(8n), Bool, z => in.StatCell.ok(x, s2, L, cu, Pg.Program.word(8n, z)), Sd.Byte.from_u32(idx), b0, eb)),
            hok_cu)
          K.bool.or_r(U32.is_zero(c2), in.StatCell.ok(x, s2, L, c2, Pg.Program.word(8n, Sd.Byte.from_u32(idx))), hok_c2),
        hne =>
          +ec2 = Equal.trans(U32, c2,
            Hp.Fd(2n, Cr.Cir.Cells.set(m, s0, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s0), cu)), slot), c1,
            Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, slot), m2, Cr.Cir.Cells.set(m, s0, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s0), cu)), ec),
            in.fd_set_ne(2n, m, s0, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s0), cu), slot, hne))
          in.or_elim(U32.is_zero(c1), in.StatCell.ok(x, st, L, c1, Pg.Program.word(8n, Sd.Byte.from_u32(idx))),
            {U32.is_zero(c2) || in.StatCell.ok(x, s2, L, c2, Pg.Program.word(8n, Sd.Byte.from_u32(idx))) == True{} : Bool}, hd,
            hz => K.bool.or_l(U32.is_zero(c2), in.StatCell.ok(x, s2, L, c2, Pg.Program.word(8n, Sd.Byte.from_u32(idx))),
              Equal.trans(Bool, U32.is_zero(c2), U32.is_zero(c1), True{}, Equal.cong(U32, Bool, z => U32.is_zero(z), c2, c1, ec2), hz)),
            hsc =>
              +sc2 = in.statcell_store2(x, st, L, c1, Pg.Program.word(8n, Sd.Byte.from_u32(idx)), s0, cu, haow, h290, himfi, hhi0, hf0,
                in.statcell_of_ok(x, st, L, c1, Pg.Program.word(8n, Sd.Byte.from_u32(idx)), hsc))
              +hs2 = Equal.trans(Bool, in.StatCell.ok(x, s2, L, c2, Pg.Program.word(8n, Sd.Byte.from_u32(idx))),
                in.StatCell.ok(x, s2, L, c1, Pg.Program.word(8n, Sd.Byte.from_u32(idx))), True{},
                Equal.cong(U32, Bool, z => in.StatCell.ok(x, s2, L, z, Pg.Program.word(8n, Sd.Byte.from_u32(idx))), c2, c1, ec2),
                in.statcell_to_ok(x, s2, L, c1, Pg.Program.word(8n, Sd.Byte.from_u32(idx)), sc2))
              K.bool.or_r(U32.is_zero(c2), in.StatCell.ok(x, s2, L, c2, Pg.Program.word(8n, Sd.Byte.from_u32(idx))), hs2)))
      K.bool.and_i(U32.is_zero(c2) || in.StatCell.ok(x, s2, L, c2, Pg.Program.word(8n, Sd.Byte.from_u32(idx))),
        in.CacheOK.go(q, x, s2, L, U32.inc(idx)),
        hd2, in.cok_store2_go(q, x, st, L, b0, cu, U32.inc(idx), haow, h290, himfi, hf0, hb2, scu, tl))

def in.cok_store2(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +b0: Word(8n), +cu: U32,
  +haow: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +h290: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hf0: {Hp.Fd(0n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(b0))) == 0 : U32},
  +scu: in.StatCell<x, st, L, cu, Pg.Program.word(8n, b0)>,
  +hok: {in.CacheOK(x, st, L) == True{} : Bool}) ->
  {in.CacheOK(x, Lg.St.store(st, 2n, U32.add(16, Sd.Byte.to_u32(b0)), cu), L) == True{} : Bool}:
  in.cok_store2_go(256n, x, st, L, b0, cu, 0, haow, h290, himfi, hf0, Unit{}, scu, hok)

# =============================================================================
# Section 9: Core Heap-Update Lemmas (bump_static_tup, bump_counted_bin, store_cache_H)
# =============================================================================

# Shared bump helpers (Part, Fix, Ptrs, Refs, Clo, St.ok, Cov.go, R.Stat)
def in.bump_reg(+st: Cr.Cir.State, +r: Nat, +pg: U32, +v: Cr.Cir.Cell, +q: Nat,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hne: {Nat.is_eq(r, q) == False{} : Bool}) ->
  {Lg.Reg(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v), q) == Lg.Reg(st, q) : Maybe<&2, U32>}:
  +s0 = Lg.St.alloc(st, r, pg)
  Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Alloc.put(s0, Lg.St.next(st), v), q), Lg.Reg(s0, q), Lg.Reg(st, q),
    in.put_reg(s0, Lg.St.next(st), v, q),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s0, q),
      Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{Lg.St.next(st)}, Lg.Reg(st, q)), Lg.Reg(st, q),
      Lg.reg.alloc(st, r, pg, q, hr),
      Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{Lg.St.next(st)}, Lg.Reg(st, q)),
        Nat.is_eq(r, q), False{}, hne)))

def in.bump_reg_eq(+st: Cr.Cir.State, +r: Nat, +pg: U32, +v: Cr.Cir.Cell,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.Reg(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v), r) == Some{Lg.St.next(st)} : Maybe<&2, U32>}:
  +s0 = Lg.St.alloc(st, r, pg)
  Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Alloc.put(s0, Lg.St.next(st), v), r), Lg.Reg(s0, r), Some{Lg.St.next(st)},
    in.put_reg(s0, Lg.St.next(st), v, r),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s0, r),
      Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, r), Some{Lg.St.next(st)}, Lg.Reg(st, r)), Some{Lg.St.next(st)},
      Lg.reg.alloc(st, r, pg, r, hr),
      Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{Lg.St.next(st)}, Lg.Reg(st, r)),
        Nat.is_eq(r, r), True{}, K.nat.is_eq_refl(r))))

def in.bump_nregs(+st: Cr.Cir.State, +r: Nat, +pg: U32, +v: Cr.Cir.Cell) ->
  {Lg.St.nregs(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v)) == Lg.St.nregs(st) : Nat}:
  Equal.trans(Nat, Lg.St.nregs(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v)),
    Lg.St.nregs(Lg.St.alloc(st, r, pg)), Lg.St.nregs(st),
    in.put_nregs(Lg.St.alloc(st, r, pg), Lg.St.next(st), v),
    Lg.nregs.alloc(st, r, pg))

def in.all_own_bump(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +r: Nat, +pg: U32, +v: Cr.Cir.Cell,
  +hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool},
  +ho: {Hp.V.all.own(cs, x, st) == True{} : Bool}) ->
  {Hp.V.all.own(cs, x, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +nx = Lg.St.next(st)
      +s2 = R.Alloc.put(Lg.St.alloc(st, r, pg), nx, v)
      +einc = in.u32_inc_nat(nx, 214748364, in.u32_lt_nat(nx, 214748364, hlt))
      +hc = K.bool.and_l(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st), ho)
      +hr = K.bool.and_r(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st), ho)
      +h1 = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, nx), hc)
      +h2 = in.u32_lt_nat(c, nx, K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, nx), hc))
      +h2b = in.u32_lt_of_nat(c, U32.inc(nx), N.le_rw_r(1n+U32.to_nat(c), 1n+U32.to_nat(nx), U32.to_nat(U32.inc(nx)),
        Equal.sym(Nat, U32.to_nat(U32.inc(nx)), 1n+U32.to_nat(nx), einc), N.le_succ(1n+U32.to_nat(c), U32.to_nat(nx), h2)))
      +hc2 = Equal.trans(Bool, Hp.V.own(x, s2, c), U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, U32.inc(nx)), True{},
        Equal.cong(U32, Bool, z => U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, z), Lg.St.next(s2), U32.inc(nx), in.bump_next_eq(st, r, pg, v)),
        K.bool.and_i(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, U32.inc(nx)), h1, h2b))
      K.bool.and_i(Hp.V.own(x, s2, c), Hp.V.all.own(rest, x, s2), hc2, in.all_own_bump(rest, x, st, r, pg, v, hlt, hr))

type in.BumpBase<-x: Hp.Cx, -st: Cr.Cir.State, -L: List<&2, U32>, -r: Nat, -pg: U32, -v: Cr.Cir.Cell> is Data:
  in.BumpBase{
    nodup:  {Hp.V.nodup(Con{Lg.St.next(st), L}) == True{} : Bool},
    aown:   {Hp.V.all.own(Con{Lg.St.next(st), L}, x, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v)) == True{} : Bool},
    len:    {List.length(&2, U32, Con{Lg.St.next(st), L}) == Nat.sub(U32.to_nat(Lg.St.next(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v))), U32.to_nat(Hp.Cx.fi(x))) : Nat},
    fix:    {Hp.Fix(x, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v)) == True{} : Bool},
    hfr:    {Lg.Reg(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v), Mc.R.free()) == Some{0} : Maybe<&2, U32>},
    sp0:    {Lg.St.reg(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v), Mc.R.sp()) == 0 : U32},
    enx:    {U32.to_nat(Lg.St.next(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v))) == 1n+U32.to_nat(Lg.St.next(st)) : Nat},
    cached: {in.cached(256n, Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v)), 16) == in.cached(256n, Lg.St.cells(st), 16) : Nat}
  }

def in.mk_bump_base(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +r: Nat, +pg: U32, +v: Cr.Cir.Cell,
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool},
  +hrf: {Nat.is_eq(r, Mc.R.free()) == False{} : Bool},
  +hrs: {Nat.is_eq(r, Mc.R.sp()) == False{} : Bool},
  +hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool},
  hp: in.H1Parts<x, st, L, cl, tl>) -> in.BumpBase<x, st, L, r, pg, v>:
  match hp:
    case in.H1Parts{+hnod, +haow, +hlen, fixp, _, _, _, _, _, _, +hsp0, _, _, _}:
      match fixp:
        case in.FixParts{+himg, +eim, +efi, +himfi, +hfinx, _, +hnregs, +houtn, +hnoout}:
          +nx = Lg.St.next(st)
          +s2 = R.Alloc.put(Lg.St.alloc(st, r, pg), nx, v)
          +ec = in.bump_cells_eq(st, r, pg, v)
          +en = in.bump_next_eq(st, r, pg, v)
          +einc = in.u32_inc_nat(nx, 214748364, in.u32_lt_nat(nx, 214748364, hlt))
          +enx = Equal.trans(Nat, U32.to_nat(Lg.St.next(s2)), U32.to_nat(U32.inc(nx)), 1n+U32.to_nat(nx),
            Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(s2), U32.inc(nx), en), einc)
          +hrn = Equal.trans(Bool, Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(r, Mc.Mach.regs()), True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), Lg.St.nregs(st), Mc.Mach.regs(), hnregs), hr)
          +hnm = in.not_mem_fresh(x, st, L, haow)
          +hnod2 = K.bool.and_i(Bool.not(K.Mem(L, nx)), Hp.V.nodup(L),
            Equal.cong(Bool, Bool, z => Bool.not(z), K.Mem(L, nx), False{}, hnm), hnod)
          +hnxown = Equal.trans(Bool, Hp.V.own(x, s2, nx), U32.is_le(Hp.Cx.fi(x), nx) && U32.is_lt(nx, U32.inc(nx)), True{},
            Equal.cong(U32, Bool, z => U32.is_le(Hp.Cx.fi(x), nx) && U32.is_lt(nx, z), Lg.St.next(s2), U32.inc(nx), en),
            K.bool.and_i(U32.is_le(Hp.Cx.fi(x), nx), U32.is_lt(nx, U32.inc(nx)), hfinx,
              in.u32_lt_of_nat(nx, U32.inc(nx), N.le_rw_r(1n+U32.to_nat(nx), 1n+U32.to_nat(nx), U32.to_nat(U32.inc(nx)),
                Equal.sym(Nat, U32.to_nat(U32.inc(nx)), 1n+U32.to_nat(nx), einc), N.le_refl(1n+U32.to_nat(nx))))))
          +haow2 = K.bool.and_i(Hp.V.own(x, s2, nx), Hp.V.all.own(L, x, s2), hnxown, in.all_own_bump(L, x, st, r, pg, v, hlt, haow))
          +hlen2 = Equal.trans(Nat, 1n+List.length(&2, U32, L), 1n+Nat.sub(U32.to_nat(nx), U32.to_nat(Hp.Cx.fi(x))),
            Nat.sub(U32.to_nat(Lg.St.next(s2)), U32.to_nat(Hp.Cx.fi(x))),
            Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, L), Nat.sub(U32.to_nat(nx), U32.to_nat(Hp.Cx.fi(x))), hlen),
            Equal.trans(Nat, 1n+Nat.sub(U32.to_nat(nx), U32.to_nat(Hp.Cx.fi(x))), Nat.sub(1n+U32.to_nat(nx), U32.to_nat(Hp.Cx.fi(x))),
              Nat.sub(U32.to_nat(Lg.St.next(s2)), U32.to_nat(Hp.Cx.fi(x))),
              Equal.sym(Nat, Nat.sub(1n+U32.to_nat(nx), U32.to_nat(Hp.Cx.fi(x))), 1n+Nat.sub(U32.to_nat(nx), U32.to_nat(Hp.Cx.fi(x))),
                in.nat_sub_succ_l(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(nx), in.u32_le_nat(Hp.Cx.fi(x), nx, hfinx))),
              Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(Hp.Cx.fi(x))), 1n+U32.to_nat(nx), U32.to_nat(Lg.St.next(s2)),
                Equal.sym(Nat, U32.to_nat(Lg.St.next(s2)), 1n+U32.to_nat(nx), enx))))
          +himlt = in.u32_lt_of_nat(Hp.Cx.im(x), nx, N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(nx),
            in.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), himfi), in.u32_le_nat(Hp.Cx.fi(x), nx, hfinx)))
          +himg2 = Equal.trans(Bool, Hp.ImgOK(x, Lg.St.cells(s2)), Hp.ImgOK(x, Cr.Cir.Cells.set(Lg.St.cells(st), nx, v)), True{},
            Equal.cong(Cr.Cir.Cells, Bool, z => Hp.ImgOK(x, z), Lg.St.cells(s2), Cr.Cir.Cells.set(Lg.St.cells(st), nx, v), ec),
            I.img.frame(x, Lg.St.cells(st), Cr.Cir.Cells.set(Lg.St.cells(st), nx, v), himg, I.img.put(x, Lg.St.cells(st), nx, v, himlt)))
          +eim2 = Equal.trans(U32, Hp.Cx.im(x), Lg.St.image(st), Lg.St.image(s2), eim,
            Equal.sym(U32, Lg.St.image(s2), Lg.St.image(st), Equal.trans(U32, Lg.St.image(s2), Lg.St.image(Lg.St.alloc(st, r, pg)), Lg.St.image(st),
              in.put_image(Lg.St.alloc(st, r, pg), nx, v), in.alloc_image(st, r, pg))))
          +efi2 = Equal.trans(U32, Hp.Cx.fi(x), Lg.St.first(st), Lg.St.first(s2), efi,
            Equal.sym(U32, Lg.St.first(s2), Lg.St.first(st), Equal.trans(U32, Lg.St.first(s2), Lg.St.first(Lg.St.alloc(st, r, pg)), Lg.St.first(st),
              in.put_first(Lg.St.alloc(st, r, pg), nx, v), in.alloc_first(st, r, pg))))
          +hfinx2 = in.u32_le_of_nat(Hp.Cx.fi(x), Lg.St.next(s2), N.le_rw_r(U32.to_nat(Hp.Cx.fi(x)), 1n+U32.to_nat(nx), U32.to_nat(Lg.St.next(s2)),
            Equal.sym(Nat, U32.to_nat(Lg.St.next(s2)), 1n+U32.to_nat(nx), enx), N.le_succ(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(nx), in.u32_le_nat(Hp.Cx.fi(x), nx, hfinx))))
          +hnx214 = in.u32_le_of_nat(Lg.St.next(s2), 214748364, N.le_rw_l(1n+U32.to_nat(nx), U32.to_nat(Lg.St.next(s2)), U32.to_nat(214748364),
            Equal.sym(Nat, U32.to_nat(Lg.St.next(s2)), 1n+U32.to_nat(nx), enx), in.u32_lt_nat(nx, 214748364, hlt)))
          +hnregs2 = Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(st), Mc.Mach.regs(), in.bump_nregs(st, r, pg, v), hnregs)
          +houtn2 = Equal.trans(U32, Lg.St.outn(s2), Lg.St.outn(Lg.St.alloc(st, r, pg)), 0, in.put_outn(Lg.St.alloc(st, r, pg), nx, v),
            Equal.trans(U32, Lg.St.outn(Lg.St.alloc(st, r, pg)), Lg.St.outn(st), 0, Lg.outn.alloc(st, r, pg), houtn))
          +hnoout2 = Equal.trans(Bool, Hp.V.no_out(Lg.St.out(s2)), Hp.V.no_out(Lg.St.out(st)), True{},
            Equal.cong(List<&2, Word(8n)>, Bool, z => Hp.V.no_out(z), Lg.St.out(s2), Lg.St.out(st),
              Equal.trans(List<&2, Word(8n)>, Lg.St.out(s2), Lg.St.out(Lg.St.alloc(st, r, pg)), Lg.St.out(st),
                in.put_out(Lg.St.alloc(st, r, pg), nx, v), in.alloc_out(st, r, pg))), hnoout)
          +hfr2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.free()), Lg.Reg(st, Mc.R.free()), Some{0}, in.bump_reg(st, r, pg, v, Mc.R.free(), hrn, hrf), hfr)
          +hsp2 = Equal.trans(U32, Lg.St.reg(s2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), 0,
            Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s2, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
              in.bump_reg(st, r, pg, v, Mc.R.sp(), hrn, hrs)), hsp0)
          +hfix2 = in.pack_fix(x, s2, himg2, eim2, efi2, himfi, hfinx2, hnx214, hnregs2, houtn2, hnoout2, hfr2)
          +h290 = in.img_le_290(x, Lg.St.cells(st), himg)
          +hnx272 = N.le_trans(272n, 290n, U32.to_nat(nx), Unit{},
            N.le_trans(290n, U32.to_nat(Hp.Cx.im(x)), U32.to_nat(nx), in.u32_le_nat(290, Hp.Cx.im(x), h290),
              N.le_trans(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(nx),
                N.weaken(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), in.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), himfi)),
                in.u32_le_nat(Hp.Cx.fi(x), nx, hfinx))))
          +ecached = Equal.trans(Nat, in.cached(256n, Lg.St.cells(s2), 16), in.cached(256n, Cr.Cir.Cells.set(Lg.St.cells(st), nx, v), 16),
            in.cached(256n, Lg.St.cells(st), 16),
            Equal.cong(Cr.Cir.Cells, Nat, z => in.cached(256n, z, 16), Lg.St.cells(s2), Cr.Cir.Cells.set(Lg.St.cells(st), nx, v), ec),
            in.cached_set_out(256n, Lg.St.cells(st), 16, nx, v, 272, Unit{}, hnx272))
          in.BumpBase{hnod2, haow2, hlen2, hfix2, hfr2, hsp2, enx, ecached}

def in.ptrs_set_ne(+m: Cr.Cir.Cells, +nx: U32, +v: Cr.Cir.Cell, +c: U32, +hne: {U32.is_eq(nx, c) == False{} : Bool}) ->
  {Hp.Ptrs(Cr.Cir.Cells.set(m, nx, v), c) == Hp.Ptrs(m, c) : List<&2, U32>}:
  +m2 = Cr.Cir.Cells.set(m, nx, v)
  +e0 = in.fd_set_ne(0n, m, nx, v, c, hne)
  +e2 = in.fd_set_ne(2n, m, nx, v, c, hne)
  +e3 = in.fd_set_ne(3n, m, nx, v, c, hne)
  +e4 = in.fd_set_ne(4n, m, nx, v, c, hne)
  +em = Equal.cong(U32, U32, f0 => Bool.pick(U32, U32.is_ne(U32.and(f0, Mc.F.build()), 0),
    U32.and(Hs.Tbl.mask(U32.and(f0, 63)), U32.not(U32.shrn(U32.and(f0, 57344), 13n))),
    Hs.Tbl.mask(U32.and(f0, 63))), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
  %Equal.sym(U32, Hp.V.mask(m2, c), Hp.V.mask(m, c), em) :
    {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m2, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m2, c), Hp.V.opt(U32.and(_, 4), Hp.Fd(4n, m2, c), []))) ==
     Hp.Ptrs(m, c) : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2) :
    {Hp.V.opt(U32.and(Hp.V.mask(m, c), 1), _, Hp.V.opt(U32.and(Hp.V.mask(m, c), 2), Hp.Fd(3n, m2, c), Hp.V.opt(U32.and(Hp.V.mask(m, c), 4), Hp.Fd(4n, m2, c), []))) ==
     Hp.Ptrs(m, c) : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), e3) :
    {Hp.V.opt(U32.and(Hp.V.mask(m, c), 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(Hp.V.mask(m, c), 2), _, Hp.V.opt(U32.and(Hp.V.mask(m, c), 4), Hp.Fd(4n, m2, c), []))) ==
     Hp.Ptrs(m, c) : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), e4) :
    {Hp.V.opt(U32.and(Hp.V.mask(m, c), 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(Hp.V.mask(m, c), 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(Hp.V.mask(m, c), 4), _, []))) ==
     Hp.Ptrs(m, c) : List<&2, U32>}
  {==}

def in.u32_ne_sym(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  K.bool.case(U32.is_eq(b, a), {U32.is_eq(b, a) == False{} : Bool},
    ht => K.bool.tf2({U32.is_eq(b, a) == False{} : Bool}, U32.is_eq(a, b),
      in.u32_eq_of(a, b, Equal.sym(U32, b, a, in.u32_eq_ok(b, a, ht))), h),
    hf => hf)

def in.refs_set_out(L: List<&2, U32>, +m: Cr.Cir.Cells, +nx: U32, +v: Cr.Cir.Cell, +c: U32,
  +hnm: {K.Mem(L, nx) == False{} : Bool}) -> {Hp.V.refs(L, Cr.Cir.Cells.set(m, nx, v), c) == Hp.V.refs(L, m, c) : Nat}:
  match L:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +hne = in.u32_ne_sym(l, nx, in.or_fl(U32.is_eq(l, nx), K.Mem(rest, nx), hnm))
      +ep = in.ptrs_set_ne(m, nx, v, l, hne)
      +er = in.refs_set_out(rest, m, nx, v, c, in.or_fr(U32.is_eq(l, nx), K.Mem(rest, nx), hnm))
      %Equal.sym(List<&2, U32>, Hp.Ptrs(Cr.Cir.Cells.set(m, nx, v), l), Hp.Ptrs(m, l), ep) :
        {Nat.add(Hp.V.occ(_, c), Hp.V.refs(rest, Cr.Cir.Cells.set(m, nx, v), c)) == Nat.add(Hp.V.occ(Hp.Ptrs(m, l), c), Hp.V.refs(rest, m, c)) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Hp.V.occ(Hp.Ptrs(m, l), c), z),
        Hp.V.refs(rest, Cr.Cir.Cells.set(m, nx, v), c), Hp.V.refs(rest, m, c), er)

def in.clo_go_bump(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +pg: U32, +v: Cr.Cir.Cell,
  +hnm: {K.Mem(cs, Lg.St.next(st)) == False{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfinx: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +hc: {Hp.Clo.go(cs, x, st, L) == True{} : Bool}) ->
  {Hp.Clo.go(cs, x, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v), Con{Lg.St.next(st), L}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +nx = Lg.St.next(st)
      +s2 = R.Alloc.put(Lg.St.alloc(st, r, pg), nx, v)
      +hne = in.u32_ne_sym(c, nx, in.or_fl(U32.is_eq(c, nx), K.Mem(rest, nx), hnm))
      +ep = Equal.trans(List<&2, U32>, Hp.Ptrs(Lg.St.cells(s2), c), Hp.Ptrs(Cr.Cir.Cells.set(Lg.St.cells(st), nx, v), c), Hp.Ptrs(Lg.St.cells(st), c),
        Equal.cong(Cr.Cir.Cells, List<&2, U32>, m => Hp.Ptrs(m, c), Lg.St.cells(s2), Cr.Cir.Cells.set(Lg.St.cells(st), nx, v), in.bump_cells_eq(st, r, pg, v)),
        in.ptrs_set_ne(Lg.St.cells(st), nx, v, c, hne))
      +h1 = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), Hp.Clo.go(rest, x, st, L), hc)
      +h2 = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), Hp.Clo.go(rest, x, st, L), hc)
      +h1b = Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(Lg.St.cells(s2), c), x, s2, Con{nx, L}),
        Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, s2, Con{nx, L}), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s2, Con{nx, L}), Hp.Ptrs(Lg.St.cells(s2), c), Hp.Ptrs(Lg.St.cells(st), c), ep),
        in.all_in_bump(Hp.Ptrs(Lg.St.cells(st), c), x, st, L, r, pg, v, himfi, hfinx, h1))
      K.bool.and_i(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(s2), c), x, s2, Con{nx, L}), Hp.Clo.go(rest, x, s2, Con{nx, L}),
        h1b, in.clo_go_bump(rest, x, st, L, r, pg, v, in.or_fr(U32.is_eq(c, nx), K.Mem(rest, nx), hnm), himfi, hfinx, h2))

def in.all_static_set_out(ps: List<&2, U32>, +m: Cr.Cir.Cells, +nx: U32, +v: Cr.Cir.Cell,
  +hnm: {K.Mem(ps, nx) == False{} : Bool}) ->
  {Hp.V.all.static(ps, Cr.Cir.Cells.set(m, nx, v)) == Hp.V.all.static(ps, m) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +hne = in.u32_ne_sym(p, nx, in.or_fl(U32.is_eq(p, nx), K.Mem(rest, nx), hnm))
      +ef0 = in.fd_set_ne(0n, m, nx, v, p, hne)
      +ehd = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, Cr.Cir.Cells.set(m, nx, v), p), Hp.Fd(0n, m, p), ef0)
      +etl = in.all_static_set_out(rest, m, nx, v, in.or_fr(U32.is_eq(p, nx), K.Mem(rest, nx), hnm))
      %Equal.sym(Bool, Hp.Fl(Cr.Cir.Cells.set(m, nx, v), p, Mc.F.static()), Hp.Fl(m, p, Mc.F.static()), ehd) :
        {Bool.and(_, Hp.V.all.static(rest, Cr.Cir.Cells.set(m, nx, v))) == Bool.and(Hp.Fl(m, p, Mc.F.static()), Hp.V.all.static(rest, m)) : Bool}
      Equal.cong(Bool, Bool, z => Hp.Fl(m, p, Mc.F.static()) && z, Hp.V.all.static(rest, Cr.Cir.Cells.set(m, nx, v)), Hp.V.all.static(rest, m), etl)

def in.st_ok_set_ne(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +v: Cr.Cir.Cell, +c: U32,
  +hne: {U32.is_eq(Lg.St.next(st), c) == False{} : Bool},
  +hvf: {Hp.V.in(x, st, L, Lg.St.next(st)) == False{} : Bool},
  +hpa: {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.st.ok(Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), c) == Hp.V.st.ok(Lg.St.cells(st), c) : Bool}:
  +m = Lg.St.cells(st)
  +nx = Lg.St.next(st)
  +m2 = Cr.Cir.Cells.set(m, nx, v)
  +ef0 = in.fd_set_ne(0n, m, nx, v, c, hne)
  +ep = in.ptrs_set_ne(m, nx, v, c, hne)
  +hnm = in.all_in_not_mem(Hp.Ptrs(m, c), x, st, L, nx, hpa, hvf)
  +eas = Equal.trans(Bool, Hp.V.all.static(Hp.Ptrs(m2, c), m2), Hp.V.all.static(Hp.Ptrs(m, c), m2), Hp.V.all.static(Hp.Ptrs(m, c), m),
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.static(z, m2), Hp.Ptrs(m2, c), Hp.Ptrs(m, c), ep),
    in.all_static_set_out(Hp.Ptrs(m, c), m, nx, v, hnm))
  %Equal.sym(Bool, Hp.V.all.static(Hp.Ptrs(m2, c), m2), Hp.V.all.static(Hp.Ptrs(m, c), m), eas) :
    {Bool.or(Bool.not(Hp.Fl(m2, c, Mc.F.static())), Bool.and(_, Bool.not(U32.is_zero(Hp.Tg(m2, c))) || Bool.not(U32.is_zero(Hp.Fv(m2, c))))) == Hp.V.st.ok(m, c) : Bool}
  Equal.cong(U32, Bool, f0 => Bool.not(U32.is_ne(U32.and(f0, Mc.F.static()), 0)) ||
    (Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(U32.and(f0, 63))) || Bool.not(U32.is_zero(U32.shrn(f0, 13n))))),
    Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0)

def in.cov_go_bump_same(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +v: Cr.Cir.Cell, +hs: List<&2, U32>,
  +hnm: {K.Mem(cs, Lg.St.next(st)) == False{} : Bool},
  +hvf: {Hp.V.in(x, st, L, Lg.St.next(st)) == False{} : Bool},
  +hclo: {Hp.Clo.go(cs, x, st, L) == True{} : Bool},
  +hcov: {Hp.Cov.go(cs, Lg.St.cells(st), hs) == True{} : Bool}) ->
  {Hp.Cov.go(cs, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v), hs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m = Lg.St.cells(st)
      +nx = Lg.St.next(st)
      +m2 = Cr.Cir.Cells.set(m, nx, v)
      +hne = in.u32_ne_sym(c, nx, in.or_fl(U32.is_eq(c, nx), K.Mem(rest, nx), hnm))
      +ef0 = in.fd_set_ne(0n, m, nx, v, c, hne)
      +hpa = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(m, c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +hclor = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(m, c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +a = Bool.not(Hp.Fl(m, c, Mc.F.build()))
      +b = Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)
      +d = Hp.V.st.ok(m, c)
      +hc3 = K.bool.and_l(a && b && d, Hp.Cov.go(rest, m, hs), hcov)
      +hcovr = K.bool.and_r(a && b && d, Hp.Cov.go(rest, m, hs), hcov)
      +hc2 = K.bool.and_l(a && b, d, hc3)
      +hd = K.bool.and_r(a && b, d, hc3)
      +ha = K.bool.and_l(a, b, hc2)
      +hb = K.bool.and_r(a, b, hc2)
      +ha2 = Equal.trans(Bool, Bool.not(Hp.Fl(m2, c, Mc.F.build())), a, True{},
        Equal.cong(U32, Bool, f0 => Bool.not(U32.is_ne(U32.and(f0, Mc.F.build()), 0)), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0), ha)
      +hb2 = Equal.trans(Bool, Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs, c), b, True{},
        Equal.cong(U32, Bool, f0 => U32.is_ne(U32.and(f0, Mc.F.static()), 0) || K.Mem(hs, c), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0), hb)
      +hd2 = Equal.trans(Bool, Hp.V.st.ok(m2, c), d, True{}, in.st_ok_set_ne(x, st, L, v, c, hne, hvf, hpa), hd)
      +h12 = K.bool.and_i(Bool.not(Hp.Fl(m2, c, Mc.F.build())), Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs, c), ha2, hb2)
      +h123 = K.bool.and_i(Bool.not(Hp.Fl(m2, c, Mc.F.build())) && (Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs, c)), Hp.V.st.ok(m2, c), h12, hd2)
      K.bool.and_i(Bool.not(Hp.Fl(m2, c, Mc.F.build())) && (Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m2, c),
        Hp.Cov.go(rest, m2, hs), h123,
        in.cov_go_bump_same(rest, x, st, L, v, hs, in.or_fr(U32.is_eq(c, nx), K.Mem(rest, nx), hnm), hvf, hclor, hcovr))

def in.cov_go_bump_wrap(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +v: Cr.Cir.Cell,
  +rl: Bool, +hs_old: List<&2, U32>, +hs_other: List<&2, U32>,
  +hnm: {K.Mem(cs, Lg.St.next(st)) == False{} : Bool},
  +hvf: {Hp.V.in(x, st, L, Lg.St.next(st)) == False{} : Bool},
  +hclo: {Hp.Clo.go(cs, x, st, L) == True{} : Bool},
  +hcov: {Hp.Cov.go(cs, Lg.St.cells(st), hs_old) == True{} : Bool}) ->
  {Hp.Cov.go(cs, Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v),
    Con{Lg.St.next(st), List.append(&2, U32, Bool.pick(List<&2, U32>, rl, hs_old, hs_other), Bool.pick(List<&2, U32>, rl, hs_other, hs_old))}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m = Lg.St.cells(st)
      +nx = Lg.St.next(st)
      +m2 = Cr.Cir.Cells.set(m, nx, v)
      +hs2 = {Con{nx, List.append(&2, U32, Bool.pick(List<&2, U32>, rl, hs_old, hs_other), Bool.pick(List<&2, U32>, rl, hs_other, hs_old))} : List<&2, U32>}
      +hne = in.u32_ne_sym(c, nx, in.or_fl(U32.is_eq(c, nx), K.Mem(rest, nx), hnm))
      +ef0 = in.fd_set_ne(0n, m, nx, v, c, hne)
      +hpa = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(m, c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +hclor = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(m, c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +a = Bool.not(Hp.Fl(m, c, Mc.F.build()))
      +b = Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs_old, c)
      +d = Hp.V.st.ok(m, c)
      +hc3 = K.bool.and_l(a && b && d, Hp.Cov.go(rest, m, hs_old), hcov)
      +hcovr = K.bool.and_r(a && b && d, Hp.Cov.go(rest, m, hs_old), hcov)
      +hc2 = K.bool.and_l(a && b, d, hc3)
      +hd = K.bool.and_r(a && b, d, hc3)
      +ha = K.bool.and_l(a, b, hc2)
      +hb = K.bool.and_r(a, b, hc2)
      +ha2 = Equal.trans(Bool, Bool.not(Hp.Fl(m2, c, Mc.F.build())), a, True{},
        Equal.cong(U32, Bool, f0 => Bool.not(U32.is_ne(U32.and(f0, Mc.F.build()), 0)), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0), ha)
      +hb2 = in.or_elim(Hp.Fl(m, c, Mc.F.static()), K.Mem(hs_old, c), {Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs2, c) == True{} : Bool}, hb,
        hst => K.bool.or_l(Hp.Fl(m2, c, Mc.F.static()), K.Mem(hs2, c),
          Equal.trans(Bool, Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), True{},
            Equal.cong(U32, Bool, f0 => U32.is_ne(U32.and(f0, Mc.F.static()), 0), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0), hst)),
        hmem =>
          +hmem2 = K.bool.case(rl, {K.Mem(List.append(&2, U32, Bool.pick(List<&2, U32>, rl, hs_old, hs_other), Bool.pick(List<&2, U32>, rl, hs_other, hs_old)), c) == True{} : Bool},
            ht => (%Equal.sym(Bool, rl, True{}, ht) : {K.Mem(List.append(&2, U32, Bool.pick(List<&2, U32>, _, hs_old, hs_other), Bool.pick(List<&2, U32>, _, hs_other, hs_old)), c) == True{} : Bool};
              in.mem_append_l(hs_old, hs_other, c, hmem)),
            hf => (%Equal.sym(Bool, rl, False{}, hf) : {K.Mem(List.append(&2, U32, Bool.pick(List<&2, U32>, _, hs_old, hs_other), Bool.pick(List<&2, U32>, _, hs_other, hs_old)), c) == True{} : Bool};
              in.mem_append_r(hs_other, hs_old, c, hmem)))
          K.bool.or_r(Hp.Fl(m2, c, Mc.F.static()), K.Mem(hs2, c),
            K.bool.or_r(U32.is_eq(nx, c), K.Mem(List.append(&2, U32, Bool.pick(List<&2, U32>, rl, hs_old, hs_other), Bool.pick(List<&2, U32>, rl, hs_other, hs_old)), c), hmem2)))
      +hd2 = Equal.trans(Bool, Hp.V.st.ok(m2, c), d, True{}, in.st_ok_set_ne(x, st, L, v, c, hne, hvf, hpa), hd)
      +h12 = K.bool.and_i(Bool.not(Hp.Fl(m2, c, Mc.F.build())), Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs2, c), ha2, hb2)
      +h123 = K.bool.and_i(Bool.not(Hp.Fl(m2, c, Mc.F.build())) && (Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs2, c)), Hp.V.st.ok(m2, c), h12, hd2)
      K.bool.and_i(Bool.not(Hp.Fl(m2, c, Mc.F.build())) && (Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs2, c)) && Hp.V.st.ok(m2, c),
        Hp.Cov.go(rest, m2, hs2), h123,
        in.cov_go_bump_wrap(rest, x, st, L, v, rl, hs_old, hs_other, in.or_fr(U32.is_eq(c, nx), K.Mem(rest, nx), hnm), hvf, hclor, hcovr))

def in.rstat_bump(+st: Cr.Cir.State, +r: Nat, +pg: U32, +v: Cr.Cir.Cell,
  +hfn: {U32.is_le(Lg.St.first(st), Lg.St.next(st)) == True{} : Bool},
  +hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool}) ->
  {R.Stat(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v)) ==
   Nat.add(R.Stat(st), Bool.pick(Nat, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0), 1n, 0n)) : Nat}:
  +nx = Lg.St.next(st)
  +fi = Lg.St.first(st)
  +m = Lg.St.cells(st)
  +s2 = R.Alloc.put(Lg.St.alloc(st, r, pg), nx, v)
  +m2 = Cr.Cir.Cells.set(m, nx, v)
  +ec = in.bump_cells_eq(st, r, pg, v)
  +en = in.bump_next_eq(st, r, pg, v)
  +efi = Equal.trans(U32, Lg.St.first(s2), Lg.St.first(Lg.St.alloc(st, r, pg)), fi,
    in.put_first(Lg.St.alloc(st, r, pg), nx, v), in.alloc_first(st, r, pg))
  +einc = in.u32_inc_nat(nx, 214748364, in.u32_lt_nat(nx, 214748364, hlt))
  +hfn_n = in.u32_le_nat(fi, nx, hfn)
  +emem = Equal.trans(Nat, R.Mem.cells(s2), Nat.sub(1n+U32.to_nat(nx), U32.to_nat(fi)), 1n+R.Mem.cells(st),
    Equal.trans(Nat, Nat.sub(U32.to_nat(Lg.St.next(s2)), U32.to_nat(Lg.St.first(s2))),
      Nat.sub(U32.to_nat(U32.inc(nx)), U32.to_nat(fi)), Nat.sub(1n+U32.to_nat(nx), U32.to_nat(fi)),
      Equal.trans(Nat, Nat.sub(U32.to_nat(Lg.St.next(s2)), U32.to_nat(Lg.St.first(s2))),
        Nat.sub(U32.to_nat(U32.inc(nx)), U32.to_nat(Lg.St.first(s2))),
        Nat.sub(U32.to_nat(U32.inc(nx)), U32.to_nat(fi)),
        Equal.cong(U32, Nat, z => Nat.sub(U32.to_nat(z), U32.to_nat(Lg.St.first(s2))), Lg.St.next(s2), U32.inc(nx), en),
        Equal.cong(U32, Nat, z => Nat.sub(U32.to_nat(U32.inc(nx)), U32.to_nat(z)), Lg.St.first(s2), fi, efi)),
      Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(fi)), U32.to_nat(U32.inc(nx)), 1n+U32.to_nat(nx), einc)),
    in.nat_sub_succ_l(U32.to_nat(fi), U32.to_nat(nx), hfn_n))
  +eadd = in.nat_sub_add(U32.to_nat(fi), U32.to_nat(nx), hfn_n)
  +hnxM = N.weaken(U32.to_nat(nx), U32.to_nat(214748364), in.u32_lt_nat(nx, 214748364, hlt))
  +hbf = N.le_rw_l(U32.to_nat(nx), Nat.add(U32.to_nat(fi), R.Mem.cells(st)), U32.to_nat(214748364),
    Equal.sym(Nat, Nat.add(U32.to_nat(fi), R.Mem.cells(st)), U32.to_nat(nx), eadd), hnxM)
  +hout = N.le_rw_l(U32.to_nat(nx), Nat.add(U32.to_nat(fi), R.Mem.cells(st)), U32.to_nat(nx),
    Equal.sym(Nat, Nat.add(U32.to_nat(fi), R.Mem.cells(st)), U32.to_nat(nx), eadd), N.le_refl(U32.to_nat(nx)))
  +efl = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, nx), Cr.Cir.Cell.get(0n, v), in.fd_set_eq(0n, m, nx, v))
  +e1 = Equal.trans(Nat, R.Stat.go(R.Mem.cells(s2), Lg.St.cells(s2), Lg.St.first(s2)),
    R.Stat.go(1n+R.Mem.cells(st), m2, fi),
    Nat.add(R.Stat.go(R.Mem.cells(st), m2, fi), Bool.pick(Nat, Hp.Fl(m2, nx, Mc.F.static()), 1n, 0n)),
    Equal.trans(Nat, R.Stat.go(R.Mem.cells(s2), Lg.St.cells(s2), Lg.St.first(s2)),
      R.Stat.go(1n+R.Mem.cells(st), Lg.St.cells(s2), Lg.St.first(s2)), R.Stat.go(1n+R.Mem.cells(st), m2, fi),
      Equal.cong(Nat, Nat, z => R.Stat.go(z, Lg.St.cells(s2), Lg.St.first(s2)), R.Mem.cells(s2), 1n+R.Mem.cells(st), emem),
      Equal.trans(Nat, R.Stat.go(1n+R.Mem.cells(st), Lg.St.cells(s2), Lg.St.first(s2)),
        R.Stat.go(1n+R.Mem.cells(st), m2, Lg.St.first(s2)), R.Stat.go(1n+R.Mem.cells(st), m2, fi),
        Equal.cong(Cr.Cir.Cells, Nat, z => R.Stat.go(1n+R.Mem.cells(st), z, Lg.St.first(s2)), Lg.St.cells(s2), m2, ec),
        Equal.cong(U32, Nat, z => R.Stat.go(1n+R.Mem.cells(st), m2, z), Lg.St.first(s2), fi, efi))),
    in.stat_go_snoc(R.Mem.cells(st), m2, fi, nx, 214748364, hnxM, eadd))
  +e2 = Equal.trans(Nat,
    Nat.add(R.Stat.go(R.Mem.cells(st), m2, fi), Bool.pick(Nat, Hp.Fl(m2, nx, Mc.F.static()), 1n, 0n)),
    Nat.add(R.Stat.go(R.Mem.cells(st), m, fi), Bool.pick(Nat, Hp.Fl(m2, nx, Mc.F.static()), 1n, 0n)),
    Nat.add(R.Stat(st), Bool.pick(Nat, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0), 1n, 0n)),
    Equal.cong(Nat, Nat, z => Nat.add(z, Bool.pick(Nat, Hp.Fl(m2, nx, Mc.F.static()), 1n, 0n)),
      R.Stat.go(R.Mem.cells(st), m2, fi), R.Stat.go(R.Mem.cells(st), m, fi),
      in.stat_go_set_above(R.Mem.cells(st), m, fi, nx, v, 214748364, hbf, hout)),
    Equal.cong(Bool, Nat, z => Nat.add(R.Stat(st), Bool.pick(Nat, z, 1n, 0n)),
      Hp.Fl(m2, nx, Mc.F.static()), U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0), efl))
  Equal.trans(Nat, R.Stat(s2),
    Nat.add(R.Stat.go(R.Mem.cells(st), m2, fi), Bool.pick(Nat, Hp.Fl(m2, nx, Mc.F.static()), 1n, 0n)),
    Nat.add(R.Stat(st), Bool.pick(Nat, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0), 1n, 0n)), e1, e2)

# V.tm step for binary Tup (hv = 1866 or 842) and App (hv = 72)
def in.vtm_tup_step(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +hv: U32, +av: U32, +bv: U32, +ta: Bk.Term, +tb: Bk.Term,
  +hnz: {U32.is_zero(nx) == False{} : Bool},
  +ef0: {Hp.Fd(0n, m, nx) == hv : U32},
  +ef2: {Hp.Fd(2n, m, nx) == av : U32},
  +ef3: {Hp.Fd(3n, m, nx) == bv : U32},
  +etg: {U32.and(hv, 63) == 10 : U32},
  +eqn: {U32.and(U32.shrn(hv, 6n), 3) == 1 : U32},
  +enbd: {U32.is_ne(U32.and(hv, Mc.F.build()), 0) == False{} : Bool},
  +edata: {U32.is_ne(U32.and(hv, Mc.F.data()), 0) == True{} : Bool},
  +efv0: {U32.shrn(hv, 13n) == 0 : U32},
  +hst: {Hp.V.st.ok(m, nx) == True{} : Bool},
  +hfva: {Hp.Fv(m, av) == 0 : U32},
  +hfvb: {Hp.Fv(m, bv) == 0 : U32},
  +htma: {Hp.V.tm(g, x, m, av, 0n) == Some{ta} : Maybe<&2, Bk.Term>},
  +htmb: {Hp.V.tm(g, x, m, bv, 0n) == Some{tb} : Maybe<&2, Bk.Term>},
  +hda: {El.Term.is_data(ta) == True{} : Bool},
  +hdb: {El.Term.is_data(tb) == True{} : Bool},
  +hva: {El.Eval.vals(Hp.Cx.ds(x), ta, False{}) == True{} : Bool},
  +hvb: {El.Eval.vals(Hp.Cx.ds(x), tb, False{}) == True{} : Bool}) ->
  {Hp.V.tm(1n+g, x, m, nx, 0n) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb}} : Maybe<&2, Bk.Term>}:
  +t = {Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb} : Bk.Term}
  +etgm = Equal.trans(U32, Hp.Tg(m, nx), U32.and(hv, 63), 10, Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m, nx), hv, ef0), etg)
  +eqnm = Equal.trans(U32, Hp.Qn(m, nx), U32.and(U32.shrn(hv, 6n), 3), 1, Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3), Hp.Fd(0n, m, nx), hv, ef0), eqn)
  +efvm = Equal.trans(U32, Hp.Fv(m, nx), U32.shrn(hv, 13n), 0, Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m, nx), hv, ef0), efv0)
  +enbdm = Equal.trans(Bool, Hp.Fl(m, nx, Mc.F.build()), U32.is_ne(U32.and(hv, Mc.F.build()), 0), False{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m, nx), hv, ef0), enbd)
  +edatam = Equal.trans(Bool, Hp.Fl(m, nx, Mc.F.data()), U32.is_ne(U32.and(hv, Mc.F.data()), 0), True{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.data()), 0), Hp.Fd(0n, m, nx), hv, ef0), edata)
  +hisd = K.bool.and_i(El.Term.is_data(ta), El.Term.is_data(tb), hda, hdb)
  +hval = K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), ta, False{}), El.Eval.vals(Hp.Cx.ds(x), tb, False{}), hva, hvb)
  +hchk_a = Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m, nx, Mc.F.build()), False{}, enbdm)
  +hchk_b = Equal.trans(Bool, Hp.V.beq(Hp.Fl(m, nx, Mc.F.data()), El.Term.is_data(t)), Hp.V.beq(True{}, True{}), True{},
    Equal.trans(Bool, Hp.V.beq(Hp.Fl(m, nx, Mc.F.data()), El.Term.is_data(t)), Hp.V.beq(True{}, El.Term.is_data(t)), Hp.V.beq(True{}, True{}),
      Equal.cong(Bool, Bool, z => Hp.V.beq(z, El.Term.is_data(t)), Hp.Fl(m, nx, Mc.F.data()), True{}, edatam),
      Equal.cong(Bool, Bool, z => Hp.V.beq(True{}, z), El.Term.is_data(t), True{}, hisd)), {==})
  +hchk_p = K.bool.or_r(Bool.not(Hp.Fl(m, nx, Mc.F.value())), El.Eval.vals(Hp.Cx.ds(x), t, False{}), hval)
  +hchk_q = Equal.cong(U32, Bool, z => U32.is_eq(z, 1), Hp.Qn(m, nx), 1, eqnm)
  +efvk = {(%Equal.sym(U32, Hp.Tg(m, nx), 10, etgm) :
      {U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, nx)), U32.from_nat(Hs.Tbl.bind(_, 2n)))),
        U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, nx)), U32.from_nat(Hs.Tbl.bind(_, 3n)))),
          Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(4n, m, nx)), U32.from_nat(Hs.Tbl.bind(_, 4n)))))) == 0 : U32};
    %Equal.sym(U32, Hp.Fd(2n, m, nx), av, ef2) : {U32.max(Mc.Img.down(Hp.Fv(m, _), 0), U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, nx)), 0), 0)) == 0 : U32};
    %Equal.sym(U32, Hp.Fd(3n, m, nx), bv, ef3) : {U32.max(Mc.Img.down(Hp.Fv(m, av), 0), U32.max(Mc.Img.down(Hp.Fv(m, _), 0), 0)) == 0 : U32};
    %Equal.sym(U32, Hp.Fv(m, av), 0, hfva) : {U32.max(Mc.Img.down(_, 0), U32.max(Mc.Img.down(Hp.Fv(m, bv), 0), 0)) == 0 : U32};
    %Equal.sym(U32, Hp.Fv(m, bv), 0, hfvb) : {U32.max(Mc.Img.down(0, 0), U32.max(Mc.Img.down(_, 0), 0)) == 0 : U32}; {==}) : {Hp.V.fv.kids(m, nx) == 0 : U32}}
  +hchk_fv = {(%Equal.sym(U32, Hp.Tg(m, nx), 10, etgm) :
      {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, nx)) || U32.is_eq(Hp.Fv(m, nx), Hp.V.fv.var(Hp.Fd(2n, m, nx))), U32.is_eq(Hp.Fv(m, nx), Hp.V.fv.kids(m, nx))) == True{} : Bool};
    %Equal.sym(U32, Hp.Fv(m, nx), 0, efvm) : {U32.is_eq(_, Hp.V.fv.kids(m, nx)) == True{} : Bool};
    %Equal.sym(U32, Hp.V.fv.kids(m, nx), 0, efvk) : {U32.is_eq(0, _) == True{} : Bool}; {==}) : {Hp.V.fv.ok(m, nx) == True{} : Bool}}
  +hchk2 = K.bool.and_i(Bool.not(Hp.Fl(m, nx, Mc.F.build())), Hp.V.beq(Hp.Fl(m, nx, Mc.F.data()), El.Term.is_data(t)), hchk_a, hchk_b)
  +hchk3 = K.bool.and_i(Bool.not(Hp.Fl(m, nx, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, nx, Mc.F.data()), El.Term.is_data(t)),
    Bool.not(Hp.Fl(m, nx, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), hchk2, hchk_p)
  +hchk4 = K.bool.and_i(Bool.not(Hp.Fl(m, nx, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, nx, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, nx, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), Hp.V.q.ok(Hp.Qn(m, nx), t), hchk3, hchk_q)
  +hchk5 = K.bool.and_i(Bool.not(Hp.Fl(m, nx, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, nx, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, nx, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, nx), t), True{}, hchk4, {==})
  +hchk6 = K.bool.and_i(Bool.not(Hp.Fl(m, nx, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, nx, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, nx, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, nx), t) && True{}, Hp.V.fv.ok(m, nx), hchk5, hchk_fv)
  +hchk = K.bool.and_i(Bool.not(Hp.Fl(m, nx, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, nx, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, nx, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, nx), t) && True{} && Hp.V.fv.ok(m, nx),
    Hp.V.st.ok(m, nx), hchk6, hst)
  +ebld = {(%Equal.sym(U32, Hp.Tg(m, nx), 10, etgm) :
      {Hp.V.build(U32.to_nat(_), x, m, nx, 0n, Hp.V.quan(Hp.Qn(m, nx)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nx), e),
        e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nx), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nx), e)) == Some{t} : Maybe<&2, Bk.Term>};
    %Equal.sym(U32, Hp.Qn(m, nx), 1, eqnm) :
      {Hp.V.mk2(a => b => Bk.Term.Tup{Hp.V.quan(_), a, b}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nx), 0n), Hp.V.tm(g, x, m, Hp.Fd(3n, m, nx), 0n)) == Some{t} : Maybe<&2, Bk.Term>};
    %Equal.sym(U32, Hp.Fd(2n, m, nx), av, ef2) :
      {Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Hp.V.tm(g, x, m, _, 0n), Hp.V.tm(g, x, m, Hp.Fd(3n, m, nx), 0n)) == Some{t} : Maybe<&2, Bk.Term>};
    %Equal.sym(U32, Hp.Fd(3n, m, nx), bv, ef3) :
      {Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Hp.V.tm(g, x, m, av, 0n), Hp.V.tm(g, x, m, _, 0n)) == Some{t} : Maybe<&2, Bk.Term>};
    %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, av, 0n), Some{ta}, htma) :
      {Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, _, Hp.V.tm(g, x, m, bv, 0n)) == Some{t} : Maybe<&2, Bk.Term>};
    %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, bv, 0n), Some{tb}, htmb) :
      {Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Some{ta}, _) == Some{t} : Maybe<&2, Bk.Term>}; {==}) :
    {Hp.V.build(U32.to_nat(Hp.Tg(m, nx)), x, m, nx, 0n, Hp.V.quan(Hp.Qn(m, nx)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nx), e),
      e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nx), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nx), e)) == Some{t} : Maybe<&2, Bk.Term>}}
  %Equal.sym(Bool, U32.is_zero(nx), False{}, hnz) :
    {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, nx)), x, m, nx, 0n, Hp.V.quan(Hp.Qn(m, nx)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nx), e),
      e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nx), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nx), e)), x, m, nx, 0n) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.build(U32.to_nat(Hp.Tg(m, nx)), x, m, nx, 0n, Hp.V.quan(Hp.Qn(m, nx)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nx), e),
      e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nx), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nx), e)), Some{t}, ebld) :
    {Hp.V.keep(False{}, _, x, m, nx, 0n) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Bool, Hp.V.chk(x, m, nx, 0n, t), True{}, hchk) : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
  {==}

def in.vtm_app_step(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +nx: U32, +av: U32, +bv: U32, +ta: Bk.Term, +tb: Bk.Term,
  +hnz: {U32.is_zero(nx) == False{} : Bool},
  +ef0: {Hp.Fd(0n, m, nx) == 72 : U32},
  +ef2: {Hp.Fd(2n, m, nx) == av : U32},
  +ef3: {Hp.Fd(3n, m, nx) == bv : U32},
  +hfva: {Hp.Fv(m, av) == 0 : U32},
  +hfvb: {Hp.Fv(m, bv) == 0 : U32},
  +htma: {Hp.V.tm(g, x, m, av, 0n) == Some{ta} : Maybe<&2, Bk.Term>},
  +htmb: {Hp.V.tm(g, x, m, bv, 0n) == Some{tb} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tm(1n+g, x, m, nx, 0n) == Some{Bk.Term.App{Bk.Quan.Q1{}, ta, tb}} : Maybe<&2, Bk.Term>}:
  +t = {Bk.Term.App{Bk.Quan.Q1{}, ta, tb} : Bk.Term}
  +etgm = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m, nx), 72, ef0)
  +eqnm = Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3), Hp.Fd(0n, m, nx), 72, ef0)
  +efvm = Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m, nx), 72, ef0)
  +efvk = {(%Equal.sym(U32, Hp.Tg(m, nx), 8, etgm) :
      {U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, nx)), U32.from_nat(Hs.Tbl.bind(_, 2n)))),
        U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, nx)), U32.from_nat(Hs.Tbl.bind(_, 3n)))),
          Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(4n, m, nx)), U32.from_nat(Hs.Tbl.bind(_, 4n)))))) == 0 : U32};
    %Equal.sym(U32, Hp.Fd(2n, m, nx), av, ef2) : {U32.max(Mc.Img.down(Hp.Fv(m, _), 0), U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, nx)), 0), 0)) == 0 : U32};
    %Equal.sym(U32, Hp.Fd(3n, m, nx), bv, ef3) : {U32.max(Mc.Img.down(Hp.Fv(m, av), 0), U32.max(Mc.Img.down(Hp.Fv(m, _), 0), 0)) == 0 : U32};
    %Equal.sym(U32, Hp.Fv(m, av), 0, hfva) : {U32.max(Mc.Img.down(_, 0), U32.max(Mc.Img.down(Hp.Fv(m, bv), 0), 0)) == 0 : U32};
    %Equal.sym(U32, Hp.Fv(m, bv), 0, hfvb) : {U32.max(Mc.Img.down(0, 0), U32.max(Mc.Img.down(_, 0), 0)) == 0 : U32}; {==}) : {Hp.V.fv.kids(m, nx) == 0 : U32}}
  +hchk = {(%Equal.sym(U32, Hp.Fd(0n, m, nx), 72, ef0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), False{}) &&
       (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
       U32.is_eq(U32.and(U32.shrn(_, 6n), 3), 1) && True{} &&
       Bool.pick(Bool, U32.is_zero(U32.and(_, 63)), U32.is_zero(U32.shrn(_, 13n)) || U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.var(Hp.Fd(2n, m, nx))), U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.kids(m, nx))) &&
       (Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) || (Hp.V.all.static(Hp.Ptrs(m, nx), m) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n)))))) == True{} : Bool};
    %Equal.sym(U32, Hp.V.fv.kids(m, nx), 0, efvk) : {U32.is_eq(0, _) && True{} == True{} : Bool}; {==}) : {Hp.V.chk(x, m, nx, 0n, t) == True{} : Bool}}
  +ebld = {(%Equal.sym(U32, Hp.Tg(m, nx), 8, etgm) :
      {Hp.V.build(U32.to_nat(_), x, m, nx, 0n, Hp.V.quan(Hp.Qn(m, nx)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nx), e),
        e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nx), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nx), e)) == Some{t} : Maybe<&2, Bk.Term>};
    %Equal.sym(U32, Hp.Qn(m, nx), 1, eqnm) :
      {Hp.V.mk2(a => b => Bk.Term.App{Hp.V.quan(_), a, b}, Hp.V.tm(g, x, m, Hp.Fd(2n, m, nx), 0n), Hp.V.tm(g, x, m, Hp.Fd(3n, m, nx), 0n)) == Some{t} : Maybe<&2, Bk.Term>};
    %Equal.sym(U32, Hp.Fd(2n, m, nx), av, ef2) :
      {Hp.V.mk2(a => b => Bk.Term.App{Bk.Quan.Q1{}, a, b}, Hp.V.tm(g, x, m, _, 0n), Hp.V.tm(g, x, m, Hp.Fd(3n, m, nx), 0n)) == Some{t} : Maybe<&2, Bk.Term>};
    %Equal.sym(U32, Hp.Fd(3n, m, nx), bv, ef3) :
      {Hp.V.mk2(a => b => Bk.Term.App{Bk.Quan.Q1{}, a, b}, Hp.V.tm(g, x, m, av, 0n), Hp.V.tm(g, x, m, _, 0n)) == Some{t} : Maybe<&2, Bk.Term>};
    %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, av, 0n), Some{ta}, htma) :
      {Hp.V.mk2(a => b => Bk.Term.App{Bk.Quan.Q1{}, a, b}, _, Hp.V.tm(g, x, m, bv, 0n)) == Some{t} : Maybe<&2, Bk.Term>};
    %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, bv, 0n), Some{tb}, htmb) :
      {Hp.V.mk2(a => b => Bk.Term.App{Bk.Quan.Q1{}, a, b}, Some{ta}, _) == Some{t} : Maybe<&2, Bk.Term>}; {==}) :
    {Hp.V.build(U32.to_nat(Hp.Tg(m, nx)), x, m, nx, 0n, Hp.V.quan(Hp.Qn(m, nx)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nx), e),
      e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nx), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nx), e)) == Some{t} : Maybe<&2, Bk.Term>}}
  %Equal.sym(Bool, U32.is_zero(nx), False{}, hnz) :
    {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, nx)), x, m, nx, 0n, Hp.V.quan(Hp.Qn(m, nx)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nx), e),
      e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nx), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nx), e)), x, m, nx, 0n) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.build(U32.to_nat(Hp.Tg(m, nx)), x, m, nx, 0n, Hp.V.quan(Hp.Qn(m, nx)), e => Hp.V.tm(g, x, m, Hp.Fd(2n, m, nx), e),
      e => Hp.V.tm(g, x, m, Hp.Fd(3n, m, nx), e), e => Hp.V.tm(g, x, m, Hp.Fd(4n, m, nx), e)), Some{t}, ebld) :
    {Hp.V.keep(False{}, _, x, m, nx, 0n) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Bool, Hp.V.chk(x, m, nx, 0n, t), True{}, hchk) : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
  {==}

# Helper: V.rc and V.cells of a fresh binary node (mask = 3, bind = 0, not BUILD)
def in.vrc_bin_step(+g: Nat, +m: Cr.Cir.Cells, +nx: U32, +tg: U32, +av: U32, +bv: U32,
  +etg: {Hp.Tg(m, nx) == tg : U32},
  +emk: {Hp.V.mask(m, nx) == 3 : U32},
  +ef2: {Hp.Fd(2n, m, nx) == av : U32},
  +ef3: {Hp.Fd(3n, m, nx) == bv : U32},
  +etz: {U32.is_zero(tg) == False{} : Bool},
  +eb2: {Hs.Tbl.bind(tg, 2n) == 0n : Nat},
  +eb3: {Hs.Tbl.bind(tg, 3n) == 0n : Nat},
  +hrca: {Hp.V.rc(g, m, av, 0n) == True{} : Bool},
  +hrcb: {Hp.V.rc(g, m, bv, 0n) == True{} : Bool}) -> {Hp.V.rc(1n+g, m, nx, 0n) == True{} : Bool}:
  %Equal.sym(U32, Hp.V.mask(m, nx), 3, emk) :
    {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, nx)), U32.is_zero(Hp.Fv(m, nx)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, nx)), 0n),
      Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(g, m, Hp.Fd(2n, m, nx), Nat.add(0n, Hs.Tbl.bind(Hp.Tg(m, nx), 2n)))) &&
      Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(g, m, Hp.Fd(3n, m, nx), Nat.add(0n, Hs.Tbl.bind(Hp.Tg(m, nx), 3n)))) &&
      Hp.V.rc.kid(U32.and(_, 4), Hp.V.rc(g, m, Hp.Fd(4n, m, nx), Nat.add(0n, Hs.Tbl.bind(Hp.Tg(m, nx), 4n))))) == True{} : Bool}
  %Equal.sym(U32, Hp.Tg(m, nx), tg, etg) :
    {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, nx)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, nx)), 0n),
      Hp.V.rc(g, m, Hp.Fd(2n, m, nx), Hs.Tbl.bind(_, 2n)) && Hp.V.rc(g, m, Hp.Fd(3n, m, nx), Hs.Tbl.bind(_, 3n)) && True{}) == True{} : Bool}
  %Equal.sym(Bool, U32.is_zero(tg), False{}, etz) :
    {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, nx)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, nx)), 0n),
      Hp.V.rc(g, m, Hp.Fd(2n, m, nx), Hs.Tbl.bind(tg, 2n)) && Hp.V.rc(g, m, Hp.Fd(3n, m, nx), Hs.Tbl.bind(tg, 3n)) && True{}) == True{} : Bool}
  %Equal.sym(Nat, Hs.Tbl.bind(tg, 2n), 0n, eb2) : {Hp.V.rc(g, m, Hp.Fd(2n, m, nx), _) && Hp.V.rc(g, m, Hp.Fd(3n, m, nx), Hs.Tbl.bind(tg, 3n)) && True{} == True{} : Bool}
  %Equal.sym(Nat, Hs.Tbl.bind(tg, 3n), 0n, eb3) : {Hp.V.rc(g, m, Hp.Fd(2n, m, nx), 0n) && Hp.V.rc(g, m, Hp.Fd(3n, m, nx), _) && True{} == True{} : Bool}
  %Equal.sym(U32, Hp.Fd(2n, m, nx), av, ef2) : {Hp.V.rc(g, m, _, 0n) && Hp.V.rc(g, m, Hp.Fd(3n, m, nx), 0n) && True{} == True{} : Bool}
  %Equal.sym(U32, Hp.Fd(3n, m, nx), bv, ef3) : {Hp.V.rc(g, m, av, 0n) && Hp.V.rc(g, m, _, 0n) && True{} == True{} : Bool}
  K.bool.and_i(Hp.V.rc(g, m, av, 0n) && Hp.V.rc(g, m, bv, 0n), True{}, K.bool.and_i(Hp.V.rc(g, m, av, 0n), Hp.V.rc(g, m, bv, 0n), hrca, hrcb), {==})

def in.vcells_bin_step(+g: Nat, +m: Cr.Cir.Cells, +nx: U32, +av: U32, +bv: U32,
  +emk: {Hp.V.mask(m, nx) == 3 : U32},
  +ef2: {Hp.Fd(2n, m, nx) == av : U32},
  +ef3: {Hp.Fd(3n, m, nx) == bv : U32}) ->
  {Hp.V.cells(1n+g, m, nx) == Con{nx, List.append(&2, U32, Hp.V.cells(g, m, av), Hp.V.cells(g, m, bv))} : List<&2, U32>}:
  %Equal.sym(U32, Hp.V.mask(m, nx), 3, emk) :
    {Con{nx, Hp.V.app(U32.and(_, 1), Hp.V.cells(g, m, Hp.Fd(2n, m, nx)),
      Hp.V.app(U32.and(_, 2), Hp.V.cells(g, m, Hp.Fd(3n, m, nx)),
        Hp.V.app(U32.and(_, 4), Hp.V.cells(g, m, Hp.Fd(4n, m, nx)), [])))} ==
     Con{nx, List.append(&2, U32, Hp.V.cells(g, m, av), Hp.V.cells(g, m, bv))} : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(2n, m, nx), av, ef2) :
    {Con{nx, List.append(&2, U32, Hp.V.cells(g, m, _), List.append(&2, U32, Hp.V.cells(g, m, Hp.Fd(3n, m, nx)), []))} ==
     Con{nx, List.append(&2, U32, Hp.V.cells(g, m, av), Hp.V.cells(g, m, bv))} : List<&2, U32>}
  %Equal.sym(U32, Hp.Fd(3n, m, nx), bv, ef3) :
    {Con{nx, List.append(&2, U32, Hp.V.cells(g, m, av), List.append(&2, U32, Hp.V.cells(g, m, _), []))} ==
     Con{nx, List.append(&2, U32, Hp.V.cells(g, m, av), Hp.V.cells(g, m, bv))} : List<&2, U32>}
  Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{nx, List.append(&2, U32, Hp.V.cells(g, m, av), z)},
    List.append(&2, U32, Hp.V.cells(g, m, bv), []), Hp.V.cells(g, m, bv), in.append_nil(Hp.V.cells(g, m, bv)))

# Lemma 9A: Bump a STATIC Tup(Q1, av, bv) cell (hv = 1866)
def in.cnt_go_bump_static(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +nx: U32, +av: U32, +bv: U32,
  +hnm: {K.Mem(cs, nx) == False{} : Bool},
  +hnmL: {K.Mem(L, nx) == False{} : Bool},
  +hsta: {Hp.Fl(m, av, Mc.F.static()) == True{} : Bool},
  +hstb: {Hp.Fl(m, bv, Mc.F.static()) == True{} : Bool},
  +hcnt: {Hp.Cnt.go(cs, m, L, rs) == True{} : Bool}) ->
  {Hp.Cnt.go(cs, Cr.Cir.Cells.set(m, nx, Cr.Cir.Cell{1866, 1, av, bv, 0}), Con{nx, L}, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +v = {Cr.Cir.Cell{1866, 1, av, bv, 0} : Cr.Cir.Cell}
      +m2 = Cr.Cir.Cells.set(m, nx, v)
      +hne = in.u32_ne_sym(c, nx, in.or_fl(U32.is_eq(c, nx), K.Mem(rest, nx), hnm))
      +ef0 = in.fd_set_ne(0n, m, nx, v, c, hne)
      +ef1 = in.fd_set_ne(1n, m, nx, v, c, hne)
      +evc = Equal.cong(U32, Bool, f0 => U32.is_lt(U32.and(f0, 63), 19) && Bool.not(U32.is_ne(U32.and(f0, Mc.F.static()), 0)) &&
        Bool.not(U32.is_ne(U32.and(f0, Mc.F.build()), 0)), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0)
      +hd = K.bool.and_l(Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +tl = K.bool.and_r(Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +hd2 = K.bool.case(Hp.V.counted(m, c),
        {Bool.not(Hp.V.counted(m2, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs, c))) == True{} : Bool},
        ht =>
          +hns = in.not_t_inv(Hp.Fl(m, c, Mc.F.static()),
            K.bool.and_r(U32.is_lt(Hp.Tg(m, c), 19), Bool.not(Hp.Fl(m, c, Mc.F.static())),
              K.bool.and_l(U32.is_lt(Hp.Tg(m, c), 19) && Bool.not(Hp.Fl(m, c, Mc.F.static())), Bool.not(Hp.Fl(m, c, Mc.F.build())), ht)))
          +hnea = K.bool.case(U32.is_eq(av, c), {U32.is_eq(av, c) == False{} : Bool},
            he => K.bool.tf2({U32.is_eq(av, c) == False{} : Bool}, Hp.Fl(m, c, Mc.F.static()),
              Equal.trans(Bool, Hp.Fl(m, c, Mc.F.static()), Hp.Fl(m, av, Mc.F.static()), True{},
                Equal.cong(U32, Bool, z => Hp.Fl(m, z, Mc.F.static()), c, av, Equal.sym(U32, av, c, in.u32_eq_ok(av, c, he))), hsta), hns),
            hf => hf)
          +hneb = K.bool.case(U32.is_eq(bv, c), {U32.is_eq(bv, c) == False{} : Bool},
            he => K.bool.tf2({U32.is_eq(bv, c) == False{} : Bool}, Hp.Fl(m, c, Mc.F.static()),
              Equal.trans(Bool, Hp.Fl(m, c, Mc.F.static()), Hp.Fl(m, bv, Mc.F.static()), True{},
                Equal.cong(U32, Bool, z => Hp.Fl(m, z, Mc.F.static()), c, bv, Equal.sym(U32, bv, c, in.u32_eq_ok(bv, c, he))), hstb), hns),
            hf => hf)
          +epnx = {(%Equal.sym(U32, Hp.Fd(0n, m2, nx), 1866, in.fd_set_eq(0n, m, nx, v)) :
              {Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
                U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 57344), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 1), Hp.Fd(2n, m2, nx),
                Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
                  U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 57344), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 2), Hp.Fd(3n, m2, nx),
                  Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
                    U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 57344), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 4), Hp.Fd(4n, m2, nx), []))) == [av, bv] : List<&2, U32>};
            %Equal.sym(U32, Hp.Fd(2n, m2, nx), av, in.fd_set_eq(2n, m, nx, v)) : {Con{_, Con{Hp.Fd(3n, m2, nx), []}} == [av, bv] : List<&2, U32>};
            %Equal.sym(U32, Hp.Fd(3n, m2, nx), bv, in.fd_set_eq(3n, m, nx, v)) : {Con{av, Con{_, []}} == [av, bv] : List<&2, U32>}; {==}) :
            {Hp.Ptrs(m2, nx) == [av, bv] : List<&2, U32>}}
          +eocc = Equal.trans(Nat, Hp.V.occ(Hp.Ptrs(m2, nx), c), Hp.V.occ([av, bv], c), 0n,
            Equal.cong(List<&2, U32>, Nat, z => Hp.V.occ(z, c), Hp.Ptrs(m2, nx), [av, bv], epnx),
            {(%Equal.sym(Bool, U32.is_eq(av, c), False{}, hnea) : {Nat.add(Bool.pick(Nat, _, 1n, 0n), Nat.add(Bool.pick(Nat, U32.is_eq(bv, c), 1n, 0n), 0n)) == 0n : Nat};
              %Equal.sym(Bool, U32.is_eq(bv, c), False{}, hneb) : {Nat.add(Bool.pick(Nat, _, 1n, 0n), 0n) == 0n : Nat}; {==}) : {Hp.V.occ([av, bv], c) == 0n : Nat}})
          +erefs = Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(m2, nx), c), Hp.V.refs(L, m2, c)), Hp.V.refs(L, m2, c), Hp.V.refs(L, m, c),
            Equal.cong(Nat, Nat, z => Nat.add(z, Hp.V.refs(L, m2, c)), Hp.V.occ(Hp.Ptrs(m2, nx), c), 0n, eocc),
            in.refs_set_out(L, m, nx, v, c, hnmL))
          +heq0 = {(%ht : {Bool.not(_) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))) == True{} : Bool}; hd) :
            {Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))) == True{} : Bool}}
          +heq2 = Equal.trans(Bool, Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs, c))),
            Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))), True{},
            Equal.trans(Bool, Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs, c))),
              Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs, c))),
              Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))),
              Equal.cong(U32, Bool, z => Nat.is_eq(U32.to_nat(z), Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs, c))), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1),
              Equal.cong(Nat, Bool, z => Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(z, Hp.Rt.count(rs, c))), Hp.V.refs(Con{nx, L}, m2, c), Hp.V.refs(L, m, c), erefs)),
            heq0)
          K.bool.or_r(Bool.not(Hp.V.counted(m2, c)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs, c))), heq2),
        hf =>
          +hf2 = Equal.trans(Bool, Hp.V.counted(m2, c), Hp.V.counted(m, c), False{}, evc, hf)
          K.bool.or_l(Bool.not(Hp.V.counted(m2, c)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs, c))),
            Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.counted(m2, c), False{}, hf2)))
      K.bool.and_i(Bool.not(Hp.V.counted(m2, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs, c))),
        Hp.Cnt.go(rest, m2, Con{nx, L}, rs), hd2,
        in.cnt_go_bump_static(rest, m, L, rs, nx, av, bv, in.or_fr(U32.is_eq(c, nx), K.Mem(rest, nx), hnm), hnmL, hsta, hstb, tl))

type in.BumpStaticRes<-x: Hp.Cx, -st: Cr.Cir.State, -L: List<&2, U32>, -cl: U32, -tl: Bk.Term,
  -r: Nat, -pg: U32, -av: U32, -bv: U32, -ta: Bk.Term, -tb: Bk.Term> is Data:
  in.BumpStaticRes{
    hh:     {Hp.H(x, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0}), Con{Lg.St.next(st), L}, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool},
    sc:     in.StatCell<x, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0}), Con{Lg.St.next(st), L}, Lg.St.next(st), Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb}>,
    rstat:  {R.Stat(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0})) == 1n+R.Stat(st) : Nat},
    vstat:  {Hp.V.stat(Con{Lg.St.next(st), L}, Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0}))) == 1n+Hp.V.stat(L, Lg.St.cells(st)) : Nat},
    cached: {in.cached(256n, Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0})), 16) == in.cached(256n, Lg.St.cells(st), 16) : Nat},
    hfr:    {Lg.Reg(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0}), Mc.R.free()) == Some{0} : Maybe<&2, U32>},
    enx:    {U32.to_nat(Lg.St.next(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0}))) == 1n+U32.to_nat(Lg.St.next(st)) : Nat},
    efvcl:  {Hp.Fv(Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0})), cl) == Hp.Fv(Lg.St.cells(st), cl) : U32}
  }

def in.vcells_mem_self(+g: Nat, +m: Cr.Cir.Cells, +cl: U32, hg: N.Le(1n, g)) -> {K.Mem(Hp.V.cells(g, m, cl), cl) == True{} : Bool}:
  match g:
    case 0n:
      Empty.absurd({K.Mem([], cl) == True{} : Bool}, hg)
    case 1n+p:
      +mk = Hp.V.mask(m, cl)
      K.bool.or_l(U32.is_eq(cl, cl), K.Mem(Hp.V.app(U32.and(mk, 1), Hp.V.cells(p, m, Hp.Fd(2n, m, cl)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(p, m, Hp.Fd(3n, m, cl)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(p, m, Hp.Fd(4n, m, cl)), []))), cl), in.u32_eq_refl(cl))

def in.vcells_ne_of_not_mem(+g: Nat, +m: Cr.Cir.Cells, +cl: U32, +nx: U32, +hg: N.Le(1n, g),
  +hnm: {K.Mem(Hp.V.cells(g, m, cl), nx) == False{} : Bool}) -> {U32.is_eq(nx, cl) == False{} : Bool}:
  K.bool.case(U32.is_eq(nx, cl), {U32.is_eq(nx, cl) == False{} : Bool},
    ht => K.bool.tf2({U32.is_eq(nx, cl) == False{} : Bool}, K.Mem(Hp.V.cells(g, m, cl), nx),
      Equal.trans(Bool, K.Mem(Hp.V.cells(g, m, cl), nx), K.Mem(Hp.V.cells(g, m, cl), cl), True{},
        Equal.cong(U32, Bool, z => K.Mem(Hp.V.cells(g, m, cl), z), nx, cl, in.u32_eq_ok(nx, cl, ht)),
        in.vcells_mem_self(g, m, cl, hg)), hnm),
    hf => hf)

def in.vcells_head_in(+g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32,
  hg: N.Le(1n, g), +hall: {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), cl), x, st, L) == True{} : Bool}) ->
  {Hp.V.in(x, st, L, cl) == True{} : Bool}:
  match g:
    case 0n:
      Empty.absurd({Hp.V.in(x, st, L, cl) == True{} : Bool}, hg)
    case 1n+p:
      +m = Lg.St.cells(st)
      +mk = Hp.V.mask(m, cl)
      K.bool.and_l(Hp.V.in(x, st, L, cl), Hp.V.all.in(Hp.V.app(U32.and(mk, 1), Hp.V.cells(p, m, Hp.Fd(2n, m, cl)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(p, m, Hp.Fd(3n, m, cl)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(p, m, Hp.Fd(4n, m, cl)), []))), x, st, L), hall)

def in.bump_static_tup.of(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +r: Nat, +pg: U32, +av: U32, +bv: U32, +ta: Bk.Term, +tb: Bk.Term,
  +hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool},
  +hstat_le: N.Le(1n+Hp.V.stat(L, Lg.St.cells(st)), 6144n),
  +hda: {El.Term.is_data(ta) == True{} : Bool}, +hdb: {El.Term.is_data(tb) == True{} : Bool},
  +hva: {El.Eval.vals(Hp.Cx.ds(x), ta, False{}) == True{} : Bool}, +hvb: {El.Eval.vals(Hp.Cx.ds(x), tb, False{}) == True{} : Bool},
  hp: in.H1Parts<x, st, L, cl, tl>,
  bb: in.BumpBase<x, st, L, r, pg, Cr.Cir.Cell{1866, 1, av, bv, 0}>,
  sa: in.StatCell<x, st, L, av, ta>,
  sb: in.StatCell<x, st, L, bv, tb>) ->
  in.BumpStaticRes<x, st, L, cl, tl, r, pg, av, bv, ta, tb>:
  match hp:
    case in.H1Parts{_, +haow, _, fixp, +hcnt, +hclo, +hroi, +hric, +hrtm, +hrrc, _, +hcovg, +hcova, _}:
      match fixp:
        case in.FixParts{+himg, +eim, +efi, +himfi, +hfinx, _, _, _, _}:
          match bb sa sb:
            case in.BumpBase{+hnod2, +haow2, +hlen2, +hfix2, +hfr2, +hsp2, +enx, +ecached}
                 in.StatCell{+hvina, +hsta, +hfva, +htma, +hrca, +halla}
                 in.StatCell{+hvinb, +hstb, +hfvb, +htmb, +hrcb, +hallb}:
              +nx = Lg.St.next(st)
              +m = Lg.St.cells(st)
              +g = U32.to_nat(nx)
              +v = {Cr.Cir.Cell{1866, 1, av, bv, 0} : Cr.Cir.Cell}
              +s2 = R.Alloc.put(Lg.St.alloc(st, r, pg), nx, v)
              +m2 = Cr.Cir.Cells.set(m, nx, v)
              +ec = in.bump_cells_eq(st, r, pg, v)
              +en = in.bump_next_eq(st, r, pg, v)
              +eg2r = Equal.trans(Nat, U32.to_nat(Lg.St.next(s2)), 1n+g, Nat.add(g, 1n), enx, Equal.sym(Nat, Nat.add(g, 1n), 1n+g, in.nat_add_comm(g, 1n)))
              +hnm = in.not_mem_fresh(x, st, L, haow)
              +hvf = in.vin_fresh_false(x, st, L, haow, himfi, hfinx)
              +h290 = in.img_le_290(x, m, himg)
              +hnx_nz = in.u32_zero_of_nat(nx, N.le_trans(1n, 290n, U32.to_nat(nx), Unit{},
                N.le_trans(290n, U32.to_nat(Hp.Cx.im(x)), U32.to_nat(nx), in.u32_le_nat(290, Hp.Cx.im(x), h290),
                  N.le_trans(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(nx),
                    N.weaken(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), in.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), himfi)),
                    in.u32_le_nat(Hp.Cx.fi(x), nx, hfinx)))))
              +ef0n = in.fd_set_eq(0n, m, nx, v)
              +ef2n = in.fd_set_eq(2n, m, nx, v)
              +ef3n = in.fd_set_eq(3n, m, nx, v)
              +emkn = {(%Equal.sym(U32, Hp.Fd(0n, m2, nx), 1866, ef0n) :
                  {Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
                    U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 57344), 13n))),
                    Hs.Tbl.mask(U32.and(_, 63))) == 3 : U32}; {==}) : {Hp.V.mask(m2, nx) == 3 : U32}}
              +epnx = {(%Equal.sym(U32, Hp.V.mask(m2, nx), 3, emkn) :
                  {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m2, nx), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m2, nx), Hp.V.opt(U32.and(_, 4), Hp.Fd(4n, m2, nx), []))) == [av, bv] : List<&2, U32>};
                %Equal.sym(U32, Hp.Fd(2n, m2, nx), av, ef2n) : {Con{_, Con{Hp.Fd(3n, m2, nx), []}} == [av, bv] : List<&2, U32>};
                %Equal.sym(U32, Hp.Fd(3n, m2, nx), bv, ef3n) : {Con{av, Con{_, []}} == [av, bv] : List<&2, U32>}; {==}) : {Hp.Ptrs(m2, nx) == [av, bv] : List<&2, U32>}}
              +hnea = K.bool.case(U32.is_eq(nx, av), {U32.is_eq(nx, av) == False{} : Bool},
                ht => K.bool.tf2({U32.is_eq(nx, av) == False{} : Bool}, Hp.V.in(x, st, L, nx),
                  Equal.trans(Bool, Hp.V.in(x, st, L, nx), Hp.V.in(x, st, L, av), True{}, Equal.cong(U32, Bool, z => Hp.V.in(x, st, L, z), nx, av, in.u32_eq_ok(nx, av, ht)), hvina), hvf), hf => hf)
              +hneb = K.bool.case(U32.is_eq(nx, bv), {U32.is_eq(nx, bv) == False{} : Bool},
                ht => K.bool.tf2({U32.is_eq(nx, bv) == False{} : Bool}, Hp.V.in(x, st, L, nx),
                  Equal.trans(Bool, Hp.V.in(x, st, L, nx), Hp.V.in(x, st, L, bv), True{}, Equal.cong(U32, Bool, z => Hp.V.in(x, st, L, z), nx, bv, in.u32_eq_ok(nx, bv, ht)), hvinb), hvf), hf => hf)
              +hsta2 = Equal.trans(Bool, Hp.Fl(m2, av, Mc.F.static()), Hp.Fl(m, av, Mc.F.static()), True{},
                Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, av), Hp.Fd(0n, m, av), in.fd_set_ne(0n, m, nx, v, av, hnea)), hsta)
              +hstb2 = Equal.trans(Bool, Hp.Fl(m2, bv, Mc.F.static()), Hp.Fl(m, bv, Mc.F.static()), True{},
                Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, bv), Hp.Fd(0n, m, bv), in.fd_set_ne(0n, m, nx, v, bv, hneb)), hstb)
              +hfva2 = Equal.trans(U32, Hp.Fv(m2, av), Hp.Fv(m, av), 0, Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, av), Hp.Fd(0n, m, av), in.fd_set_ne(0n, m, nx, v, av, hnea)), hfva)
              +hfvb2 = Equal.trans(U32, Hp.Fv(m2, bv), Hp.Fv(m, bv), 0, Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, bv), Hp.Fd(0n, m, bv), in.fd_set_ne(0n, m, nx, v, bv, hneb)), hfvb)
              +haga = Hp.agree.put(Hp.V.cells(g, m, av), m, nx, v, in.all_in_not_mem(Hp.V.cells(g, m, av), x, st, L, nx, halla, hvf))
              +hagb = Hp.agree.put(Hp.V.cells(g, m, bv), m, nx, v, in.all_in_not_mem(Hp.V.cells(g, m, bv), x, st, L, nx, hallb, hvf))
              +htma2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m2, av, 0n), Hp.V.tm(g, x, m, av, 0n), Some{ta}, Hp.view.frame(g, x, m, m2, av, 0n, haga), htma)
              +htmb2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m2, bv, 0n), Hp.V.tm(g, x, m, bv, 0n), Some{tb}, Hp.view.frame(g, x, m, m2, bv, 0n, hagb), htmb)
              +hrca2 = Equal.trans(Bool, Hp.V.rc(g, m2, av, 0n), Hp.V.rc(g, m, av, 0n), True{}, Hp.view.rc_frame(g, m, m2, av, 0n, haga), hrca)
              +hrcb2 = Equal.trans(Bool, Hp.V.rc(g, m2, bv, 0n), Hp.V.rc(g, m, bv, 0n), True{}, Hp.view.rc_frame(g, m, m2, bv, 0n, hagb), hrcb)
              +hstnx = {(%Equal.sym(List<&2, U32>, Hp.Ptrs(m2, nx), [av, bv], epnx) :
                  {Bool.not(Hp.Fl(m2, nx, Mc.F.static())) || (Hp.V.all.static(_, m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, nx))) || Bool.not(U32.is_zero(Hp.Fv(m2, nx))))) == True{} : Bool};
                %Equal.sym(U32, Hp.Fd(0n, m2, nx), 1866, ef0n) :
                  {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) || ((Hp.Fl(m2, av, Mc.F.static()) && (Hp.Fl(m2, bv, Mc.F.static()) && True{})) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n))))) == True{} : Bool};
                K.bool.and_i(Hp.Fl(m2, av, Mc.F.static()) && (Hp.Fl(m2, bv, Mc.F.static()) && True{}), True{},
                  K.bool.and_i(Hp.Fl(m2, av, Mc.F.static()), Hp.Fl(m2, bv, Mc.F.static()) && True{}, hsta2, K.bool.and_i(Hp.Fl(m2, bv, Mc.F.static()), True{}, hstb2, {==})), {==})) :
                {Hp.V.st.ok(m2, nx) == True{} : Bool}}
              # Cnt for Con{nx, L}
              +hvc_nx = Equal.cong(U32, Bool, f0 => Bool.not(U32.is_lt(U32.and(f0, 63), 19) && Bool.not(U32.is_ne(U32.and(f0, Mc.F.static()), 0)) &&
                Bool.not(U32.is_ne(U32.and(f0, Mc.F.build()), 0))), Hp.Fd(0n, m2, nx), 1866, ef0n)
              +hcnt2 = Equal.trans(Bool, Hp.Cnt(Lg.St.cells(s2), Con{nx, L}, [Hp.Rt{cl, 0n, tl}]), Hp.Cnt(m2, Con{nx, L}, [Hp.Rt{cl, 0n, tl}]), True{},
                Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Cnt(z, Con{nx, L}, [Hp.Rt{cl, 0n, tl}]), Lg.St.cells(s2), m2, ec),
                K.bool.and_i(Bool.not(Hp.V.counted(m2, nx)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, nx)), Nat.add(Hp.V.refs(Con{nx, L}, m2, nx), Hp.Rt.count([Hp.Rt{cl, 0n, tl}], nx))),
                  Hp.Cnt.go(L, m2, Con{nx, L}, [Hp.Rt{cl, 0n, tl}]),
                  K.bool.or_l(Bool.not(Hp.V.counted(m2, nx)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, nx)), Nat.add(Hp.V.refs(Con{nx, L}, m2, nx), Hp.Rt.count([Hp.Rt{cl, 0n, tl}], nx))), hvc_nx),
                  in.cnt_go_bump_static(L, m, L, [Hp.Rt{cl, 0n, tl}], nx, av, bv, hnm, hnm, hsta, hstb, hcnt)))
              # Clo for Con{nx, L}
              +hclo_nx = Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(Lg.St.cells(s2), nx), x, s2, Con{nx, L}), Hp.V.all.in([av, bv], x, s2, Con{nx, L}), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s2, Con{nx, L}), Hp.Ptrs(Lg.St.cells(s2), nx), [av, bv],
                  Equal.trans(List<&2, U32>, Hp.Ptrs(Lg.St.cells(s2), nx), Hp.Ptrs(m2, nx), [av, bv],
                    Equal.cong(Cr.Cir.Cells, List<&2, U32>, z => Hp.Ptrs(z, nx), Lg.St.cells(s2), m2, ec), epnx)),
                K.bool.and_i(Hp.V.in(x, s2, Con{nx, L}, av), Hp.V.in(x, s2, Con{nx, L}, bv) && True{},
                  in.vin_bump_mono(x, st, L, r, pg, v, av, himfi, hfinx, hvina),
                  K.bool.and_i(Hp.V.in(x, s2, Con{nx, L}, bv), True{}, in.vin_bump_mono(x, st, L, r, pg, v, bv, himfi, hfinx, hvinb), {==})))
              +hclo2 = K.bool.and_i(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(s2), nx), x, s2, Con{nx, L}), Hp.Clo.go(L, x, s2, Con{nx, L}),
                hclo_nx, in.clo_go_bump(L, x, st, L, r, pg, v, hnm, himfi, hfinx, hclo))
              # Root cl preservation
              +hnmcl = in.all_in_not_mem(Hp.V.cells(g, m, cl), x, st, L, nx, hcova, hvf)
              +hagcl = Equal.trans(Bool, Hp.Agree(Hp.V.cells(g, m, cl), m, Lg.St.cells(s2)), Hp.Agree(Hp.V.cells(g, m, cl), m, m2), True{},
                Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Hp.V.cells(g, m, cl), m, z), Lg.St.cells(s2), m2, ec), Hp.agree.put(Hp.V.cells(g, m, cl), m, nx, v, hnmcl))
              +hrtm0 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, Lg.St.cells(s2), cl, 0n), Hp.V.tm(g, x, m, cl, 0n), Some{tl},
                Hp.view.frame(g, x, m, Lg.St.cells(s2), cl, 0n, hagcl), hrtm)
              +hrtm2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(Lg.St.next(s2)), x, Lg.St.cells(s2), cl, 0n),
                Hp.V.tm(Nat.add(g, 1n), x, Lg.St.cells(s2), cl, 0n), Some{tl},
                Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, Lg.St.cells(s2), cl, 0n), U32.to_nat(Lg.St.next(s2)), Nat.add(g, 1n), eg2r),
                Hp.view.more(g, 1n, x, Lg.St.cells(s2), cl, 0n, tl, hrtm0))
              +hrrc0 = Equal.trans(Bool, Hp.V.rc(g, Lg.St.cells(s2), cl, 0n), Hp.V.rc(g, m, cl, 0n), True{}, Hp.view.rc_frame(g, m, Lg.St.cells(s2), cl, 0n, hagcl), hrrc)
              +hrrc2 = Equal.trans(Bool, Hp.V.rc(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cl, 0n), Hp.V.rc(Nat.add(g, 1n), Lg.St.cells(s2), cl, 0n), True{},
                Equal.cong(Nat, Bool, z => Hp.V.rc(z, Lg.St.cells(s2), cl, 0n), U32.to_nat(Lg.St.next(s2)), Nat.add(g, 1n), eg2r),
                Hp.view.rc_more(g, 1n, Lg.St.cells(s2), cl, 0n, hrrc0))
              +ecs_cl = Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cl),
                Hp.V.cells(Nat.add(g, 1n), Lg.St.cells(s2), cl), Hp.V.cells(g, m, cl),
                Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, Lg.St.cells(s2), cl), U32.to_nat(Lg.St.next(s2)), Nat.add(g, 1n), eg2r),
                Equal.trans(List<&2, U32>, Hp.V.cells(Nat.add(g, 1n), Lg.St.cells(s2), cl), Hp.V.cells(g, Lg.St.cells(s2), cl), Hp.V.cells(g, m, cl),
                  in.vcells_more(g, 1n, x, Lg.St.cells(s2), cl, 0n, tl, hrtm0), in.vcells_frame(g, m, Lg.St.cells(s2), cl, hagcl)))
              +hnecl = in.vcells_ne_of_not_mem(g, m, cl, nx, in.u32_ne_zero(nx, hnx_nz), hnmcl)
              +efvcl = Equal.trans(U32, Hp.Fv(Lg.St.cells(s2), cl), Hp.Fv(m2, cl), Hp.Fv(m, cl),
                Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fv(z, cl), Lg.St.cells(s2), m2, ec),
                Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, cl), Hp.Fd(0n, m, cl), in.fd_set_ne(0n, m, nx, v, cl, hnecl)))
              +hroi2 = in.or_elim(Hp.V.own(x, st, cl), Hp.V.img(x, m, cl), {Hp.V.own(x, s2, cl) || Hp.V.img(x, Lg.St.cells(s2), cl) == True{} : Bool}, hroi,
                hown =>
                  +h1 = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), cl), U32.is_lt(cl, nx), hown)
                  +h2 = in.u32_lt_of_nat(cl, Lg.St.next(s2), N.le_rw_r(1n+U32.to_nat(cl), 1n+U32.to_nat(nx), U32.to_nat(Lg.St.next(s2)),
                    Equal.sym(Nat, U32.to_nat(Lg.St.next(s2)), 1n+U32.to_nat(nx), enx),
                    N.le_succ(1n+U32.to_nat(cl), U32.to_nat(nx), in.u32_lt_nat(cl, nx, K.bool.and_r(U32.is_le(Hp.Cx.fi(x), cl), U32.is_lt(cl, nx), hown)))))
                  K.bool.or_l(Hp.V.own(x, s2, cl), Hp.V.img(x, Lg.St.cells(s2), cl), K.bool.and_i(U32.is_le(Hp.Cx.fi(x), cl), U32.is_lt(cl, Lg.St.next(s2)), h1, h2)),
                himgc =>
                  +ef0cl = Equal.trans(U32, Hp.Fd(0n, Lg.St.cells(s2), cl), Hp.Fd(0n, m2, cl), Hp.Fd(0n, m, cl),
                    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(0n, z, cl), Lg.St.cells(s2), m2, ec), in.fd_set_ne(0n, m, nx, v, cl, hnecl))
                  K.bool.or_r(Hp.V.own(x, s2, cl), Hp.V.img(x, Lg.St.cells(s2), cl),
                    Equal.trans(Bool, Hp.V.img(x, Lg.St.cells(s2), cl), Hp.V.img(x, m, cl), True{},
                      Equal.cong(U32, Bool, z => Bool.not(U32.is_zero(cl)) && U32.is_le(cl, Hp.Cx.im(x)) && U32.is_ne(U32.and(z, Mc.F.static()), 0),
                        Hp.Fd(0n, Lg.St.cells(s2), cl), Hp.Fd(0n, m, cl), ef0cl), himgc)))
              +hric2 = in.or_elim(Bool.not(U32.is_zero(cl)) && U32.is_le(cl, Lg.St.image(st)), U32.is_le(Lg.St.first(st), cl) && U32.is_lt(cl, nx),
                {Lg.St.is_cell(s2, cl) == True{} : Bool}, hric,
                hl =>
                  +eim_s = Equal.trans(U32, Lg.St.image(s2), Lg.St.image(Lg.St.alloc(st, r, pg)), Lg.St.image(st),
                    in.put_image(Lg.St.alloc(st, r, pg), nx, v), in.alloc_image(st, r, pg))
                  K.bool.or_l(Bool.not(U32.is_zero(cl)) && U32.is_le(cl, Lg.St.image(s2)), U32.is_le(Lg.St.first(s2), cl) && U32.is_lt(cl, Lg.St.next(s2)),
                    Equal.trans(Bool, Bool.not(U32.is_zero(cl)) && U32.is_le(cl, Lg.St.image(s2)), Bool.not(U32.is_zero(cl)) && U32.is_le(cl, Lg.St.image(st)), True{},
                      Equal.cong(U32, Bool, z => Bool.not(U32.is_zero(cl)) && U32.is_le(cl, z), Lg.St.image(s2), Lg.St.image(st), eim_s), hl)),
                hr_ =>
                  +efi_s = Equal.trans(U32, Lg.St.first(s2), Lg.St.first(Lg.St.alloc(st, r, pg)), Lg.St.first(st),
                    in.put_first(Lg.St.alloc(st, r, pg), nx, v), in.alloc_first(st, r, pg))
                  +h1 = Equal.trans(Bool, U32.is_le(Lg.St.first(s2), cl), U32.is_le(Lg.St.first(st), cl), True{},
                    Equal.cong(U32, Bool, z => U32.is_le(z, cl), Lg.St.first(s2), Lg.St.first(st), efi_s),
                    K.bool.and_l(U32.is_le(Lg.St.first(st), cl), U32.is_lt(cl, nx), hr_))
                  +h2 = in.u32_lt_of_nat(cl, Lg.St.next(s2), N.le_rw_r(1n+U32.to_nat(cl), 1n+U32.to_nat(nx), U32.to_nat(Lg.St.next(s2)),
                    Equal.sym(Nat, U32.to_nat(Lg.St.next(s2)), 1n+U32.to_nat(nx), enx),
                    N.le_succ(1n+U32.to_nat(cl), U32.to_nat(nx), in.u32_lt_nat(cl, nx, K.bool.and_r(U32.is_le(Lg.St.first(st), cl), U32.is_lt(cl, nx), hr_)))))
                  K.bool.or_r(Bool.not(U32.is_zero(cl)) && U32.is_le(cl, Lg.St.image(s2)), U32.is_le(Lg.St.first(s2), cl) && U32.is_lt(cl, Lg.St.next(s2)),
                    K.bool.and_i(U32.is_le(Lg.St.first(s2), cl), U32.is_lt(cl, Lg.St.next(s2)), h1, h2)))
              # Cov for Con{nx, L}
              +hcov_nx = {(%Equal.sym(U32, Hp.Fd(0n, m2, nx), 1866, ef0n) :
                  {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && (U32.is_ne(U32.and(_, Mc.F.static()), 0) || K.Mem(Hp.V.cells(g, m, cl), nx)) && Hp.V.st.ok(m2, nx) == True{} : Bool};
                hstnx) : {Bool.not(Hp.Fl(m2, nx, Mc.F.build())) && (Hp.Fl(m2, nx, Mc.F.static()) || K.Mem(Hp.V.cells(g, m, cl), nx)) && Hp.V.st.ok(m2, nx) == True{} : Bool}}
              +hcovg2 = Equal.trans(Bool, Hp.Cov.go(Con{nx, L}, Lg.St.cells(s2), Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cl)),
                Hp.Cov.go(Con{nx, L}, m2, Hp.V.cells(g, m, cl)), True{},
                Equal.trans(Bool, Hp.Cov.go(Con{nx, L}, Lg.St.cells(s2), Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cl)),
                  Hp.Cov.go(Con{nx, L}, Lg.St.cells(s2), Hp.V.cells(g, m, cl)), Hp.Cov.go(Con{nx, L}, m2, Hp.V.cells(g, m, cl)),
                  Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(Con{nx, L}, Lg.St.cells(s2), z),
                    Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cl), Hp.V.cells(g, m, cl), ecs_cl),
                  Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Cov.go(Con{nx, L}, z, Hp.V.cells(g, m, cl)), Lg.St.cells(s2), m2, ec)),
                K.bool.and_i(Bool.not(Hp.Fl(m2, nx, Mc.F.build())) && (Hp.Fl(m2, nx, Mc.F.static()) || K.Mem(Hp.V.cells(g, m, cl), nx)) && Hp.V.st.ok(m2, nx),
                  Hp.Cov.go(L, m2, Hp.V.cells(g, m, cl)), hcov_nx, in.cov_go_bump_same(L, x, st, L, v, Hp.V.cells(g, m, cl), hnm, hvf, hclo, hcovg)))
              +hcova2 = Equal.trans(Bool, Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cl), x, s2, Con{nx, L}),
                Hp.V.all.in(Hp.V.cells(g, m, cl), x, s2, Con{nx, L}), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s2, Con{nx, L}),
                  Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cl), Hp.V.cells(g, m, cl), ecs_cl),
                in.all_in_bump(Hp.V.cells(g, m, cl), x, st, L, r, pg, v, himfi, hfinx, hcova))
              +evstat = Equal.trans(Nat, Hp.V.stat(Con{nx, L}, Lg.St.cells(s2)), Hp.V.stat(Con{nx, L}, m2), 1n+Hp.V.stat(L, m),
                Equal.cong(Cr.Cir.Cells, Nat, z => Hp.V.stat(Con{nx, L}, z), Lg.St.cells(s2), m2, ec),
                Equal.trans(Nat, Nat.add(Bool.pick(Nat, Hp.Fl(m2, nx, Mc.F.static()), 1n, 0n), Hp.V.stat(L, m2)),
                  1n+Hp.V.stat(L, m2), 1n+Hp.V.stat(L, m),
                  Equal.cong(U32, Nat, z => Nat.add(Bool.pick(Nat, U32.is_ne(U32.and(z, Mc.F.static()), 0), 1n, 0n), Hp.V.stat(L, m2)), Hp.Fd(0n, m2, nx), 1866, ef0n),
                  Equal.cong(Nat, Nat, z => 1n+z, Hp.V.stat(L, m2), Hp.V.stat(L, m), in.vstat_set_out(L, m, nx, v, hnm))))
              +hstat2 = in.nat_le_of_N(Hp.V.stat(Con{nx, L}, Lg.St.cells(s2)), 6144n,
                N.le_rw_l(1n+Hp.V.stat(L, m), Hp.V.stat(Con{nx, L}, Lg.St.cells(s2)), 6144n,
                  Equal.sym(Nat, Hp.V.stat(Con{nx, L}, Lg.St.cells(s2)), 1n+Hp.V.stat(L, m), evstat), hstat_le))
              +hh2 = in.pack_H1(x, s2, Con{nx, L}, cl, tl, hfr2, hnod2, haow2, hlen2, hfix2, hcnt2, hclo2, hroi2, hric2, hrtm2, hrrc2, hsp2, hcovg2, hcova2, hstat2)
              # StatCell for nx
              +htmnx_m2 = in.vtm_tup_step(g, x, m2, nx, 1866, av, bv, ta, tb, hnx_nz, ef0n, ef2n, ef3n, {==}, {==}, {==}, {==}, {==},
                hstnx, hfva2, hfvb2, htma2, htmb2, hda, hdb, hva, hvb)
              +htmnx = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(Lg.St.next(s2)), x, Lg.St.cells(s2), nx, 0n),
                Hp.V.tm(1n+g, x, m2, nx, 0n), Some{Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb}},
                Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(Lg.St.next(s2)), x, Lg.St.cells(s2), nx, 0n),
                  Hp.V.tm(1n+g, x, Lg.St.cells(s2), nx, 0n), Hp.V.tm(1n+g, x, m2, nx, 0n),
                  Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, Lg.St.cells(s2), nx, 0n), U32.to_nat(Lg.St.next(s2)), 1n+g, enx),
                  Equal.cong(Cr.Cir.Cells, Maybe<&2, Bk.Term>, z => Hp.V.tm(1n+g, x, z, nx, 0n), Lg.St.cells(s2), m2, ec)),
                htmnx_m2)
              +hrcnx = Equal.trans(Bool, Hp.V.rc(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), nx, 0n), Hp.V.rc(1n+g, m2, nx, 0n), True{},
                Equal.trans(Bool, Hp.V.rc(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), nx, 0n), Hp.V.rc(1n+g, Lg.St.cells(s2), nx, 0n), Hp.V.rc(1n+g, m2, nx, 0n),
                  Equal.cong(Nat, Bool, z => Hp.V.rc(z, Lg.St.cells(s2), nx, 0n), U32.to_nat(Lg.St.next(s2)), 1n+g, enx),
                  Equal.cong(Cr.Cir.Cells, Bool, z => Hp.V.rc(1n+g, z, nx, 0n), Lg.St.cells(s2), m2, ec)),
                in.vrc_bin_step(g, m2, nx, 10, av, bv, Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, nx), 1866, ef0n), emkn, ef2n, ef3n, {==}, {==}, {==}, hrca2, hrcb2))
              +ecsnx = Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), nx),
                Con{nx, List.append(&2, U32, Hp.V.cells(g, m2, av), Hp.V.cells(g, m2, bv))},
                Con{nx, List.append(&2, U32, Hp.V.cells(g, m, av), Hp.V.cells(g, m, bv))},
                Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), nx), Hp.V.cells(1n+g, m2, nx),
                  Con{nx, List.append(&2, U32, Hp.V.cells(g, m2, av), Hp.V.cells(g, m2, bv))},
                  Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), nx), Hp.V.cells(1n+g, Lg.St.cells(s2), nx), Hp.V.cells(1n+g, m2, nx),
                    Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, Lg.St.cells(s2), nx), U32.to_nat(Lg.St.next(s2)), 1n+g, enx),
                    Equal.cong(Cr.Cir.Cells, List<&2, U32>, z => Hp.V.cells(1n+g, z, nx), Lg.St.cells(s2), m2, ec)),
                  in.vcells_bin_step(g, m2, nx, av, bv, emkn, ef2n, ef3n)),
                Equal.trans(List<&2, U32>, Con{nx, List.append(&2, U32, Hp.V.cells(g, m2, av), Hp.V.cells(g, m2, bv))},
                  Con{nx, List.append(&2, U32, Hp.V.cells(g, m, av), Hp.V.cells(g, m2, bv))},
                  Con{nx, List.append(&2, U32, Hp.V.cells(g, m, av), Hp.V.cells(g, m, bv))},
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{nx, List.append(&2, U32, z, Hp.V.cells(g, m2, bv))},
                    Hp.V.cells(g, m2, av), Hp.V.cells(g, m, av), in.vcells_frame(g, m, m2, av, haga)),
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{nx, List.append(&2, U32, Hp.V.cells(g, m, av), z)},
                    Hp.V.cells(g, m2, bv), Hp.V.cells(g, m, bv), in.vcells_frame(g, m, m2, bv, hagb))))
              +hvinnx = K.bool.or_l(K.Mem(Con{nx, L}, nx), Hp.V.img(x, Lg.St.cells(s2), nx), K.bool.or_l(U32.is_eq(nx, nx), K.Mem(L, nx), in.u32_eq_refl(nx)))
              +hallnx = Equal.trans(Bool, Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), nx), x, s2, Con{nx, L}),
                Hp.V.all.in(Con{nx, List.append(&2, U32, Hp.V.cells(g, m, av), Hp.V.cells(g, m, bv))}, x, s2, Con{nx, L}), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s2, Con{nx, L}),
                  Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), nx), Con{nx, List.append(&2, U32, Hp.V.cells(g, m, av), Hp.V.cells(g, m, bv))}, ecsnx),
                K.bool.and_i(Hp.V.in(x, s2, Con{nx, L}, nx), Hp.V.all.in(List.append(&2, U32, Hp.V.cells(g, m, av), Hp.V.cells(g, m, bv)), x, s2, Con{nx, L}),
                  hvinnx, in.all_in_append(Hp.V.cells(g, m, av), Hp.V.cells(g, m, bv), x, s2, Con{nx, L},
                    in.all_in_bump(Hp.V.cells(g, m, av), x, st, L, r, pg, v, himfi, hfinx, halla),
                    in.all_in_bump(Hp.V.cells(g, m, bv), x, st, L, r, pg, v, himfi, hfinx, hallb))))
              +hstcnx = Equal.trans(Bool, Hp.Fl(Lg.St.cells(s2), nx, Mc.F.static()), Hp.Fl(m2, nx, Mc.F.static()), True{},
                Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Fl(z, nx, Mc.F.static()), Lg.St.cells(s2), m2, ec),
                Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, nx), 1866, ef0n))
              +hfvnx = Equal.trans(U32, Hp.Fv(Lg.St.cells(s2), nx), Hp.Fv(m2, nx), 0,
                Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fv(z, nx), Lg.St.cells(s2), m2, ec),
                Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, nx), 1866, ef0n))
              +hfn_st = Equal.trans(Bool, U32.is_le(Lg.St.first(st), nx), U32.is_le(Hp.Cx.fi(x), nx), True{},
                Equal.cong(U32, Bool, z => U32.is_le(z, nx), Lg.St.first(st), Hp.Cx.fi(x), Equal.sym(U32, Hp.Cx.fi(x), Lg.St.first(st), efi)), hfinx)
              +erstat = Equal.trans(Nat, R.Stat(s2), Nat.add(R.Stat(st), 1n), 1n+R.Stat(st),
                in.rstat_bump(st, r, pg, v, hfn_st, hlt), in.nat_add_comm(R.Stat(st), 1n))
              in.BumpStaticRes{hh2, in.StatCell{hvinnx, hstcnx, hfvnx, htmnx, hrcnx, hallnx}, erstat, evstat, ecached, hfr2, enx, efvcl}

def in.bump_static_tup(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +r: Nat, +pg: U32, +av: U32, +bv: U32, +ta: Bk.Term, +tb: Bk.Term,
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool},
  +hrf: {Nat.is_eq(r, Mc.R.free()) == False{} : Bool},
  +hrs: {Nat.is_eq(r, Mc.R.sp()) == False{} : Bool},
  +hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool},
  +hstat_le: N.Le(1n+Hp.V.stat(L, Lg.St.cells(st)), 6144n),
  +hda: {El.Term.is_data(ta) == True{} : Bool}, +hdb: {El.Term.is_data(tb) == True{} : Bool},
  +hva: {El.Eval.vals(Hp.Cx.ds(x), ta, False{}) == True{} : Bool}, +hvb: {El.Eval.vals(Hp.Cx.ds(x), tb, False{}) == True{} : Bool},
  +hh: {Hp.H(x, st, L, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool},
  +sa: in.StatCell<x, st, L, av, ta>,
  +sb: in.StatCell<x, st, L, bv, tb>) ->
  in.BumpStaticRes<x, st, L, cl, tl, r, pg, av, bv, ta, tb>:
  +hp = in.unpack_H1(x, st, L, cl, tl, hfr, hh)
  +bb = in.mk_bump_base(x, st, L, cl, tl, r, pg, Cr.Cir.Cell{1866, 1, av, bv, 0}, hfr, hr, hrf, hrs, hlt, hp)
  in.bump_static_tup.of(x, st, L, cl, tl, r, pg, av, bv, ta, tb, hlt, hstat_le, hda, hdb, hva, hvb, hp, bb, sa, sb)

# Lemma 9B: Bump a COUNTED binary node (hv = 842 for Tup, hv = 72 for App) over root cl and static c_stat
def in.occ_not_mem(ps: List<&2, U32>, +o: U32, +hnm: {K.Mem(ps, o) == False{} : Bool}) -> {Hp.V.occ(ps, o) == 0n : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +hne = in.or_fl(U32.is_eq(p, o), K.Mem(rest, o), hnm)
      +htl = in.occ_not_mem(rest, o, in.or_fr(U32.is_eq(p, o), K.Mem(rest, o), hnm))
      %Equal.sym(Bool, U32.is_eq(p, o), False{}, hne) : {Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.V.occ(rest, o)) == 0n : Nat}
      htl

def in.refs_fresh_zero(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hvf: {Hp.V.in(x, st, L, Lg.St.next(st)) == False{} : Bool},
  +hclo: {Hp.Clo.go(cs, x, st, L) == True{} : Bool}) ->
  {Hp.V.refs(cs, Lg.St.cells(st), Lg.St.next(st)) == 0n : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +nx = Lg.St.next(st)
      +m = Lg.St.cells(st)
      +h1 = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(m, c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +h2 = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(m, c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +hnm = in.all_in_not_mem(Hp.Ptrs(m, c), x, st, L, nx, h1, hvf)
      +eocc = in.occ_not_mem(Hp.Ptrs(m, c), nx, hnm)
      %Equal.sym(Nat, Hp.V.occ(Hp.Ptrs(m, c), nx), 0n, eocc) : {Nat.add(_, Hp.V.refs(rest, m, nx)) == 0n : Nat}
      in.refs_fresh_zero(rest, x, st, L, hvf, h2)

def in.cnt_go_bump_counted(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>,
  +cl: U32, +tl: Bk.Term, +nx: U32, +hv: U32, +rl: Bool, +cstat: U32, +tnew: Bk.Term,
  +hnm: {K.Mem(cs, nx) == False{} : Bool},
  +hnmL: {K.Mem(L, nx) == False{} : Bool},
  +hstc: {Hp.Fl(m, cstat, Mc.F.static()) == True{} : Bool},
  +epnx: {Hp.Ptrs(Cr.Cir.Cells.set(m, nx, Cr.Cir.Cell{hv, 1, Bool.pick(U32, rl, cl, cstat), Bool.pick(U32, rl, cstat, cl), 0}), nx) ==
          [Bool.pick(U32, rl, cl, cstat), Bool.pick(U32, rl, cstat, cl)] : List<&2, U32>},
  +hcnt: {Hp.Cnt.go(cs, m, L, [Hp.Rt{cl, 0n, tl}]) == True{} : Bool}) ->
  {Hp.Cnt.go(cs, Cr.Cir.Cells.set(m, nx, Cr.Cir.Cell{hv, 1, Bool.pick(U32, rl, cl, cstat), Bool.pick(U32, rl, cstat, cl), 0}),
    Con{nx, L}, [Hp.Rt{nx, 0n, tnew}]) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +av = Bool.pick(U32, rl, cl, cstat)
      +bv = Bool.pick(U32, rl, cstat, cl)
      +v = {Cr.Cir.Cell{hv, 1, av, bv, 0} : Cr.Cir.Cell}
      +m2 = Cr.Cir.Cells.set(m, nx, v)
      +rs1 = {[Hp.Rt{cl, 0n, tl}] : List<&2, Hp.Rt>}
      +rs2 = {[Hp.Rt{nx, 0n, tnew}] : List<&2, Hp.Rt>}
      +hne = in.u32_ne_sym(c, nx, in.or_fl(U32.is_eq(c, nx), K.Mem(rest, nx), hnm))
      +ef0 = in.fd_set_ne(0n, m, nx, v, c, hne)
      +ef1 = in.fd_set_ne(1n, m, nx, v, c, hne)
      +evc = Equal.cong(U32, Bool, f0 => U32.is_lt(U32.and(f0, 63), 19) && Bool.not(U32.is_ne(U32.and(f0, Mc.F.static()), 0)) &&
        Bool.not(U32.is_ne(U32.and(f0, Mc.F.build()), 0)), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0)
      +hd = K.bool.and_l(Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs1, c))),
        Hp.Cnt.go(rest, m, L, rs1), hcnt)
      +tl_ = K.bool.and_r(Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs1, c))),
        Hp.Cnt.go(rest, m, L, rs1), hcnt)
      +hd2 = K.bool.case(Hp.V.counted(m, c),
        {Bool.not(Hp.V.counted(m2, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs2, c))) == True{} : Bool},
        ht =>
          +hns = in.not_t_inv(Hp.Fl(m, c, Mc.F.static()),
            K.bool.and_r(U32.is_lt(Hp.Tg(m, c), 19), Bool.not(Hp.Fl(m, c, Mc.F.static())),
              K.bool.and_l(U32.is_lt(Hp.Tg(m, c), 19) && Bool.not(Hp.Fl(m, c, Mc.F.static())), Bool.not(Hp.Fl(m, c, Mc.F.build())), ht)))
          +hnes = K.bool.case(U32.is_eq(cstat, c), {U32.is_eq(cstat, c) == False{} : Bool},
            he => K.bool.tf2({U32.is_eq(cstat, c) == False{} : Bool}, Hp.Fl(m, c, Mc.F.static()),
              Equal.trans(Bool, Hp.Fl(m, c, Mc.F.static()), Hp.Fl(m, cstat, Mc.F.static()), True{},
                Equal.cong(U32, Bool, z => Hp.Fl(m, z, Mc.F.static()), c, cstat, Equal.sym(U32, cstat, c, in.u32_eq_ok(cstat, c, he))), hstc), hns),
            hf => hf)
          +eocc0 = K.bool.case(rl, {Hp.V.occ([av, bv], c) == Hp.Rt.count(rs1, c) : Nat},
            htr => (
              %Equal.sym(Bool, rl, True{}, htr) :
                {Nat.add(Bool.pick(Nat, U32.is_eq(Bool.pick(U32, _, cl, cstat), c), 1n, 0n), Nat.add(Bool.pick(Nat, U32.is_eq(Bool.pick(U32, _, cstat, cl), c), 1n, 0n), 0n)) ==
                 Nat.add(Bool.pick(Nat, U32.is_eq(cl, c), 1n, 0n), 0n) : Nat}
              %Equal.sym(Bool, U32.is_eq(cstat, c), False{}, hnes) :
                {Nat.add(Bool.pick(Nat, U32.is_eq(cl, c), 1n, 0n), Nat.add(Bool.pick(Nat, _, 1n, 0n), 0n)) == Nat.add(Bool.pick(Nat, U32.is_eq(cl, c), 1n, 0n), 0n) : Nat}
              {==}),
            hfr => (
              %Equal.sym(Bool, rl, False{}, hfr) :
                {Nat.add(Bool.pick(Nat, U32.is_eq(Bool.pick(U32, _, cl, cstat), c), 1n, 0n), Nat.add(Bool.pick(Nat, U32.is_eq(Bool.pick(U32, _, cstat, cl), c), 1n, 0n), 0n)) ==
                 Nat.add(Bool.pick(Nat, U32.is_eq(cl, c), 1n, 0n), 0n) : Nat}
              %Equal.sym(Bool, U32.is_eq(cstat, c), False{}, hnes) :
                {Nat.add(Bool.pick(Nat, _, 1n, 0n), Nat.add(Bool.pick(Nat, U32.is_eq(cl, c), 1n, 0n), 0n)) == Nat.add(Bool.pick(Nat, U32.is_eq(cl, c), 1n, 0n), 0n) : Nat}
              {==}))
          +eocc = Equal.trans(Nat, Hp.V.occ(Hp.Ptrs(m2, nx), c), Hp.V.occ([av, bv], c), Hp.Rt.count(rs1, c),
            Equal.cong(List<&2, U32>, Nat, z => Hp.V.occ(z, c), Hp.Ptrs(m2, nx), [av, bv], epnx), eocc0)
          +ert2 = {(%Equal.sym(Bool, U32.is_eq(nx, c), False{}, hne) : {Nat.add(Bool.pick(Nat, _, 1n, 0n), 0n) == 0n : Nat}; {==}) : {Hp.Rt.count(rs2, c) == 0n : Nat}}
          +esum = Equal.trans(Nat, Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs2, c)),
            Hp.V.refs(Con{nx, L}, m2, c), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs1, c)),
            Equal.trans(Nat, Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs2, c)),
              Nat.add(Hp.V.refs(Con{nx, L}, m2, c), 0n), Hp.V.refs(Con{nx, L}, m2, c),
              Equal.cong(Nat, Nat, z => Nat.add(Hp.V.refs(Con{nx, L}, m2, c), z), Hp.Rt.count(rs2, c), 0n, ert2),
              N.add_zero(Hp.V.refs(Con{nx, L}, m2, c))),
            Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(m2, nx), c), Hp.V.refs(L, m2, c)),
              Nat.add(Hp.Rt.count(rs1, c), Hp.V.refs(L, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs1, c)),
              Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(m2, nx), c), Hp.V.refs(L, m2, c)),
                Nat.add(Hp.Rt.count(rs1, c), Hp.V.refs(L, m2, c)), Nat.add(Hp.Rt.count(rs1, c), Hp.V.refs(L, m, c)),
                Equal.cong(Nat, Nat, z => Nat.add(z, Hp.V.refs(L, m2, c)), Hp.V.occ(Hp.Ptrs(m2, nx), c), Hp.Rt.count(rs1, c), eocc),
                Equal.cong(Nat, Nat, z => Nat.add(Hp.Rt.count(rs1, c), z), Hp.V.refs(L, m2, c), Hp.V.refs(L, m, c), in.refs_set_out(L, m, nx, v, c, hnmL))),
              in.nat_add_comm(Hp.Rt.count(rs1, c), Hp.V.refs(L, m, c))))
          +heq0 = {(%ht : {Bool.not(_) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs1, c))) == True{} : Bool}; hd) :
            {Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs1, c))) == True{} : Bool}}
          +heq2 = Equal.trans(Bool, Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs2, c))),
            Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs1, c))), True{},
            Equal.trans(Bool, Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs2, c))),
              Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs2, c))),
              Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs1, c))),
              Equal.cong(U32, Bool, z => Nat.is_eq(U32.to_nat(z), Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs2, c))), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1),
              Equal.cong(Nat, Bool, z => Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), z), Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs2, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs1, c)), esum)),
            heq0)
          K.bool.or_r(Bool.not(Hp.V.counted(m2, c)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs2, c))), heq2),
        hf =>
          +hf2 = Equal.trans(Bool, Hp.V.counted(m2, c), Hp.V.counted(m, c), False{}, evc, hf)
          K.bool.or_l(Bool.not(Hp.V.counted(m2, c)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs2, c))),
            Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.counted(m2, c), False{}, hf2)))
      K.bool.and_i(Bool.not(Hp.V.counted(m2, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(Con{nx, L}, m2, c), Hp.Rt.count(rs2, c))),
        Hp.Cnt.go(rest, m2, Con{nx, L}, rs2), hd2,
        in.cnt_go_bump_counted(rest, m, L, cl, tl, nx, hv, rl, cstat, tnew, in.or_fr(U32.is_eq(c, nx), K.Mem(rest, nx), hnm), hnmL, hstc, epnx, tl_))

type in.BumpCountedRes<-x: Hp.Cx, -st: Cr.Cir.State, -L: List<&2, U32>, -r: Nat, -pg: U32,
  -hv: U32, -av: U32, -bv: U32, -tnew: Bk.Term> is Data:
  in.BumpCountedRes{
    hh:     {Hp.H(x, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{hv, 1, av, bv, 0}), Con{Lg.St.next(st), L}, [Hp.Rt{Lg.St.next(st), 0n, tnew}], [], []) == True{} : Bool},
    rstat:  {R.Stat(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{hv, 1, av, bv, 0})) == R.Stat(st) : Nat},
    vstat:  {Hp.V.stat(Con{Lg.St.next(st), L}, Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{hv, 1, av, bv, 0}))) == Hp.V.stat(L, Lg.St.cells(st)) : Nat},
    cached: {in.cached(256n, Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{hv, 1, av, bv, 0})), 16) == in.cached(256n, Lg.St.cells(st), 16) : Nat},
    hfr:    {Lg.Reg(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{hv, 1, av, bv, 0}), Mc.R.free()) == Some{0} : Maybe<&2, U32>},
    enx:    {U32.to_nat(Lg.St.next(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{hv, 1, av, bv, 0}))) == 1n+U32.to_nat(Lg.St.next(st)) : Nat},
    hfv:    {Hp.Fv(Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{hv, 1, av, bv, 0})), Lg.St.next(st)) == 0 : U32}
  }

def in.bump_counted_bin.of(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +r: Nat, +pg: U32, +hv: U32, +tg: U32, +rl: Bool, +cstat: U32, +tstat: Bk.Term, +tnew: Bk.Term,
  +hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool},
  +etg: {U32.and(hv, 63) == tg : U32},
  +etz: {U32.is_zero(tg) == False{} : Bool},
  +emk: {Hs.Tbl.mask(tg) == 3 : U32},
  +eb2: {Hs.Tbl.bind(tg, 2n) == 0n : Nat},
  +eb3: {Hs.Tbl.bind(tg, 3n) == 0n : Nat},
  +enbd: {U32.is_ne(U32.and(hv, Mc.F.build()), 0) == False{} : Bool},
  +enst: {U32.is_ne(U32.and(hv, Mc.F.static()), 0) == False{} : Bool},
  +efv0: {U32.shrn(hv, 13n) == 0 : U32},
  +htm_new: {Hp.V.tm(1n+U32.to_nat(Lg.St.next(st)), x,
    Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), Cr.Cir.Cell{hv, 1, Bool.pick(U32, rl, cl, cstat), Bool.pick(U32, rl, cstat, cl), 0}),
    Lg.St.next(st), 0n) == Some{tnew} : Maybe<&2, Bk.Term>},
  hp: in.H1Parts<x, st, L, cl, tl>,
  bb: in.BumpBase<x, st, L, r, pg, Cr.Cir.Cell{hv, 1, Bool.pick(U32, rl, cl, cstat), Bool.pick(U32, rl, cstat, cl), 0}>,
  sc: in.StatCell<x, st, L, cstat, tstat>) ->
  in.BumpCountedRes<x, st, L, r, pg, hv, Bool.pick(U32, rl, cl, cstat), Bool.pick(U32, rl, cstat, cl), tnew>:
  match hp:
    case in.H1Parts{_, +haow, _, fixp, +hcnt, +hclo, +hroi, _, _, +hrrc, _, +hcovg, +hcova, +hstat}:
      match fixp:
        case in.FixParts{+himg, _, +efi, +himfi, +hfinx, _, _, _, _}:
          match bb sc:
            case in.BumpBase{+hnod2, +haow2, +hlen2, +hfix2, +hfr2, +hsp2, +enx, +ecached}
                 in.StatCell{+hvins, +hsts, _, _, +hrcs, +halls}:
              +nx = Lg.St.next(st)
              +m = Lg.St.cells(st)
              +g = U32.to_nat(nx)
              +av = Bool.pick(U32, rl, cl, cstat)
              +bv = Bool.pick(U32, rl, cstat, cl)
              +v = {Cr.Cir.Cell{hv, 1, av, bv, 0} : Cr.Cir.Cell}
              +s2 = R.Alloc.put(Lg.St.alloc(st, r, pg), nx, v)
              +m2 = Cr.Cir.Cells.set(m, nx, v)
              +ec = in.bump_cells_eq(st, r, pg, v)
              +hnm = in.not_mem_fresh(x, st, L, haow)
              +hvf = in.vin_fresh_false(x, st, L, haow, himfi, hfinx)
              +ef0n = in.fd_set_eq(0n, m, nx, v)
              +ef1n = in.fd_set_eq(1n, m, nx, v)
              +ef2n = in.fd_set_eq(2n, m, nx, v)
              +ef3n = in.fd_set_eq(3n, m, nx, v)
              +etgm = Equal.trans(U32, Hp.Tg(m2, nx), U32.and(hv, 63), tg, Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, nx), hv, ef0n), etg)
              +enbdm = Equal.trans(Bool, Hp.Fl(m2, nx, Mc.F.build()), U32.is_ne(U32.and(hv, Mc.F.build()), 0), False{},
                Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m2, nx), hv, ef0n), enbd)
              +enstm = Equal.trans(Bool, Hp.Fl(m2, nx, Mc.F.static()), U32.is_ne(U32.and(hv, Mc.F.static()), 0), False{},
                Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, nx), hv, ef0n), enst)
              +emkn = {(%Equal.sym(Bool, Hp.Fl(m2, nx, Mc.F.build()), False{}, enbdm) :
                  {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m2, nx)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m2, nx), 57344), 13n))), Hs.Tbl.mask(Hp.Tg(m2, nx))) == 3 : U32};
                %Equal.sym(U32, Hp.Tg(m2, nx), tg, etgm) : {Hs.Tbl.mask(_) == 3 : U32}; emk) : {Hp.V.mask(m2, nx) == 3 : U32}}
              +epnx = {(%Equal.sym(U32, Hp.V.mask(m2, nx), 3, emkn) :
                  {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m2, nx), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m2, nx), Hp.V.opt(U32.and(_, 4), Hp.Fd(4n, m2, nx), []))) == [av, bv] : List<&2, U32>};
                %Equal.sym(U32, Hp.Fd(2n, m2, nx), av, ef2n) : {Con{_, Con{Hp.Fd(3n, m2, nx), []}} == [av, bv] : List<&2, U32>};
                %Equal.sym(U32, Hp.Fd(3n, m2, nx), bv, ef3n) : {Con{av, Con{_, []}} == [av, bv] : List<&2, U32>}; {==}) : {Hp.Ptrs(m2, nx) == [av, bv] : List<&2, U32>}}
              +h290 = in.img_le_290(x, m, himg)
              +hg1 = N.le_trans(1n, 290n, g, Unit{},
                N.le_trans(290n, U32.to_nat(Hp.Cx.im(x)), g, in.u32_le_nat(290, Hp.Cx.im(x), h290),
                  N.le_trans(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), g,
                    N.weaken(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), in.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), himfi)),
                    in.u32_le_nat(Hp.Cx.fi(x), nx, hfinx))))
              +hvin_cl = in.vcells_head_in(g, x, st, L, cl, hg1, hcova)
              +hvin_a = K.bool.case(rl, {Hp.V.in(x, st, L, av) == True{} : Bool},
                ht => (%Equal.sym(Bool, rl, True{}, ht) : {Hp.V.in(x, st, L, Bool.pick(U32, _, cl, cstat)) == True{} : Bool}; hvin_cl),
                hf => (%Equal.sym(Bool, rl, False{}, hf) : {Hp.V.in(x, st, L, Bool.pick(U32, _, cl, cstat)) == True{} : Bool}; hvins))
              +hvin_b = K.bool.case(rl, {Hp.V.in(x, st, L, bv) == True{} : Bool},
                ht => (%Equal.sym(Bool, rl, True{}, ht) : {Hp.V.in(x, st, L, Bool.pick(U32, _, cstat, cl)) == True{} : Bool}; hvins),
                hf => (%Equal.sym(Bool, rl, False{}, hf) : {Hp.V.in(x, st, L, Bool.pick(U32, _, cstat, cl)) == True{} : Bool}; hvin_cl))
              +hnea = K.bool.case(U32.is_eq(av, nx), {U32.is_eq(av, nx) == False{} : Bool},
                ht => K.bool.tf2({U32.is_eq(av, nx) == False{} : Bool}, Hp.V.in(x, st, L, nx),
                  Equal.trans(Bool, Hp.V.in(x, st, L, nx), Hp.V.in(x, st, L, av), True{}, Equal.cong(U32, Bool, z => Hp.V.in(x, st, L, z), nx, av, Equal.sym(U32, av, nx, in.u32_eq_ok(av, nx, ht))), hvin_a), hvf), hf => hf)
              +hneb = K.bool.case(U32.is_eq(bv, nx), {U32.is_eq(bv, nx) == False{} : Bool},
                ht => K.bool.tf2({U32.is_eq(bv, nx) == False{} : Bool}, Hp.V.in(x, st, L, nx),
                  Equal.trans(Bool, Hp.V.in(x, st, L, nx), Hp.V.in(x, st, L, bv), True{}, Equal.cong(U32, Bool, z => Hp.V.in(x, st, L, z), nx, bv, Equal.sym(U32, bv, nx, in.u32_eq_ok(bv, nx, ht))), hvin_b), hvf), hf => hf)
              # Cnt for head nx: fd1 == 1, refs == 0, Rt.count == 1
              +eocc_nx = Equal.trans(Nat, Hp.V.occ(Hp.Ptrs(m2, nx), nx), Hp.V.occ([av, bv], nx), 0n,
                Equal.cong(List<&2, U32>, Nat, z => Hp.V.occ(z, nx), Hp.Ptrs(m2, nx), [av, bv], epnx),
                {(%Equal.sym(Bool, U32.is_eq(av, nx), False{}, hnea) : {Nat.add(Bool.pick(Nat, _, 1n, 0n), Nat.add(Bool.pick(Nat, U32.is_eq(bv, nx), 1n, 0n), 0n)) == 0n : Nat};
                  %Equal.sym(Bool, U32.is_eq(bv, nx), False{}, hneb) : {Nat.add(Bool.pick(Nat, _, 1n, 0n), 0n) == 0n : Nat}; {==}) : {Hp.V.occ([av, bv], nx) == 0n : Nat}})
              +erefs_nx = Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(m2, nx), nx), Hp.V.refs(L, m2, nx)), Hp.V.refs(L, m2, nx), 0n,
                Equal.cong(Nat, Nat, z => Nat.add(z, Hp.V.refs(L, m2, nx)), Hp.V.occ(Hp.Ptrs(m2, nx), nx), 0n, eocc_nx),
                Equal.trans(Nat, Hp.V.refs(L, m2, nx), Hp.V.refs(L, m, nx), 0n, in.refs_set_out(L, m, nx, v, nx, hnm), in.refs_fresh_zero(L, x, st, L, hvf, hclo)))
              +ert_nx = {(%Equal.sym(Bool, U32.is_eq(nx, nx), True{}, in.u32_eq_refl(nx)) : {Nat.add(Bool.pick(Nat, _, 1n, 0n), 0n) == 1n : Nat}; {==}) :
                {Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], nx) == 1n : Nat}}
              +hcnt_nx = {(%Equal.sym(U32, Hp.Fd(1n, m2, nx), 1, ef1n) :
                  {Nat.is_eq(U32.to_nat(_), Nat.add(Hp.V.refs(Con{nx, L}, m2, nx), Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], nx))) == True{} : Bool};
                %Equal.sym(Nat, Hp.V.refs(Con{nx, L}, m2, nx), 0n, erefs_nx) : {Nat.is_eq(1n, Nat.add(_, Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], nx))) == True{} : Bool};
                %Equal.sym(Nat, Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], nx), 1n, ert_nx) : {Nat.is_eq(1n, _) == True{} : Bool}; {==}) :
                {Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, nx)), Nat.add(Hp.V.refs(Con{nx, L}, m2, nx), Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], nx))) == True{} : Bool}}
              +hcnt2 = Equal.trans(Bool, Hp.Cnt(Lg.St.cells(s2), Con{nx, L}, [Hp.Rt{nx, 0n, tnew}]), Hp.Cnt(m2, Con{nx, L}, [Hp.Rt{nx, 0n, tnew}]), True{},
                Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Cnt(z, Con{nx, L}, [Hp.Rt{nx, 0n, tnew}]), Lg.St.cells(s2), m2, ec),
                K.bool.and_i(Bool.not(Hp.V.counted(m2, nx)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, nx)), Nat.add(Hp.V.refs(Con{nx, L}, m2, nx), Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], nx))),
                  Hp.Cnt.go(L, m2, Con{nx, L}, [Hp.Rt{nx, 0n, tnew}]),
                  K.bool.or_r(Bool.not(Hp.V.counted(m2, nx)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, nx)), Nat.add(Hp.V.refs(Con{nx, L}, m2, nx), Hp.Rt.count([Hp.Rt{nx, 0n, tnew}], nx))), hcnt_nx),
                  in.cnt_go_bump_counted(L, m, L, cl, tl, nx, hv, rl, cstat, tnew, hnm, hnm, hsts, epnx, hcnt)))
              # Clo
              +hclo_nx = Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(Lg.St.cells(s2), nx), x, s2, Con{nx, L}), Hp.V.all.in([av, bv], x, s2, Con{nx, L}), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s2, Con{nx, L}), Hp.Ptrs(Lg.St.cells(s2), nx), [av, bv],
                  Equal.trans(List<&2, U32>, Hp.Ptrs(Lg.St.cells(s2), nx), Hp.Ptrs(m2, nx), [av, bv],
                    Equal.cong(Cr.Cir.Cells, List<&2, U32>, z => Hp.Ptrs(z, nx), Lg.St.cells(s2), m2, ec), epnx)),
                K.bool.and_i(Hp.V.in(x, s2, Con{nx, L}, av), Hp.V.in(x, s2, Con{nx, L}, bv) && True{},
                  in.vin_bump_mono(x, st, L, r, pg, v, av, himfi, hfinx, hvin_a),
                  K.bool.and_i(Hp.V.in(x, s2, Con{nx, L}, bv), True{}, in.vin_bump_mono(x, st, L, r, pg, v, bv, himfi, hfinx, hvin_b), {==})))
              +hclo2 = K.bool.and_i(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(s2), nx), x, s2, Con{nx, L}), Hp.Clo.go(L, x, s2, Con{nx, L}),
                hclo_nx, in.clo_go_bump(L, x, st, L, r, pg, v, hnm, himfi, hfinx, hclo))
              # Root nx: own, is_cell, tm, rc, cells
              +hroi2 = K.bool.or_l(Hp.V.own(x, s2, nx), Hp.V.img(x, Lg.St.cells(s2), nx),
                K.bool.and_l(Hp.V.own(x, s2, nx), Hp.V.all.own(L, x, s2), haow2))
              +hfn_st = Equal.trans(Bool, U32.is_le(Lg.St.first(st), nx), U32.is_le(Hp.Cx.fi(x), nx), True{},
                Equal.cong(U32, Bool, z => U32.is_le(z, nx), Lg.St.first(st), Hp.Cx.fi(x), Equal.sym(U32, Hp.Cx.fi(x), Lg.St.first(st), efi)), hfinx)
              +hric2 = in.hic_put(Lg.St.alloc(st, r, pg), nx, v, in.alloc_next_is_cell(st, r, pg, hfn_st, hlt))
              +hrtm2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(Lg.St.next(s2)), x, Lg.St.cells(s2), nx, 0n), Hp.V.tm(1n+g, x, m2, nx, 0n), Some{tnew},
                Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(Lg.St.next(s2)), x, Lg.St.cells(s2), nx, 0n), Hp.V.tm(1n+g, x, Lg.St.cells(s2), nx, 0n), Hp.V.tm(1n+g, x, m2, nx, 0n),
                  Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, Lg.St.cells(s2), nx, 0n), U32.to_nat(Lg.St.next(s2)), 1n+g, enx),
                  Equal.cong(Cr.Cir.Cells, Maybe<&2, Bk.Term>, z => Hp.V.tm(1n+g, x, z, nx, 0n), Lg.St.cells(s2), m2, ec)),
                htm_new)
              +hagcl = Hp.agree.put(Hp.V.cells(g, m, cl), m, nx, v, in.all_in_not_mem(Hp.V.cells(g, m, cl), x, st, L, nx, hcova, hvf))
              +hags = Hp.agree.put(Hp.V.cells(g, m, cstat), m, nx, v, in.all_in_not_mem(Hp.V.cells(g, m, cstat), x, st, L, nx, halls, hvf))
              +hrccl2 = Equal.trans(Bool, Hp.V.rc(g, m2, cl, 0n), Hp.V.rc(g, m, cl, 0n), True{}, Hp.view.rc_frame(g, m, m2, cl, 0n, hagcl), hrrc)
              +hrcs2 = Equal.trans(Bool, Hp.V.rc(g, m2, cstat, 0n), Hp.V.rc(g, m, cstat, 0n), True{}, Hp.view.rc_frame(g, m, m2, cstat, 0n, hags), hrcs)
              +hrca2 = K.bool.case(rl, {Hp.V.rc(g, m2, av, 0n) == True{} : Bool},
                ht => (%Equal.sym(Bool, rl, True{}, ht) : {Hp.V.rc(g, m2, Bool.pick(U32, _, cl, cstat), 0n) == True{} : Bool}; hrccl2),
                hf => (%Equal.sym(Bool, rl, False{}, hf) : {Hp.V.rc(g, m2, Bool.pick(U32, _, cl, cstat), 0n) == True{} : Bool}; hrcs2))
              +hrcb2 = K.bool.case(rl, {Hp.V.rc(g, m2, bv, 0n) == True{} : Bool},
                ht => (%Equal.sym(Bool, rl, True{}, ht) : {Hp.V.rc(g, m2, Bool.pick(U32, _, cstat, cl), 0n) == True{} : Bool}; hrcs2),
                hf => (%Equal.sym(Bool, rl, False{}, hf) : {Hp.V.rc(g, m2, Bool.pick(U32, _, cstat, cl), 0n) == True{} : Bool}; hrccl2))
              +hrrc2 = Equal.trans(Bool, Hp.V.rc(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), nx, 0n), Hp.V.rc(1n+g, m2, nx, 0n), True{},
                Equal.trans(Bool, Hp.V.rc(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), nx, 0n), Hp.V.rc(1n+g, Lg.St.cells(s2), nx, 0n), Hp.V.rc(1n+g, m2, nx, 0n),
                  Equal.cong(Nat, Bool, z => Hp.V.rc(z, Lg.St.cells(s2), nx, 0n), U32.to_nat(Lg.St.next(s2)), 1n+g, enx),
                  Equal.cong(Cr.Cir.Cells, Bool, z => Hp.V.rc(1n+g, z, nx, 0n), Lg.St.cells(s2), m2, ec)),
                in.vrc_bin_step(g, m2, nx, tg, av, bv, etgm, emkn, ef2n, ef3n, etz, eb2, eb3, hrca2, hrcb2))
              +efr_a = K.bool.case(rl, {Hp.V.cells(g, m2, av) == Bool.pick(List<&2, U32>, rl, Hp.V.cells(g, m, cl), Hp.V.cells(g, m, cstat)) : List<&2, U32>},
                ht => (%Equal.sym(Bool, rl, True{}, ht) : {Hp.V.cells(g, m2, Bool.pick(U32, _, cl, cstat)) == Bool.pick(List<&2, U32>, _, Hp.V.cells(g, m, cl), Hp.V.cells(g, m, cstat)) : List<&2, U32>}; in.vcells_frame(g, m, m2, cl, hagcl)),
                hf => (%Equal.sym(Bool, rl, False{}, hf) : {Hp.V.cells(g, m2, Bool.pick(U32, _, cl, cstat)) == Bool.pick(List<&2, U32>, _, Hp.V.cells(g, m, cl), Hp.V.cells(g, m, cstat)) : List<&2, U32>}; in.vcells_frame(g, m, m2, cstat, hags)))
              +efr_b = K.bool.case(rl, {Hp.V.cells(g, m2, bv) == Bool.pick(List<&2, U32>, rl, Hp.V.cells(g, m, cstat), Hp.V.cells(g, m, cl)) : List<&2, U32>},
                ht => (%Equal.sym(Bool, rl, True{}, ht) : {Hp.V.cells(g, m2, Bool.pick(U32, _, cstat, cl)) == Bool.pick(List<&2, U32>, _, Hp.V.cells(g, m, cstat), Hp.V.cells(g, m, cl)) : List<&2, U32>}; in.vcells_frame(g, m, m2, cstat, hags)),
                hf => (%Equal.sym(Bool, rl, False{}, hf) : {Hp.V.cells(g, m2, Bool.pick(U32, _, cstat, cl)) == Bool.pick(List<&2, U32>, _, Hp.V.cells(g, m, cstat), Hp.V.cells(g, m, cl)) : List<&2, U32>}; in.vcells_frame(g, m, m2, cl, hagcl)))
              +hs2 = {Con{nx, List.append(&2, U32, Bool.pick(List<&2, U32>, rl, Hp.V.cells(g, m, cl), Hp.V.cells(g, m, cstat)), Bool.pick(List<&2, U32>, rl, Hp.V.cells(g, m, cstat), Hp.V.cells(g, m, cl)))} : List<&2, U32>}
              +ecs_nx = Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), nx),
                Con{nx, List.append(&2, U32, Hp.V.cells(g, m2, av), Hp.V.cells(g, m2, bv))}, hs2,
                Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), nx), Hp.V.cells(1n+g, m2, nx),
                  Con{nx, List.append(&2, U32, Hp.V.cells(g, m2, av), Hp.V.cells(g, m2, bv))},
                  Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), nx), Hp.V.cells(1n+g, Lg.St.cells(s2), nx), Hp.V.cells(1n+g, m2, nx),
                    Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, Lg.St.cells(s2), nx), U32.to_nat(Lg.St.next(s2)), 1n+g, enx),
                    Equal.cong(Cr.Cir.Cells, List<&2, U32>, z => Hp.V.cells(1n+g, z, nx), Lg.St.cells(s2), m2, ec)),
                  in.vcells_bin_step(g, m2, nx, av, bv, emkn, ef2n, ef3n)),
                Equal.trans(List<&2, U32>, Con{nx, List.append(&2, U32, Hp.V.cells(g, m2, av), Hp.V.cells(g, m2, bv))},
                  Con{nx, List.append(&2, U32, Bool.pick(List<&2, U32>, rl, Hp.V.cells(g, m, cl), Hp.V.cells(g, m, cstat)), Hp.V.cells(g, m2, bv))}, hs2,
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{nx, List.append(&2, U32, z, Hp.V.cells(g, m2, bv))},
                    Hp.V.cells(g, m2, av), Bool.pick(List<&2, U32>, rl, Hp.V.cells(g, m, cl), Hp.V.cells(g, m, cstat)), efr_a),
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{nx, List.append(&2, U32, Bool.pick(List<&2, U32>, rl, Hp.V.cells(g, m, cl), Hp.V.cells(g, m, cstat)), z)},
                    Hp.V.cells(g, m2, bv), Bool.pick(List<&2, U32>, rl, Hp.V.cells(g, m, cstat), Hp.V.cells(g, m, cl)), efr_b)))
              # Cov
              +hcov_nx = K.bool.and_i(Bool.not(Hp.Fl(m2, nx, Mc.F.build())) && (Hp.Fl(m2, nx, Mc.F.static()) || K.Mem(hs2, nx)), Hp.V.st.ok(m2, nx),
                K.bool.and_i(Bool.not(Hp.Fl(m2, nx, Mc.F.build())), Hp.Fl(m2, nx, Mc.F.static()) || K.Mem(hs2, nx),
                  Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, nx, Mc.F.build()), False{}, enbdm),
                  K.bool.or_r(Hp.Fl(m2, nx, Mc.F.static()), K.Mem(hs2, nx), K.bool.or_l(U32.is_eq(nx, nx), K.Mem(List.append(&2, U32, Bool.pick(List<&2, U32>, rl, Hp.V.cells(g, m, cl), Hp.V.cells(g, m, cstat)), Bool.pick(List<&2, U32>, rl, Hp.V.cells(g, m, cstat), Hp.V.cells(g, m, cl))), nx), in.u32_eq_refl(nx)))),
                K.bool.or_l(Bool.not(Hp.Fl(m2, nx, Mc.F.static())), Hp.V.all.static(Hp.Ptrs(m2, nx), m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, nx))) || Bool.not(U32.is_zero(Hp.Fv(m2, nx)))),
                  Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, nx, Mc.F.static()), False{}, enstm)))
              +hcovg2 = Equal.trans(Bool, Hp.Cov.go(Con{nx, L}, Lg.St.cells(s2), Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), nx)),
                Hp.Cov.go(Con{nx, L}, m2, hs2), True{},
                Equal.trans(Bool, Hp.Cov.go(Con{nx, L}, Lg.St.cells(s2), Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), nx)),
                  Hp.Cov.go(Con{nx, L}, Lg.St.cells(s2), hs2), Hp.Cov.go(Con{nx, L}, m2, hs2),
                  Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(Con{nx, L}, Lg.St.cells(s2), z),
                    Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), nx), hs2, ecs_nx),
                  Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Cov.go(Con{nx, L}, z, hs2), Lg.St.cells(s2), m2, ec)),
                K.bool.and_i(Bool.not(Hp.Fl(m2, nx, Mc.F.build())) && (Hp.Fl(m2, nx, Mc.F.static()) || K.Mem(hs2, nx)) && Hp.V.st.ok(m2, nx),
                  Hp.Cov.go(L, m2, hs2), hcov_nx, in.cov_go_bump_wrap(L, x, st, L, v, rl, Hp.V.cells(g, m, cl), Hp.V.cells(g, m, cstat), hnm, hvf, hclo, hcovg)))
              +hall_cl2 = in.all_in_bump(Hp.V.cells(g, m, cl), x, st, L, r, pg, v, himfi, hfinx, hcova)
              +hall_st2 = in.all_in_bump(Hp.V.cells(g, m, cstat), x, st, L, r, pg, v, himfi, hfinx, halls)
              +hall_p1 = K.bool.case(rl, {Hp.V.all.in(Bool.pick(List<&2, U32>, rl, Hp.V.cells(g, m, cl), Hp.V.cells(g, m, cstat)), x, s2, Con{nx, L}) == True{} : Bool},
                ht => (%Equal.sym(Bool, rl, True{}, ht) : {Hp.V.all.in(Bool.pick(List<&2, U32>, _, Hp.V.cells(g, m, cl), Hp.V.cells(g, m, cstat)), x, s2, Con{nx, L}) == True{} : Bool}; hall_cl2),
                hf => (%Equal.sym(Bool, rl, False{}, hf) : {Hp.V.all.in(Bool.pick(List<&2, U32>, _, Hp.V.cells(g, m, cl), Hp.V.cells(g, m, cstat)), x, s2, Con{nx, L}) == True{} : Bool}; hall_st2))
              +hall_p2 = K.bool.case(rl, {Hp.V.all.in(Bool.pick(List<&2, U32>, rl, Hp.V.cells(g, m, cstat), Hp.V.cells(g, m, cl)), x, s2, Con{nx, L}) == True{} : Bool},
                ht => (%Equal.sym(Bool, rl, True{}, ht) : {Hp.V.all.in(Bool.pick(List<&2, U32>, _, Hp.V.cells(g, m, cstat), Hp.V.cells(g, m, cl)), x, s2, Con{nx, L}) == True{} : Bool}; hall_st2),
                hf => (%Equal.sym(Bool, rl, False{}, hf) : {Hp.V.all.in(Bool.pick(List<&2, U32>, _, Hp.V.cells(g, m, cstat), Hp.V.cells(g, m, cl)), x, s2, Con{nx, L}) == True{} : Bool}; hall_cl2))
              +hvinnx = K.bool.or_l(K.Mem(Con{nx, L}, nx), Hp.V.img(x, Lg.St.cells(s2), nx), K.bool.or_l(U32.is_eq(nx, nx), K.Mem(L, nx), in.u32_eq_refl(nx)))
              +hcova2 = Equal.trans(Bool, Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), nx), x, s2, Con{nx, L}),
                Hp.V.all.in(hs2, x, s2, Con{nx, L}), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s2, Con{nx, L}), Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), nx), hs2, ecs_nx),
                K.bool.and_i(Hp.V.in(x, s2, Con{nx, L}, nx),
                  Hp.V.all.in(List.append(&2, U32, Bool.pick(List<&2, U32>, rl, Hp.V.cells(g, m, cl), Hp.V.cells(g, m, cstat)), Bool.pick(List<&2, U32>, rl, Hp.V.cells(g, m, cstat), Hp.V.cells(g, m, cl))), x, s2, Con{nx, L}),
                  hvinnx, in.all_in_append(Bool.pick(List<&2, U32>, rl, Hp.V.cells(g, m, cl), Hp.V.cells(g, m, cstat)), Bool.pick(List<&2, U32>, rl, Hp.V.cells(g, m, cstat), Hp.V.cells(g, m, cl)), x, s2, Con{nx, L}, hall_p1, hall_p2)))
              +evstat = Equal.trans(Nat, Hp.V.stat(Con{nx, L}, Lg.St.cells(s2)), Hp.V.stat(Con{nx, L}, m2), Hp.V.stat(L, m),
                Equal.cong(Cr.Cir.Cells, Nat, z => Hp.V.stat(Con{nx, L}, z), Lg.St.cells(s2), m2, ec),
                Equal.trans(Nat, Nat.add(Bool.pick(Nat, Hp.Fl(m2, nx, Mc.F.static()), 1n, 0n), Hp.V.stat(L, m2)),
                  Hp.V.stat(L, m2), Hp.V.stat(L, m),
                  Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.V.stat(L, m2)), Hp.Fl(m2, nx, Mc.F.static()), False{}, enstm),
                  in.vstat_set_out(L, m, nx, v, hnm)))
              +hstat2 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(Con{nx, L}, Lg.St.cells(s2)), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), True{},
                Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(Con{nx, L}, Lg.St.cells(s2)), Hp.V.stat(L, m), evstat), hstat)
              +hh2 = in.pack_H1(x, s2, Con{nx, L}, nx, tnew, hfr2, hnod2, haow2, hlen2, hfix2, hcnt2, hclo2, hroi2, hric2, hrtm2, hrrc2, hsp2, hcovg2, hcova2, hstat2)
              +erstat = Equal.trans(Nat, R.Stat(s2), Nat.add(R.Stat(st), 0n), R.Stat(st),
                Equal.trans(Nat, R.Stat(s2), Nat.add(R.Stat(st), Bool.pick(Nat, U32.is_ne(U32.and(hv, Mc.F.static()), 0), 1n, 0n)), Nat.add(R.Stat(st), 0n),
                  in.rstat_bump(st, r, pg, v, hfn_st, hlt),
                  Equal.cong(Bool, Nat, z => Nat.add(R.Stat(st), Bool.pick(Nat, z, 1n, 0n)), U32.is_ne(U32.and(hv, Mc.F.static()), 0), False{}, enst)),
                N.add_zero(R.Stat(st)))
              +hfvnx = Equal.trans(U32, Hp.Fv(Lg.St.cells(s2), nx), Hp.Fv(m2, nx), 0,
                Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fv(z, nx), Lg.St.cells(s2), m2, ec),
                Equal.trans(U32, Hp.Fv(m2, nx), U32.shrn(hv, 13n), 0, Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, nx), hv, ef0n), efv0))
              in.BumpCountedRes{hh2, erstat, evstat, ecached, hfr2, enx, hfvnx}

# Wrappers for hv = 842 (Tup) and hv = 72 (App)
def in.bump_counted_tup.of(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +r: Nat, +pg: U32, +rl: Bool, +cstat: U32, +tstat: Bk.Term,
  +hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool},
  +hfvcl: {Hp.Fv(Lg.St.cells(st), cl) == 0 : U32},
  +hdl: {El.Term.is_data(tl) == True{} : Bool}, +hds: {El.Term.is_data(tstat) == True{} : Bool},
  +hvl: {El.Eval.vals(Hp.Cx.ds(x), tl, False{}) == True{} : Bool}, +hvs: {El.Eval.vals(Hp.Cx.ds(x), tstat, False{}) == True{} : Bool},
  hp1: in.H1Parts<x, st, L, cl, tl>,
  sc1: in.StatCell<x, st, L, cstat, tstat>,
  hp2: in.H1Parts<x, st, L, cl, tl>,
  bb: in.BumpBase<x, st, L, r, pg, Cr.Cir.Cell{842, 1, Bool.pick(U32, rl, cl, cstat), Bool.pick(U32, rl, cstat, cl), 0}>,
  sc2: in.StatCell<x, st, L, cstat, tstat>) ->
  in.BumpCountedRes<x, st, L, r, pg, 842, Bool.pick(U32, rl, cl, cstat), Bool.pick(U32, rl, cstat, cl),
    Bk.Term.Tup{Bk.Quan.Q1{}, Bool.pick(Bk.Term, rl, tl, tstat), Bool.pick(Bk.Term, rl, tstat, tl)}>:
  match hp1:
    case in.H1Parts{_, +haow, _, fixp, _, _, _, _, +hrtm, _, _, _, +hcova, _}:
      match fixp:
        case in.FixParts{+himg, _, _, +himfi, +hfinx, _, _, _, _}:
          match sc1:
            case in.StatCell{+hvins, _, +hfvs, +htms, _, +halls}:
              +av = Bool.pick(U32, rl, cl, cstat)
              +bv = Bool.pick(U32, rl, cstat, cl)
              +ta = Bool.pick(Bk.Term, rl, tl, tstat)
              +tb = Bool.pick(Bk.Term, rl, tstat, tl)
              +v = {Cr.Cir.Cell{842, 1, av, bv, 0} : Cr.Cir.Cell}
              +nx = Lg.St.next(st)
              +m = Lg.St.cells(st)
              +g = U32.to_nat(nx)
              +m2 = Cr.Cir.Cells.set(m, nx, v)
              +hvf = in.vin_fresh_false(x, st, L, haow, himfi, hfinx)
              +h290 = in.img_le_290(x, m, himg)
              +hnx_nz = in.u32_zero_of_nat(nx, N.le_trans(1n, 290n, U32.to_nat(nx), Unit{},
                N.le_trans(290n, U32.to_nat(Hp.Cx.im(x)), U32.to_nat(nx), in.u32_le_nat(290, Hp.Cx.im(x), h290),
                  N.le_trans(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(nx),
                    N.weaken(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), in.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), himfi)),
                    in.u32_le_nat(Hp.Cx.fi(x), nx, hfinx)))))
              +ef0n = in.fd_set_eq(0n, m, nx, v)
              +hstnx = K.bool.or_l(Bool.not(Hp.Fl(m2, nx, Mc.F.static())),
                Hp.V.all.static(Hp.Ptrs(m2, nx), m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, nx))) || Bool.not(U32.is_zero(Hp.Fv(m2, nx)))),
                Equal.cong(U32, Bool, z => Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)), Hp.Fd(0n, m2, nx), 842, ef0n))
              +hnmcl = in.all_in_not_mem(Hp.V.cells(g, m, cl), x, st, L, nx, hcova, hvf)
              +hnms = in.all_in_not_mem(Hp.V.cells(g, m, cstat), x, st, L, nx, halls, hvf)
              +hagcl = Hp.agree.put(Hp.V.cells(g, m, cl), m, nx, v, hnmcl)
              +hags = Hp.agree.put(Hp.V.cells(g, m, cstat), m, nx, v, hnms)
              +hnecl = in.vcells_ne_of_not_mem(g, m, cl, nx, in.u32_ne_zero(nx, hnx_nz), hnmcl)
              +hnes = K.bool.case(U32.is_eq(nx, cstat), {U32.is_eq(nx, cstat) == False{} : Bool},
                ht => K.bool.tf2({U32.is_eq(nx, cstat) == False{} : Bool}, Hp.V.in(x, st, L, nx),
                  Equal.trans(Bool, Hp.V.in(x, st, L, nx), Hp.V.in(x, st, L, cstat), True{},
                    Equal.cong(U32, Bool, z => Hp.V.in(x, st, L, z), nx, cstat, in.u32_eq_ok(nx, cstat, ht)), hvins), hvf), hf => hf)
              +hfvcl2 = Equal.trans(U32, Hp.Fv(m2, cl), Hp.Fv(m, cl), 0, Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, cl), Hp.Fd(0n, m, cl), in.fd_set_ne(0n, m, nx, v, cl, hnecl)), hfvcl)
              +hfvs2 = Equal.trans(U32, Hp.Fv(m2, cstat), Hp.Fv(m, cstat), 0, Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, cstat), Hp.Fd(0n, m, cstat), in.fd_set_ne(0n, m, nx, v, cstat, hnes)), hfvs)
              +htmcl2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m2, cl, 0n), Hp.V.tm(g, x, m, cl, 0n), Some{tl}, Hp.view.frame(g, x, m, m2, cl, 0n, hagcl), hrtm)
              +htms2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m2, cstat, 0n), Hp.V.tm(g, x, m, cstat, 0n), Some{tstat}, Hp.view.frame(g, x, m, m2, cstat, 0n, hags), htms)
              +hfva = K.bool.case(rl, {Hp.Fv(m2, av) == 0 : U32},
                ht => (%Equal.sym(Bool, rl, True{}, ht) : {Hp.Fv(m2, Bool.pick(U32, _, cl, cstat)) == 0 : U32}; hfvcl2),
                hf => (%Equal.sym(Bool, rl, False{}, hf) : {Hp.Fv(m2, Bool.pick(U32, _, cl, cstat)) == 0 : U32}; hfvs2))
              +hfvb = K.bool.case(rl, {Hp.Fv(m2, bv) == 0 : U32},
                ht => (%Equal.sym(Bool, rl, True{}, ht) : {Hp.Fv(m2, Bool.pick(U32, _, cstat, cl)) == 0 : U32}; hfvs2),
                hf => (%Equal.sym(Bool, rl, False{}, hf) : {Hp.Fv(m2, Bool.pick(U32, _, cstat, cl)) == 0 : U32}; hfvcl2))
              +htma = K.bool.case(rl, {Hp.V.tm(g, x, m2, av, 0n) == Some{ta} : Maybe<&2, Bk.Term>},
                ht => (%Equal.sym(Bool, rl, True{}, ht) : {Hp.V.tm(g, x, m2, Bool.pick(U32, _, cl, cstat), 0n) == Some{Bool.pick(Bk.Term, _, tl, tstat)} : Maybe<&2, Bk.Term>}; htmcl2),
                hf => (%Equal.sym(Bool, rl, False{}, hf) : {Hp.V.tm(g, x, m2, Bool.pick(U32, _, cl, cstat), 0n) == Some{Bool.pick(Bk.Term, _, tl, tstat)} : Maybe<&2, Bk.Term>}; htms2))
              +htmb = K.bool.case(rl, {Hp.V.tm(g, x, m2, bv, 0n) == Some{tb} : Maybe<&2, Bk.Term>},
                ht => (%Equal.sym(Bool, rl, True{}, ht) : {Hp.V.tm(g, x, m2, Bool.pick(U32, _, cstat, cl), 0n) == Some{Bool.pick(Bk.Term, _, tstat, tl)} : Maybe<&2, Bk.Term>}; htms2),
                hf => (%Equal.sym(Bool, rl, False{}, hf) : {Hp.V.tm(g, x, m2, Bool.pick(U32, _, cstat, cl), 0n) == Some{Bool.pick(Bk.Term, _, tstat, tl)} : Maybe<&2, Bk.Term>}; htmcl2))
              +hda = K.bool.case(rl, {El.Term.is_data(ta) == True{} : Bool},
                ht => (%Equal.sym(Bool, rl, True{}, ht) : {El.Term.is_data(Bool.pick(Bk.Term, _, tl, tstat)) == True{} : Bool}; hdl),
                hf => (%Equal.sym(Bool, rl, False{}, hf) : {El.Term.is_data(Bool.pick(Bk.Term, _, tl, tstat)) == True{} : Bool}; hds))
              +hdb = K.bool.case(rl, {El.Term.is_data(tb) == True{} : Bool},
                ht => (%Equal.sym(Bool, rl, True{}, ht) : {El.Term.is_data(Bool.pick(Bk.Term, _, tstat, tl)) == True{} : Bool}; hds),
                hf => (%Equal.sym(Bool, rl, False{}, hf) : {El.Term.is_data(Bool.pick(Bk.Term, _, tstat, tl)) == True{} : Bool}; hdl))
              +hva = K.bool.case(rl, {El.Eval.vals(Hp.Cx.ds(x), ta, False{}) == True{} : Bool},
                ht => (%Equal.sym(Bool, rl, True{}, ht) : {El.Eval.vals(Hp.Cx.ds(x), Bool.pick(Bk.Term, _, tl, tstat), False{}) == True{} : Bool}; hvl),
                hf => (%Equal.sym(Bool, rl, False{}, hf) : {El.Eval.vals(Hp.Cx.ds(x), Bool.pick(Bk.Term, _, tl, tstat), False{}) == True{} : Bool}; hvs))
              +hvb = K.bool.case(rl, {El.Eval.vals(Hp.Cx.ds(x), tb, False{}) == True{} : Bool},
                ht => (%Equal.sym(Bool, rl, True{}, ht) : {El.Eval.vals(Hp.Cx.ds(x), Bool.pick(Bk.Term, _, tstat, tl), False{}) == True{} : Bool}; hvs),
                hf => (%Equal.sym(Bool, rl, False{}, hf) : {El.Eval.vals(Hp.Cx.ds(x), Bool.pick(Bk.Term, _, tstat, tl), False{}) == True{} : Bool}; hvl))
              +htm_new = in.vtm_tup_step(g, x, m2, nx, 842, av, bv, ta, tb, hnx_nz, ef0n, in.fd_set_eq(2n, m, nx, v), in.fd_set_eq(3n, m, nx, v),
                {==}, {==}, {==}, {==}, {==}, hstnx, hfva, hfvb, htma, htmb, hda, hdb, hva, hvb)
              in.bump_counted_bin.of(x, st, L, cl, tl, r, pg, 842, 10, rl, cstat, tstat, Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb},
                hlt, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, htm_new, hp2, bb, sc2)

def in.bump_counted_tup(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +r: Nat, +pg: U32, +rl: Bool, +cstat: U32, +tstat: Bk.Term,
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool},
  +hrf: {Nat.is_eq(r, Mc.R.free()) == False{} : Bool},
  +hrs: {Nat.is_eq(r, Mc.R.sp()) == False{} : Bool},
  +hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool},
  +hfvcl: {Hp.Fv(Lg.St.cells(st), cl) == 0 : U32},
  +hdl: {El.Term.is_data(tl) == True{} : Bool}, +hds: {El.Term.is_data(tstat) == True{} : Bool},
  +hvl: {El.Eval.vals(Hp.Cx.ds(x), tl, False{}) == True{} : Bool}, +hvs: {El.Eval.vals(Hp.Cx.ds(x), tstat, False{}) == True{} : Bool},
  +hh: {Hp.H(x, st, L, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool},
  +sc: in.StatCell<x, st, L, cstat, tstat>) ->
  in.BumpCountedRes<x, st, L, r, pg, 842, Bool.pick(U32, rl, cl, cstat), Bool.pick(U32, rl, cstat, cl),
    Bk.Term.Tup{Bk.Quan.Q1{}, Bool.pick(Bk.Term, rl, tl, tstat), Bool.pick(Bk.Term, rl, tstat, tl)}>:
  +hp = in.unpack_H1(x, st, L, cl, tl, hfr, hh)
  +v = {Cr.Cir.Cell{842, 1, Bool.pick(U32, rl, cl, cstat), Bool.pick(U32, rl, cstat, cl), 0} : Cr.Cir.Cell}
  +bb = in.mk_bump_base(x, st, L, cl, tl, r, pg, v, hfr, hr, hrf, hrs, hlt, hp)
  in.bump_counted_tup.of(x, st, L, cl, tl, r, pg, rl, cstat, tstat, hlt, hfvcl, hdl, hds, hvl, hvs, hp, sc, hp, bb, sc)

def in.bump_counted_app.of(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +r: Nat, +pg: U32, +cstat: U32, +tstat: Bk.Term,
  +hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool},
  +hfvcl: {Hp.Fv(Lg.St.cells(st), cl) == 0 : U32},
  hp1: in.H1Parts<x, st, L, cl, tl>,
  sc1: in.StatCell<x, st, L, cstat, tstat>,
  hp2: in.H1Parts<x, st, L, cl, tl>,
  bb: in.BumpBase<x, st, L, r, pg, Cr.Cir.Cell{72, 1, cstat, cl, 0}>,
  sc2: in.StatCell<x, st, L, cstat, tstat>) ->
  in.BumpCountedRes<x, st, L, r, pg, 72, cstat, cl, Bk.Term.App{Bk.Quan.Q1{}, tstat, tl}>:
  match hp1:
    case in.H1Parts{_, +haow, _, fixp, _, _, _, _, +hrtm, _, _, _, +hcova, _}:
      match fixp:
        case in.FixParts{+himg, _, _, +himfi, +hfinx, _, _, _, _}:
          match sc1:
            case in.StatCell{+hvins, _, +hfvs, +htms, _, +halls}:
              +v = {Cr.Cir.Cell{72, 1, cstat, cl, 0} : Cr.Cir.Cell}
              +nx = Lg.St.next(st)
              +m = Lg.St.cells(st)
              +g = U32.to_nat(nx)
              +m2 = Cr.Cir.Cells.set(m, nx, v)
              +hvf = in.vin_fresh_false(x, st, L, haow, himfi, hfinx)
              +h290 = in.img_le_290(x, m, himg)
              +hnx_nz = in.u32_zero_of_nat(nx, N.le_trans(1n, 290n, U32.to_nat(nx), Unit{},
                N.le_trans(290n, U32.to_nat(Hp.Cx.im(x)), U32.to_nat(nx), in.u32_le_nat(290, Hp.Cx.im(x), h290),
                  N.le_trans(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(nx),
                    N.weaken(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), in.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), himfi)),
                    in.u32_le_nat(Hp.Cx.fi(x), nx, hfinx)))))
              +hnmcl = in.all_in_not_mem(Hp.V.cells(g, m, cl), x, st, L, nx, hcova, hvf)
              +hnms = in.all_in_not_mem(Hp.V.cells(g, m, cstat), x, st, L, nx, halls, hvf)
              +hagcl = Hp.agree.put(Hp.V.cells(g, m, cl), m, nx, v, hnmcl)
              +hags = Hp.agree.put(Hp.V.cells(g, m, cstat), m, nx, v, hnms)
              +hnecl = in.vcells_ne_of_not_mem(g, m, cl, nx, in.u32_ne_zero(nx, hnx_nz), hnmcl)
              +hnes = K.bool.case(U32.is_eq(nx, cstat), {U32.is_eq(nx, cstat) == False{} : Bool},
                ht => K.bool.tf2({U32.is_eq(nx, cstat) == False{} : Bool}, Hp.V.in(x, st, L, nx),
                  Equal.trans(Bool, Hp.V.in(x, st, L, nx), Hp.V.in(x, st, L, cstat), True{},
                    Equal.cong(U32, Bool, z => Hp.V.in(x, st, L, z), nx, cstat, in.u32_eq_ok(nx, cstat, ht)), hvins), hvf), hf => hf)
              +hfvcl2 = Equal.trans(U32, Hp.Fv(m2, cl), Hp.Fv(m, cl), 0, Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, cl), Hp.Fd(0n, m, cl), in.fd_set_ne(0n, m, nx, v, cl, hnecl)), hfvcl)
              +hfvs2 = Equal.trans(U32, Hp.Fv(m2, cstat), Hp.Fv(m, cstat), 0, Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, cstat), Hp.Fd(0n, m, cstat), in.fd_set_ne(0n, m, nx, v, cstat, hnes)), hfvs)
              +htmcl2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m2, cl, 0n), Hp.V.tm(g, x, m, cl, 0n), Some{tl}, Hp.view.frame(g, x, m, m2, cl, 0n, hagcl), hrtm)
              +htms2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m2, cstat, 0n), Hp.V.tm(g, x, m, cstat, 0n), Some{tstat}, Hp.view.frame(g, x, m, m2, cstat, 0n, hags), htms)
              +htm_new = in.vtm_app_step(g, x, m2, nx, cstat, cl, tstat, tl, hnx_nz, in.fd_set_eq(0n, m, nx, v), in.fd_set_eq(2n, m, nx, v), in.fd_set_eq(3n, m, nx, v),
                hfvs2, hfvcl2, htms2, htmcl2)
              in.bump_counted_bin.of(x, st, L, cl, tl, r, pg, 72, 8, False{}, cstat, tstat, Bk.Term.App{Bk.Quan.Q1{}, tstat, tl},
                hlt, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, htm_new, hp2, bb, sc2)

def in.bump_counted_app(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +r: Nat, +pg: U32, +cstat: U32, +tstat: Bk.Term,
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool},
  +hrf: {Nat.is_eq(r, Mc.R.free()) == False{} : Bool},
  +hrs: {Nat.is_eq(r, Mc.R.sp()) == False{} : Bool},
  +hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool},
  +hfvcl: {Hp.Fv(Lg.St.cells(st), cl) == 0 : U32},
  +hh: {Hp.H(x, st, L, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool},
  +sc: in.StatCell<x, st, L, cstat, tstat>) ->
  in.BumpCountedRes<x, st, L, r, pg, 72, cstat, cl, Bk.Term.App{Bk.Quan.Q1{}, tstat, tl}>:
  +hp = in.unpack_H1(x, st, L, cl, tl, hfr, hh)
  +v = {Cr.Cir.Cell{72, 1, cstat, cl, 0} : Cr.Cir.Cell}
  +bb = in.mk_bump_base(x, st, L, cl, tl, r, pg, v, hfr, hr, hrf, hrs, hlt, hp)
  in.bump_counted_app.of(x, st, L, cl, tl, r, pg, cstat, tstat, hlt, hfvcl, hp, sc, hp, bb, sc)

# Lemma 9C: Store cu into cache slot s (field 2) preserves H
def in.cnt_go_store2(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +s: U32, +cu: U32,
  +hnm: {K.Mem(cs, s) == False{} : Bool}, +hnmL: {K.Mem(L, s) == False{} : Bool},
  +hcnt: {Hp.Cnt.go(cs, m, L, rs) == True{} : Bool}) ->
  {Hp.Cnt.go(cs, Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), cu)), L, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +v = Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), cu)
      +m2 = Cr.Cir.Cells.set(m, s, v)
      +hne = in.u32_ne_sym(c, s, in.or_fl(U32.is_eq(c, s), K.Mem(rest, s), hnm))
      +ef0 = in.fd_set_ne(0n, m, s, v, c, hne)
      +ef1 = in.fd_set_ne(1n, m, s, v, c, hne)
      +erefs = in.refs_set_out(L, m, s, v, c, hnmL)
      +hd = K.bool.and_l(Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +tl = K.bool.and_r(Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +ehd = Equal.trans(Bool,
        Bool.not(Hp.V.counted(m2, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(L, m2, c), Hp.Rt.count(rs, c))),
        Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m2, c), Hp.Rt.count(rs, c))),
        Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))),
        Equal.trans(Bool,
          Bool.not(Hp.V.counted(m2, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(L, m2, c), Hp.Rt.count(rs, c))),
          Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(L, m2, c), Hp.Rt.count(rs, c))),
          Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m2, c), Hp.Rt.count(rs, c))),
          Equal.cong(U32, Bool, f0 => Bool.not(U32.is_lt(U32.and(f0, 63), 19) && Bool.not(U32.is_ne(U32.and(f0, Mc.F.static()), 0)) &&
            Bool.not(U32.is_ne(U32.and(f0, Mc.F.build()), 0))) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(L, m2, c), Hp.Rt.count(rs, c))),
            Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0),
          Equal.cong(U32, Bool, f1 => Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(f1), Nat.add(Hp.V.refs(L, m2, c), Hp.Rt.count(rs, c))),
            Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1)),
        Equal.cong(Nat, Bool, z => Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(z, Hp.Rt.count(rs, c))),
          Hp.V.refs(L, m2, c), Hp.V.refs(L, m, c), erefs))
      K.bool.and_i(Bool.not(Hp.V.counted(m2, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(L, m2, c), Hp.Rt.count(rs, c))),
        Hp.Cnt.go(rest, m2, L, rs),
        Equal.trans(Bool, Bool.not(Hp.V.counted(m2, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(L, m2, c), Hp.Rt.count(rs, c))),
          Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))), True{}, ehd, hd),
        in.cnt_go_store2(rest, m, L, rs, s, cu, in.or_fr(U32.is_eq(c, s), K.Mem(rest, s), hnm), hnmL, tl))

def in.clo_go_store2(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +s: U32, +cu: U32,
  +hnm: {K.Mem(cs, s) == False{} : Bool},
  +hc: {Hp.Clo.go(cs, x, st, L) == True{} : Bool}) ->
  {Hp.Clo.go(cs, x, Lg.St.store(st, 2n, s, cu), L) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +s2 = Lg.St.store(st, 2n, s, cu)
      +v = Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(Lg.St.cells(st), s), cu)
      +hne = in.u32_ne_sym(c, s, in.or_fl(U32.is_eq(c, s), K.Mem(rest, s), hnm))
      +ep = Equal.trans(List<&2, U32>, Hp.Ptrs(Lg.St.cells(s2), c), Hp.Ptrs(Cr.Cir.Cells.set(Lg.St.cells(st), s, v), c), Hp.Ptrs(Lg.St.cells(st), c),
        Equal.cong(Cr.Cir.Cells, List<&2, U32>, z => Hp.Ptrs(z, c), Lg.St.cells(s2), Cr.Cir.Cells.set(Lg.St.cells(st), s, v), Lg.cells.store(st, 2n, s, cu)),
        in.ptrs_set_ne(Lg.St.cells(st), s, v, c, hne))
      +h1 = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), Hp.Clo.go(rest, x, st, L), hc)
      +h2 = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), Hp.Clo.go(rest, x, st, L), hc)
      +h1b = Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(Lg.St.cells(s2), c), x, s2, L), Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, s2, L), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s2, L), Hp.Ptrs(Lg.St.cells(s2), c), Hp.Ptrs(Lg.St.cells(st), c), ep),
        in.all_in_store2(Hp.Ptrs(Lg.St.cells(st), c), x, st, L, s, cu, h1))
      K.bool.and_i(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(s2), c), x, s2, L), Hp.Clo.go(rest, x, s2, L),
        h1b, in.clo_go_store2(rest, x, st, L, s, cu, in.or_fr(U32.is_eq(c, s), K.Mem(rest, s), hnm), h2))

def in.all_static_store2(ps: List<&2, U32>, +m: Cr.Cir.Cells, +s: U32, +cu: U32) ->
  {Hp.V.all.static(ps, Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), cu))) == Hp.V.all.static(ps, m) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +m2 = Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), cu))
      +ehd = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, p), Hp.Fd(0n, m, p), in.fd0_store2(m, s, cu, p))
      %Equal.sym(Bool, Hp.Fl(m2, p, Mc.F.static()), Hp.Fl(m, p, Mc.F.static()), ehd) :
        {Bool.and(_, Hp.V.all.static(rest, m2)) == Bool.and(Hp.Fl(m, p, Mc.F.static()), Hp.V.all.static(rest, m)) : Bool}
      Equal.cong(Bool, Bool, z => Hp.Fl(m, p, Mc.F.static()) && z, Hp.V.all.static(rest, m2), Hp.V.all.static(rest, m), in.all_static_store2(rest, m, s, cu))

def in.cov_go_store2(cs: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>, +s: U32, +cu: U32,
  +hnm: {K.Mem(cs, s) == False{} : Bool},
  +hcov: {Hp.Cov.go(cs, m, hs) == True{} : Bool}) ->
  {Hp.Cov.go(cs, Cr.Cir.Cells.set(m, s, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), cu)), hs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +v = Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), cu)
      +m2 = Cr.Cir.Cells.set(m, s, v)
      +hne = in.u32_ne_sym(c, s, in.or_fl(U32.is_eq(c, s), K.Mem(rest, s), hnm))
      +ef0 = in.fd0_store2(m, s, cu, c)
      +ep = in.ptrs_set_ne(m, s, v, c, hne)
      +eas = Equal.trans(Bool, Hp.V.all.static(Hp.Ptrs(m2, c), m2), Hp.V.all.static(Hp.Ptrs(m, c), m2), Hp.V.all.static(Hp.Ptrs(m, c), m),
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.static(z, m2), Hp.Ptrs(m2, c), Hp.Ptrs(m, c), ep),
        in.all_static_store2(Hp.Ptrs(m, c), m, s, cu))
      +est = {(%Equal.sym(Bool, Hp.V.all.static(Hp.Ptrs(m2, c), m2), Hp.V.all.static(Hp.Ptrs(m, c), m), eas) :
          {Bool.or(Bool.not(Hp.Fl(m2, c, Mc.F.static())), Bool.and(_, Bool.not(U32.is_zero(Hp.Tg(m2, c))) || Bool.not(U32.is_zero(Hp.Fv(m2, c))))) == Hp.V.st.ok(m, c) : Bool};
        Equal.cong(U32, Bool, f0 => Bool.not(U32.is_ne(U32.and(f0, Mc.F.static()), 0)) ||
          (Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(U32.and(f0, 63))) || Bool.not(U32.is_zero(U32.shrn(f0, 13n))))),
          Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0)) : {Hp.V.st.ok(m2, c) == Hp.V.st.ok(m, c) : Bool}}
      +a = Bool.not(Hp.Fl(m, c, Mc.F.build()))
      +b = Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)
      +d = Hp.V.st.ok(m, c)
      +hc3 = K.bool.and_l(a && b && d, Hp.Cov.go(rest, m, hs), hcov)
      +hcovr = K.bool.and_r(a && b && d, Hp.Cov.go(rest, m, hs), hcov)
      +hc2 = K.bool.and_l(a && b, d, hc3)
      +hd = K.bool.and_r(a && b, d, hc3)
      +ha = K.bool.and_l(a, b, hc2)
      +hb = K.bool.and_r(a, b, hc2)
      +ha2 = Equal.trans(Bool, Bool.not(Hp.Fl(m2, c, Mc.F.build())), a, True{},
        Equal.cong(U32, Bool, f0 => Bool.not(U32.is_ne(U32.and(f0, Mc.F.build()), 0)), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0), ha)
      +hb2 = Equal.trans(Bool, Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs, c), b, True{},
        Equal.cong(U32, Bool, f0 => U32.is_ne(U32.and(f0, Mc.F.static()), 0) || K.Mem(hs, c), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0), hb)
      +hd2 = Equal.trans(Bool, Hp.V.st.ok(m2, c), d, True{}, est, hd)
      +h12 = K.bool.and_i(Bool.not(Hp.Fl(m2, c, Mc.F.build())), Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs, c), ha2, hb2)
      +h123 = K.bool.and_i(Bool.not(Hp.Fl(m2, c, Mc.F.build())) && (Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs, c)), Hp.V.st.ok(m2, c), h12, hd2)
      K.bool.and_i(Bool.not(Hp.Fl(m2, c, Mc.F.build())) && (Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m2, c),
        Hp.Cov.go(rest, m2, hs), h123, in.cov_go_store2(rest, m, hs, s, cu, in.or_fr(U32.is_eq(c, s), K.Mem(rest, s), hnm), hcovr))

def in.all_own_next_eq(cs: List<&2, U32>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +en: {Lg.St.next(st1) == Lg.St.next(st2) : U32}) ->
  {Hp.V.all.own(cs, x, st1) == Hp.V.all.own(cs, x, st2) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +ehd = Equal.cong(U32, Bool, z => U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, z), Lg.St.next(st1), Lg.St.next(st2), en)
      %Equal.sym(Bool, Hp.V.own(x, st1, c), Hp.V.own(x, st2, c), ehd) :
        {Bool.and(_, Hp.V.all.own(rest, x, st1)) == Bool.and(Hp.V.own(x, st2, c), Hp.V.all.own(rest, x, st2)) : Bool}
      Equal.cong(Bool, Bool, z => Hp.V.own(x, st2, c) && z, Hp.V.all.own(rest, x, st1), Hp.V.all.own(rest, x, st2), in.all_own_next_eq(rest, x, st1, st2, en))

def in.store_cache_H.of(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term, +bv: Word(8n), +cu: U32,
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hf0: {Hp.Fd(0n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(bv))) == 0 : U32},
  hp: in.H1Parts<x, st, L, cl, tl>) ->
  {Hp.H(x, Lg.St.store(st, 2n, U32.add(16, Sd.Byte.to_u32(bv)), cu), L, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool}:
  match hp:
    case in.H1Parts{+hnod, +haow, +hlen, fixp, +hcnt, +hclo, +hroi, +hric, +hrtm, +hrrc, +hsp0, +hcovg, +hcova, +hstat}:
      match fixp:
        case in.FixParts{+himg, +eim, +efi, +himfi, +hfinx, +hnx214, +hnregs, +houtn, +hnoout}:
          +s = U32.add(16, Sd.Byte.to_u32(bv))
          +s2 = Lg.St.store(st, 2n, s, cu)
          +m = Lg.St.cells(st)
          +v = Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, s), cu)
          +m2 = Cr.Cir.Cells.set(m, s, v)
          +ec = Lg.cells.store(st, 2n, s, cu)
          +en = Lg.next.store(st, 2n, s, cu)
          +g = U32.to_nat(Lg.St.next(st))
          +eg = Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(s2), Lg.St.next(st), en)
          +h290 = in.img_le_290(x, m, himg)
          +hlo = in.cache_slot_lo(bv)
          +hhi = in.cache_slot_hi(bv)
          +hsfi = N.le_trans(1n+U32.to_nat(s), 272n, U32.to_nat(Hp.Cx.fi(x)), hhi,
            N.le_trans(272n, 290n, U32.to_nat(Hp.Cx.fi(x)), Unit{},
              N.le_trans(290n, U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), in.u32_le_nat(290, Hp.Cx.im(x), h290),
                N.weaken(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), in.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), himfi)))))
          +hnm = in.not_mem_lt_first(x, st, L, s, haow, hsfi)
          +haow2 = Equal.trans(Bool, Hp.V.all.own(L, x, s2), Hp.V.all.own(L, x, st), True{},
            in.all_own_next_eq(L, x, s2, st, en), haow)
          +hlen2 = Equal.trans(Nat, List.length(&2, U32, L), Nat.sub(g, U32.to_nat(Hp.Cx.fi(x))), Nat.sub(U32.to_nat(Lg.St.next(s2)), U32.to_nat(Hp.Cx.fi(x))),
            hlen, Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(Hp.Cx.fi(x))), g, U32.to_nat(Lg.St.next(s2)), Equal.sym(Nat, U32.to_nat(Lg.St.next(s2)), g, eg)))
          +hout_ok = K.bool.or_r(Nat.is_eq(2n, 1n) || U32.is_lt(Hp.Cx.im(x), s), U32.is_le(Mc.I.cache(), s) && U32.is_lt(s, Mc.I.table()),
            K.bool.and_i(U32.is_le(Mc.I.cache(), s), U32.is_lt(s, Mc.I.table()), in.u32_le_of_nat(16, s, hlo), in.u32_lt_of_nat(s, 272, hhi)))
          +himg2 = Equal.trans(Bool, Hp.ImgOK(x, Lg.St.cells(s2)), Hp.ImgOK(x, m2), True{},
            Equal.cong(Cr.Cir.Cells, Bool, z => Hp.ImgOK(x, z), Lg.St.cells(s2), m2, ec),
            I.img.frame(x, m, m2, himg, I.img.store(x, m, s, 2n, cu, hout_ok)))
          +eim2 = Equal.trans(U32, Hp.Cx.im(x), Lg.St.image(st), Lg.St.image(s2), eim, Equal.sym(U32, Lg.St.image(s2), Lg.St.image(st), in.store_image(st, 2n, s, cu)))
          +efi2 = Equal.trans(U32, Hp.Cx.fi(x), Lg.St.first(st), Lg.St.first(s2), efi, Equal.sym(U32, Lg.St.first(s2), Lg.St.first(st), in.store_first(st, 2n, s, cu)))
          +hfinx2 = Equal.trans(Bool, U32.is_le(Hp.Cx.fi(x), Lg.St.next(s2)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), True{},
            Equal.cong(U32, Bool, z => U32.is_le(Hp.Cx.fi(x), z), Lg.St.next(s2), Lg.St.next(st), en), hfinx)
          +hnx214_2 = Equal.trans(Bool, U32.is_le(Lg.St.next(s2), 214748364), U32.is_le(Lg.St.next(st), 214748364), True{},
            Equal.cong(U32, Bool, z => U32.is_le(z, 214748364), Lg.St.next(s2), Lg.St.next(st), en), hnx214)
          +hnregs2 = Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(st), Mc.Mach.regs(),
            Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), Lg.St.regs(s2), Lg.St.regs(st), in.store_regs(st, 2n, s, cu)), hnregs)
          +houtn2 = Equal.trans(U32, Lg.St.outn(s2), Lg.St.outn(st), 0, Lg.outn.store(st, 2n, s, cu), houtn)
          +hnoout2 = Equal.trans(Bool, Hp.V.no_out(Lg.St.out(s2)), Hp.V.no_out(Lg.St.out(st)), True{},
            Equal.cong(List<&2, Word(8n)>, Bool, z => Hp.V.no_out(z), Lg.St.out(s2), Lg.St.out(st), in.store_out(st, 2n, s, cu)), hnoout)
          +hfr2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.free()), Lg.Reg(st, Mc.R.free()), Some{0}, Lg.reg.store(st, 2n, s, cu, Mc.R.free()), hfr)
          +hsp2 = Equal.trans(U32, Lg.St.reg(s2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), 0,
            Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s2, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()), Lg.reg.store(st, 2n, s, cu, Mc.R.sp())), hsp0)
          +hfix2 = in.pack_fix(x, s2, himg2, eim2, efi2, himfi, hfinx2, hnx214_2, hnregs2, houtn2, hnoout2, hfr2)
          +hcnt2 = Equal.trans(Bool, Hp.Cnt(Lg.St.cells(s2), L, [Hp.Rt{cl, 0n, tl}]), Hp.Cnt(m2, L, [Hp.Rt{cl, 0n, tl}]), True{},
            Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Cnt(z, L, [Hp.Rt{cl, 0n, tl}]), Lg.St.cells(s2), m2, ec),
            in.cnt_go_store2(L, m, L, [Hp.Rt{cl, 0n, tl}], s, cu, hnm, hnm, hcnt))
          +hclo2 = in.clo_go_store2(L, x, st, L, s, cu, hnm, hclo)
          +hroi2 = Equal.trans(Bool, Hp.V.own(x, s2, cl) || Hp.V.img(x, Lg.St.cells(s2), cl), Hp.V.own(x, st, cl) || Hp.V.img(x, m, cl), True{},
            Equal.trans(Bool, Hp.V.own(x, s2, cl) || Hp.V.img(x, Lg.St.cells(s2), cl), Hp.V.own(x, st, cl) || Hp.V.img(x, Lg.St.cells(s2), cl), Hp.V.own(x, st, cl) || Hp.V.img(x, m, cl),
              Equal.cong(U32, Bool, z => (U32.is_le(Hp.Cx.fi(x), cl) && U32.is_lt(cl, z)) || Hp.V.img(x, Lg.St.cells(s2), cl), Lg.St.next(s2), Lg.St.next(st), en),
              Equal.cong(U32, Bool, z => Hp.V.own(x, st, cl) || (Bool.not(U32.is_zero(cl)) && U32.is_le(cl, Hp.Cx.im(x)) && U32.is_ne(U32.and(z, Mc.F.static()), 0)),
                Hp.Fd(0n, Lg.St.cells(s2), cl), Hp.Fd(0n, m, cl),
                Equal.trans(U32, Hp.Fd(0n, Lg.St.cells(s2), cl), Hp.Fd(0n, m2, cl), Hp.Fd(0n, m, cl),
                  Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(0n, z, cl), Lg.St.cells(s2), m2, ec), in.fd0_store2(m, s, cu, cl)))), hroi)
          +hric2 = Equal.trans(Bool, Lg.St.is_cell(s2, cl), Lg.St.is_cell(st, cl), True{},
            Equal.trans(Bool, Cr.Cir.is_cell(cl, Lg.St.image(s2), Lg.St.first(s2), Lg.St.next(s2)),
              Cr.Cir.is_cell(cl, Lg.St.image(st), Lg.St.first(s2), Lg.St.next(s2)), Cr.Cir.is_cell(cl, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
              Equal.cong(U32, Bool, z => Cr.Cir.is_cell(cl, z, Lg.St.first(s2), Lg.St.next(s2)), Lg.St.image(s2), Lg.St.image(st), in.store_image(st, 2n, s, cu)),
              Equal.trans(Bool, Cr.Cir.is_cell(cl, Lg.St.image(st), Lg.St.first(s2), Lg.St.next(s2)),
                Cr.Cir.is_cell(cl, Lg.St.image(st), Lg.St.first(st), Lg.St.next(s2)), Cr.Cir.is_cell(cl, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
                Equal.cong(U32, Bool, z => Cr.Cir.is_cell(cl, Lg.St.image(st), z, Lg.St.next(s2)), Lg.St.first(s2), Lg.St.first(st), in.store_first(st, 2n, s, cu)),
                Equal.cong(U32, Bool, z => Cr.Cir.is_cell(cl, Lg.St.image(st), Lg.St.first(st), z), Lg.St.next(s2), Lg.St.next(st), en))), hric)
          +hnmcl = in.all_in_not_mem(Hp.V.cells(g, m, cl), x, st, L, s, hcova, in.vin_cache_false(x, st, L, s, haow, h290, himfi, hhi, hf0))
          +hagcl = Equal.trans(Bool, Hp.Agree(Hp.V.cells(g, m, cl), m, Lg.St.cells(s2)), Hp.Agree(Hp.V.cells(g, m, cl), m, m2), True{},
            Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Hp.V.cells(g, m, cl), m, z), Lg.St.cells(s2), m2, ec),
            Hp.agree.store(Hp.V.cells(g, m, cl), m, s, 2n, cu, hnmcl))
          +hrtm2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(Lg.St.next(s2)), x, Lg.St.cells(s2), cl, 0n), Hp.V.tm(g, x, Lg.St.cells(s2), cl, 0n), Some{tl},
            Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, Lg.St.cells(s2), cl, 0n), U32.to_nat(Lg.St.next(s2)), g, eg),
            Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, Lg.St.cells(s2), cl, 0n), Hp.V.tm(g, x, m, cl, 0n), Some{tl},
              Hp.view.frame(g, x, m, Lg.St.cells(s2), cl, 0n, hagcl), hrtm))
          +hrrc2 = Equal.trans(Bool, Hp.V.rc(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cl, 0n), Hp.V.rc(g, Lg.St.cells(s2), cl, 0n), True{},
            Equal.cong(Nat, Bool, z => Hp.V.rc(z, Lg.St.cells(s2), cl, 0n), U32.to_nat(Lg.St.next(s2)), g, eg),
            Equal.trans(Bool, Hp.V.rc(g, Lg.St.cells(s2), cl, 0n), Hp.V.rc(g, m, cl, 0n), True{},
              Hp.view.rc_frame(g, m, Lg.St.cells(s2), cl, 0n, hagcl), hrrc))
          +ecs_cl = Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cl), Hp.V.cells(g, Lg.St.cells(s2), cl), Hp.V.cells(g, m, cl),
            Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, Lg.St.cells(s2), cl), U32.to_nat(Lg.St.next(s2)), g, eg),
            in.vcells_frame(g, m, Lg.St.cells(s2), cl, hagcl))
          +hcovg2 = Equal.trans(Bool, Hp.Cov.go(L, Lg.St.cells(s2), Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cl)),
            Hp.Cov.go(L, m2, Hp.V.cells(g, m, cl)), True{},
            Equal.trans(Bool, Hp.Cov.go(L, Lg.St.cells(s2), Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cl)),
              Hp.Cov.go(L, Lg.St.cells(s2), Hp.V.cells(g, m, cl)), Hp.Cov.go(L, m2, Hp.V.cells(g, m, cl)),
              Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(L, Lg.St.cells(s2), z), Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cl), Hp.V.cells(g, m, cl), ecs_cl),
              Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Cov.go(L, z, Hp.V.cells(g, m, cl)), Lg.St.cells(s2), m2, ec)),
            in.cov_go_store2(L, m, Hp.V.cells(g, m, cl), s, cu, hnm, hcovg))
          +hcova2 = Equal.trans(Bool, Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cl), x, s2, L),
            Hp.V.all.in(Hp.V.cells(g, m, cl), x, s2, L), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s2, L), Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), cl), Hp.V.cells(g, m, cl), ecs_cl),
            in.all_in_store2(Hp.V.cells(g, m, cl), x, st, L, s, cu, hcova))
          +evstat = Equal.trans(Nat, Hp.V.stat(L, Lg.St.cells(s2)), Hp.V.stat(L, m2), Hp.V.stat(L, m),
            Equal.cong(Cr.Cir.Cells, Nat, z => Hp.V.stat(L, z), Lg.St.cells(s2), m2, ec), in.vstat_store2(L, m, s, cu))
          +hstat2 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(L, Lg.St.cells(s2)), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), True{},
            Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(L, Lg.St.cells(s2)), Hp.V.stat(L, m), evstat), hstat)
          in.pack_H1(x, s2, L, cl, tl, hfr2, hnod, haow2, hlen2, hfix2, hcnt2, hclo2, hroi2, hric2, hrtm2, hrrc2, hsp2, hcovg2, hcova2, hstat2)

def in.store_cache_H(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term, +bv: Word(8n), +cu: U32,
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hf0: {Hp.Fd(0n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(bv))) == 0 : U32},
  +hh: {Hp.H(x, st, L, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool}) ->
  {Hp.H(x, Lg.St.store(st, 2n, U32.add(16, Sd.Byte.to_u32(bv)), cu), L, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool}:
  in.store_cache_H.of(x, st, L, cl, tl, bv, cu, hfr, hf0, in.unpack_H1(x, st, L, cl, tl, hfr, hh))

# =============================================================================
# Section 10A: Data/Vals, Arithmetic, Eval, and HInfo/StatCell Extractors
# =============================================================================

def in.is_data_bit(b: Bool) -> {El.Term.is_data(Pg.Program.bit(b)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def in.vals_bit(+ds: List<&2, Bk.Def>, b: Bool) -> {El.Eval.vals(ds, Pg.Program.bit(b), False{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def in.is_data_word(+n: Nat, +w: Word(n)) -> {El.Term.is_data(Pg.Program.word(n, w)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{+b, +t}:
          +hb = in.is_data_bit(b)
          +ht = in.is_data_word(p, t)
          K.bool.and_i(El.Term.is_data(Pg.Program.bit(b)), El.Term.is_data(Pg.Program.word(p, t)) && True{},
            hb, K.bool.and_i(El.Term.is_data(Pg.Program.word(p, t)), True{}, ht, {==}))

def in.vals_word(+ds: List<&2, Bk.Def>, +n: Nat, +w: Word(n)) -> {El.Eval.vals(ds, Pg.Program.word(n, w), False{}) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{+b, +t}:
          +hb = in.vals_bit(ds, b)
          +ht = in.vals_word(ds, p, t)
          K.bool.and_i(El.Eval.vals(ds, Pg.Program.bit(b), False{}), El.Eval.vals(ds, Pg.Program.word(p, t), False{}) && True{},
            hb, K.bool.and_i(El.Eval.vals(ds, Pg.Program.word(p, t), False{}), True{}, ht, {==}))

def in.is_data_bytes(+xs: List<&2, Word(8n)>) -> {El.Term.is_data(Pg.Program.bytes(xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +hb = in.is_data_word(8n, b)
      +hr = in.is_data_bytes(rest)
      K.bool.and_i(El.Term.is_data(Pg.Program.word(8n, b)), El.Term.is_data(Pg.Program.bytes(rest)) && True{},
        hb, K.bool.and_i(El.Term.is_data(Pg.Program.bytes(rest)), True{}, hr, {==}))

def in.vals_bytes(+ds: List<&2, Bk.Def>, +xs: List<&2, Word(8n)>) -> {El.Eval.vals(ds, Pg.Program.bytes(xs), False{}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +hb = in.vals_word(ds, 8n, b)
      +hr = in.vals_bytes(ds, rest)
      K.bool.and_i(El.Eval.vals(ds, Pg.Program.word(8n, b), False{}), El.Eval.vals(ds, Pg.Program.bytes(rest), False{}) && True{},
        hb, K.bool.and_i(El.Eval.vals(ds, Pg.Program.bytes(rest), False{}), True{}, hr, {==}))

def in.u32_sub1_from_nat(+p: Nat, +M: U32, +h: N.Le(1n+p, U32.to_nat(M))) ->
  {U32.sub(U32.from_nat(1n+p), 1) == U32.from_nat(p) : U32}:
  +e1 = MO.tofrom(1n+p, M, h)
  +e0 = MO.tofrom(p, M, N.weaken(p, U32.to_nat(M), h))
  +h1 = N.le_rw_r(1n, 1n+p, U32.to_nat(U32.from_nat(1n+p)), Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+p)), 1n+p, e1), N.le_zero(p))
  +ed = Z.dec.nat(U32.from_nat(1n+p), h1)
  +ep = in.nat_pred_eq(U32.to_nat(U32.sub(U32.from_nat(1n+p), 1)), p,
    Equal.trans(Nat, 1n+U32.to_nat(U32.sub(U32.from_nat(1n+p), 1)), U32.to_nat(U32.from_nat(1n+p)), 1n+p, ed, e1))
  HpV.view.u32.to_nat_inj(U32.sub(U32.from_nat(1n+p), 1), U32.from_nat(p),
    Equal.trans(Nat, U32.to_nat(U32.sub(U32.from_nat(1n+p), 1)), p, U32.to_nat(U32.from_nat(p)),
      ep, Equal.sym(Nat, U32.to_nat(U32.from_nat(p)), p, e0)))

def in.u32_from_nat_nz(+p: Nat, +M: U32, +h: N.Le(1n+p, U32.to_nat(M))) ->
  {U32.is_zero(U32.from_nat(1n+p)) == False{} : Bool}:
  +e1 = MO.tofrom(1n+p, M, h)
  in.u32_zero_of_nat(U32.from_nat(1n+p),
    N.le_rw_r(1n, 1n+p, U32.to_nat(U32.from_nat(1n+p)), Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+p)), 1n+p, e1), N.le_zero(p)))

def in.nat_mul_mono_r(+k: Nat, +a: Nat, +b: Nat, +h: N.Le(a, b)) -> N.Le(Nat.mul(k, a), Nat.mul(k, b)):
  match k:
    case 0n:
      Unit{}
    case 1n+p:
      N.add_mono(a, b, Nat.mul(p, a), Nat.mul(p, b), h, in.nat_mul_mono_r(p, a, b, h))

def in.nat_mul_add_r(+k: Nat, +a: Nat, +b: Nat) ->
  {Nat.mul(k, Nat.add(a, b)) == Nat.add(Nat.mul(k, a), Nat.mul(k, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      +ih = in.nat_mul_add_r(p, a, b)
      +e1 = Equal.cong(Nat, Nat, z => Nat.add(Nat.add(a, b), z), Nat.mul(p, Nat.add(a, b)), Nat.add(Nat.mul(p, a), Nat.mul(p, b)), ih)
      +e2 = in.nat_add_assoc(a, b, Nat.add(Nat.mul(p, a), Nat.mul(p, b)))
      +e3 = Equal.cong(Nat, Nat, z => Nat.add(a, z),
        Nat.add(b, Nat.add(Nat.mul(p, a), Nat.mul(p, b))),
        Nat.add(Nat.mul(p, a), Nat.add(b, Nat.mul(p, b))),
        Equal.trans(Nat, Nat.add(b, Nat.add(Nat.mul(p, a), Nat.mul(p, b))),
          Nat.add(Nat.add(b, Nat.mul(p, a)), Nat.mul(p, b)),
          Nat.add(Nat.mul(p, a), Nat.add(b, Nat.mul(p, b))),
          Equal.sym(Nat, Nat.add(Nat.add(b, Nat.mul(p, a)), Nat.mul(p, b)), Nat.add(b, Nat.add(Nat.mul(p, a), Nat.mul(p, b))),
            in.nat_add_assoc(b, Nat.mul(p, a), Nat.mul(p, b))),
          Equal.trans(Nat, Nat.add(Nat.add(b, Nat.mul(p, a)), Nat.mul(p, b)),
            Nat.add(Nat.add(Nat.mul(p, a), b), Nat.mul(p, b)),
            Nat.add(Nat.mul(p, a), Nat.add(b, Nat.mul(p, b))),
            Equal.cong(Nat, Nat, w => Nat.add(w, Nat.mul(p, b)), Nat.add(b, Nat.mul(p, a)), Nat.add(Nat.mul(p, a), b), in.nat_add_comm(b, Nat.mul(p, a))),
            in.nat_add_assoc(Nat.mul(p, a), b, Nat.mul(p, b)))))
      +e4 = Equal.sym(Nat, Nat.add(Nat.add(a, Nat.mul(p, a)), Nat.add(b, Nat.mul(p, b))),
        Nat.add(a, Nat.add(Nat.mul(p, a), Nat.add(b, Nat.mul(p, b)))),
        in.nat_add_assoc(a, Nat.mul(p, a), Nat.add(b, Nat.mul(p, b))))
      Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.mul(p, Nat.add(a, b))),
        Nat.add(Nat.add(a, b), Nat.add(Nat.mul(p, a), Nat.mul(p, b))),
        Nat.add(Nat.add(a, Nat.mul(p, a)), Nat.add(b, Nat.mul(p, b))),
        e1, Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(Nat.mul(p, a), Nat.mul(p, b))),
          Nat.add(a, Nat.add(b, Nat.add(Nat.mul(p, a), Nat.mul(p, b)))),
          Nat.add(Nat.add(a, Nat.mul(p, a)), Nat.add(b, Nat.mul(p, b))),
          e2, Equal.trans(Nat, Nat.add(a, Nat.add(b, Nat.add(Nat.mul(p, a), Nat.mul(p, b)))),
            Nat.add(a, Nat.add(Nat.mul(p, a), Nat.add(b, Nat.mul(p, b)))),
            Nat.add(Nat.add(a, Nat.mul(p, a)), Nat.add(b, Nat.mul(p, b))),
            e3, e4)))

def in.nat_sub_le(+a: Nat, +b: Nat) -> N.Le(Nat.sub(a, b), a):
  match a b:
    case 0n _:
      Unit{}
    case 1n+p 0n:
      N.le_refl(1n+p)
    case 1n+p 1n+q:
      N.le_succ(Nat.sub(p, q), p, in.nat_sub_le(p, q))

def in.nat_sub_zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def in.nat_sub_succ_eq(+a: Nat, +p: Nat, +h: N.Le(1n+p, a)) ->
  {Nat.sub(a, p) == 1n+Nat.sub(a, 1n+p) : Nat}:
  match a p:
    case 0n _:
      Empty.absurd({Nat.sub(0n, p) == 1n+Nat.sub(0n, 1n+p) : Nat}, h)
    case 1n+a0 0n:
      Equal.cong(Nat, Nat, z => 1n+z, a0, Nat.sub(a0, 0n), Equal.sym(Nat, Nat.sub(a0, 0n), a0, in.nat_sub_zero(a0)))
    case 1n+a0 1n+p0:
      in.nat_sub_succ_eq(a0, p0, h)

def in.nat_le_is_le(a: Nat, b: Nat, h: N.Le(a, b)) -> {Nat.is_le(a, b) == True{} : Bool}:
  in.fromT(Nat.is_le(a, b), h)

def in.budget_ok(+nx: U32, +first: U32, +i: List<&2, Word(8n)>,
  +h: N.Le(1n+U32.to_nat(nx), Nat.add(U32.to_nat(first), Nat.add(1n, Nat.mul(27n, List.length(&2, Word(8n), i)))))) ->
  {Nat.is_le(Nat.mul(20n, Nat.add(U32.to_nat(nx), 1n)), R.Input.budget(first, i)) == True{} : Bool}:
  +h1 = N.le_rw_l(1n+U32.to_nat(nx), Nat.add(U32.to_nat(nx), 1n),
    Nat.add(U32.to_nat(first), Nat.add(1n, Nat.mul(27n, List.length(&2, Word(8n), i)))),
    Equal.sym(Nat, Nat.add(U32.to_nat(nx), 1n), 1n+U32.to_nat(nx), in.nat_add_comm(U32.to_nat(nx), 1n)), h)
  in.nat_le_is_le(Nat.mul(20n, Nat.add(U32.to_nat(nx), 1n)), R.Input.budget(first, i),
    in.nat_mul_mono_r(20n, Nat.add(U32.to_nat(nx), 1n),
      Nat.add(U32.to_nat(first), Nat.add(1n, Nat.mul(27n, List.length(&2, Word(8n), i)))), h1))

def in.stat_bound_add(+c0: Nat, +k: Nat, +hc0: N.Le(1n+c0, 256n), +hk: N.Le(k, 24n)) ->
  N.Le(Nat.add(Nat.mul(24n, c0), k), 6144n):
  +h1 = N.add_mono(Nat.mul(24n, c0), Nat.mul(24n, c0), k, 24n, N.le_refl(Nat.mul(24n, c0)), hk)
  +e2 = Equal.trans(Nat, Nat.add(Nat.mul(24n, c0), 24n), Nat.add(24n, Nat.mul(24n, c0)), Nat.mul(24n, 1n+c0),
    in.nat_add_comm(Nat.mul(24n, c0), 24n),
    Equal.sym(Nat, Nat.mul(24n, 1n+c0), Nat.add(24n, Nat.mul(24n, c0)), in.nat_mul_add_r(24n, 1n, c0)))
  N.le_trans(Nat.add(Nat.mul(24n, c0), k), Nat.mul(24n, 1n+c0), 6144n,
    N.le_rw_r(Nat.add(Nat.mul(24n, c0), k), Nat.add(Nat.mul(24n, c0), 24n), Nat.mul(24n, 1n+c0), e2, h1),
    in.nat_mul_mono_r(24n, 1n+c0, 256n, hc0))

def in.stat_24_done(+c0: Nat) -> {Nat.add(Nat.mul(24n, c0), 24n) == Nat.mul(24n, 1n+c0) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.mul(24n, c0), 24n), Nat.add(24n, Nat.mul(24n, c0)), Nat.mul(24n, 1n+c0),
    in.nat_add_comm(Nat.mul(24n, c0), 24n),
    Equal.sym(Nat, Nat.mul(24n, 1n+c0), Nat.add(24n, Nat.mul(24n, c0)), in.nat_mul_add_r(24n, 1n, c0)))

# Eval helpers
def in.eval_ne0(+st: Cr.Cir.State, +r: Nat, +v: U32, +hr: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.ne(Mc.M.g(r), Mc.M.c(0)), st) == Some{Bool.to_u32(Bool.not(U32.is_zero(v)))} : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.op(Wa.Wasm.Op.ne{}, z, Some{0}), Lg.Reg(st, r), Some{v}, hr)

def in.eval_eq0(+st: Cr.Cir.State, +r: Nat, +v: U32, +hr: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.eq(Mc.M.g(r), Mc.M.c(0)), st) == Some{Bool.to_u32(U32.is_zero(v))} : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.op(Wa.Wasm.Op.eq{}, z, Some{0}), Lg.Reg(st, r), Some{v}, hr)

def in.eval_sub1(+st: Cr.Cir.State, +r: Nat, +v: U32, +hr: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.sub(Mc.M.g(r), Mc.M.c(1)), st) == Some{U32.sub(v, 1)} : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.op(Wa.Wasm.Op.sub{}, z, Some{1}), Lg.Reg(st, r), Some{v}, hr)

def in.eval_add16(+st: Cr.Cir.State, +r: Nat, +v: U32, +hr: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.add(Mc.M.c(16), Mc.M.g(r)), st) == Some{U32.add(16, v)} : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.op(Wa.Wasm.Op.add{}, Some{16}, z), Lg.Reg(st, r), Some{v}, hr)

def in.eval_input_eq(st: Cr.Cir.State) -> {Cr.Cir.eval.input(st) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.eval_byte_at(+st: Cr.Cir.State, +i: List<&2, Word(8n)>, +p: Nat, +bv: Word(8n),
  +eii: {Lg.Reg(st, Mc.R.ii()) == Some{U32.from_nat(p)} : Maybe<&2, U32>},
  +ep:  {U32.to_nat(U32.from_nat(p)) == p : Nat},
  +ein: {Lg.St.input(st) == i : List<&2, Word(8n)>},
  +eg:  {List.get(&2, Word(8n), i, p) == Some{bv} : Maybe<&2, Word(8n)>}) ->
  {Cr.Cir.eval(Cr.Cir.Expr.byte{Mc.M.g(Mc.R.ii())}, st) == Some{Sd.Byte.to_u32(bv)} : Maybe<&2, U32>}:
  +e1 = Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.byte(z, Cr.Cir.eval.input(st)), Lg.Reg(st, Mc.R.ii()), Some{U32.from_nat(p)}, eii)
  +ein0 = Equal.trans(List<&2, Word(8n)>, Cr.Cir.eval.input(st), Lg.St.input(st), i, in.eval_input_eq(st), ein)
  +e2 = Equal.cong(List<&2, Word(8n)>, Maybe<&2, U32>, z => Cr.Cir.eval.byte.of(List.get(&2, Word(8n), z, U32.to_nat(U32.from_nat(p)))), Cr.Cir.eval.input(st), i, ein0)
  +e3 = Equal.cong(Nat, Maybe<&2, U32>, z => Cr.Cir.eval.byte.of(List.get(&2, Word(8n), i, z)), U32.to_nat(U32.from_nat(p)), p, ep)
  +e4 = Equal.cong(Maybe<&2, Word(8n)>, Maybe<&2, U32>, z => Cr.Cir.eval.byte.of(z), List.get(&2, Word(8n), i, p), Some{bv}, eg)
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Cr.Cir.Expr.byte{Mc.M.g(Mc.R.ii())}, st),
    Cr.Cir.eval.byte.of(List.get(&2, Word(8n), Cr.Cir.eval.input(st), U32.to_nat(U32.from_nat(p)))), Some{Sd.Byte.to_u32(bv)},
    e1, Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.byte.of(List.get(&2, Word(8n), Cr.Cir.eval.input(st), U32.to_nat(U32.from_nat(p)))),
      Cr.Cir.eval.byte.of(List.get(&2, Word(8n), i, U32.to_nat(U32.from_nat(p)))), Some{Sd.Byte.to_u32(bv)},
      e2, Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.byte.of(List.get(&2, Word(8n), i, U32.to_nat(U32.from_nat(p)))),
        Cr.Cir.eval.byte.of(List.get(&2, Word(8n), i, p)), Some{Sd.Byte.to_u32(bv)}, e3, e4)))

def in.eval_field_some(st: Cr.Cir.State, +k: Nat, +c: U32,
  +hic: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval.field(k, Some{c}, st) == Some{Hp.Fd(k, Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, cells, next, first, image, _, _, _, _, _}:
      Equal.cong(Bool, Maybe<&2, U32>, z => Cr.Cir.eval.field.if(z, k, cells, c),
        Cr.Cir.is_cell(c, image, first, next), True{}, hic)

def in.cache_is_cell(+x: Hp.Cx, +st: Cr.Cir.State, +bv: Word(8n),
  +h290: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +eim:  {Hp.Cx.im(x) == Lg.St.image(st) : U32}) ->
  {Lg.St.is_cell(st, U32.add(16, Sd.Byte.to_u32(bv))) == True{} : Bool}:
  +s = U32.add(16, Sd.Byte.to_u32(bv))
  +hlo = in.cache_slot_lo(bv)
  +hhi = in.cache_slot_hi(bv)
  +hnz = in.u32_zero_of_nat(s, N.le_trans(1n, 16n, U32.to_nat(s), Unit{}, hlo))
  +hle = in.u32_le_of_nat(s, Hp.Cx.im(x), N.le_trans(U32.to_nat(s), 272n, U32.to_nat(Hp.Cx.im(x)),
    N.weaken(U32.to_nat(s), 272n, hhi), N.le_trans(272n, 290n, U32.to_nat(Hp.Cx.im(x)), Unit{}, in.u32_le_nat(290, Hp.Cx.im(x), h290))))
  +hle2 = Equal.trans(Bool, U32.is_le(s, Lg.St.image(st)), U32.is_le(s, Hp.Cx.im(x)), True{},
    Equal.cong(U32, Bool, z => U32.is_le(s, z), Lg.St.image(st), Hp.Cx.im(x), Equal.sym(U32, Hp.Cx.im(x), Lg.St.image(st), eim)), hle)
  K.bool.or_l(Bool.not(U32.is_zero(s)) && U32.is_le(s, Lg.St.image(st)),
    U32.is_le(Lg.St.first(st), s) && U32.is_lt(s, Lg.St.next(st)),
    K.bool.and_i(Bool.not(U32.is_zero(s)), U32.is_le(s, Lg.St.image(st)),
      Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_zero(s), False{}, hnz), hle2))

def in.eval_cache_fd2(+x: Hp.Cx, +st: Cr.Cir.State, +bv: Word(8n),
  +hib:  {Lg.Reg(st, Mc.R.ib()) == Some{Sd.Byte.to_u32(bv)} : Maybe<&2, U32>},
  +h290: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +eim:  {Hp.Cx.im(x) == Lg.St.image(st) : U32}) ->
  {Cr.Cir.eval(Mc.M.f(2n, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(Mc.R.ib()))), st) ==
   Some{Hp.Fd(2n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(bv)))} : Maybe<&2, U32>}:
  +s = U32.add(16, Sd.Byte.to_u32(bv))
  Equal.trans(Maybe<&2, U32>,
    Cr.Cir.eval.field(2n, Cr.Cir.eval(Mc.M.add(Mc.M.c(16), Mc.M.g(Mc.R.ib())), st), st),
    Cr.Cir.eval.field(2n, Some{s}, st),
    Some{Hp.Fd(2n, Lg.St.cells(st), s)},
    Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.field(2n, z, st),
      Cr.Cir.eval(Mc.M.add(Mc.M.c(16), Mc.M.g(Mc.R.ib())), st), Some{s}, in.eval_add16(st, Mc.R.ib(), Sd.Byte.to_u32(bv), hib)),
    in.eval_field_some(st, 2n, s, in.cache_is_cell(x, st, bv, h290, eim)))

# Compact info extracted from Hp.H(x, st, L, [Rt{cl, 0n, tl}], [], [])
type in.HInfo<-x: Hp.Cx, -st: Cr.Cir.State, -L: List<&2, U32>> is Data:
  in.HInfo{
    h290:  {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
    himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
    hfinx: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
    hfnst: {U32.is_le(Lg.St.first(st), Lg.St.next(st)) == True{} : Bool},
    himnx: N.Le(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st))),
    hnreg: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
    houtn: {Lg.St.outn(st) == 0 : U32},
    haow:  {Hp.V.all.own(L, x, st) == True{} : Bool},
    eim:   {Hp.Cx.im(x) == Lg.St.image(st) : U32},
    efi:   {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
    fixed: in.ImgFixed<U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st)>
  }

def in.get_HInfo.of(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  hp: in.H1Parts<x, st, L, cl, tl>) -> in.HInfo<x, st, L>:
  match hp:
    case in.H1Parts{_, +haow, _, fixp, _, _, _, _, _, _, _, _, _, _}:
      match fixp:
        case in.FixParts{+himg, +eim, +efi, +himfi, +hfinx, _, +hnreg, +houtn, _}:
          +m = Lg.St.cells(st)
          +h123 = K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) &&
            Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
            Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book()), himg)
          +h12 = K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m),
            Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), h123)
          +h290 = K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)), Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m), h12)
          +hfix = K.bool.and_r(U32.is_le(290, Hp.Cx.im(x)), Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m), h12)
          +hfnst = Equal.trans(Bool, U32.is_le(Lg.St.first(st), Lg.St.next(st)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), True{},
            Equal.cong(U32, Bool, z => U32.is_le(z, Lg.St.next(st)), Lg.St.first(st), Hp.Cx.fi(x), Equal.sym(U32, Hp.Cx.fi(x), Lg.St.first(st), efi)), hfinx)
          +himnx = N.le_trans(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)),
            N.weaken(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), in.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), himfi)),
            in.u32_le_nat(Hp.Cx.fi(x), Lg.St.next(st), hfinx))
          in.HInfo{h290, himfi, hfinx, hfnst, himnx, hnreg, houtn, haow, eim, efi, in.img_fixed_parts(U32.to_nat(Hp.Cx.im(x)), x, m, hfix)}

def in.get_HInfo(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hh: {Hp.H(x, st, L, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool}) -> in.HInfo<x, st, L>:
  in.get_HInfo.of(x, st, L, cl, tl, in.unpack_H1(x, st, L, cl, tl, hfr, hh))

def in.stat_c1(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, hi: in.HInfo<x, st, L>) ->
  in.StatCell<x, st, L, 1, Bk.Term.Lab{Pg.Program.name.unit()}>:
  match hi:
    case in.HInfo{+h290, _, _, _, +himnx, _, _, _, _, _, fx}:
      match fx:
        case in.ImgFixed{+c1, _, _, _, _, _, _, _}:
          in.stat_of_img_leaf(x, st, L, 1, Bk.Term.Lab{Pg.Program.name.unit()}, h290, himnx, Unit{}, Unit{}, {==}, {==}, c1)

def in.stat_c3(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, hi: in.HInfo<x, st, L>) ->
  in.StatCell<x, st, L, 3, Bk.Term.Lab{Pg.Program.name.con()}>:
  match hi:
    case in.HInfo{+h290, _, _, _, +himnx, _, _, _, _, _, fx}:
      match fx:
        case in.ImgFixed{_, +c3, _, _, _, _, _, _}:
          in.stat_of_img_leaf(x, st, L, 3, Bk.Term.Lab{Pg.Program.name.con()}, h290, himnx, Unit{}, Unit{}, {==}, {==}, c3)

def in.stat_c5(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, hi: in.HInfo<x, st, L>) ->
  in.StatCell<x, st, L, 5, Bk.Term.Lab{Pg.Program.name.wcon()}>:
  match hi:
    case in.HInfo{+h290, _, _, _, +himnx, _, _, _, _, _, fx}:
      match fx:
        case in.ImgFixed{_, _, +c5, _, _, _, _, _}:
          in.stat_of_img_leaf(x, st, L, 5, Bk.Term.Lab{Pg.Program.name.wcon()}, h290, himnx, Unit{}, Unit{}, {==}, {==}, c5)

def in.stat_c14(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, hi: in.HInfo<x, st, L>) ->
  in.StatCell<x, st, L, 14, Pg.Program.word(0n, WNil{})>:
  match hi:
    case in.HInfo{+h290, _, _, _, +himnx, _, _, _, _, _, fx}:
      match fx:
        case in.ImgFixed{_, _, _, _, _, _, +c14, _}:
          in.stat_of_img_ctor0(x, st, L, 14, Pg.Program.name.wnil(), h290, himnx, c14)

def in.stat_c15(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, hi: in.HInfo<x, st, L>) ->
  in.StatCell<x, st, L, 15, Bk.Term.Ref{Pg.Program.name.main()}>:
  match hi:
    case in.HInfo{+h290, _, _, _, +himnx, _, _, _, _, _, fx}:
      match fx:
        case in.ImgFixed{_, _, _, _, _, _, _, +c15}:
          in.stat_of_img_leaf(x, st, L, 15, Bk.Term.Ref{Pg.Program.name.main()}, h290, himnx, Unit{}, Unit{}, {==}, {==}, c15)

def in.stat_bit(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, bit: Bool, hi: in.HInfo<x, st, L>) ->
  in.StatCell<x, st, L, Bool.pick(U32, bit, 12, 13), Pg.Program.bit(bit)>:
  match hi:
    case in.HInfo{+h290, _, _, _, +himnx, _, _, _, _, _, fx}:
      match fx:
        case in.ImgFixed{_, _, _, _, +c12, +c13, _, _}:
          in.img_bit_stat(x, st, L, bit, h290, himnx, c12, c13)

def in.hi_h290(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, hi: in.HInfo<x, st, L>) -> {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool}:
  match hi:
    case in.HInfo{h, _, _, _, _, _, _, _, _, _, _}:
      h

def in.hi_himfi(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, hi: in.HInfo<x, st, L>) -> {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}:
  match hi:
    case in.HInfo{_, h, _, _, _, _, _, _, _, _, _}:
      h

def in.hi_hfinx(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, hi: in.HInfo<x, st, L>) -> {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool}:
  match hi:
    case in.HInfo{_, _, h, _, _, _, _, _, _, _, _}:
      h

def in.hi_hfnst(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, hi: in.HInfo<x, st, L>) -> {U32.is_le(Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}:
  match hi:
    case in.HInfo{_, _, _, h, _, _, _, _, _, _, _}:
      h

def in.hi_hnreg(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, hi: in.HInfo<x, st, L>) -> {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}:
  match hi:
    case in.HInfo{_, _, _, _, _, h, _, _, _, _, _}:
      h

def in.hi_houtn(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, hi: in.HInfo<x, st, L>) -> {Lg.St.outn(st) == 0 : U32}:
  match hi:
    case in.HInfo{_, _, _, _, _, _, h, _, _, _, _}:
      h

def in.hi_haow(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, hi: in.HInfo<x, st, L>) -> {Hp.V.all.own(L, x, st) == True{} : Bool}:
  match hi:
    case in.HInfo{_, _, _, _, _, _, _, h, _, _, _}:
      h

def in.hi_eim(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, hi: in.HInfo<x, st, L>) -> {Hp.Cx.im(x) == Lg.St.image(st) : U32}:
  match hi:
    case in.HInfo{_, _, _, _, _, _, _, _, h, _, _}:
      h

# =============================================================================
# Section 10B: Generic Static-Bump WP Wrapper and 8-Bit Inner Loop
# =============================================================================

def in.bump_input(st: Cr.Cir.State, +r: Nat, +pg: U32, +v: Cr.Cir.Cell) ->
  {Lg.St.input(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v)) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.bump_cache_fd2(+x: Hp.Cx, +st: Cr.Cir.State, +r: Nat, +pg: U32, +v: Cr.Cir.Cell, +bv: Word(8n),
  +h290: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfinx: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool}) ->
  {Hp.Fd(2n, Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), v)), U32.add(16, Sd.Byte.to_u32(bv))) ==
   Hp.Fd(2n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(bv))) : U32}:
  +s = U32.add(16, Sd.Byte.to_u32(bv))
  +nx = Lg.St.next(st)
  +s2 = R.Alloc.put(Lg.St.alloc(st, r, pg), nx, v)
  +hsnx = N.le_trans(1n+U32.to_nat(s), 272n, U32.to_nat(nx), in.cache_slot_hi(bv),
    N.le_trans(272n, 290n, U32.to_nat(nx), Unit{},
      N.le_trans(290n, U32.to_nat(Hp.Cx.im(x)), U32.to_nat(nx), in.u32_le_nat(290, Hp.Cx.im(x), h290),
        N.le_trans(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(nx),
          N.weaken(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), in.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), himfi)),
          in.u32_le_nat(Hp.Cx.fi(x), nx, hfinx)))))
  Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(s2), s), Hp.Fd(2n, Cr.Cir.Cells.set(Lg.St.cells(st), nx, v), s), Hp.Fd(2n, Lg.St.cells(st), s),
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, s), Lg.St.cells(s2), Cr.Cir.Cells.set(Lg.St.cells(st), nx, v), in.bump_cells_eq(st, r, pg, v)),
    in.fd_set_ne(2n, Lg.St.cells(st), nx, v, s, in.u32_ne_of_gt(nx, s, hsnx)))

def in.eval_bit_pick(+st: Cr.Cir.State, +s: Cr.Cir.State, +r: Nat, +bv: Word(8n), +j_nxt: U32, +bit: Bool, +rest31: Word(31n),
  +er: {Lg.St.regs(s) == List.set(&2, U32, Lg.St.regs(st), r, Lg.St.next(st)) : List<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hib: {Lg.Reg(st, Mc.R.ib()) == Some{Sd.Byte.to_u32(bv)} : Maybe<&2, U32>},
  +hij: {Lg.Reg(st, Mc.R.ij()) == Some{j_nxt} : Maybe<&2, U32>},
  +hrib: {Nat.is_eq(r, Mc.R.ib()) == False{} : Bool},
  +hrij: {Nat.is_eq(r, Mc.R.ij()) == False{} : Bool},
  +eshr: {Wa.Wasm.op(Wa.Wasm.Op.shr_u{}, Sd.Byte.to_u32(bv), j_nxt) == U32{WCon{bit, rest31}} : U32}) ->
  {Cr.Cir.eval(Mc.M.pick(Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.ib()), Mc.M.g(Mc.R.ij())), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), s) ==
   Some{Bool.pick(U32, bit, 12, 13)} : Maybe<&2, U32>}:
  +eib = in.ev_get_after_alloc(Mc.R.ib(), r, Sd.Byte.to_u32(bv), st, s, hrib, hr, hib, er)
  +eij = in.ev_get_after_alloc(Mc.R.ij(), r, j_nxt, st, s, hrij, hr, hij, er)
  +es1 = Equal.trans(Maybe<&2, U32>,
    Cr.Cir.eval.op(Wa.Wasm.Op.shr_u{}, Lg.Reg(s, Mc.R.ib()), Lg.Reg(s, Mc.R.ij())),
    Cr.Cir.eval.op(Wa.Wasm.Op.shr_u{}, Some{Sd.Byte.to_u32(bv)}, Some{j_nxt}),
    Some{U32{WCon{bit, rest31}}},
    Equal.trans(Maybe<&2, U32>,
      Cr.Cir.eval.op(Wa.Wasm.Op.shr_u{}, Lg.Reg(s, Mc.R.ib()), Lg.Reg(s, Mc.R.ij())),
      Cr.Cir.eval.op(Wa.Wasm.Op.shr_u{}, Some{Sd.Byte.to_u32(bv)}, Lg.Reg(s, Mc.R.ij())),
      Cr.Cir.eval.op(Wa.Wasm.Op.shr_u{}, Some{Sd.Byte.to_u32(bv)}, Some{j_nxt}),
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.op(Wa.Wasm.Op.shr_u{}, z, Lg.Reg(s, Mc.R.ij())), Lg.Reg(s, Mc.R.ib()), Some{Sd.Byte.to_u32(bv)}, eib),
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.op(Wa.Wasm.Op.shr_u{}, Some{Sd.Byte.to_u32(bv)}, z), Lg.Reg(s, Mc.R.ij()), Some{j_nxt}, eij)),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Wa.Wasm.op(Wa.Wasm.Op.shr_u{}, Sd.Byte.to_u32(bv), j_nxt), U32{WCon{bit, rest31}}, eshr))
  +ec = Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.op(Wa.Wasm.Op.and{}, z, Some{1}),
    Cr.Cir.eval(Mc.M.shr(Mc.M.g(Mc.R.ib()), Mc.M.g(Mc.R.ij())), s), Some{U32{WCon{bit, rest31}}}, es1)
  +c0 = U32.and(U32{WCon{bit, rest31}}, 1)
  +ef = Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>,
    z => Cr.Cir.eval.op(Wa.Wasm.Op.or{},
      Cr.Cir.eval.op(Wa.Wasm.Op.and{}, Some{12}, Cr.Cir.eval.op(Wa.Wasm.Op.sub{}, Some{0}, z)),
      Cr.Cir.eval.op(Wa.Wasm.Op.and{}, Some{13}, Cr.Cir.eval.op(Wa.Wasm.Op.sub{}, z, Some{1}))),
    Cr.Cir.eval(Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.ib()), Mc.M.g(Mc.R.ij())), Mc.M.c(1)), s), Some{c0}, ec)
  Equal.trans(Maybe<&2, U32>,
    Cr.Cir.eval(Mc.M.pick(Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.ib()), Mc.M.g(Mc.R.ij())), Mc.M.c(1)), Mc.M.c(12), Mc.M.c(13)), s),
    Some{Wa.Wasm.op(Wa.Wasm.Op.or{},
      Wa.Wasm.op(Wa.Wasm.Op.and{}, 12, Wa.Wasm.op(Wa.Wasm.Op.sub{}, 0, c0)),
      Wa.Wasm.op(Wa.Wasm.Op.and{}, 13, Wa.Wasm.op(Wa.Wasm.Op.sub{}, c0, 1)))},
    Some{Bool.pick(U32, bit, 12, 13)},
    ef, Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
      Wa.Wasm.op(Wa.Wasm.Op.or{},
        Wa.Wasm.op(Wa.Wasm.Op.and{}, 12, Wa.Wasm.op(Wa.Wasm.Op.sub{}, 0, c0)),
        Wa.Wasm.op(Wa.Wasm.Op.and{}, 13, Wa.Wasm.op(Wa.Wasm.Op.sub{}, c0, 1))),
      Bool.pick(U32, bit, 12, 13), in.eval_pick_bit(bit, rest31)))

def in.bsr_hh(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term, +r: Nat, +pg: U32, +av: U32, +bv: U32, +ta: Bk.Term, +tb: Bk.Term,
  res: in.BumpStaticRes<x, st, L, cl, tl, r, pg, av, bv, ta, tb>) ->
  {Hp.H(x, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0}), Con{Lg.St.next(st), L}, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool}:
  match res:
    case in.BumpStaticRes{h, _, _, _, _, _, _, _}:
      h

def in.bsr_scn(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term, +r: Nat, +pg: U32, +av: U32, +bv: U32, +ta: Bk.Term, +tb: Bk.Term,
  res: in.BumpStaticRes<x, st, L, cl, tl, r, pg, av, bv, ta, tb>) ->
  in.StatCell<x, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0}), Con{Lg.St.next(st), L}, Lg.St.next(st), Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb}>:
  match res:
    case in.BumpStaticRes{_, h, _, _, _, _, _, _}:
      h

def in.bsr_ers(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term, +r: Nat, +pg: U32, +av: U32, +bv: U32, +ta: Bk.Term, +tb: Bk.Term,
  res: in.BumpStaticRes<x, st, L, cl, tl, r, pg, av, bv, ta, tb>) ->
  {R.Stat(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0})) == 1n+R.Stat(st) : Nat}:
  match res:
    case in.BumpStaticRes{_, _, h, _, _, _, _, _}:
      h

def in.bsr_evs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term, +r: Nat, +pg: U32, +av: U32, +bv: U32, +ta: Bk.Term, +tb: Bk.Term,
  res: in.BumpStaticRes<x, st, L, cl, tl, r, pg, av, bv, ta, tb>) ->
  {Hp.V.stat(Con{Lg.St.next(st), L}, Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0}))) == 1n+Hp.V.stat(L, Lg.St.cells(st)) : Nat}:
  match res:
    case in.BumpStaticRes{_, _, _, h, _, _, _, _}:
      h

def in.bsr_eca(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term, +r: Nat, +pg: U32, +av: U32, +bv: U32, +ta: Bk.Term, +tb: Bk.Term,
  res: in.BumpStaticRes<x, st, L, cl, tl, r, pg, av, bv, ta, tb>) ->
  {in.cached(256n, Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0})), 16) == in.cached(256n, Lg.St.cells(st), 16) : Nat}:
  match res:
    case in.BumpStaticRes{_, _, _, _, h, _, _, _}:
      h

def in.bsr_hfr(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term, +r: Nat, +pg: U32, +av: U32, +bv: U32, +ta: Bk.Term, +tb: Bk.Term,
  res: in.BumpStaticRes<x, st, L, cl, tl, r, pg, av, bv, ta, tb>) ->
  {Lg.Reg(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0}), Mc.R.free()) == Some{0} : Maybe<&2, U32>}:
  match res:
    case in.BumpStaticRes{_, _, _, _, _, h, _, _}:
      h

def in.bsr_enx(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term, +r: Nat, +pg: U32, +av: U32, +bv: U32, +ta: Bk.Term, +tb: Bk.Term,
  res: in.BumpStaticRes<x, st, L, cl, tl, r, pg, av, bv, ta, tb>) ->
  {U32.to_nat(Lg.St.next(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0}))) == 1n+U32.to_nat(Lg.St.next(st)) : Nat}:
  match res:
    case in.BumpStaticRes{_, _, _, _, _, _, h, _}:
      h

def in.bsr_efvc(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term, +r: Nat, +pg: U32, +av: U32, +bv: U32, +ta: Bk.Term, +tb: Bk.Term,
  res: in.BumpStaticRes<x, st, L, cl, tl, r, pg, av, bv, ta, tb>) ->
  {Hp.Fv(Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0})), cl) == Hp.Fv(Lg.St.cells(st), cl) : U32}:
  match res:
    case in.BumpStaticRes{_, _, _, _, _, _, _, h}:
      h

def in.bcr_hh(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +pg: U32, +hv: U32, +av: U32, +bv: U32, +tnew: Bk.Term,
  res: in.BumpCountedRes<x, st, L, r, pg, hv, av, bv, tnew>) ->
  {Hp.H(x, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{hv, 1, av, bv, 0}), Con{Lg.St.next(st), L}, [Hp.Rt{Lg.St.next(st), 0n, tnew}], [], []) == True{} : Bool}:
  match res:
    case in.BumpCountedRes{h, _, _, _, _, _, _}:
      h

def in.bcr_ers(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +pg: U32, +hv: U32, +av: U32, +bv: U32, +tnew: Bk.Term,
  res: in.BumpCountedRes<x, st, L, r, pg, hv, av, bv, tnew>) ->
  {R.Stat(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{hv, 1, av, bv, 0})) == R.Stat(st) : Nat}:
  match res:
    case in.BumpCountedRes{_, h, _, _, _, _, _}:
      h

def in.bcr_evs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +pg: U32, +hv: U32, +av: U32, +bv: U32, +tnew: Bk.Term,
  res: in.BumpCountedRes<x, st, L, r, pg, hv, av, bv, tnew>) ->
  {Hp.V.stat(Con{Lg.St.next(st), L}, Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{hv, 1, av, bv, 0}))) == Hp.V.stat(L, Lg.St.cells(st)) : Nat}:
  match res:
    case in.BumpCountedRes{_, _, h, _, _, _, _}:
      h

def in.bcr_eca(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +pg: U32, +hv: U32, +av: U32, +bv: U32, +tnew: Bk.Term,
  res: in.BumpCountedRes<x, st, L, r, pg, hv, av, bv, tnew>) ->
  {in.cached(256n, Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{hv, 1, av, bv, 0})), 16) == in.cached(256n, Lg.St.cells(st), 16) : Nat}:
  match res:
    case in.BumpCountedRes{_, _, _, h, _, _, _}:
      h

def in.bcr_hfr(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +pg: U32, +hv: U32, +av: U32, +bv: U32, +tnew: Bk.Term,
  res: in.BumpCountedRes<x, st, L, r, pg, hv, av, bv, tnew>) ->
  {Lg.Reg(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{hv, 1, av, bv, 0}), Mc.R.free()) == Some{0} : Maybe<&2, U32>}:
  match res:
    case in.BumpCountedRes{_, _, _, _, h, _, _}:
      h

def in.bcr_enx(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +pg: U32, +hv: U32, +av: U32, +bv: U32, +tnew: Bk.Term,
  res: in.BumpCountedRes<x, st, L, r, pg, hv, av, bv, tnew>) ->
  {U32.to_nat(Lg.St.next(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{hv, 1, av, bv, 0}))) == 1n+U32.to_nat(Lg.St.next(st)) : Nat}:
  match res:
    case in.BumpCountedRes{_, _, _, _, _, h, _}:
      h

def in.bcr_hfv(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +pg: U32, +hv: U32, +av: U32, +bv: U32, +tnew: Bk.Term,
  res: in.BumpCountedRes<x, st, L, r, pg, hv, av, bv, tnew>) ->
  {Hp.Fv(Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{hv, 1, av, bv, 0})), Lg.St.next(st)) == 0 : U32}:
  match res:
    case in.BumpCountedRes{_, _, _, _, _, _, h}:
      h

def in.wp_bump_static(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +r: Nat, +ae: Cr.Cir.Expr, +be: Cr.Cir.Expr, +av: U32, +bv: U32, +ta: Bk.Term, +tb: Bk.Term, +B: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hr:  {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool},
  +hrf: {Nat.is_eq(r, Mc.R.free()) == False{} : Bool},
  +hrs: {Nat.is_eq(r, Mc.R.sp()) == False{} : Bool},
  +hb:  {Nat.is_le(Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), B) == True{} : Bool},
  +hstat_le: N.Le(1n+Hp.V.stat(L, Lg.St.cells(st)), 6144n),
  +hda: {El.Term.is_data(ta) == True{} : Bool}, +hdb: {El.Term.is_data(tb) == True{} : Bool},
  +hva: {El.Eval.vals(Hp.Cx.ds(x), ta, False{}) == True{} : Bool}, +hvb: {El.Eval.vals(Hp.Cx.ds(x), tb, False{}) == True{} : Bool},
  +hh:  {Hp.H(x, st, L, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool},
  +hcz0: {in.CacheZero0(Lg.St.cells(st)) == True{} : Bool},
  +hcok: {in.CacheOK(x, st, L) == True{} : Bool},
  +sa: in.StatCell<x, st, L, av, ta>, +sb: in.StatCell<x, st, L, bv, tb>,
  ea: @+s: Cr.Cir.State -> {Lg.St.regs(s) == List.set(&2, U32, Lg.St.regs(st), r, Lg.St.next(st)) : List<&2, U32>} ->
    {Cr.Cir.eval(ae, s) == Some{av} : Maybe<&2, U32>},
  eb: @+s: Cr.Cir.State -> {Lg.St.regs(s) == List.set(&2, U32, Lg.St.regs(st), r, Lg.St.next(st)) : List<&2, U32>} ->
    {Cr.Cir.eval(be, s) == Some{bv} : Maybe<&2, U32>},
  cont: @+pg: U32 -> @+hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool} ->
    @+res: in.BumpStaticRes<x, st, L, cl, tl, r, pg, av, bv, ta, tb> ->
    {in.CacheZero0(Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0}))) == True{} : Bool} ->
    {in.CacheOK(x, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0}), Con{Lg.St.next(st), L}) == True{} : Bool} ->
    K(H, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st), Cr.Cir.Cell{1866, 1, av, bv, 0}))) ->
  Lg.WP(Mc.M.make(r, Mc.M.c(Mc.M.h.static()), ae, be, Mc.M.c(0)), B, K, H, st):
  +hi = in.get_HInfo(x, st, L, cl, tl, hfr, hh)
  +h290 = in.hi_h290(x, st, L, hi)
  +himfi = in.hi_himfi(x, st, L, hi)
  +hfinx = in.hi_hfinx(x, st, L, hi)
  +hfnst = in.hi_hfnst(x, st, L, hi)
  +hnreg = in.hi_hnreg(x, st, L, hi)
  +houtn = in.hi_houtn(x, st, L, hi)
  +haow = in.hi_haow(x, st, L, hi)
  +hr_st = Equal.trans(Bool, Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(r, Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), Lg.St.nregs(st), Mc.Mach.regs(), hnreg), hr)
  in.wp_make_bump(r, Mc.M.c(1866), ae, be, Mc.M.c(0), 1866, av, bv, 0, st, B, K, H,
    hr_st, hfr, houtn, hfnst, hb,
    s => er => {==}, ea, eb, s => er => {==},
    pg => hlt =>
      +v = {Cr.Cir.Cell{1866, 1, av, bv, 0} : Cr.Cir.Cell}
      +res = in.bump_static_tup(x, st, L, cl, tl, r, pg, av, bv, ta, tb, hfr, hr, hrf, hrs, hlt, hstat_le, hda, hdb, hva, hvb, hh, sa, sb)
      +hcz0_2 = in.cz0_bump(x, st, r, pg, v, h290, himfi, hfinx, hcz0)
      +hcok_2 = in.cok_bump(x, st, L, r, pg, v, haow, h290, himfi, hfinx, hlt, hcok)
      cont(pg, hlt, res, hcz0_2, hcok_2))

# Inner 8-bit loop definitions & invariant
def in.inner_body() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.ij(), Mc.M.sub(Mc.M.g(Mc.R.ij()), Mc.M.c(1))),
    Mc.M.make(Mc.R.t1(), Mc.M.c(Mc.M.h.static()), Mc.M.g(Mc.R.iu()), Mc.M.c(Mc.I.lab(Mc.N.unit())), Mc.M.c(0)),
    Mc.M.make(Mc.R.t2(), Mc.M.c(Mc.M.h.static()),
      Mc.M.pick(Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.ib()), Mc.M.g(Mc.R.ij())), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())),
      Mc.M.g(Mc.R.t1()), Mc.M.c(0)),
    Mc.M.make(Mc.R.iu(), Mc.M.c(Mc.M.h.static()), Mc.M.c(Mc.I.lab(Mc.N.wcon())), Mc.M.g(Mc.R.t2()), Mc.M.c(0))])

def in.inner_while() -> Cr.Cir.Stmt:
  Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.ij()), Mc.M.c(0)), in.inner_body())

type in.BitInv<-x: Hp.Cx, -i: List<&2, Word(8n)>, -st: Cr.Cir.State, -L: List<&2, U32>, -cl: U32, -tl: Bk.Term,
  -ii_v: U32, -bv: Word(8n), -cu: U32, -j: U32, -c0: Nat, -nx0: Nat, -k: Nat, -wt: Word(k)> is Data:
  in.BitInv{
    hfr:  {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
    hii:  {Lg.Reg(st, Mc.R.ii()) == Some{ii_v} : Maybe<&2, U32>},
    hib:  {Lg.Reg(st, Mc.R.ib()) == Some{Sd.Byte.to_u32(bv)} : Maybe<&2, U32>},
    hil:  {Lg.Reg(st, Mc.R.il()) == Some{cl} : Maybe<&2, U32>},
    hiu:  {Lg.Reg(st, Mc.R.iu()) == Some{cu} : Maybe<&2, U32>},
    hij:  {Lg.Reg(st, Mc.R.ij()) == Some{j} : Maybe<&2, U32>},
    ein:  {Lg.St.input(st) == i : List<&2, Word(8n)>},
    hh:   {Hp.H(x, st, L, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool},
    hfvc: {Hp.Fv(Lg.St.cells(st), cl) == 0 : U32},
    scu:  in.StatCell<x, st, L, cu, Pg.Program.word(k, wt)>,
    hcz0: {in.CacheZero0(Lg.St.cells(st)) == True{} : Bool},
    hcok: {in.CacheOK(x, st, L) == True{} : Bool},
    hs0:  {Hp.Fd(2n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(bv))) == 0 : U32},
    ers:  {R.Stat(st) == Nat.add(Nat.mul(24n, c0), Nat.mul(3n, k)) : Nat},
    evs:  {Hp.V.stat(L, Lg.St.cells(st)) == Nat.add(Nat.mul(24n, c0), Nat.mul(3n, k)) : Nat},
    eca:  {in.cached(256n, Lg.St.cells(st), 16) == c0 : Nat},
    enx:  {U32.to_nat(Lg.St.next(st)) == Nat.add(nx0, Nat.mul(3n, k)) : Nat}
  }

def in.bit_le_3k(+k: Nat, +m: Nat, +hk7: N.Le(k, 7n), +hm: N.Le(m, 3n)) -> N.Le(Nat.add(Nat.mul(3n, k), m), 24n):
  +h3k = in.nat_mul_mono_r(3n, k, 7n, hk7)
  N.add_mono(Nat.mul(3n, k), 21n, m, 3n, h3k, hm)

def in.bit_nx_budget(+nx: U32, +nx0: Nat, +k: Nat, +m: Nat, +first: U32, +i: List<&2, Word(8n)>,
  +enx: {U32.to_nat(nx) == Nat.add(nx0, Nat.add(Nat.mul(3n, k), m)) : Nat},
  +hk7: N.Le(k, 7n), +hm: N.Le(m, 2n),
  +hnx_lim: N.Le(Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i))))) ->
  {Nat.is_le(Nat.mul(20n, Nat.add(U32.to_nat(nx), 1n)), R.Input.budget(first, i)) == True{} : Bool}:
  +h1 = N.le_trans(1n+Nat.add(Nat.mul(3n, k), m), 24n, 27n,
    N.le_rw_l(Nat.add(Nat.mul(3n, k), 1n+m), 1n+Nat.add(Nat.mul(3n, k), m), 24n, N.add_succ_r(Nat.mul(3n, k), m),
      in.bit_le_3k(k, 1n+m, hk7, hm)), Unit{})
  +h2 = N.le_rw_l(Nat.add(nx0, 1n+Nat.add(Nat.mul(3n, k), m)), 1n+Nat.add(nx0, Nat.add(Nat.mul(3n, k), m)), Nat.add(nx0, 27n),
    N.add_succ_r(nx0, Nat.add(Nat.mul(3n, k), m)),
    N.add_mono(nx0, nx0, 1n+Nat.add(Nat.mul(3n, k), m), 27n, N.le_refl(nx0), h1))
  +h3 = N.le_trans(1n+Nat.add(nx0, Nat.add(Nat.mul(3n, k), m)), Nat.add(nx0, 27n),
    Nat.add(U32.to_nat(first), Nat.add(1n, Nat.mul(27n, List.length(&2, Word(8n), i)))),
    h2, N.le_trans(Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i))),
      Nat.add(U32.to_nat(first), Nat.add(1n, Nat.mul(27n, List.length(&2, Word(8n), i)))),
      hnx_lim, N.add_mono(U32.to_nat(first), U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i)),
        1n+Nat.mul(27n, List.length(&2, Word(8n), i)), N.le_refl(U32.to_nat(first)), N.le_succ(Nat.mul(27n, List.length(&2, Word(8n), i)), Nat.mul(27n, List.length(&2, Word(8n), i)), N.le_refl(Nat.mul(27n, List.length(&2, Word(8n), i)))))))
  in.budget_ok(nx, first, i, N.le_rw_l(1n+Nat.add(nx0, Nat.add(Nat.mul(3n, k), m)), 1n+U32.to_nat(nx),
    Nat.add(U32.to_nat(first), Nat.add(1n, Nat.mul(27n, List.length(&2, Word(8n), i)))),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(nx0, Nat.add(Nat.mul(3n, k), m)), U32.to_nat(nx), Equal.sym(Nat, U32.to_nat(nx), Nat.add(nx0, Nat.add(Nat.mul(3n, k), m)), enx)), h3))

def in.add_1_step(+a: Nat, +b: Nat, +m: Nat) -> {1n+Nat.add(a, Nat.add(b, m)) == Nat.add(a, Nat.add(b, 1n+m)) : Nat}:
  Equal.sym(Nat, Nat.add(a, Nat.add(b, 1n+m)), 1n+Nat.add(a, Nat.add(b, m)),
    Equal.trans(Nat, Nat.add(a, Nat.add(b, 1n+m)), Nat.add(a, 1n+Nat.add(b, m)), 1n+Nat.add(a, Nat.add(b, m)),
      Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(b, 1n+m), 1n+Nat.add(b, m), N.add_succ_r(b, m)),
      N.add_succ_r(a, Nat.add(b, m))))

def in.add_3_eq(+a: Nat, +k: Nat) -> {Nat.add(a, Nat.add(Nat.mul(3n, k), 3n)) == Nat.add(a, Nat.mul(3n, 1n+k)) : Nat}:
  Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(Nat.mul(3n, k), 3n), Nat.mul(3n, 1n+k),
    Equal.trans(Nat, Nat.add(Nat.mul(3n, k), 3n), Nat.add(3n, Nat.mul(3n, k)), Nat.mul(3n, 1n+k),
      in.nat_add_comm(Nat.mul(3n, k), 3n),
      Equal.sym(Nat, Nat.mul(3n, 1n+k), Nat.add(3n, Nat.mul(3n, k)), in.nat_mul_add_r(3n, 1n, k))))

def in.bit_step_m3(+x: Hp.Cx, +i: List<&2, Word(8n)>, +first: U32, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +ii_v: U32, +bv: Word(8n), +ct2: U32, +j_nxt: U32, +c0: Nat, +nx0: Nat, +k: Nat, +bit: Bool, +wt: Word(k),
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hc0: N.Le(1n+c0, 256n), +hk7: N.Le(k, 7n),
  +hnx_lim: N.Le(Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i)))),
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hii: {Lg.Reg(st, Mc.R.ii()) == Some{ii_v} : Maybe<&2, U32>},
  +hib: {Lg.Reg(st, Mc.R.ib()) == Some{Sd.Byte.to_u32(bv)} : Maybe<&2, U32>},
  +hil: {Lg.Reg(st, Mc.R.il()) == Some{cl} : Maybe<&2, U32>},
  +hij: {Lg.Reg(st, Mc.R.ij()) == Some{j_nxt} : Maybe<&2, U32>},
  +ht2: {Lg.Reg(st, Mc.R.t2()) == Some{ct2} : Maybe<&2, U32>},
  +ein: {Lg.St.input(st) == i : List<&2, Word(8n)>},
  +hh:  {Hp.H(x, st, L, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool},
  +hfvc: {Hp.Fv(Lg.St.cells(st), cl) == 0 : U32},
  +sct2: in.StatCell<x, st, L, ct2, Pg.Program.fields([Pg.Program.bit(bit), Pg.Program.word(k, wt)])>,
  +hcz0: {in.CacheZero0(Lg.St.cells(st)) == True{} : Bool},
  +hcok: {in.CacheOK(x, st, L) == True{} : Bool},
  +hs0: {Hp.Fd(2n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(bv))) == 0 : U32},
  +ers: {R.Stat(st) == Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 2n)) : Nat},
  +evs: {Hp.V.stat(L, Lg.St.cells(st)) == Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 2n)) : Nat},
  +eca: {in.cached(256n, Lg.St.cells(st), 16) == c0 : Nat},
  +enx: {U32.to_nat(Lg.St.next(st)) == Nat.add(nx0, Nat.add(Nat.mul(3n, k), 2n)) : Nat},
  cont: @+st2: Cr.Cir.State -> @+L2: List<&2, U32> -> @+cu2: U32 ->
    in.BitInv<x, i, st2, L2, cl, tl, ii_v, bv, cu2, j_nxt, c0, nx0, 1n+k, WCon{bit, wt}> ->
    {U32.is_zero(cu2) == False{} : Bool} -> K(H, st2)) ->
  Lg.WP(Mc.M.make(Mc.R.iu(), Mc.M.c(Mc.M.h.static()), Mc.M.c(Mc.I.lab(Mc.N.wcon())), Mc.M.g(Mc.R.t2()), Mc.M.c(0)),
    R.Input.budget(first, i), K, H, st):
  +B = R.Input.budget(first, i)
  +hi = in.get_HInfo(x, st, L, cl, tl, hfr, hh)
  +sc5 = in.stat_c5(x, st, L, hi)
  +td2 = {Pg.Program.fields([Pg.Program.bit(bit), Pg.Program.word(k, wt)]) : Bk.Term}
  +hdb = K.bool.and_i(El.Term.is_data(Pg.Program.bit(bit)), El.Term.is_data(Pg.Program.word(k, wt)) && True{},
    in.is_data_bit(bit), K.bool.and_i(El.Term.is_data(Pg.Program.word(k, wt)), True{}, in.is_data_word(k, wt), {==}))
  +hvb = K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), Pg.Program.bit(bit), False{}), El.Eval.vals(Hp.Cx.ds(x), Pg.Program.word(k, wt), False{}) && True{},
    in.vals_bit(Hp.Cx.ds(x), bit), K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), Pg.Program.word(k, wt), False{}), True{}, in.vals_word(Hp.Cx.ds(x), k, wt), {==}))
  +hstl = N.le_rw_l(Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 3n)), 1n+Hp.V.stat(L, Lg.St.cells(st)), 6144n,
    Equal.sym(Nat, 1n+Hp.V.stat(L, Lg.St.cells(st)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 3n)),
      Equal.trans(Nat, 1n+Hp.V.stat(L, Lg.St.cells(st)), 1n+Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 2n)),
        Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 3n)),
        Equal.cong(Nat, Nat, z => 1n+z, Hp.V.stat(L, Lg.St.cells(st)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 2n)), evs),
        in.add_1_step(Nat.mul(24n, c0), Nat.mul(3n, k), 2n))),
    in.stat_bound_add(c0, Nat.add(Nat.mul(3n, k), 3n), hc0, in.bit_le_3k(k, 3n, hk7, Unit{})))
  +hb = in.bit_nx_budget(Lg.St.next(st), nx0, k, 2n, first, i, enx, hk7, Unit{}, hnx_lim)
  +hnreg = in.hi_hnreg(x, st, L, hi)
  +hr_st = Equal.trans(Bool, Nat.is_lt(Mc.R.iu(), Lg.St.nregs(st)), True{}, True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.iu(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnreg), {==})
  in.wp_bump_static(x, st, L, cl, tl, Mc.R.iu(), Mc.M.c(5), Mc.M.g(Mc.R.t2()), 5, ct2,
    Bk.Term.Lab{Pg.Program.name.wcon()}, td2, B, K, H,
    hfr, {==}, {==}, {==}, hb, hstl, {==}, hdb, {==}, hvb, hh, hcz0, hcok, sc5, sct2,
    s => er => {==}, s => er => in.ev_get_after_alloc(Mc.R.t2(), Mc.R.iu(), ct2, st, s, {==}, hr_st, ht2, er),
    pg => hlt => res => hcz0_2 => hcok_2 =>
      +hh2 = in.bsr_hh(x, st, L, cl, tl, Mc.R.iu(), pg, 5, ct2, Bk.Term.Lab{Pg.Program.name.wcon()}, td2, res)
      +scn = in.bsr_scn(x, st, L, cl, tl, Mc.R.iu(), pg, 5, ct2, Bk.Term.Lab{Pg.Program.name.wcon()}, td2, res)
      +ers2 = in.bsr_ers(x, st, L, cl, tl, Mc.R.iu(), pg, 5, ct2, Bk.Term.Lab{Pg.Program.name.wcon()}, td2, res)
      +evs2 = in.bsr_evs(x, st, L, cl, tl, Mc.R.iu(), pg, 5, ct2, Bk.Term.Lab{Pg.Program.name.wcon()}, td2, res)
      +eca2 = in.bsr_eca(x, st, L, cl, tl, Mc.R.iu(), pg, 5, ct2, Bk.Term.Lab{Pg.Program.name.wcon()}, td2, res)
      +hfr2 = in.bsr_hfr(x, st, L, cl, tl, Mc.R.iu(), pg, 5, ct2, Bk.Term.Lab{Pg.Program.name.wcon()}, td2, res)
      +enx2 = in.bsr_enx(x, st, L, cl, tl, Mc.R.iu(), pg, 5, ct2, Bk.Term.Lab{Pg.Program.name.wcon()}, td2, res)
      +efvc2 = in.bsr_efvc(x, st, L, cl, tl, Mc.R.iu(), pg, 5, ct2, Bk.Term.Lab{Pg.Program.name.wcon()}, td2, res)
      +h290 = in.hi_h290(x, st, L, hi)
      +himfi = in.hi_himfi(x, st, L, hi)
      +hfinx = in.hi_hfinx(x, st, L, hi)
      +nx = Lg.St.next(st)
      +v = {Cr.Cir.Cell{1866, 1, 5, ct2, 0} : Cr.Cir.Cell}
      +s2 = R.Alloc.put(Lg.St.alloc(st, Mc.R.iu(), pg), nx, v)
      +hii2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.ii()), Lg.Reg(st, Mc.R.ii()), Some{ii_v}, in.bump_reg(st, Mc.R.iu(), pg, v, Mc.R.ii(), hr_st, {==}), hii)
      +hib2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.ib()), Lg.Reg(st, Mc.R.ib()), Some{Sd.Byte.to_u32(bv)}, in.bump_reg(st, Mc.R.iu(), pg, v, Mc.R.ib(), hr_st, {==}), hib)
      +hil2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.il()), Lg.Reg(st, Mc.R.il()), Some{cl}, in.bump_reg(st, Mc.R.iu(), pg, v, Mc.R.il(), hr_st, {==}), hil)
      +hiu2 = in.bump_reg_eq(st, Mc.R.iu(), pg, v, hr_st)
      +hij2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.ij()), Lg.Reg(st, Mc.R.ij()), Some{j_nxt}, in.bump_reg(st, Mc.R.iu(), pg, v, Mc.R.ij(), hr_st, {==}), hij)
      +ein2 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(s2), Lg.St.input(st), i, in.bump_input(st, Mc.R.iu(), pg, v), ein)
      +hfvc_n = Equal.trans(U32, Hp.Fv(Lg.St.cells(s2), cl), Hp.Fv(Lg.St.cells(st), cl), 0, efvc2, hfvc)
      +hs0_2 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(s2), U32.add(16, Sd.Byte.to_u32(bv))), Hp.Fd(2n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(bv))), 0,
        in.bump_cache_fd2(x, st, Mc.R.iu(), pg, v, bv, h290, himfi, hfinx), hs0)
      +ers_n = Equal.trans(Nat, R.Stat(s2), 1n+R.Stat(st), Nat.add(Nat.mul(24n, c0), Nat.mul(3n, 1n+k)), ers2,
        Equal.trans(Nat, 1n+R.Stat(st), 1n+Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 2n)), Nat.add(Nat.mul(24n, c0), Nat.mul(3n, 1n+k)),
          Equal.cong(Nat, Nat, z => 1n+z, R.Stat(st), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 2n)), ers),
          Equal.trans(Nat, 1n+Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 2n)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 3n)),
            Nat.add(Nat.mul(24n, c0), Nat.mul(3n, 1n+k)), in.add_1_step(Nat.mul(24n, c0), Nat.mul(3n, k), 2n), in.add_3_eq(Nat.mul(24n, c0), k))))
      +evs_n = Equal.trans(Nat, Hp.V.stat(Con{nx, L}, Lg.St.cells(s2)), 1n+Hp.V.stat(L, Lg.St.cells(st)), Nat.add(Nat.mul(24n, c0), Nat.mul(3n, 1n+k)), evs2,
        Equal.trans(Nat, 1n+Hp.V.stat(L, Lg.St.cells(st)), 1n+Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 2n)), Nat.add(Nat.mul(24n, c0), Nat.mul(3n, 1n+k)),
          Equal.cong(Nat, Nat, z => 1n+z, Hp.V.stat(L, Lg.St.cells(st)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 2n)), evs),
          Equal.trans(Nat, 1n+Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 2n)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 3n)),
            Nat.add(Nat.mul(24n, c0), Nat.mul(3n, 1n+k)), in.add_1_step(Nat.mul(24n, c0), Nat.mul(3n, k), 2n), in.add_3_eq(Nat.mul(24n, c0), k))))
      +eca_n = Equal.trans(Nat, in.cached(256n, Lg.St.cells(s2), 16), in.cached(256n, Lg.St.cells(st), 16), c0, eca2, eca)
      +enx_n = Equal.trans(Nat, U32.to_nat(Lg.St.next(s2)), 1n+U32.to_nat(nx), Nat.add(nx0, Nat.mul(3n, 1n+k)), enx2,
        Equal.trans(Nat, 1n+U32.to_nat(nx), 1n+Nat.add(nx0, Nat.add(Nat.mul(3n, k), 2n)), Nat.add(nx0, Nat.mul(3n, 1n+k)),
          Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(nx), Nat.add(nx0, Nat.add(Nat.mul(3n, k), 2n)), enx),
          Equal.trans(Nat, 1n+Nat.add(nx0, Nat.add(Nat.mul(3n, k), 2n)), Nat.add(nx0, Nat.add(Nat.mul(3n, k), 3n)),
            Nat.add(nx0, Nat.mul(3n, 1n+k)), in.add_1_step(nx0, Nat.mul(3n, k), 2n), in.add_3_eq(nx0, k))))
      +hnx_nz = in.u32_zero_of_nat(nx, N.le_trans(1n, 290n, U32.to_nat(nx), Unit{},
        N.le_trans(290n, U32.to_nat(Hp.Cx.im(x)), U32.to_nat(nx), in.u32_le_nat(290, Hp.Cx.im(x), h290),
          N.le_trans(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(nx),
            N.weaken(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), in.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), himfi)),
            in.u32_le_nat(Hp.Cx.fi(x), nx, hfinx)))))
      cont(s2, Con{nx, L}, nx,
        in.BitInv{hfr2, hii2, hib2, hil2, hiu2, hij2, ein2, hh2, hfvc_n, scn, hcz0_2, hcok_2, hs0_2, ers_n, evs_n, eca_n, enx_n},
        hnx_nz))

def in.bit_step_m2(+x: Hp.Cx, +i: List<&2, Word(8n)>, +first: U32, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +ii_v: U32, +bv: Word(8n), +ct1: U32, +j_nxt: U32, +c0: Nat, +nx0: Nat, +k: Nat, +bit: Bool, +rest31: Word(31n), +wt: Word(k),
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hc0: N.Le(1n+c0, 256n), +hk7: N.Le(k, 7n),
  +hnx_lim: N.Le(Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i)))),
  +eshr: {Wa.Wasm.op(Wa.Wasm.Op.shr_u{}, Sd.Byte.to_u32(bv), j_nxt) == U32{WCon{bit, rest31}} : U32},
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hii: {Lg.Reg(st, Mc.R.ii()) == Some{ii_v} : Maybe<&2, U32>},
  +hib: {Lg.Reg(st, Mc.R.ib()) == Some{Sd.Byte.to_u32(bv)} : Maybe<&2, U32>},
  +hil: {Lg.Reg(st, Mc.R.il()) == Some{cl} : Maybe<&2, U32>},
  +hij: {Lg.Reg(st, Mc.R.ij()) == Some{j_nxt} : Maybe<&2, U32>},
  +ht1: {Lg.Reg(st, Mc.R.t1()) == Some{ct1} : Maybe<&2, U32>},
  +ein: {Lg.St.input(st) == i : List<&2, Word(8n)>},
  +hh:  {Hp.H(x, st, L, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool},
  +hfvc: {Hp.Fv(Lg.St.cells(st), cl) == 0 : U32},
  +sct1: in.StatCell<x, st, L, ct1, Pg.Program.fields([Pg.Program.word(k, wt)])>,
  +hcz0: {in.CacheZero0(Lg.St.cells(st)) == True{} : Bool},
  +hcok: {in.CacheOK(x, st, L) == True{} : Bool},
  +hs0: {Hp.Fd(2n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(bv))) == 0 : U32},
  +ers: {R.Stat(st) == Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 1n)) : Nat},
  +evs: {Hp.V.stat(L, Lg.St.cells(st)) == Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 1n)) : Nat},
  +eca: {in.cached(256n, Lg.St.cells(st), 16) == c0 : Nat},
  +enx: {U32.to_nat(Lg.St.next(st)) == Nat.add(nx0, Nat.add(Nat.mul(3n, k), 1n)) : Nat},
  cont: @+st2: Cr.Cir.State -> @+L2: List<&2, U32> -> @+cu2: U32 ->
    in.BitInv<x, i, st2, L2, cl, tl, ii_v, bv, cu2, j_nxt, c0, nx0, 1n+k, WCon{bit, wt}> ->
    {U32.is_zero(cu2) == False{} : Bool} -> K(H, st2)) ->
  Lg.WP(Mc.M.do([
    Mc.M.make(Mc.R.t2(), Mc.M.c(Mc.M.h.static()),
      Mc.M.pick(Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.ib()), Mc.M.g(Mc.R.ij())), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())),
      Mc.M.g(Mc.R.t1()), Mc.M.c(0)),
    Mc.M.make(Mc.R.iu(), Mc.M.c(Mc.M.h.static()), Mc.M.c(Mc.I.lab(Mc.N.wcon())), Mc.M.g(Mc.R.t2()), Mc.M.c(0))]),
    R.Input.budget(first, i), K, H, st):
  +B = R.Input.budget(first, i)
  +hi = in.get_HInfo(x, st, L, cl, tl, hfr, hh)
  +scb = in.stat_bit(x, st, L, bit, hi)
  +td1 = {Pg.Program.fields([Pg.Program.word(k, wt)]) : Bk.Term}
  +hdb = K.bool.and_i(El.Term.is_data(Pg.Program.word(k, wt)), True{}, in.is_data_word(k, wt), {==})
  +hvb = K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), Pg.Program.word(k, wt), False{}), True{}, in.vals_word(Hp.Cx.ds(x), k, wt), {==})
  +hstl = N.le_rw_l(Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 2n)), 1n+Hp.V.stat(L, Lg.St.cells(st)), 6144n,
    Equal.sym(Nat, 1n+Hp.V.stat(L, Lg.St.cells(st)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 2n)),
      Equal.trans(Nat, 1n+Hp.V.stat(L, Lg.St.cells(st)), 1n+Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 1n)),
        Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 2n)),
        Equal.cong(Nat, Nat, z => 1n+z, Hp.V.stat(L, Lg.St.cells(st)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 1n)), evs),
        in.add_1_step(Nat.mul(24n, c0), Nat.mul(3n, k), 1n))),
    in.stat_bound_add(c0, Nat.add(Nat.mul(3n, k), 2n), hc0, in.bit_le_3k(k, 2n, hk7, Unit{})))
  +hb = in.bit_nx_budget(Lg.St.next(st), nx0, k, 1n, first, i, enx, hk7, Unit{}, hnx_lim)
  +hnreg = in.hi_hnreg(x, st, L, hi)
  +hr_st = Equal.trans(Bool, Nat.is_lt(Mc.R.t2(), Lg.St.nregs(st)), True{}, True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.t2(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnreg), {==})
  in.wp_bump_static(x, st, L, cl, tl, Mc.R.t2(),
    Mc.M.pick(Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.ib()), Mc.M.g(Mc.R.ij())), Mc.M.c(1)), Mc.M.c(12), Mc.M.c(13)),
    Mc.M.g(Mc.R.t1()), Bool.pick(U32, bit, 12, 13), ct1, Pg.Program.bit(bit), td1, B,
    h => t => Lg.WP(Mc.M.do([Mc.M.make(Mc.R.iu(), Mc.M.c(1866), Mc.M.c(5), Mc.M.g(Mc.R.t2()), Mc.M.c(0))]), B, k2 => y => K(k2, y), j => y => h(j, y), t),
    j => y => H(j, y),
    hfr, {==}, {==}, {==}, hb, hstl, in.is_data_bit(bit), hdb, in.vals_bit(Hp.Cx.ds(x), bit), hvb, hh, hcz0, hcok, scb, sct1,
    s => er => in.eval_bit_pick(st, s, Mc.R.t2(), bv, j_nxt, bit, rest31, er, hr_st, hib, hij, {==}, {==}, eshr),
    s => er => in.ev_get_after_alloc(Mc.R.t1(), Mc.R.t2(), ct1, st, s, {==}, hr_st, ht1, er),
    pg => hlt => res => hcz0_2 => hcok_2 =>
      +av2 = Bool.pick(U32, bit, 12, 13)
      +hh2 = in.bsr_hh(x, st, L, cl, tl, Mc.R.t2(), pg, av2, ct1, Pg.Program.bit(bit), td1, res)
      +scn = in.bsr_scn(x, st, L, cl, tl, Mc.R.t2(), pg, av2, ct1, Pg.Program.bit(bit), td1, res)
      +ers2 = in.bsr_ers(x, st, L, cl, tl, Mc.R.t2(), pg, av2, ct1, Pg.Program.bit(bit), td1, res)
      +evs2 = in.bsr_evs(x, st, L, cl, tl, Mc.R.t2(), pg, av2, ct1, Pg.Program.bit(bit), td1, res)
      +eca2 = in.bsr_eca(x, st, L, cl, tl, Mc.R.t2(), pg, av2, ct1, Pg.Program.bit(bit), td1, res)
      +hfr2 = in.bsr_hfr(x, st, L, cl, tl, Mc.R.t2(), pg, av2, ct1, Pg.Program.bit(bit), td1, res)
      +enx2 = in.bsr_enx(x, st, L, cl, tl, Mc.R.t2(), pg, av2, ct1, Pg.Program.bit(bit), td1, res)
      +efvc2 = in.bsr_efvc(x, st, L, cl, tl, Mc.R.t2(), pg, av2, ct1, Pg.Program.bit(bit), td1, res)
      +h290 = in.hi_h290(x, st, L, hi)
      +himfi = in.hi_himfi(x, st, L, hi)
      +hfinx = in.hi_hfinx(x, st, L, hi)
      +nx = Lg.St.next(st)
      +v = {Cr.Cir.Cell{1866, 1, av2, ct1, 0} : Cr.Cir.Cell}
      +s2 = R.Alloc.put(Lg.St.alloc(st, Mc.R.t2(), pg), nx, v)
      +hii2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.ii()), Lg.Reg(st, Mc.R.ii()), Some{ii_v}, in.bump_reg(st, Mc.R.t2(), pg, v, Mc.R.ii(), hr_st, {==}), hii)
      +hib2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.ib()), Lg.Reg(st, Mc.R.ib()), Some{Sd.Byte.to_u32(bv)}, in.bump_reg(st, Mc.R.t2(), pg, v, Mc.R.ib(), hr_st, {==}), hib)
      +hil2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.il()), Lg.Reg(st, Mc.R.il()), Some{cl}, in.bump_reg(st, Mc.R.t2(), pg, v, Mc.R.il(), hr_st, {==}), hil)
      +hij2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.ij()), Lg.Reg(st, Mc.R.ij()), Some{j_nxt}, in.bump_reg(st, Mc.R.t2(), pg, v, Mc.R.ij(), hr_st, {==}), hij)
      +ht2_2 = in.bump_reg_eq(st, Mc.R.t2(), pg, v, hr_st)
      +ein2 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(s2), Lg.St.input(st), i, in.bump_input(st, Mc.R.t2(), pg, v), ein)
      +hfvc_n = Equal.trans(U32, Hp.Fv(Lg.St.cells(s2), cl), Hp.Fv(Lg.St.cells(st), cl), 0, efvc2, hfvc)
      +hs0_2 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(s2), U32.add(16, Sd.Byte.to_u32(bv))), Hp.Fd(2n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(bv))), 0,
        in.bump_cache_fd2(x, st, Mc.R.t2(), pg, v, bv, h290, himfi, hfinx), hs0)
      +ers_n = Equal.trans(Nat, R.Stat(s2), 1n+R.Stat(st), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 2n)), ers2,
        Equal.trans(Nat, 1n+R.Stat(st), 1n+Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 1n)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 2n)),
          Equal.cong(Nat, Nat, z => 1n+z, R.Stat(st), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 1n)), ers), in.add_1_step(Nat.mul(24n, c0), Nat.mul(3n, k), 1n)))
      +evs_n = Equal.trans(Nat, Hp.V.stat(Con{nx, L}, Lg.St.cells(s2)), 1n+Hp.V.stat(L, Lg.St.cells(st)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 2n)), evs2,
        Equal.trans(Nat, 1n+Hp.V.stat(L, Lg.St.cells(st)), 1n+Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 1n)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 2n)),
          Equal.cong(Nat, Nat, z => 1n+z, Hp.V.stat(L, Lg.St.cells(st)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 1n)), evs), in.add_1_step(Nat.mul(24n, c0), Nat.mul(3n, k), 1n)))
      +eca_n = Equal.trans(Nat, in.cached(256n, Lg.St.cells(s2), 16), in.cached(256n, Lg.St.cells(st), 16), c0, eca2, eca)
      +enx_n = Equal.trans(Nat, U32.to_nat(Lg.St.next(s2)), 1n+U32.to_nat(nx), Nat.add(nx0, Nat.add(Nat.mul(3n, k), 2n)), enx2,
        Equal.trans(Nat, 1n+U32.to_nat(nx), 1n+Nat.add(nx0, Nat.add(Nat.mul(3n, k), 1n)), Nat.add(nx0, Nat.add(Nat.mul(3n, k), 2n)),
          Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(nx), Nat.add(nx0, Nat.add(Nat.mul(3n, k), 1n)), enx), in.add_1_step(nx0, Nat.mul(3n, k), 1n)))
      in.bit_step_m3(x, i, first, s2, Con{nx, L}, cl, tl, ii_v, bv, nx, j_nxt, c0, nx0, k, bit, wt,
        k2 => y => K(k2, y), j => y => H(j, y),
        hc0, hk7, hnx_lim, hfr2, hii2, hib2, hil2, hij2, ht2_2, ein2, hh2, hfvc_n, scn, hcz0_2, hcok_2, hs0_2, ers_n, evs_n, eca_n, enx_n, cont))

def in.bit_step_m1(+x: Hp.Cx, +i: List<&2, Word(8n)>, +first: U32, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +ii_v: U32, +bv: Word(8n), +cu: U32, +j_nxt: U32, +c0: Nat, +nx0: Nat, +k: Nat, +bit: Bool, +rest31: Word(31n), +wt: Word(k),
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hc0: N.Le(1n+c0, 256n), +hk7: N.Le(k, 7n),
  +hnx_lim: N.Le(Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i)))),
  +eshr: {Wa.Wasm.op(Wa.Wasm.Op.shr_u{}, Sd.Byte.to_u32(bv), j_nxt) == U32{WCon{bit, rest31}} : U32},
  inv: in.BitInv<x, i, st, L, cl, tl, ii_v, bv, cu, j_nxt, c0, nx0, k, wt>,
  cont: @+st2: Cr.Cir.State -> @+L2: List<&2, U32> -> @+cu2: U32 ->
    in.BitInv<x, i, st2, L2, cl, tl, ii_v, bv, cu2, j_nxt, c0, nx0, 1n+k, WCon{bit, wt}> ->
    {U32.is_zero(cu2) == False{} : Bool} -> K(H, st2)) ->
  Lg.WP(Mc.M.do([
    Mc.M.make(Mc.R.t1(), Mc.M.c(Mc.M.h.static()), Mc.M.g(Mc.R.iu()), Mc.M.c(Mc.I.lab(Mc.N.unit())), Mc.M.c(0)),
    Mc.M.make(Mc.R.t2(), Mc.M.c(Mc.M.h.static()),
      Mc.M.pick(Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.ib()), Mc.M.g(Mc.R.ij())), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())),
      Mc.M.g(Mc.R.t1()), Mc.M.c(0)),
    Mc.M.make(Mc.R.iu(), Mc.M.c(Mc.M.h.static()), Mc.M.c(Mc.I.lab(Mc.N.wcon())), Mc.M.g(Mc.R.t2()), Mc.M.c(0))]),
    R.Input.budget(first, i), K, H, st):
  match inv:
    case in.BitInv{+hfr, +hii, +hib, +hil, +hiu, +hij, +ein, +hh, +hfvc, +scu, +hcz0, +hcok, +hs0, +ers, +evs, +eca, +enx}:
      +B = R.Input.budget(first, i)
      +hi = in.get_HInfo(x, st, L, cl, tl, hfr, hh)
      +sc1 = in.stat_c1(x, st, L, hi)
      +ers0 = Equal.trans(Nat, R.Stat(st), Nat.add(Nat.mul(24n, c0), Nat.mul(3n, k)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 0n)),
        ers, Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(24n, c0), z), Nat.mul(3n, k), Nat.add(Nat.mul(3n, k), 0n), Equal.sym(Nat, Nat.add(Nat.mul(3n, k), 0n), Nat.mul(3n, k), N.add_zero(Nat.mul(3n, k)))))
      +evs0 = Equal.trans(Nat, Hp.V.stat(L, Lg.St.cells(st)), Nat.add(Nat.mul(24n, c0), Nat.mul(3n, k)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 0n)),
        evs, Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(24n, c0), z), Nat.mul(3n, k), Nat.add(Nat.mul(3n, k), 0n), Equal.sym(Nat, Nat.add(Nat.mul(3n, k), 0n), Nat.mul(3n, k), N.add_zero(Nat.mul(3n, k)))))
      +enx0 = Equal.trans(Nat, U32.to_nat(Lg.St.next(st)), Nat.add(nx0, Nat.mul(3n, k)), Nat.add(nx0, Nat.add(Nat.mul(3n, k), 0n)),
        enx, Equal.cong(Nat, Nat, z => Nat.add(nx0, z), Nat.mul(3n, k), Nat.add(Nat.mul(3n, k), 0n), Equal.sym(Nat, Nat.add(Nat.mul(3n, k), 0n), Nat.mul(3n, k), N.add_zero(Nat.mul(3n, k)))))
      +hstl = N.le_rw_l(Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 1n)), 1n+Hp.V.stat(L, Lg.St.cells(st)), 6144n,
        Equal.sym(Nat, 1n+Hp.V.stat(L, Lg.St.cells(st)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 1n)),
          Equal.trans(Nat, 1n+Hp.V.stat(L, Lg.St.cells(st)), 1n+Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 0n)),
            Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 1n)),
            Equal.cong(Nat, Nat, z => 1n+z, Hp.V.stat(L, Lg.St.cells(st)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 0n)), evs0),
            in.add_1_step(Nat.mul(24n, c0), Nat.mul(3n, k), 0n))),
        in.stat_bound_add(c0, Nat.add(Nat.mul(3n, k), 1n), hc0, in.bit_le_3k(k, 1n, hk7, Unit{})))
      +hb = in.bit_nx_budget(Lg.St.next(st), nx0, k, 0n, first, i, enx0, hk7, Unit{}, hnx_lim)
      +hnreg = in.hi_hnreg(x, st, L, hi)
      +hr_st = Equal.trans(Bool, Nat.is_lt(Mc.R.t1(), Lg.St.nregs(st)), True{}, True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.t1(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnreg), {==})
      in.wp_bump_static(x, st, L, cl, tl, Mc.R.t1(), Mc.M.g(Mc.R.iu()), Mc.M.c(1), cu, 1,
        Pg.Program.word(k, wt), Bk.Term.Lab{Pg.Program.name.unit()}, B,
        h => t => Lg.WP(Mc.M.do([
          Mc.M.make(Mc.R.t2(), Mc.M.c(1866),
            Mc.M.pick(Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.ib()), Mc.M.g(Mc.R.ij())), Mc.M.c(1)), Mc.M.c(12), Mc.M.c(13)),
            Mc.M.g(Mc.R.t1()), Mc.M.c(0)),
          Mc.M.make(Mc.R.iu(), Mc.M.c(1866), Mc.M.c(5), Mc.M.g(Mc.R.t2()), Mc.M.c(0))]), B, k2 => y => K(k2, y), j => y => h(j, y), t),
        j => y => H(j, y),
        hfr, {==}, {==}, {==}, hb, hstl, in.is_data_word(k, wt), {==}, in.vals_word(Hp.Cx.ds(x), k, wt), {==}, hh, hcz0, hcok, scu, sc1,
        s => er => in.ev_get_after_alloc(Mc.R.iu(), Mc.R.t1(), cu, st, s, {==}, hr_st, hiu, er),
        s => er => {==},
        pg => hlt => res => hcz0_2 => hcok_2 =>
          +hh2 = in.bsr_hh(x, st, L, cl, tl, Mc.R.t1(), pg, cu, 1, Pg.Program.word(k, wt), Bk.Term.Lab{Pg.Program.name.unit()}, res)
          +scn = in.bsr_scn(x, st, L, cl, tl, Mc.R.t1(), pg, cu, 1, Pg.Program.word(k, wt), Bk.Term.Lab{Pg.Program.name.unit()}, res)
          +ers2 = in.bsr_ers(x, st, L, cl, tl, Mc.R.t1(), pg, cu, 1, Pg.Program.word(k, wt), Bk.Term.Lab{Pg.Program.name.unit()}, res)
          +evs2 = in.bsr_evs(x, st, L, cl, tl, Mc.R.t1(), pg, cu, 1, Pg.Program.word(k, wt), Bk.Term.Lab{Pg.Program.name.unit()}, res)
          +eca2 = in.bsr_eca(x, st, L, cl, tl, Mc.R.t1(), pg, cu, 1, Pg.Program.word(k, wt), Bk.Term.Lab{Pg.Program.name.unit()}, res)
          +hfr2 = in.bsr_hfr(x, st, L, cl, tl, Mc.R.t1(), pg, cu, 1, Pg.Program.word(k, wt), Bk.Term.Lab{Pg.Program.name.unit()}, res)
          +enx2 = in.bsr_enx(x, st, L, cl, tl, Mc.R.t1(), pg, cu, 1, Pg.Program.word(k, wt), Bk.Term.Lab{Pg.Program.name.unit()}, res)
          +efvc2 = in.bsr_efvc(x, st, L, cl, tl, Mc.R.t1(), pg, cu, 1, Pg.Program.word(k, wt), Bk.Term.Lab{Pg.Program.name.unit()}, res)
          +h290 = in.hi_h290(x, st, L, hi)
          +himfi = in.hi_himfi(x, st, L, hi)
          +hfinx = in.hi_hfinx(x, st, L, hi)
          +nx = Lg.St.next(st)
          +v = {Cr.Cir.Cell{1866, 1, cu, 1, 0} : Cr.Cir.Cell}
          +s2 = R.Alloc.put(Lg.St.alloc(st, Mc.R.t1(), pg), nx, v)
          +hii2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.ii()), Lg.Reg(st, Mc.R.ii()), Some{ii_v}, in.bump_reg(st, Mc.R.t1(), pg, v, Mc.R.ii(), hr_st, {==}), hii)
          +hib2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.ib()), Lg.Reg(st, Mc.R.ib()), Some{Sd.Byte.to_u32(bv)}, in.bump_reg(st, Mc.R.t1(), pg, v, Mc.R.ib(), hr_st, {==}), hib)
          +hil2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.il()), Lg.Reg(st, Mc.R.il()), Some{cl}, in.bump_reg(st, Mc.R.t1(), pg, v, Mc.R.il(), hr_st, {==}), hil)
          +hij2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.ij()), Lg.Reg(st, Mc.R.ij()), Some{j_nxt}, in.bump_reg(st, Mc.R.t1(), pg, v, Mc.R.ij(), hr_st, {==}), hij)
          +ht1_2 = in.bump_reg_eq(st, Mc.R.t1(), pg, v, hr_st)
          +ein2 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(s2), Lg.St.input(st), i, in.bump_input(st, Mc.R.t1(), pg, v), ein)
          +hfvc_n = Equal.trans(U32, Hp.Fv(Lg.St.cells(s2), cl), Hp.Fv(Lg.St.cells(st), cl), 0, efvc2, hfvc)
          +hs0_2 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(s2), U32.add(16, Sd.Byte.to_u32(bv))), Hp.Fd(2n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(bv))), 0,
            in.bump_cache_fd2(x, st, Mc.R.t1(), pg, v, bv, h290, himfi, hfinx), hs0)
          +ers_n = Equal.trans(Nat, R.Stat(s2), 1n+R.Stat(st), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 1n)), ers2,
            Equal.trans(Nat, 1n+R.Stat(st), 1n+Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 0n)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 1n)),
              Equal.cong(Nat, Nat, z => 1n+z, R.Stat(st), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 0n)), ers0), in.add_1_step(Nat.mul(24n, c0), Nat.mul(3n, k), 0n)))
          +evs_n = Equal.trans(Nat, Hp.V.stat(Con{nx, L}, Lg.St.cells(s2)), 1n+Hp.V.stat(L, Lg.St.cells(st)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 1n)), evs2,
            Equal.trans(Nat, 1n+Hp.V.stat(L, Lg.St.cells(st)), 1n+Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 0n)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 1n)),
              Equal.cong(Nat, Nat, z => 1n+z, Hp.V.stat(L, Lg.St.cells(st)), Nat.add(Nat.mul(24n, c0), Nat.add(Nat.mul(3n, k), 0n)), evs0), in.add_1_step(Nat.mul(24n, c0), Nat.mul(3n, k), 0n)))
          +eca_n = Equal.trans(Nat, in.cached(256n, Lg.St.cells(s2), 16), in.cached(256n, Lg.St.cells(st), 16), c0, eca2, eca)
          +enx_n = Equal.trans(Nat, U32.to_nat(Lg.St.next(s2)), 1n+U32.to_nat(nx), Nat.add(nx0, Nat.add(Nat.mul(3n, k), 1n)), enx2,
            Equal.trans(Nat, 1n+U32.to_nat(nx), 1n+Nat.add(nx0, Nat.add(Nat.mul(3n, k), 0n)), Nat.add(nx0, Nat.add(Nat.mul(3n, k), 1n)),
              Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(nx), Nat.add(nx0, Nat.add(Nat.mul(3n, k), 0n)), enx0), in.add_1_step(nx0, Nat.mul(3n, k), 0n)))
          in.bit_step_m2(x, i, first, s2, Con{nx, L}, cl, tl, ii_v, bv, nx, j_nxt, c0, nx0, k, bit, rest31, wt,
            k2 => y => K(k2, y), j => y => H(j, y),
            hc0, hk7, hnx_lim, eshr, hfr2, hii2, hib2, hil2, hij2, ht1_2, ein2, hh2, hfvc_n, scn, hcz0_2, hcok_2, hs0_2, ers_n, evs_n, eca_n, enx_n, cont))

def in.set_reg_eq(+st: Cr.Cir.State, +r: Nat, +v: U32, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), r) == Some{v} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, v), r), Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, r), Some{v}, Lg.Reg(st, r)), Some{v},
    Lg.reg.set(st, r, v, r, hr),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{v}, Lg.Reg(st, r)), Nat.is_eq(r, r), True{}, K.nat.is_eq_refl(r)))

def in.set_reg_ne(+st: Cr.Cir.State, +r: Nat, +v: U32, +q: Nat,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}, +hne: {Nat.is_eq(r, q) == False{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), q) == Lg.Reg(st, q) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, v), q), Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{v}, Lg.Reg(st, q)), Lg.Reg(st, q),
    Lg.reg.set(st, r, v, q, hr),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{v}, Lg.Reg(st, q)), Nat.is_eq(r, q), False{}, hne))

def in.bit_step(+x: Hp.Cx, +i: List<&2, Word(8n)>, +first: U32, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +ii_v: U32, +bv: Word(8n), +cu: U32, +j_cur: U32, +j_nxt: U32, +c0: Nat, +nx0: Nat, +k: Nat, +bit: Bool, +rest31: Word(31n), +wt: Word(k),
  -Q: Cr.Cir.State -> Type,
  +hc0: N.Le(1n+c0, 256n), +hk7: N.Le(k, 7n),
  +hnx_lim: N.Le(Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i)))),
  +ej: {U32.sub(j_cur, 1) == j_nxt : U32},
  +eshr: {Wa.Wasm.op(Wa.Wasm.Op.shr_u{}, Sd.Byte.to_u32(bv), j_nxt) == U32{WCon{bit, rest31}} : U32},
  inv: in.BitInv<x, i, st, L, cl, tl, ii_v, bv, cu, j_cur, c0, nx0, k, wt>,
  cont: @+st2: Cr.Cir.State -> @+L2: List<&2, U32> -> @+cu2: U32 ->
    in.BitInv<x, i, st2, L2, cl, tl, ii_v, bv, cu2, j_nxt, c0, nx0, 1n+k, WCon{bit, wt}> ->
    {U32.is_zero(cu2) == False{} : Bool} -> Q(st2)) ->
  Lg.Tot(in.inner_body(), st, R.Input.budget(first, i), Q, Lg.No):
  match inv:
    case in.BitInv{+hfr, +hii, +hib, +hil, +hiu, +hij, +ein, +hh, +hfvc, +scu, +hcz0, +hcok, +hs0, +ers, +evs, +eca, +enx}:
      +B = R.Input.budget(first, i)
      +hnreg = in.hi_hnreg(x, st, L, in.get_HInfo(x, st, L, cl, tl, hfr, hh))
      +hr_st = Equal.trans(Bool, Nat.is_lt(Mc.R.ij(), Lg.St.nregs(st)), True{}, True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.ij(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnreg), {==})
      +hev = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.sub(Mc.M.g(Mc.R.ij()), Mc.M.c(1)), st), Some{U32.sub(j_cur, 1)}, Some{j_nxt},
        in.eval_sub1(st, Mc.R.ij(), j_cur, hij), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.sub(j_cur, 1), j_nxt, ej))
      +s1 = Lg.St.set(st, Mc.R.ij(), j_nxt)
      +hfr1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.free()), Lg.Reg(st, Mc.R.free()), Some{0}, in.set_reg_ne(st, Mc.R.ij(), j_nxt, Mc.R.free(), hr_st, {==}), hfr)
      +hii1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.ii()), Lg.Reg(st, Mc.R.ii()), Some{ii_v}, in.set_reg_ne(st, Mc.R.ij(), j_nxt, Mc.R.ii(), hr_st, {==}), hii)
      +hib1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.ib()), Lg.Reg(st, Mc.R.ib()), Some{Sd.Byte.to_u32(bv)}, in.set_reg_ne(st, Mc.R.ij(), j_nxt, Mc.R.ib(), hr_st, {==}), hib)
      +hil1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.il()), Lg.Reg(st, Mc.R.il()), Some{cl}, in.set_reg_ne(st, Mc.R.ij(), j_nxt, Mc.R.il(), hr_st, {==}), hil)
      +hiu1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.iu()), Lg.Reg(st, Mc.R.iu()), Some{cu}, in.set_reg_ne(st, Mc.R.ij(), j_nxt, Mc.R.iu(), hr_st, {==}), hiu)
      +hij1 = in.set_reg_eq(st, Mc.R.ij(), j_nxt, hr_st)
      +ein1 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(s1), Lg.St.input(st), i, in.set_input(st, Mc.R.ij(), j_nxt), ein)
      +hh1 = Hp.h.set(x, st, L, [Hp.Rt{cl, 0n, tl}], [], [], Mc.R.ij(), j_nxt, hh, {==})
      +ec = Lg.cells.set(st, Mc.R.ij(), j_nxt)
      +en = Lg.next.set(st, Mc.R.ij(), j_nxt)
      +hfvc1 = Equal.trans(U32, Hp.Fv(Lg.St.cells(s1), cl), Hp.Fv(Lg.St.cells(st), cl), 0, Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fv(z, cl), Lg.St.cells(s1), Lg.St.cells(st), ec), hfvc)
      +scu1 = in.statcell_set_reg(x, st, L, cu, Pg.Program.word(k, wt), Mc.R.ij(), j_nxt, scu)
      +hcz0_1 = Equal.trans(Bool, in.CacheZero0(Lg.St.cells(s1)), in.CacheZero0(Lg.St.cells(st)), True{}, Equal.cong(Cr.Cir.Cells, Bool, z => in.CacheZero0(z), Lg.St.cells(s1), Lg.St.cells(st), ec), hcz0)
      +hcok_1 = in.cok_set_reg(x, st, L, Mc.R.ij(), j_nxt, hcok)
      +hs0_1 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(s1), U32.add(16, Sd.Byte.to_u32(bv))), Hp.Fd(2n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(bv))), 0,
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, U32.add(16, Sd.Byte.to_u32(bv))), Lg.St.cells(s1), Lg.St.cells(st), ec), hs0)
      +ers1 = Equal.trans(Nat, R.Stat(s1), R.Stat(st), Nat.add(Nat.mul(24n, c0), Nat.mul(3n, k)), in.stat_set_reg(st, Mc.R.ij(), j_nxt), ers)
      +evs1 = Equal.trans(Nat, Hp.V.stat(L, Lg.St.cells(s1)), Hp.V.stat(L, Lg.St.cells(st)), Nat.add(Nat.mul(24n, c0), Nat.mul(3n, k)),
        Equal.cong(Cr.Cir.Cells, Nat, z => Hp.V.stat(L, z), Lg.St.cells(s1), Lg.St.cells(st), ec), evs)
      +eca1 = Equal.trans(Nat, in.cached(256n, Lg.St.cells(s1), 16), in.cached(256n, Lg.St.cells(st), 16), c0,
        Equal.cong(Cr.Cir.Cells, Nat, z => in.cached(256n, z, 16), Lg.St.cells(s1), Lg.St.cells(st), ec), eca)
      +enx1 = Equal.trans(Nat, U32.to_nat(Lg.St.next(s1)), U32.to_nat(Lg.St.next(st)), Nat.add(nx0, Nat.mul(3n, k)),
        Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(s1), Lg.St.next(st), en), enx)
      Lg.tot.of_wp(in.inner_body(), st, B, h => t => Q(t), Lg.No,
        Lg.wp.set(Mc.R.ij(), Mc.M.sub(Mc.M.g(Mc.R.ij()), Mc.M.c(1)), st, B,
          h => t => Lg.WP(Mc.M.do([
            Mc.M.make(Mc.R.t1(), Mc.M.c(1866), Mc.M.g(Mc.R.iu()), Mc.M.c(1), Mc.M.c(0)),
            Mc.M.make(Mc.R.t2(), Mc.M.c(1866),
              Mc.M.pick(Mc.M.and(Mc.M.shr(Mc.M.g(Mc.R.ib()), Mc.M.g(Mc.R.ij())), Mc.M.c(1)), Mc.M.c(12), Mc.M.c(13)),
              Mc.M.g(Mc.R.t1()), Mc.M.c(0)),
            Mc.M.make(Mc.R.iu(), Mc.M.c(1866), Mc.M.c(5), Mc.M.g(Mc.R.t2()), Mc.M.c(0))]), B, k2 => y => Q(y), j => y => h(j, y), t),
          j => y => Lg.No(j, y), j_nxt, hev, hr_st,
          in.bit_step_m1(x, i, first, s1, L, cl, tl, ii_v, bv, cu, j_nxt, c0, nx0, k, bit, rest31, wt,
            k2 => y => Q(y), j => y => Lg.No(j, y), hc0, hk7, hnx_lim, eshr,
            in.BitInv{hfr1, hii1, hib1, hil1, hiu1, hij1, ein1, hh1, hfvc1, scu1, hcz0_1, hcok_1, hs0_1, ers1, evs1, eca1, enx1},
            cont)))

def in.inner_while_step(+x: Hp.Cx, +i: List<&2, Word(8n)>, +first: U32, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +ii_v: U32, +bv: Word(8n), +cu: U32, +j_cur: U32, +j_nxt: U32, +c0: Nat, +nx0: Nat, +k: Nat, +bit: Bool, +rest31: Word(31n), +wt: Word(k),
  -Q: Cr.Cir.State -> Type,
  +hc0: N.Le(1n+c0, 256n), +hk7: N.Le(k, 7n),
  +hnx_lim: N.Le(Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i)))),
  +hj_nz: {U32.is_zero(Bool.to_u32(Bool.not(U32.is_zero(j_cur)))) == False{} : Bool},
  +ej: {U32.sub(j_cur, 1) == j_nxt : U32},
  +eshr: {Wa.Wasm.op(Wa.Wasm.Op.shr_u{}, Sd.Byte.to_u32(bv), j_nxt) == U32{WCon{bit, rest31}} : U32},
  inv: in.BitInv<x, i, st, L, cl, tl, ii_v, bv, cu, j_cur, c0, nx0, k, wt>,
  rest: @+st2: Cr.Cir.State -> @+L2: List<&2, U32> -> @+cu2: U32 ->
    in.BitInv<x, i, st2, L2, cl, tl, ii_v, bv, cu2, j_nxt, c0, nx0, 1n+k, WCon{bit, wt}> ->
    {U32.is_zero(cu2) == False{} : Bool} -> Lg.Tot(in.inner_while(), st2, R.Input.budget(first, i), Q, Lg.No)) ->
  Lg.Tot(in.inner_while(), st, R.Input.budget(first, i), Q, Lg.No):
  match inv:
    case in.BitInv{+hfr, +hii, +hib, +hil, +hiu, +hij, +ein, +hh, +hfvc, +scu, +hcz0, +hcok, +hs0, +ers, +evs, +eca, +enx}:
      Lg.tot.while.step(Mc.M.ne(Mc.M.g(Mc.R.ij()), Mc.M.c(0)), in.inner_body(), st, R.Input.budget(first, i), Q, Lg.No,
        Bool.to_u32(Bool.not(U32.is_zero(j_cur))), in.eval_ne0(st, Mc.R.ij(), j_cur, hij), hj_nz,
        in.bit_step(x, i, first, st, L, cl, tl, ii_v, bv, cu, j_cur, j_nxt, c0, nx0, k, bit, rest31, wt,
          t => Lg.Tot(in.inner_while(), t, R.Input.budget(first, i), Q, Lg.No),
          hc0, hk7, hnx_lim, ej, eshr,
          in.BitInv{hfr, hii, hib, hil, hiu, hij, ein, hh, hfvc, scu, hcz0, hcok, hs0, ers, evs, eca, enx}, rest))

def in.inner_loop_end(+x: Hp.Cx, +i: List<&2, Word(8n)>, +first: U32, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +ii_v: U32, +bv: Word(8n), +cu: U32, +c0: Nat, +nx0: Nat, -Q: Cr.Cir.State -> Type,
  inv: in.BitInv<x, i, st, L, cl, tl, ii_v, bv, cu, 0, c0, nx0, 8n, bv>,
  +hcu_nz: {U32.is_zero(cu) == False{} : Bool},
  cont: @+st2: Cr.Cir.State -> @+L2: List<&2, U32> -> @+cu2: U32 ->
    in.BitInv<x, i, st2, L2, cl, tl, ii_v, bv, cu2, 0, c0, nx0, 8n, bv> ->
    {U32.is_zero(cu2) == False{} : Bool} -> Q(st2)) ->
  Lg.Tot(in.inner_while(), st, R.Input.budget(first, i), Q, Lg.No):
  match inv:
    case in.BitInv{+hfr, +hii, +hib, +hil, +hiu, +hij, +ein, +hh, +hfvc, +scu, +hcz0, +hcok, +hs0, +ers, +evs, +eca, +enx}:
      Lg.tot.while.done(Mc.M.ne(Mc.M.g(Mc.R.ij()), Mc.M.c(0)), in.inner_body(), st, R.Input.budget(first, i), Q, Lg.No,
        0, in.eval_ne0(st, Mc.R.ij(), 0, hij), {==},
        cont(st, L, cu, in.BitInv{hfr, hii, hib, hil, hiu, hij, ein, hh, hfvc, scu, hcz0, hcok, hs0, ers, evs, eca, enx}, hcu_nz))

def in.inner_loop(+x: Hp.Cx, +i: List<&2, Word(8n)>, +first: U32, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +ii_v: U32, +bv: Word(8n), +cu: U32, +c0: Nat, +nx0: Nat, -Q: Cr.Cir.State -> Type,
  +hc0: N.Le(1n+c0, 256n),
  +hnx_lim: N.Le(Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i)))),
  inv: in.BitInv<x, i, st, L, cl, tl, ii_v, bv, cu, 8, c0, nx0, 0n, WNil{}>,
  cont: @+st2: Cr.Cir.State -> @+L2: List<&2, U32> -> @+cu2: U32 ->
    in.BitInv<x, i, st2, L2, cl, tl, ii_v, bv, cu2, 0, c0, nx0, 8n, bv> ->
    {U32.is_zero(cu2) == False{} : Bool} -> Q(st2)) ->
  Lg.Tot(in.inner_while(), st, R.Input.budget(first, i), Q, Lg.No):
  match bv:
    case WCon{+b0, w1}:
      match w1:
        case WCon{+b1, w2}:
          match w2:
            case WCon{+b2, w3}:
              match w3:
                case WCon{+b3, w4}:
                  match w4:
                    case WCon{+b4, w5}:
                      match w5:
                        case WCon{+b5, w6}:
                          match w6:
                            case WCon{+b6, w7}:
                              match w7:
                                case WCon{+b7, w8}:
                                  match w8:
                                    case WNil{}:
                                      +bv0 = {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
                                      in.inner_while_step(x, i, first, st, L, cl, tl, ii_v, bv0, cu, 8, 7, c0, nx0, 0n, b7, Word.zero(31n), WNil{}, Q,
                                        hc0, Unit{}, hnx_lim, {==}, {==}, {==}, inv,
                                        s1 => L1 => u1 => iv1 => _ =>
                                          in.inner_while_step(x, i, first, s1, L1, cl, tl, ii_v, bv0, u1, 7, 6, c0, nx0, 1n, b6, WCon{b7, Word.zero(30n)}, WCon{b7, WNil{}}, Q,
                                            hc0, Unit{}, hnx_lim, {==}, {==}, {==}, iv1,
                                            s2 => L2 => u2 => iv2 => _ =>
                                              in.inner_while_step(x, i, first, s2, L2, cl, tl, ii_v, bv0, u2, 6, 5, c0, nx0, 2n, b5, WCon{b6, WCon{b7, Word.zero(29n)}}, WCon{b6, WCon{b7, WNil{}}}, Q,
                                                hc0, Unit{}, hnx_lim, {==}, {==}, {==}, iv2,
                                                s3 => L3 => u3 => iv3 => _ =>
                                                  in.inner_while_step(x, i, first, s3, L3, cl, tl, ii_v, bv0, u3, 5, 4, c0, nx0, 3n, b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(28n)}}}, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}, Q,
                                                    hc0, Unit{}, hnx_lim, {==}, {==}, {==}, iv3,
                                                    s4 => L4 => u4 => iv4 => _ =>
                                                      in.inner_while_step(x, i, first, s4, L4, cl, tl, ii_v, bv0, u4, 4, 3, c0, nx0, 4n, b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(27n)}}}}, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}, Q,
                                                        hc0, Unit{}, hnx_lim, {==}, {==}, {==}, iv4,
                                                        s5 => L5 => u5 => iv5 => _ =>
                                                          in.inner_while_step(x, i, first, s5, L5, cl, tl, ii_v, bv0, u5, 3, 2, c0, nx0, 5n, b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(26n)}}}}}, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}, Q,
                                                            hc0, Unit{}, hnx_lim, {==}, {==}, {==}, iv5,
                                                            s6 => L6 => u6 => iv6 => _ =>
                                                              in.inner_while_step(x, i, first, s6, L6, cl, tl, ii_v, bv0, u6, 2, 1, c0, nx0, 6n, b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(25n)}}}}}}, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}, Q,
                                                                hc0, Unit{}, hnx_lim, {==}, {==}, {==}, iv6,
                                                                s7 => L7 => u7 => iv7 => _ =>
                                                                  in.inner_while_step(x, i, first, s7, L7, cl, tl, ii_v, bv0, u7, 1, 0, c0, nx0, 7n, b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, Word.zero(24n)}}}}}}}, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}, Q,
                                                                    hc0, Unit{}, hnx_lim, {==}, {==}, {==}, iv7,
                                                                    s8 => L8 => u8 => iv8 => hnz8 =>
                                                                      in.inner_loop_end(x, i, first, s8, L8, cl, tl, ii_v, bv0, u8, c0, nx0, Q, iv8, hnz8, cont)))))))))

# =============================================================================
# Section 10C: Cache Miss/Hit, Outer Byte Loop, Final Focus, and R.input.spec
# =============================================================================

def in.stat_store2(st: Cr.Cir.State, +s: U32, +v: U32) -> {R.Stat(Lg.St.store(st, 2n, s, v)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, cells, next, +first, _, _, _, _, _, _}:
      in.stat_go_store2(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, first, s, v)

def in.reg_some_eq(+st: Cr.Cir.State, +q: Nat, +v: U32, +hq: {Lg.Reg(st, q) == Some{v} : Maybe<&2, U32>}) ->
  {Lg.St.reg(st, q) == v : U32}:
  +hlt = Lg.reg.lt(st, q, v, hq)
  in.some_eq(U32, Lg.St.reg(st, q), v,
    Equal.trans(Maybe<&2, U32>, Some{Lg.St.reg(st, q)}, Lg.Reg(st, q), Some{v},
      Equal.sym(Maybe<&2, U32>, Lg.Reg(st, q), Some{Lg.St.reg(st, q)}, Lg.reg.some(st, q, hlt)), hq))

def in.eval_size_eq(st: Cr.Cir.State) ->
  {Cr.Cir.eval(Cr.Cir.Expr.size{}, st) == Some{Cr.Wasm.encode.len(Word(8n), Lg.St.input(st))} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def in.cache_miss_body() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.iu(), Mc.M.c(Mc.I.wnil())),
    Mc.M.set(Mc.R.ij(), Mc.M.c(8)),
    in.inner_while(),
    Mc.M.st(2n, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(Mc.R.ib())), Mc.M.g(Mc.R.iu()))])

def in.cache_when() -> Cr.Cir.Stmt:
  Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.iu()), Mc.M.c(0)), in.cache_miss_body())

def in.outer_body() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.ii(), Mc.M.sub(Mc.M.g(Mc.R.ii()), Mc.M.c(1))),
    Mc.M.set(Mc.R.ib(), Cr.Cir.Expr.byte{Mc.M.g(Mc.R.ii())}),
    Mc.M.set(Mc.R.iu(), Mc.M.f(2n, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(Mc.R.ib())))),
    in.cache_when(),
    Mc.M.make(Mc.R.t1(), Mc.M.c(Mc.M.h.data()), Mc.M.g(Mc.R.il()), Mc.M.c(Mc.I.lab(Mc.N.unit())), Mc.M.c(0)),
    Mc.M.make(Mc.R.t2(), Mc.M.c(Mc.M.h.data()), Mc.M.g(Mc.R.iu()), Mc.M.g(Mc.R.t1()), Mc.M.c(0)),
    Mc.M.make(Mc.R.il(), Mc.M.c(Mc.M.h.data()), Mc.M.c(Mc.I.lab(Mc.N.con())), Mc.M.g(Mc.R.t2()), Mc.M.c(0))])

def in.outer_while() -> Cr.Cir.Stmt:
  Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.ii()), Mc.M.c(0)), in.outer_body())

def in.cache_miss_store(+x: Hp.Cx, +i: List<&2, Word(8n)>, +first: U32, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +ii_v: U32, +bv: Word(8n), +cu: U32, +c0: Nat, +nx0: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  inv: in.BitInv<x, i, st, L, cl, tl, ii_v, bv, cu, 0, c0, nx0, 8n, bv>,
  +hcu_nz: {U32.is_zero(cu) == False{} : Bool},
  cont: @+st2: Cr.Cir.State -> @+L2: List<&2, U32> -> @+cu2: U32 ->
    {Lg.Reg(st2, Mc.R.free()) == Some{0} : Maybe<&2, U32>} ->
    {Lg.Reg(st2, Mc.R.ii()) == Some{ii_v} : Maybe<&2, U32>} ->
    {Lg.Reg(st2, Mc.R.il()) == Some{cl} : Maybe<&2, U32>} ->
    {Lg.Reg(st2, Mc.R.iu()) == Some{cu2} : Maybe<&2, U32>} ->
    {Lg.St.input(st2) == i : List<&2, Word(8n)>} ->
    {Hp.H(x, st2, L2, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool} ->
    {Hp.Fv(Lg.St.cells(st2), cl) == 0 : U32} ->
    in.StatCell<x, st2, L2, cu2, Pg.Program.word(8n, bv)> ->
    {in.CacheZero0(Lg.St.cells(st2)) == True{} : Bool} ->
    {in.CacheOK(x, st2, L2) == True{} : Bool} ->
    {R.Stat(st2) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st2), 16)) : Nat} ->
    {Hp.V.stat(L2, Lg.St.cells(st2)) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st2), 16)) : Nat} ->
    N.Le(U32.to_nat(Lg.St.next(st2)), Nat.add(nx0, 24n)) ->
    K(H, st2)) ->
  Lg.WP(Mc.M.st(2n, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(Mc.R.ib())), Mc.M.g(Mc.R.iu())),
    R.Input.budget(first, i), K, H, st):
  match inv:
    case in.BitInv{+hfr, +hii, +hib, +hil, +hiu, _, +ein, +hh, +hfvc, +scu, +hcz0, +hcok, +hs0, +ers, +evs, +eca, +enx}:
      +B = R.Input.budget(first, i)
      +hi = in.get_HInfo(x, st, L, cl, tl, hfr, hh)
      +h290 = in.hi_h290(x, st, L, hi)
      +himfi = in.hi_himfi(x, st, L, hi)
      +haow = in.hi_haow(x, st, L, hi)
      +eim = in.hi_eim(x, st, L, hi)
      +slot = U32.add(16, Sd.Byte.to_u32(bv))
      +m = Lg.St.cells(st)
      +s2 = Lg.St.store(st, 2n, slot, cu)
      +ec = Lg.cells.store(st, 2n, slot, cu)
      +hf0 = in.cz0_get(m, bv, hcz0)
      +hfr2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.free()), Lg.Reg(st, Mc.R.free()), Some{0}, Lg.reg.store(st, 2n, slot, cu, Mc.R.free()), hfr)
      +hii2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.ii()), Lg.Reg(st, Mc.R.ii()), Some{ii_v}, Lg.reg.store(st, 2n, slot, cu, Mc.R.ii()), hii)
      +hil2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.il()), Lg.Reg(st, Mc.R.il()), Some{cl}, Lg.reg.store(st, 2n, slot, cu, Mc.R.il()), hil)
      +hiu2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.iu()), Lg.Reg(st, Mc.R.iu()), Some{cu}, Lg.reg.store(st, 2n, slot, cu, Mc.R.iu()), hiu)
      +ein2 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(s2), Lg.St.input(st), i, in.store_input(st, 2n, slot, cu), ein)
      +hh2 = in.store_cache_H(x, st, L, cl, tl, bv, cu, hfr, hf0, hh)
      +m2 = Cr.Cir.Cells.set(m, slot, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, slot), cu))
      +hfvc2 = Equal.trans(U32, Hp.Fv(Lg.St.cells(s2), cl), Hp.Fv(m, cl), 0,
        Equal.trans(U32, Hp.Fv(Lg.St.cells(s2), cl), Hp.Fv(m2, cl), Hp.Fv(m, cl),
          Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fv(z, cl), Lg.St.cells(s2), m2, ec),
          Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, m2, cl), Hp.Fd(0n, m, cl), in.fd0_store2(m, slot, cu, cl))), hfvc)
      +scu2 = in.statcell_store2(x, st, L, cu, Pg.Program.word(8n, bv), slot, cu, haow, h290, himfi, in.cache_slot_hi(bv), hf0, scu)
      +hcz0_2 = in.cz0_store2(st, slot, cu, hcz0)
      +hcok_2 = in.cok_store2(x, st, L, bv, cu, haow, h290, himfi, hf0, scu, hcok)
      +hz0 = Equal.cong(U32, Bool, z => U32.is_zero(z), Hp.Fd(2n, m, slot), 0, hs0)
      +eca2 = Equal.trans(Nat, in.cached(256n, Lg.St.cells(s2), 16), 1n+in.cached(256n, m, 16), 1n+c0,
        Equal.trans(Nat, in.cached(256n, Lg.St.cells(s2), 16), in.cached(256n, m2, 16), 1n+in.cached(256n, m, 16),
          Equal.cong(Cr.Cir.Cells, Nat, z => in.cached(256n, z, 16), Lg.St.cells(s2), m2, ec),
          in.cached_set(256n, m, 16, slot, cu, 272, Unit{}, in.cache_slot_lo(bv), in.cache_slot_hi(bv), hz0, hcu_nz)),
        Equal.cong(Nat, Nat, z => 1n+z, in.cached(256n, m, 16), c0, eca))
      +e24 = Equal.trans(Nat, Nat.add(Nat.mul(24n, c0), 24n), Nat.mul(24n, 1n+c0), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)),
        in.stat_24_done(c0), Equal.cong(Nat, Nat, z => Nat.mul(24n, z), 1n+c0, in.cached(256n, Lg.St.cells(s2), 16),
          Equal.sym(Nat, in.cached(256n, Lg.St.cells(s2), 16), 1n+c0, eca2)))
      +ers2 = Equal.trans(Nat, R.Stat(s2), R.Stat(st), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)),
        in.stat_store2(st, slot, cu), Equal.trans(Nat, R.Stat(st), Nat.add(Nat.mul(24n, c0), 24n), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)), ers, e24))
      +evs2 = Equal.trans(Nat, Hp.V.stat(L, Lg.St.cells(s2)), Hp.V.stat(L, m), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)),
        Equal.trans(Nat, Hp.V.stat(L, Lg.St.cells(s2)), Hp.V.stat(L, m2), Hp.V.stat(L, m),
          Equal.cong(Cr.Cir.Cells, Nat, z => Hp.V.stat(L, z), Lg.St.cells(s2), m2, ec), in.vstat_store2(L, m, slot, cu)),
        Equal.trans(Nat, Hp.V.stat(L, m), Nat.add(Nat.mul(24n, c0), 24n), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)), evs, e24))
      +enx2 = Equal.trans(Nat, U32.to_nat(Lg.St.next(s2)), U32.to_nat(Lg.St.next(st)), Nat.add(nx0, 24n),
        Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(s2), Lg.St.next(st), Lg.next.store(st, 2n, slot, cu)), enx)
      +hnx2 = N.le_rw_l(Nat.add(nx0, 24n), U32.to_nat(Lg.St.next(s2)), Nat.add(nx0, 24n),
        Equal.sym(Nat, U32.to_nat(Lg.St.next(s2)), Nat.add(nx0, 24n), enx2), N.le_refl(Nat.add(nx0, 24n)))
      Lg.wp.store(2n, Mc.M.add(Mc.M.c(16), Mc.M.g(Mc.R.ib())), Mc.M.g(Mc.R.iu()), st, B, K, H,
        slot, cu, in.eval_add16(st, Mc.R.ib(), Sd.Byte.to_u32(bv), hib), hiu, in.cache_is_cell(x, st, bv, h290, eim),
        cont(s2, L, cu, hfr2, hii2, hil2, hiu2, ein2, hh2, hfvc2, scu2, hcz0_2, hcok_2, ers2, evs2, hnx2))

def in.cache_miss(+x: Hp.Cx, +i: List<&2, Word(8n)>, +first: U32, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +ii_v: U32, +bv: Word(8n),
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hii: {Lg.Reg(st, Mc.R.ii()) == Some{ii_v} : Maybe<&2, U32>},
  +hib: {Lg.Reg(st, Mc.R.ib()) == Some{Sd.Byte.to_u32(bv)} : Maybe<&2, U32>},
  +hil: {Lg.Reg(st, Mc.R.il()) == Some{cl} : Maybe<&2, U32>},
  +ein: {Lg.St.input(st) == i : List<&2, Word(8n)>},
  +hh:  {Hp.H(x, st, L, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool},
  +hfvc: {Hp.Fv(Lg.St.cells(st), cl) == 0 : U32},
  +hcz0: {in.CacheZero0(Lg.St.cells(st)) == True{} : Bool},
  +hcok: {in.CacheOK(x, st, L) == True{} : Bool},
  +hs0: {Hp.Fd(2n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(bv))) == 0 : U32},
  +ers: {R.Stat(st) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)) : Nat},
  +evs: {Hp.V.stat(L, Lg.St.cells(st)) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)) : Nat},
  +hnx_lim: N.Le(Nat.add(U32.to_nat(Lg.St.next(st)), 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i)))),
  cont: @+st2: Cr.Cir.State -> @+L2: List<&2, U32> -> @+cu2: U32 ->
    {Lg.Reg(st2, Mc.R.free()) == Some{0} : Maybe<&2, U32>} ->
    {Lg.Reg(st2, Mc.R.ii()) == Some{ii_v} : Maybe<&2, U32>} ->
    {Lg.Reg(st2, Mc.R.il()) == Some{cl} : Maybe<&2, U32>} ->
    {Lg.Reg(st2, Mc.R.iu()) == Some{cu2} : Maybe<&2, U32>} ->
    {Lg.St.input(st2) == i : List<&2, Word(8n)>} ->
    {Hp.H(x, st2, L2, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool} ->
    {Hp.Fv(Lg.St.cells(st2), cl) == 0 : U32} ->
    in.StatCell<x, st2, L2, cu2, Pg.Program.word(8n, bv)> ->
    {in.CacheZero0(Lg.St.cells(st2)) == True{} : Bool} ->
    {in.CacheOK(x, st2, L2) == True{} : Bool} ->
    {R.Stat(st2) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st2), 16)) : Nat} ->
    {Hp.V.stat(L2, Lg.St.cells(st2)) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st2), 16)) : Nat} ->
    N.Le(U32.to_nat(Lg.St.next(st2)), Nat.add(U32.to_nat(Lg.St.next(st)), 24n)) ->
    K(H, st2)) ->
  Lg.WP(in.cache_miss_body(), R.Input.budget(first, i), K, H, st):
  +B = R.Input.budget(first, i)
  +hi = in.get_HInfo(x, st, L, cl, tl, hfr, hh)
  +hnreg = in.hi_hnreg(x, st, L, hi)
  +c0 = in.cached(256n, Lg.St.cells(st), 16)
  +nx0 = U32.to_nat(Lg.St.next(st))
  +slot = U32.add(16, Sd.Byte.to_u32(bv))
  +hz0 = Equal.cong(U32, Bool, z => U32.is_zero(z), Hp.Fd(2n, Lg.St.cells(st), slot), 0, hs0)
  +hc0 = in.cached_zero_lt(256n, Lg.St.cells(st), 16, slot, 272, Unit{}, in.cache_slot_lo(bv), in.cache_slot_hi(bv), hz0)
  +hru = Equal.trans(Bool, Nat.is_lt(Mc.R.iu(), Lg.St.nregs(st)), True{}, True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.iu(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnreg), {==})
  +s1 = Lg.St.set(st, Mc.R.iu(), 14)
  +ec1 = Lg.cells.set(st, Mc.R.iu(), 14)
  +en1 = Lg.next.set(st, Mc.R.iu(), 14)
  +hfr1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.free()), Lg.Reg(st, Mc.R.free()), Some{0}, in.set_reg_ne(st, Mc.R.iu(), 14, Mc.R.free(), hru, {==}), hfr)
  +hii1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.ii()), Lg.Reg(st, Mc.R.ii()), Some{ii_v}, in.set_reg_ne(st, Mc.R.iu(), 14, Mc.R.ii(), hru, {==}), hii)
  +hib1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.ib()), Lg.Reg(st, Mc.R.ib()), Some{Sd.Byte.to_u32(bv)}, in.set_reg_ne(st, Mc.R.iu(), 14, Mc.R.ib(), hru, {==}), hib)
  +hil1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.il()), Lg.Reg(st, Mc.R.il()), Some{cl}, in.set_reg_ne(st, Mc.R.iu(), 14, Mc.R.il(), hru, {==}), hil)
  +hiu1 = in.set_reg_eq(st, Mc.R.iu(), 14, hru)
  +hh1 = Hp.h.set(x, st, L, [Hp.Rt{cl, 0n, tl}], [], [], Mc.R.iu(), 14, hh, {==})
  +sc14 = in.statcell_set_reg(x, st, L, 14, Pg.Program.word(0n, WNil{}), Mc.R.iu(), 14, in.stat_c14(x, st, L, hi))
  +hcok1 = in.cok_set_reg(x, st, L, Mc.R.iu(), 14, hcok)
  +hnreg1 = in.hi_hnreg(x, s1, L, in.get_HInfo(x, s1, L, cl, tl, hfr1, hh1))
  +hrj = Equal.trans(Bool, Nat.is_lt(Mc.R.ij(), Lg.St.nregs(s1)), True{}, True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.ij(), z), Lg.St.nregs(s1), Mc.Mach.regs(), hnreg1), {==})
  +s2 = Lg.St.set(s1, Mc.R.ij(), 8)
  +ec2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(s1), Lg.St.cells(st), Lg.cells.set(s1, Mc.R.ij(), 8), ec1)
  +en2 = Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), Lg.St.next(st), Lg.next.set(s1, Mc.R.ij(), 8), en1)
  +hfr2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.free()), Lg.Reg(s1, Mc.R.free()), Some{0}, in.set_reg_ne(s1, Mc.R.ij(), 8, Mc.R.free(), hrj, {==}), hfr1)
  +hii2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.ii()), Lg.Reg(s1, Mc.R.ii()), Some{ii_v}, in.set_reg_ne(s1, Mc.R.ij(), 8, Mc.R.ii(), hrj, {==}), hii1)
  +hib2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.ib()), Lg.Reg(s1, Mc.R.ib()), Some{Sd.Byte.to_u32(bv)}, in.set_reg_ne(s1, Mc.R.ij(), 8, Mc.R.ib(), hrj, {==}), hib1)
  +hil2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.il()), Lg.Reg(s1, Mc.R.il()), Some{cl}, in.set_reg_ne(s1, Mc.R.ij(), 8, Mc.R.il(), hrj, {==}), hil1)
  +hiu2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.iu()), Lg.Reg(s1, Mc.R.iu()), Some{14}, in.set_reg_ne(s1, Mc.R.ij(), 8, Mc.R.iu(), hrj, {==}), hiu1)
  +hij2 = in.set_reg_eq(s1, Mc.R.ij(), 8, hrj)
  +ein2 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(s2), Lg.St.input(s1), i, in.set_input(s1, Mc.R.ij(), 8),
    Equal.trans(List<&2, Word(8n)>, Lg.St.input(s1), Lg.St.input(st), i, in.set_input(st, Mc.R.iu(), 14), ein))
  +hh2 = Hp.h.set(x, s1, L, [Hp.Rt{cl, 0n, tl}], [], [], Mc.R.ij(), 8, hh1, {==})
  +hfvc2 = Equal.trans(U32, Hp.Fv(Lg.St.cells(s2), cl), Hp.Fv(Lg.St.cells(st), cl), 0, Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fv(z, cl), Lg.St.cells(s2), Lg.St.cells(st), ec2), hfvc)
  +sc14_2 = in.statcell_set_reg(x, s1, L, 14, Pg.Program.word(0n, WNil{}), Mc.R.ij(), 8, sc14)
  +hcz0_2 = Equal.trans(Bool, in.CacheZero0(Lg.St.cells(s2)), in.CacheZero0(Lg.St.cells(st)), True{}, Equal.cong(Cr.Cir.Cells, Bool, z => in.CacheZero0(z), Lg.St.cells(s2), Lg.St.cells(st), ec2), hcz0)
  +hcok2 = in.cok_set_reg(x, s1, L, Mc.R.ij(), 8, hcok1)
  +hs0_2 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(s2), slot), Hp.Fd(2n, Lg.St.cells(st), slot), 0, Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, slot), Lg.St.cells(s2), Lg.St.cells(st), ec2), hs0)
  +ers2 = Equal.trans(Nat, R.Stat(s2), Nat.mul(24n, c0), Nat.add(Nat.mul(24n, c0), 0n),
    Equal.trans(Nat, R.Stat(s2), R.Stat(s1), Nat.mul(24n, c0), in.stat_set_reg(s1, Mc.R.ij(), 8),
      Equal.trans(Nat, R.Stat(s1), R.Stat(st), Nat.mul(24n, c0), in.stat_set_reg(st, Mc.R.iu(), 14), ers)),
    Equal.sym(Nat, Nat.add(Nat.mul(24n, c0), 0n), Nat.mul(24n, c0), N.add_zero(Nat.mul(24n, c0))))
  +evs2 = Equal.trans(Nat, Hp.V.stat(L, Lg.St.cells(s2)), Nat.mul(24n, c0), Nat.add(Nat.mul(24n, c0), 0n),
    Equal.trans(Nat, Hp.V.stat(L, Lg.St.cells(s2)), Hp.V.stat(L, Lg.St.cells(st)), Nat.mul(24n, c0),
      Equal.cong(Cr.Cir.Cells, Nat, z => Hp.V.stat(L, z), Lg.St.cells(s2), Lg.St.cells(st), ec2), evs),
    Equal.sym(Nat, Nat.add(Nat.mul(24n, c0), 0n), Nat.mul(24n, c0), N.add_zero(Nat.mul(24n, c0))))
  +eca2 = Equal.cong(Cr.Cir.Cells, Nat, z => in.cached(256n, z, 16), Lg.St.cells(s2), Lg.St.cells(st), ec2)
  +enx2 = Equal.trans(Nat, U32.to_nat(Lg.St.next(s2)), nx0, Nat.add(nx0, 0n),
    Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(s2), Lg.St.next(st), en2),
    Equal.sym(Nat, Nat.add(nx0, 0n), nx0, N.add_zero(nx0)))
  Lg.wp.set(Mc.R.iu(), Mc.M.c(14), st, B,
    h => t => Lg.WP(Mc.M.do([Mc.M.set(Mc.R.ij(), Mc.M.c(8)), in.inner_while(), Mc.M.st(2n, Mc.M.add(Mc.M.c(16), Mc.M.g(Mc.R.ib())), Mc.M.g(Mc.R.iu()))]), B, k2 => y => K(k2, y), j => y => h(j, y), t),
    j => y => H(j, y), 14, {==}, hru,
    Lg.wp.set(Mc.R.ij(), Mc.M.c(8), s1, B,
      h => t => Lg.WP(Mc.M.do([in.inner_while(), Mc.M.st(2n, Mc.M.add(Mc.M.c(16), Mc.M.g(Mc.R.ib())), Mc.M.g(Mc.R.iu()))]), B, k2 => y => K(k2, y), j => y => h(j, y), t),
      j => y => H(j, y), 8, {==}, hrj,
      Lg.wp.of_tot(in.inner_while(), s2, B,
        h => t => Lg.WP(Mc.M.do([Mc.M.st(2n, Mc.M.add(Mc.M.c(16), Mc.M.g(Mc.R.ib())), Mc.M.g(Mc.R.iu()))]), B, k2 => y => K(k2, y), j => y => h(j, y), t),
        j => y => H(j, y),
        Lg.tot.wk(in.inner_while(), s2, B, B,
          t => Lg.WP(Mc.M.st(2n, Mc.M.add(Mc.M.c(16), Mc.M.g(Mc.R.ib())), Mc.M.g(Mc.R.iu())), B, k2 => y => K(k2, y), j => y => H(j, y), t),
          t => Lg.WP(Mc.M.st(2n, Mc.M.add(Mc.M.c(16), Mc.M.g(Mc.R.ib())), Mc.M.g(Mc.R.iu())), B, k2 => y => K(k2, y), j => y => H(j, y), t),
          Lg.No, j => y => H(j, y),
          in.nat_le_is_le(B, B, N.le_refl(B)), t => q => q, k => y => e => Empty.absurd(H(k, y), e),
          in.inner_loop(x, i, first, s2, L, cl, tl, ii_v, bv, 14, c0, nx0,
            t => Lg.WP(Mc.M.st(2n, Mc.M.add(Mc.M.c(16), Mc.M.g(Mc.R.ib())), Mc.M.g(Mc.R.iu())), B, k2 => y => K(k2, y), j => y => H(j, y), t),
            hc0, hnx_lim,
            in.BitInv{hfr2, hii2, hib2, hil2, hiu2, hij2, ein2, hh2, hfvc2, sc14_2, hcz0_2, hcok2, hs0_2, ers2, evs2, eca2, enx2},
            s3 => L3 => cu3 => iv3 => hnz3 =>
              in.cache_miss_store(x, i, first, s3, L3, cl, tl, ii_v, bv, cu3, c0, nx0, k2 => y => K(k2, y), j => y => H(j, y), iv3, hnz3, cont))))))

def in.get_byte_cell.case(b: Bool, +x: Hp.Cx, +i: List<&2, Word(8n)>, +first: U32, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +ii_v: U32, +bv: Word(8n), +cu0: U32,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +eb:  {U32.is_zero(cu0) == b : Bool},
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hii: {Lg.Reg(st, Mc.R.ii()) == Some{ii_v} : Maybe<&2, U32>},
  +hib: {Lg.Reg(st, Mc.R.ib()) == Some{Sd.Byte.to_u32(bv)} : Maybe<&2, U32>},
  +hil: {Lg.Reg(st, Mc.R.il()) == Some{cl} : Maybe<&2, U32>},
  +hiu: {Lg.Reg(st, Mc.R.iu()) == Some{cu0} : Maybe<&2, U32>},
  +ecu0: {cu0 == Hp.Fd(2n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(bv))) : U32},
  +ein: {Lg.St.input(st) == i : List<&2, Word(8n)>},
  +hh:  {Hp.H(x, st, L, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool},
  +hfvc: {Hp.Fv(Lg.St.cells(st), cl) == 0 : U32},
  +hcz0: {in.CacheZero0(Lg.St.cells(st)) == True{} : Bool},
  +hcok: {in.CacheOK(x, st, L) == True{} : Bool},
  +ers: {R.Stat(st) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)) : Nat},
  +evs: {Hp.V.stat(L, Lg.St.cells(st)) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)) : Nat},
  +hnx_lim: N.Le(Nat.add(U32.to_nat(Lg.St.next(st)), 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i)))),
  cont: @+st2: Cr.Cir.State -> @+L2: List<&2, U32> -> @+cu2: U32 ->
    {Lg.Reg(st2, Mc.R.free()) == Some{0} : Maybe<&2, U32>} ->
    {Lg.Reg(st2, Mc.R.ii()) == Some{ii_v} : Maybe<&2, U32>} ->
    {Lg.Reg(st2, Mc.R.il()) == Some{cl} : Maybe<&2, U32>} ->
    {Lg.Reg(st2, Mc.R.iu()) == Some{cu2} : Maybe<&2, U32>} ->
    {Lg.St.input(st2) == i : List<&2, Word(8n)>} ->
    {Hp.H(x, st2, L2, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool} ->
    {Hp.Fv(Lg.St.cells(st2), cl) == 0 : U32} ->
    in.StatCell<x, st2, L2, cu2, Pg.Program.word(8n, bv)> ->
    {in.CacheZero0(Lg.St.cells(st2)) == True{} : Bool} ->
    {in.CacheOK(x, st2, L2) == True{} : Bool} ->
    {R.Stat(st2) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st2), 16)) : Nat} ->
    {Hp.V.stat(L2, Lg.St.cells(st2)) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st2), 16)) : Nat} ->
    N.Le(U32.to_nat(Lg.St.next(st2)), Nat.add(U32.to_nat(Lg.St.next(st)), 24n)) ->
    K(H, st2)) ->
  Lg.Tot(Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(U32.is_zero(cu0))), Cr.Cir.Stmt.nop{}, in.cache_miss_body()), st, R.Input.budget(first, i), t => K(H, t), H):
  match b:
    case True{}:
      +B = R.Input.budget(first, i)
      +slot = U32.add(16, Sd.Byte.to_u32(bv))
      +hs0 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(st), slot), cu0, 0,
        Equal.sym(U32, cu0, Hp.Fd(2n, Lg.St.cells(st), slot), ecu0), in.u32_zero_ok(cu0, eb))
      %Equal.sym(Bool, U32.is_zero(cu0), True{}, eb) :
        Lg.Tot(Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(_)), Cr.Cir.Stmt.nop{}, in.cache_miss_body()), st, B, t => K(H, t), H)
      Lg.tot.of_wp(in.cache_miss_body(), st, B, K, H,
        in.cache_miss(x, i, first, st, L, cl, tl, ii_v, bv, K, H, hfr, hii, hib, hil, ein, hh, hfvc, hcz0, hcok, hs0, ers, evs, hnx_lim, cont))
    case False{}:
      +B = R.Input.budget(first, i)
      +slot = U32.add(16, Sd.Byte.to_u32(bv))
      +hnz = Equal.trans(Bool, U32.is_zero(Hp.Fd(2n, Lg.St.cells(st), slot)), U32.is_zero(cu0), False{},
        Equal.cong(U32, Bool, z => U32.is_zero(z), Hp.Fd(2n, Lg.St.cells(st), slot), cu0, Equal.sym(U32, cu0, Hp.Fd(2n, Lg.St.cells(st), slot), ecu0)), eb)
      +scu0 = in.cok_get(x, st, L, bv, hcok, hnz)
      +scu = {(%Equal.sym(U32, cu0, Hp.Fd(2n, Lg.St.cells(st), slot), ecu0) : in.StatCell<x, st, L, _, Pg.Program.word(8n, bv)>; scu0) : in.StatCell<x, st, L, cu0, Pg.Program.word(8n, bv)>}
      %Equal.sym(Bool, U32.is_zero(cu0), False{}, eb) :
        Lg.Tot(Bool.pick(Cr.Cir.Stmt, U32.is_zero(Bool.to_u32(_)), Cr.Cir.Stmt.nop{}, in.cache_miss_body()), st, B, t => K(H, t), H)
      Lg.tot.of_wp(Cr.Cir.Stmt.nop{}, st, B, K, H,
        cont(st, L, cu0, hfr, hii, hil, hiu, ein, hh, hfvc, scu, hcz0, hcok, ers, evs, N.le_add_r(U32.to_nat(Lg.St.next(st)), 24n)))

def in.get_byte_cell(+x: Hp.Cx, +i: List<&2, Word(8n)>, +first: U32, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +ii_v: U32, +bv: Word(8n), +cu0: U32,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hii: {Lg.Reg(st, Mc.R.ii()) == Some{ii_v} : Maybe<&2, U32>},
  +hib: {Lg.Reg(st, Mc.R.ib()) == Some{Sd.Byte.to_u32(bv)} : Maybe<&2, U32>},
  +hil: {Lg.Reg(st, Mc.R.il()) == Some{cl} : Maybe<&2, U32>},
  +hiu: {Lg.Reg(st, Mc.R.iu()) == Some{cu0} : Maybe<&2, U32>},
  +ecu0: {cu0 == Hp.Fd(2n, Lg.St.cells(st), U32.add(16, Sd.Byte.to_u32(bv))) : U32},
  +ein: {Lg.St.input(st) == i : List<&2, Word(8n)>},
  +hh:  {Hp.H(x, st, L, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool},
  +hfvc: {Hp.Fv(Lg.St.cells(st), cl) == 0 : U32},
  +hcz0: {in.CacheZero0(Lg.St.cells(st)) == True{} : Bool},
  +hcok: {in.CacheOK(x, st, L) == True{} : Bool},
  +ers: {R.Stat(st) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)) : Nat},
  +evs: {Hp.V.stat(L, Lg.St.cells(st)) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)) : Nat},
  +hnx_lim: N.Le(Nat.add(U32.to_nat(Lg.St.next(st)), 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i)))),
  cont: @+st2: Cr.Cir.State -> @+L2: List<&2, U32> -> @+cu2: U32 ->
    {Lg.Reg(st2, Mc.R.free()) == Some{0} : Maybe<&2, U32>} ->
    {Lg.Reg(st2, Mc.R.ii()) == Some{ii_v} : Maybe<&2, U32>} ->
    {Lg.Reg(st2, Mc.R.il()) == Some{cl} : Maybe<&2, U32>} ->
    {Lg.Reg(st2, Mc.R.iu()) == Some{cu2} : Maybe<&2, U32>} ->
    {Lg.St.input(st2) == i : List<&2, Word(8n)>} ->
    {Hp.H(x, st2, L2, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool} ->
    {Hp.Fv(Lg.St.cells(st2), cl) == 0 : U32} ->
    in.StatCell<x, st2, L2, cu2, Pg.Program.word(8n, bv)> ->
    {in.CacheZero0(Lg.St.cells(st2)) == True{} : Bool} ->
    {in.CacheOK(x, st2, L2) == True{} : Bool} ->
    {R.Stat(st2) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st2), 16)) : Nat} ->
    {Hp.V.stat(L2, Lg.St.cells(st2)) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st2), 16)) : Nat} ->
    N.Le(U32.to_nat(Lg.St.next(st2)), Nat.add(U32.to_nat(Lg.St.next(st)), 24n)) ->
    K(H, st2)) ->
  Lg.WP(in.cache_when(), R.Input.budget(first, i), K, H, st):
  +B = R.Input.budget(first, i)
  Lg.wp.of_tot(in.cache_when(), st, B, K, H,
    Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.iu()), Mc.M.c(0)), in.cache_miss_body(), Cr.Cir.Stmt.nop{}, st, B, t => K(H, t), H,
      Bool.to_u32(U32.is_zero(cu0)), in.eval_eq0(st, Mc.R.iu(), cu0, hiu),
      in.get_byte_cell.case(U32.is_zero(cu0), x, i, first, st, L, cl, tl, ii_v, bv, cu0, K, H, {==},
        hfr, hii, hib, hil, hiu, ecu0, ein, hh, hfvc, hcz0, hcok, ers, evs, hnx_lim, cont)))

# Generic counted-tup WP wrapper
def in.wp_bump_counted_tup(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +tl: Bk.Term,
  +r: Nat, +rl: Bool, +ae: Cr.Cir.Expr, +be: Cr.Cir.Expr, +cstat: U32, +tstat: Bk.Term, +B: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hr:  {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool},
  +hrf: {Nat.is_eq(r, Mc.R.free()) == False{} : Bool},
  +hrs: {Nat.is_eq(r, Mc.R.sp()) == False{} : Bool},
  +hb:  {Nat.is_le(Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n)), B) == True{} : Bool},
  +hfvcl: {Hp.Fv(Lg.St.cells(st), cl) == 0 : U32},
  +hdl: {El.Term.is_data(tl) == True{} : Bool}, +hds: {El.Term.is_data(tstat) == True{} : Bool},
  +hvl: {El.Eval.vals(Hp.Cx.ds(x), tl, False{}) == True{} : Bool}, +hvs: {El.Eval.vals(Hp.Cx.ds(x), tstat, False{}) == True{} : Bool},
  +hh:  {Hp.H(x, st, L, [Hp.Rt{cl, 0n, tl}], [], []) == True{} : Bool},
  +hcz0: {in.CacheZero0(Lg.St.cells(st)) == True{} : Bool},
  +hcok: {in.CacheOK(x, st, L) == True{} : Bool},
  +sc: in.StatCell<x, st, L, cstat, tstat>,
  ea: @+s: Cr.Cir.State -> {Lg.St.regs(s) == List.set(&2, U32, Lg.St.regs(st), r, Lg.St.next(st)) : List<&2, U32>} ->
    {Cr.Cir.eval(ae, s) == Some{Bool.pick(U32, rl, cl, cstat)} : Maybe<&2, U32>},
  eb: @+s: Cr.Cir.State -> {Lg.St.regs(s) == List.set(&2, U32, Lg.St.regs(st), r, Lg.St.next(st)) : List<&2, U32>} ->
    {Cr.Cir.eval(be, s) == Some{Bool.pick(U32, rl, cstat, cl)} : Maybe<&2, U32>},
  cont: @+pg: U32 -> @+hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool} ->
    @+res: in.BumpCountedRes<x, st, L, r, pg, 842, Bool.pick(U32, rl, cl, cstat), Bool.pick(U32, rl, cstat, cl),
      Bk.Term.Tup{Bk.Quan.Q1{}, Bool.pick(Bk.Term, rl, tl, tstat), Bool.pick(Bk.Term, rl, tstat, tl)}> ->
    {in.CacheZero0(Lg.St.cells(R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st),
      Cr.Cir.Cell{842, 1, Bool.pick(U32, rl, cl, cstat), Bool.pick(U32, rl, cstat, cl), 0}))) == True{} : Bool} ->
    {in.CacheOK(x, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st),
      Cr.Cir.Cell{842, 1, Bool.pick(U32, rl, cl, cstat), Bool.pick(U32, rl, cstat, cl), 0}), Con{Lg.St.next(st), L}) == True{} : Bool} ->
    K(H, R.Alloc.put(Lg.St.alloc(st, r, pg), Lg.St.next(st),
      Cr.Cir.Cell{842, 1, Bool.pick(U32, rl, cl, cstat), Bool.pick(U32, rl, cstat, cl), 0}))) ->
  Lg.WP(Mc.M.make(r, Mc.M.c(Mc.M.h.data()), ae, be, Mc.M.c(0)), B, K, H, st):
  +hi = in.get_HInfo(x, st, L, cl, tl, hfr, hh)
  +h290 = in.hi_h290(x, st, L, hi)
  +himfi = in.hi_himfi(x, st, L, hi)
  +hfinx = in.hi_hfinx(x, st, L, hi)
  +hfnst = in.hi_hfnst(x, st, L, hi)
  +hnreg = in.hi_hnreg(x, st, L, hi)
  +houtn = in.hi_houtn(x, st, L, hi)
  +haow = in.hi_haow(x, st, L, hi)
  +hr_st = Equal.trans(Bool, Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(r, Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), Lg.St.nregs(st), Mc.Mach.regs(), hnreg), hr)
  +av = Bool.pick(U32, rl, cl, cstat)
  +bv = Bool.pick(U32, rl, cstat, cl)
  in.wp_make_bump(r, Mc.M.c(842), ae, be, Mc.M.c(0), 842, av, bv, 0, st, B, K, H,
    hr_st, hfr, houtn, hfnst, hb,
    s => er => {==}, ea, eb, s => er => {==},
    pg => hlt =>
      +v = {Cr.Cir.Cell{842, 1, av, bv, 0} : Cr.Cir.Cell}
      +res = in.bump_counted_tup(x, st, L, cl, tl, r, pg, rl, cstat, tstat, hfr, hr, hrf, hrs, hlt, hfvcl, hdl, hds, hvl, hvs, hh, sc)
      +hcz0_2 = in.cz0_bump(x, st, r, pg, v, h290, himfi, hfinx, hcz0)
      +hcok_2 = in.cok_bump(x, st, L, r, pg, v, haow, h290, himfi, hfinx, hlt, hcok)
      cont(pg, hlt, res, hcz0_2, hcok_2))

# Outer loop invariant & arithmetic helpers
type in.OutInv<-x: Hp.Cx, -i: List<&2, Word(8n)>, -first: U32, -n: Nat, -st: Cr.Cir.State, -L: List<&2, U32>, -cl: U32> is Data:
  in.OutInv{
    hfr:  {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
    hii:  {Lg.Reg(st, Mc.R.ii()) == Some{U32.from_nat(n)} : Maybe<&2, U32>},
    hil:  {Lg.Reg(st, Mc.R.il()) == Some{cl} : Maybe<&2, U32>},
    ein:  {Lg.St.input(st) == i : List<&2, Word(8n)>},
    hh:   {Hp.H(x, st, L, [Hp.Rt{cl, 0n, Pg.Program.bytes(in.drop(n, i))}], [], []) == True{} : Bool},
    hfvc: {Hp.Fv(Lg.St.cells(st), cl) == 0 : U32},
    hcz0: {in.CacheZero0(Lg.St.cells(st)) == True{} : Bool},
    hcok: {in.CacheOK(x, st, L) == True{} : Bool},
    ers:  {R.Stat(st) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)) : Nat},
    evs:  {Hp.V.stat(L, Lg.St.cells(st)) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)) : Nat},
    hnx:  N.Le(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(first), Nat.mul(27n, Nat.sub(List.length(&2, Word(8n), i), n))))
  }

def in.outer_nx_step(+nx0: Nat, +first: U32, +len_i: Nat, +p: Nat,
  +hp: N.Le(1n+p, len_i),
  +h0: N.Le(nx0, Nat.add(U32.to_nat(first), Nat.mul(27n, Nat.sub(len_i, 1n+p))))) ->
  N.Le(Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, Nat.sub(len_i, p)))):
  +h1 = N.add_mono(nx0, Nat.add(U32.to_nat(first), Nat.mul(27n, Nat.sub(len_i, 1n+p))), 27n, 27n, h0, N.le_refl(27n))
  +em = Equal.trans(Nat, Nat.add(Nat.mul(27n, Nat.sub(len_i, 1n+p)), 27n), Nat.mul(27n, 1n+Nat.sub(len_i, 1n+p)), Nat.mul(27n, Nat.sub(len_i, p)),
    Equal.trans(Nat, Nat.add(Nat.mul(27n, Nat.sub(len_i, 1n+p)), 27n), Nat.add(27n, Nat.mul(27n, Nat.sub(len_i, 1n+p))), Nat.mul(27n, 1n+Nat.sub(len_i, 1n+p)),
      in.nat_add_comm(Nat.mul(27n, Nat.sub(len_i, 1n+p)), 27n),
      Equal.sym(Nat, Nat.mul(27n, 1n+Nat.sub(len_i, 1n+p)), Nat.add(27n, Nat.mul(27n, Nat.sub(len_i, 1n+p))), in.nat_mul_add_r(27n, 1n, Nat.sub(len_i, 1n+p)))),
    Equal.cong(Nat, Nat, z => Nat.mul(27n, z), 1n+Nat.sub(len_i, 1n+p), Nat.sub(len_i, p), Equal.sym(Nat, Nat.sub(len_i, p), 1n+Nat.sub(len_i, 1n+p), in.nat_sub_succ_eq(len_i, p, hp))))
  +er = Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(first), Nat.mul(27n, Nat.sub(len_i, 1n+p))), 27n),
    Nat.add(U32.to_nat(first), Nat.add(Nat.mul(27n, Nat.sub(len_i, 1n+p)), 27n)),
    Nat.add(U32.to_nat(first), Nat.mul(27n, Nat.sub(len_i, p))),
    in.nat_add_assoc(U32.to_nat(first), Nat.mul(27n, Nat.sub(len_i, 1n+p)), 27n),
    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(first), z), Nat.add(Nat.mul(27n, Nat.sub(len_i, 1n+p)), 27n), Nat.mul(27n, Nat.sub(len_i, p)), em))
  N.le_rw_r(Nat.add(nx0, 27n), Nat.add(Nat.add(U32.to_nat(first), Nat.mul(27n, Nat.sub(len_i, 1n+p))), 27n),
    Nat.add(U32.to_nat(first), Nat.mul(27n, Nat.sub(len_i, p))), er, h1)

def in.outer_nx_budget(+nx: U32, +nx0: Nat, +d: Nat, +first: U32, +i: List<&2, Word(8n)>,
  +hle: N.Le(U32.to_nat(nx), Nat.add(nx0, d)),
  +hd:  N.Le(1n+d, 27n),
  +hlim: N.Le(Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i))))) ->
  {Nat.is_le(Nat.mul(20n, Nat.add(U32.to_nat(nx), 1n)), R.Input.budget(first, i)) == True{} : Bool}:
  +h1 = N.le_trans(1n+U32.to_nat(nx), 1n+Nat.add(nx0, d), Nat.add(nx0, 27n), hle,
    N.le_rw_l(Nat.add(nx0, 1n+d), 1n+Nat.add(nx0, d), Nat.add(nx0, 27n), N.add_succ_r(nx0, d),
      N.add_mono(nx0, nx0, 1n+d, 27n, N.le_refl(nx0), hd)))
  +h2 = N.le_trans(1n+U32.to_nat(nx), Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i))), h1, hlim)
  +h3 = N.le_trans(1n+U32.to_nat(nx), Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i))),
    Nat.add(U32.to_nat(first), Nat.add(1n, Nat.mul(27n, List.length(&2, Word(8n), i)))), h2,
    N.add_mono(U32.to_nat(first), U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i)),
      Nat.add(1n, Nat.mul(27n, List.length(&2, Word(8n), i))), N.le_refl(U32.to_nat(first)), N.le_add_l(1n, Nat.mul(27n, List.length(&2, Word(8n), i)))))
  in.budget_ok(nx, first, i, h3)

def in.outer_m3(+x: Hp.Cx, +i: List<&2, Word(8n)>, +first: U32, +p: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +ct2: U32,
  +bv: Word(8n), +nx0: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +edrop: {in.drop(p, i) == Con{bv, in.drop(1n+p, i)} : List<&2, Word(8n)>},
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hii: {Lg.Reg(st, Mc.R.ii()) == Some{U32.from_nat(p)} : Maybe<&2, U32>},
  +ht2: {Lg.Reg(st, Mc.R.t2()) == Some{ct2} : Maybe<&2, U32>},
  +ein: {Lg.St.input(st) == i : List<&2, Word(8n)>},
  +hh:  {Hp.H(x, st, L, [Hp.Rt{ct2, 0n, Pg.Program.fields([Pg.Program.word(8n, bv), Pg.Program.bytes(in.drop(1n+p, i))])}], [], []) == True{} : Bool},
  +hfvc: {Hp.Fv(Lg.St.cells(st), ct2) == 0 : U32},
  +hcz0: {in.CacheZero0(Lg.St.cells(st)) == True{} : Bool},
  +hcok: {in.CacheOK(x, st, L) == True{} : Bool},
  +ers: {R.Stat(st) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)) : Nat},
  +evs: {Hp.V.stat(L, Lg.St.cells(st)) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)) : Nat},
  +hnx_le: N.Le(U32.to_nat(Lg.St.next(st)), Nat.add(nx0, 26n)),
  +hnx_step: N.Le(Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, Nat.sub(List.length(&2, Word(8n), i), p)))),
  +hnx_lim: N.Le(Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i)))),
  cont: @+st2: Cr.Cir.State -> @+L2: List<&2, U32> -> @+cl2: U32 ->
    in.OutInv<x, i, first, p, st2, L2, cl2> -> K(H, st2)) ->
  Lg.WP(Mc.M.make(Mc.R.il(), Mc.M.c(Mc.M.h.data()), Mc.M.c(Mc.I.lab(Mc.N.con())), Mc.M.g(Mc.R.t2()), Mc.M.c(0)),
    R.Input.budget(first, i), K, H, st):
  +B = R.Input.budget(first, i)
  +td2 = {Pg.Program.fields([Pg.Program.word(8n, bv), Pg.Program.bytes(in.drop(1n+p, i))]) : Bk.Term}
  +hi = in.get_HInfo(x, st, L, ct2, td2, hfr, hh)
  +sc3 = in.stat_c3(x, st, L, hi)
  +hnreg = in.hi_hnreg(x, st, L, hi)
  +hr_st = Equal.trans(Bool, Nat.is_lt(Mc.R.il(), Lg.St.nregs(st)), True{}, True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.il(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnreg), {==})
  +hdl = K.bool.and_i(El.Term.is_data(Pg.Program.word(8n, bv)), El.Term.is_data(Pg.Program.bytes(in.drop(1n+p, i))) && True{},
    in.is_data_word(8n, bv), K.bool.and_i(El.Term.is_data(Pg.Program.bytes(in.drop(1n+p, i))), True{}, in.is_data_bytes(in.drop(1n+p, i)), {==}))
  +hvl = K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), Pg.Program.word(8n, bv), False{}), El.Eval.vals(Hp.Cx.ds(x), Pg.Program.bytes(in.drop(1n+p, i)), False{}) && True{},
    in.vals_word(Hp.Cx.ds(x), 8n, bv), K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), Pg.Program.bytes(in.drop(1n+p, i)), False{}), True{}, in.vals_bytes(Hp.Cx.ds(x), in.drop(1n+p, i)), {==}))
  +hb = in.outer_nx_budget(Lg.St.next(st), nx0, 26n, first, i, hnx_le, Unit{}, hnx_lim)
  in.wp_bump_counted_tup(x, st, L, ct2, td2, Mc.R.il(), False{}, Mc.M.c(3), Mc.M.g(Mc.R.t2()), 3, Bk.Term.Lab{Pg.Program.name.con()}, B, K, H,
    hfr, {==}, {==}, {==}, hb, hfvc, hdl, {==}, hvl, {==}, hh, hcz0, hcok, sc3,
    s => er => {==}, s => er => in.ev_get_after_alloc(Mc.R.t2(), Mc.R.il(), ct2, st, s, {==}, hr_st, ht2, er),
    pg => hlt => res => hcz0_2 => hcok_2 =>
      +tnew = {Pg.Program.bytes(Con{bv, in.drop(1n+p, i)}) : Bk.Term}
      +hh2a = in.bcr_hh(x, st, L, Mc.R.il(), pg, 842, 3, ct2, tnew, res)
      +ers2 = in.bcr_ers(x, st, L, Mc.R.il(), pg, 842, 3, ct2, tnew, res)
      +evs2 = in.bcr_evs(x, st, L, Mc.R.il(), pg, 842, 3, ct2, tnew, res)
      +eca2 = in.bcr_eca(x, st, L, Mc.R.il(), pg, 842, 3, ct2, tnew, res)
      +hfr2 = in.bcr_hfr(x, st, L, Mc.R.il(), pg, 842, 3, ct2, tnew, res)
      +enx2 = in.bcr_enx(x, st, L, Mc.R.il(), pg, 842, 3, ct2, tnew, res)
      +hfv2 = in.bcr_hfv(x, st, L, Mc.R.il(), pg, 842, 3, ct2, tnew, res)
      +nx = Lg.St.next(st)
      +v = {Cr.Cir.Cell{842, 1, 3, ct2, 0} : Cr.Cir.Cell}
      +s2 = R.Alloc.put(Lg.St.alloc(st, Mc.R.il(), pg), nx, v)
      +hh2 = Equal.trans(Bool, Hp.H(x, s2, Con{nx, L}, [Hp.Rt{nx, 0n, Pg.Program.bytes(in.drop(p, i))}], [], []),
        Hp.H(x, s2, Con{nx, L}, [Hp.Rt{nx, 0n, tnew}], [], []), True{},
        Equal.cong(List<&2, Word(8n)>, Bool, z => Hp.H(x, s2, Con{nx, L}, [Hp.Rt{nx, 0n, Pg.Program.bytes(z)}], [], []),
          in.drop(p, i), Con{bv, in.drop(1n+p, i)}, edrop), hh2a)
      +hii2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.ii()), Lg.Reg(st, Mc.R.ii()), Some{U32.from_nat(p)}, in.bump_reg(st, Mc.R.il(), pg, v, Mc.R.ii(), hr_st, {==}), hii)
      +hil2 = in.bump_reg_eq(st, Mc.R.il(), pg, v, hr_st)
      +ein2 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(s2), Lg.St.input(st), i, in.bump_input(st, Mc.R.il(), pg, v), ein)
      +emul = Equal.cong(Nat, Nat, z => Nat.mul(24n, z), in.cached(256n, Lg.St.cells(st), 16), in.cached(256n, Lg.St.cells(s2), 16),
        Equal.sym(Nat, in.cached(256n, Lg.St.cells(s2), 16), in.cached(256n, Lg.St.cells(st), 16), eca2))
      +ers_n = Equal.trans(Nat, R.Stat(s2), R.Stat(st), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)), ers2,
        Equal.trans(Nat, R.Stat(st), Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)), ers, emul))
      +evs_n = Equal.trans(Nat, Hp.V.stat(Con{nx, L}, Lg.St.cells(s2)), Hp.V.stat(L, Lg.St.cells(st)), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)), evs2,
        Equal.trans(Nat, Hp.V.stat(L, Lg.St.cells(st)), Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)), evs, emul))
      +hnx_27 = N.le_rw_l(1n+U32.to_nat(nx), U32.to_nat(Lg.St.next(s2)), Nat.add(nx0, 27n),
        Equal.sym(Nat, U32.to_nat(Lg.St.next(s2)), 1n+U32.to_nat(nx), enx2),
        N.le_rw_r(1n+U32.to_nat(nx), 1n+Nat.add(nx0, 26n), Nat.add(nx0, 27n), Equal.sym(Nat, Nat.add(nx0, 27n), 1n+Nat.add(nx0, 26n), N.add_succ_r(nx0, 26n)), hnx_le))
      +hnx_n = N.le_trans(U32.to_nat(Lg.St.next(s2)), Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, Nat.sub(List.length(&2, Word(8n), i), p))), hnx_27, hnx_step)
      cont(s2, Con{nx, L}, nx, in.OutInv{hfr2, hii2, hil2, ein2, hh2, hfv2, hcz0_2, hcok_2, ers_n, evs_n, hnx_n}))

def in.outer_m2(+x: Hp.Cx, +i: List<&2, Word(8n)>, +first: U32, +p: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +ct1: U32, +cu: U32,
  +bv: Word(8n), +nx0: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +edrop: {in.drop(p, i) == Con{bv, in.drop(1n+p, i)} : List<&2, Word(8n)>},
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hii: {Lg.Reg(st, Mc.R.ii()) == Some{U32.from_nat(p)} : Maybe<&2, U32>},
  +hiu: {Lg.Reg(st, Mc.R.iu()) == Some{cu} : Maybe<&2, U32>},
  +ht1: {Lg.Reg(st, Mc.R.t1()) == Some{ct1} : Maybe<&2, U32>},
  +ein: {Lg.St.input(st) == i : List<&2, Word(8n)>},
  +hh:  {Hp.H(x, st, L, [Hp.Rt{ct1, 0n, Pg.Program.fields([Pg.Program.bytes(in.drop(1n+p, i))])}], [], []) == True{} : Bool},
  +hfvc: {Hp.Fv(Lg.St.cells(st), ct1) == 0 : U32},
  +scu: in.StatCell<x, st, L, cu, Pg.Program.word(8n, bv)>,
  +hcz0: {in.CacheZero0(Lg.St.cells(st)) == True{} : Bool},
  +hcok: {in.CacheOK(x, st, L) == True{} : Bool},
  +ers: {R.Stat(st) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)) : Nat},
  +evs: {Hp.V.stat(L, Lg.St.cells(st)) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)) : Nat},
  +hnx_le: N.Le(U32.to_nat(Lg.St.next(st)), Nat.add(nx0, 25n)),
  +hnx_step: N.Le(Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, Nat.sub(List.length(&2, Word(8n), i), p)))),
  +hnx_lim: N.Le(Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i)))),
  cont: @+st2: Cr.Cir.State -> @+L2: List<&2, U32> -> @+cl2: U32 ->
    in.OutInv<x, i, first, p, st2, L2, cl2> -> K(H, st2)) ->
  Lg.WP(Mc.M.do([
    Mc.M.make(Mc.R.t2(), Mc.M.c(Mc.M.h.data()), Mc.M.g(Mc.R.iu()), Mc.M.g(Mc.R.t1()), Mc.M.c(0)),
    Mc.M.make(Mc.R.il(), Mc.M.c(Mc.M.h.data()), Mc.M.c(Mc.I.lab(Mc.N.con())), Mc.M.g(Mc.R.t2()), Mc.M.c(0))]),
    R.Input.budget(first, i), K, H, st):
  +B = R.Input.budget(first, i)
  +td1 = {Pg.Program.fields([Pg.Program.bytes(in.drop(1n+p, i))]) : Bk.Term}
  +hi = in.get_HInfo(x, st, L, ct1, td1, hfr, hh)
  +hnreg = in.hi_hnreg(x, st, L, hi)
  +hr_st = Equal.trans(Bool, Nat.is_lt(Mc.R.t2(), Lg.St.nregs(st)), True{}, True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.t2(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnreg), {==})
  +hdl = K.bool.and_i(El.Term.is_data(Pg.Program.bytes(in.drop(1n+p, i))), True{}, in.is_data_bytes(in.drop(1n+p, i)), {==})
  +hvl = K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), Pg.Program.bytes(in.drop(1n+p, i)), False{}), True{}, in.vals_bytes(Hp.Cx.ds(x), in.drop(1n+p, i)), {==})
  +hb = in.outer_nx_budget(Lg.St.next(st), nx0, 25n, first, i, hnx_le, Unit{}, hnx_lim)
  in.wp_bump_counted_tup(x, st, L, ct1, td1, Mc.R.t2(), False{}, Mc.M.g(Mc.R.iu()), Mc.M.g(Mc.R.t1()), cu, Pg.Program.word(8n, bv), B,
    h => t => Lg.WP(Mc.M.do([Mc.M.make(Mc.R.il(), Mc.M.c(842), Mc.M.c(3), Mc.M.g(Mc.R.t2()), Mc.M.c(0))]), B, k2 => y => K(k2, y), j => y => h(j, y), t),
    j => y => H(j, y),
    hfr, {==}, {==}, {==}, hb, hfvc, hdl, in.is_data_word(8n, bv), hvl, in.vals_word(Hp.Cx.ds(x), 8n, bv), hh, hcz0, hcok, scu,
    s => er => in.ev_get_after_alloc(Mc.R.iu(), Mc.R.t2(), cu, st, s, {==}, hr_st, hiu, er),
    s => er => in.ev_get_after_alloc(Mc.R.t1(), Mc.R.t2(), ct1, st, s, {==}, hr_st, ht1, er),
    pg => hlt => res => hcz0_2 => hcok_2 =>
      +tnew = {Pg.Program.fields([Pg.Program.word(8n, bv), Pg.Program.bytes(in.drop(1n+p, i))]) : Bk.Term}
      +hh2 = in.bcr_hh(x, st, L, Mc.R.t2(), pg, 842, cu, ct1, tnew, res)
      +ers2 = in.bcr_ers(x, st, L, Mc.R.t2(), pg, 842, cu, ct1, tnew, res)
      +evs2 = in.bcr_evs(x, st, L, Mc.R.t2(), pg, 842, cu, ct1, tnew, res)
      +eca2 = in.bcr_eca(x, st, L, Mc.R.t2(), pg, 842, cu, ct1, tnew, res)
      +hfr2 = in.bcr_hfr(x, st, L, Mc.R.t2(), pg, 842, cu, ct1, tnew, res)
      +enx2 = in.bcr_enx(x, st, L, Mc.R.t2(), pg, 842, cu, ct1, tnew, res)
      +hfv2 = in.bcr_hfv(x, st, L, Mc.R.t2(), pg, 842, cu, ct1, tnew, res)
      +nx = Lg.St.next(st)
      +v = {Cr.Cir.Cell{842, 1, cu, ct1, 0} : Cr.Cir.Cell}
      +s2 = R.Alloc.put(Lg.St.alloc(st, Mc.R.t2(), pg), nx, v)
      +hii2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.ii()), Lg.Reg(st, Mc.R.ii()), Some{U32.from_nat(p)}, in.bump_reg(st, Mc.R.t2(), pg, v, Mc.R.ii(), hr_st, {==}), hii)
      +ht2_2 = in.bump_reg_eq(st, Mc.R.t2(), pg, v, hr_st)
      +ein2 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(s2), Lg.St.input(st), i, in.bump_input(st, Mc.R.t2(), pg, v), ein)
      +emul = Equal.cong(Nat, Nat, z => Nat.mul(24n, z), in.cached(256n, Lg.St.cells(st), 16), in.cached(256n, Lg.St.cells(s2), 16),
        Equal.sym(Nat, in.cached(256n, Lg.St.cells(s2), 16), in.cached(256n, Lg.St.cells(st), 16), eca2))
      +ers_n = Equal.trans(Nat, R.Stat(s2), R.Stat(st), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)), ers2,
        Equal.trans(Nat, R.Stat(st), Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)), ers, emul))
      +evs_n = Equal.trans(Nat, Hp.V.stat(Con{nx, L}, Lg.St.cells(s2)), Hp.V.stat(L, Lg.St.cells(st)), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)), evs2,
        Equal.trans(Nat, Hp.V.stat(L, Lg.St.cells(st)), Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)), evs, emul))
      +hnx_26 = N.le_rw_l(1n+U32.to_nat(nx), U32.to_nat(Lg.St.next(s2)), Nat.add(nx0, 26n),
        Equal.sym(Nat, U32.to_nat(Lg.St.next(s2)), 1n+U32.to_nat(nx), enx2),
        N.le_rw_r(1n+U32.to_nat(nx), 1n+Nat.add(nx0, 25n), Nat.add(nx0, 26n), Equal.sym(Nat, Nat.add(nx0, 26n), 1n+Nat.add(nx0, 25n), N.add_succ_r(nx0, 25n)), hnx_le))
      in.outer_m3(x, i, first, p, s2, Con{nx, L}, nx, bv, nx0, k2 => y => K(k2, y), j => y => H(j, y),
        edrop, hfr2, hii2, ht2_2, ein2, hh2, hfv2, hcz0_2, hcok_2, ers_n, evs_n, hnx_26, hnx_step, hnx_lim, cont))

def in.outer_m1(+x: Hp.Cx, +i: List<&2, Word(8n)>, +first: U32, +p: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32, +cu: U32,
  +bv: Word(8n), +nx0: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +edrop: {in.drop(p, i) == Con{bv, in.drop(1n+p, i)} : List<&2, Word(8n)>},
  +hfr: {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hii: {Lg.Reg(st, Mc.R.ii()) == Some{U32.from_nat(p)} : Maybe<&2, U32>},
  +hil: {Lg.Reg(st, Mc.R.il()) == Some{cl} : Maybe<&2, U32>},
  +hiu: {Lg.Reg(st, Mc.R.iu()) == Some{cu} : Maybe<&2, U32>},
  +ein: {Lg.St.input(st) == i : List<&2, Word(8n)>},
  +hh:  {Hp.H(x, st, L, [Hp.Rt{cl, 0n, Pg.Program.bytes(in.drop(1n+p, i))}], [], []) == True{} : Bool},
  +hfvc: {Hp.Fv(Lg.St.cells(st), cl) == 0 : U32},
  +scu: in.StatCell<x, st, L, cu, Pg.Program.word(8n, bv)>,
  +hcz0: {in.CacheZero0(Lg.St.cells(st)) == True{} : Bool},
  +hcok: {in.CacheOK(x, st, L) == True{} : Bool},
  +ers: {R.Stat(st) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)) : Nat},
  +evs: {Hp.V.stat(L, Lg.St.cells(st)) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)) : Nat},
  +hnx_le: N.Le(U32.to_nat(Lg.St.next(st)), Nat.add(nx0, 24n)),
  +hnx_step: N.Le(Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, Nat.sub(List.length(&2, Word(8n), i), p)))),
  +hnx_lim: N.Le(Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i)))),
  cont: @+st2: Cr.Cir.State -> @+L2: List<&2, U32> -> @+cl2: U32 ->
    in.OutInv<x, i, first, p, st2, L2, cl2> -> K(H, st2)) ->
  Lg.WP(Mc.M.do([
    Mc.M.make(Mc.R.t1(), Mc.M.c(Mc.M.h.data()), Mc.M.g(Mc.R.il()), Mc.M.c(Mc.I.lab(Mc.N.unit())), Mc.M.c(0)),
    Mc.M.make(Mc.R.t2(), Mc.M.c(Mc.M.h.data()), Mc.M.g(Mc.R.iu()), Mc.M.g(Mc.R.t1()), Mc.M.c(0)),
    Mc.M.make(Mc.R.il(), Mc.M.c(Mc.M.h.data()), Mc.M.c(Mc.I.lab(Mc.N.con())), Mc.M.g(Mc.R.t2()), Mc.M.c(0))]),
    R.Input.budget(first, i), K, H, st):
  +B = R.Input.budget(first, i)
  +tl = Pg.Program.bytes(in.drop(1n+p, i))
  +hi = in.get_HInfo(x, st, L, cl, tl, hfr, hh)
  +sc1 = in.stat_c1(x, st, L, hi)
  +hnreg = in.hi_hnreg(x, st, L, hi)
  +hr_st = Equal.trans(Bool, Nat.is_lt(Mc.R.t1(), Lg.St.nregs(st)), True{}, True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.t1(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnreg), {==})
  +hb = in.outer_nx_budget(Lg.St.next(st), nx0, 24n, first, i, hnx_le, Unit{}, hnx_lim)
  in.wp_bump_counted_tup(x, st, L, cl, tl, Mc.R.t1(), True{}, Mc.M.g(Mc.R.il()), Mc.M.c(1), 1, Bk.Term.Lab{Pg.Program.name.unit()}, B,
    h => t => Lg.WP(Mc.M.do([
      Mc.M.make(Mc.R.t2(), Mc.M.c(842), Mc.M.g(Mc.R.iu()), Mc.M.g(Mc.R.t1()), Mc.M.c(0)),
      Mc.M.make(Mc.R.il(), Mc.M.c(842), Mc.M.c(3), Mc.M.g(Mc.R.t2()), Mc.M.c(0))]), B, k2 => y => K(k2, y), j => y => h(j, y), t),
    j => y => H(j, y),
    hfr, {==}, {==}, {==}, hb, hfvc, in.is_data_bytes(in.drop(1n+p, i)), {==}, in.vals_bytes(Hp.Cx.ds(x), in.drop(1n+p, i)), {==}, hh, hcz0, hcok, sc1,
    s => er => in.ev_get_after_alloc(Mc.R.il(), Mc.R.t1(), cl, st, s, {==}, hr_st, hil, er),
    s => er => {==},
    pg => hlt => res => hcz0_2 => hcok_2 =>
      +tnew = {Pg.Program.fields([tl]) : Bk.Term}
      +hh2 = in.bcr_hh(x, st, L, Mc.R.t1(), pg, 842, cl, 1, tnew, res)
      +ers2 = in.bcr_ers(x, st, L, Mc.R.t1(), pg, 842, cl, 1, tnew, res)
      +evs2 = in.bcr_evs(x, st, L, Mc.R.t1(), pg, 842, cl, 1, tnew, res)
      +eca2 = in.bcr_eca(x, st, L, Mc.R.t1(), pg, 842, cl, 1, tnew, res)
      +hfr2 = in.bcr_hfr(x, st, L, Mc.R.t1(), pg, 842, cl, 1, tnew, res)
      +enx2 = in.bcr_enx(x, st, L, Mc.R.t1(), pg, 842, cl, 1, tnew, res)
      +hfv2 = in.bcr_hfv(x, st, L, Mc.R.t1(), pg, 842, cl, 1, tnew, res)
      +haow = in.hi_haow(x, st, L, hi)
      +himfi = in.hi_himfi(x, st, L, hi)
      +hfinx = in.hi_hfinx(x, st, L, hi)
      +nx = Lg.St.next(st)
      +v = {Cr.Cir.Cell{842, 1, cl, 1, 0} : Cr.Cir.Cell}
      +s2 = R.Alloc.put(Lg.St.alloc(st, Mc.R.t1(), pg), nx, v)
      +hii2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.ii()), Lg.Reg(st, Mc.R.ii()), Some{U32.from_nat(p)}, in.bump_reg(st, Mc.R.t1(), pg, v, Mc.R.ii(), hr_st, {==}), hii)
      +hiu2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.iu()), Lg.Reg(st, Mc.R.iu()), Some{cu}, in.bump_reg(st, Mc.R.t1(), pg, v, Mc.R.iu(), hr_st, {==}), hiu)
      +ht1_2 = in.bump_reg_eq(st, Mc.R.t1(), pg, v, hr_st)
      +ein2 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(s2), Lg.St.input(st), i, in.bump_input(st, Mc.R.t1(), pg, v), ein)
      +scu2 = in.statcell_bump(x, st, L, cu, Pg.Program.word(8n, bv), Mc.R.t1(), pg, v, haow, himfi, hfinx, hlt, scu)
      +emul = Equal.cong(Nat, Nat, z => Nat.mul(24n, z), in.cached(256n, Lg.St.cells(st), 16), in.cached(256n, Lg.St.cells(s2), 16),
        Equal.sym(Nat, in.cached(256n, Lg.St.cells(s2), 16), in.cached(256n, Lg.St.cells(st), 16), eca2))
      +ers_n = Equal.trans(Nat, R.Stat(s2), R.Stat(st), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)), ers2,
        Equal.trans(Nat, R.Stat(st), Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)), ers, emul))
      +evs_n = Equal.trans(Nat, Hp.V.stat(Con{nx, L}, Lg.St.cells(s2)), Hp.V.stat(L, Lg.St.cells(st)), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)), evs2,
        Equal.trans(Nat, Hp.V.stat(L, Lg.St.cells(st)), Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)), evs, emul))
      +hnx_25 = N.le_rw_l(1n+U32.to_nat(nx), U32.to_nat(Lg.St.next(s2)), Nat.add(nx0, 25n),
        Equal.sym(Nat, U32.to_nat(Lg.St.next(s2)), 1n+U32.to_nat(nx), enx2),
        N.le_rw_r(1n+U32.to_nat(nx), 1n+Nat.add(nx0, 24n), Nat.add(nx0, 25n), Equal.sym(Nat, Nat.add(nx0, 25n), 1n+Nat.add(nx0, 24n), N.add_succ_r(nx0, 24n)), hnx_le))
      in.outer_m2(x, i, first, p, s2, Con{nx, L}, nx, cu, bv, nx0, k2 => y => K(k2, y), j => y => H(j, y),
        edrop, hfr2, hii2, hiu2, ht1_2, ein2, hh2, hfv2, scu2, hcz0_2, hcok_2, ers_n, evs_n, hnx_25, hnx_step, hnx_lim, cont))

def in.outer_step.of(+x: Hp.Cx, +i: List<&2, Word(8n)>, +first: U32, +len: U32, +p: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32,
  -Q: Cr.Cir.State -> Type,
  +elen: {List.length(&2, Word(8n), i) == U32.to_nat(len) : Nat},
  +hp: N.Le(1n+p, List.length(&2, Word(8n), i)),
  inv: in.OutInv<x, i, first, 1n+p, st, L, cl>,
  dg: &b:Word(8n) -> {List.get(&2, Word(8n), i, p) == Some{b} : Maybe<&2, Word(8n)>} &
    {in.drop(p, i) == Con{b, in.drop(1n+p, i)} : List<&2, Word(8n)>},
  cont: @+st2: Cr.Cir.State -> @+L2: List<&2, U32> -> @+cl2: U32 ->
    in.OutInv<x, i, first, p, st2, L2, cl2> -> Q(st2)) ->
  Lg.Tot(in.outer_body(), st, R.Input.budget(first, i), Q, Lg.No):
  match inv:
    case in.OutInv{+hfr, +hii, +hil, +ein, +hh, +hfvc, +hcz0, +hcok, +ers, +evs, +hnx}:
      match dg:
        case (+bv, (+eg, +edrop)):
          +B = R.Input.budget(first, i)
          +tl = Pg.Program.bytes(in.drop(1n+p, i))
          +nx0 = U32.to_nat(Lg.St.next(st))
          +hp_len = N.le_rw_r(1n+p, List.length(&2, Word(8n), i), U32.to_nat(len), elen, hp)
          +ep_nat = MO.tofrom(p, len, N.weaken(p, U32.to_nat(len), hp_len))
          +esub = in.u32_sub1_from_nat(p, len, hp_len)
          +hi0 = in.get_HInfo(x, st, L, cl, tl, hfr, hh)
          +hnreg0 = in.hi_hnreg(x, st, L, hi0)
          +hrii = Equal.trans(Bool, Nat.is_lt(Mc.R.ii(), Lg.St.nregs(st)), True{}, True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.ii(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnreg0), {==})
          +hev1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.sub(Mc.M.g(Mc.R.ii()), Mc.M.c(1)), st), Some{U32.sub(U32.from_nat(1n+p), 1)}, Some{U32.from_nat(p)},
            in.eval_sub1(st, Mc.R.ii(), U32.from_nat(1n+p), hii), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.sub(U32.from_nat(1n+p), 1), U32.from_nat(p), esub))
          +s1 = Lg.St.set(st, Mc.R.ii(), U32.from_nat(p))
          +ec1 = Lg.cells.set(st, Mc.R.ii(), U32.from_nat(p))
          +en1 = Lg.next.set(st, Mc.R.ii(), U32.from_nat(p))
          +hfr1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.free()), Lg.Reg(st, Mc.R.free()), Some{0}, in.set_reg_ne(st, Mc.R.ii(), U32.from_nat(p), Mc.R.free(), hrii, {==}), hfr)
          +hii1 = in.set_reg_eq(st, Mc.R.ii(), U32.from_nat(p), hrii)
          +hil1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.il()), Lg.Reg(st, Mc.R.il()), Some{cl}, in.set_reg_ne(st, Mc.R.ii(), U32.from_nat(p), Mc.R.il(), hrii, {==}), hil)
          +ein1 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(s1), Lg.St.input(st), i, in.set_input(st, Mc.R.ii(), U32.from_nat(p)), ein)
          +hh1 = Hp.h.set(x, st, L, [Hp.Rt{cl, 0n, tl}], [], [], Mc.R.ii(), U32.from_nat(p), hh, {==})
          +hcok1 = in.cok_set_reg(x, st, L, Mc.R.ii(), U32.from_nat(p), hcok)
          +hnreg1 = in.hi_hnreg(x, s1, L, in.get_HInfo(x, s1, L, cl, tl, hfr1, hh1))
          +hrib = Equal.trans(Bool, Nat.is_lt(Mc.R.ib(), Lg.St.nregs(s1)), True{}, True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.ib(), z), Lg.St.nregs(s1), Mc.Mach.regs(), hnreg1), {==})
          +hev2 = in.eval_byte_at(s1, i, p, bv, hii1, ep_nat, ein1, eg)
          +s2 = Lg.St.set(s1, Mc.R.ib(), Sd.Byte.to_u32(bv))
          +ec2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(s1), Lg.St.cells(st), Lg.cells.set(s1, Mc.R.ib(), Sd.Byte.to_u32(bv)), ec1)
          +en2 = Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), Lg.St.next(st), Lg.next.set(s1, Mc.R.ib(), Sd.Byte.to_u32(bv)), en1)
          +hfr2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.free()), Lg.Reg(s1, Mc.R.free()), Some{0}, in.set_reg_ne(s1, Mc.R.ib(), Sd.Byte.to_u32(bv), Mc.R.free(), hrib, {==}), hfr1)
          +hii2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.ii()), Lg.Reg(s1, Mc.R.ii()), Some{U32.from_nat(p)}, in.set_reg_ne(s1, Mc.R.ib(), Sd.Byte.to_u32(bv), Mc.R.ii(), hrib, {==}), hii1)
          +hib2 = in.set_reg_eq(s1, Mc.R.ib(), Sd.Byte.to_u32(bv), hrib)
          +hil2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.il()), Lg.Reg(s1, Mc.R.il()), Some{cl}, in.set_reg_ne(s1, Mc.R.ib(), Sd.Byte.to_u32(bv), Mc.R.il(), hrib, {==}), hil1)
          +ein2 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(s2), Lg.St.input(s1), i, in.set_input(s1, Mc.R.ib(), Sd.Byte.to_u32(bv)), ein1)
          +hh2 = Hp.h.set(x, s1, L, [Hp.Rt{cl, 0n, tl}], [], [], Mc.R.ib(), Sd.Byte.to_u32(bv), hh1, {==})
          +hcok2 = in.cok_set_reg(x, s1, L, Mc.R.ib(), Sd.Byte.to_u32(bv), hcok1)
          +hi2 = in.get_HInfo(x, s2, L, cl, tl, hfr2, hh2)
          +hnreg2 = in.hi_hnreg(x, s2, L, hi2)
          +h290_2 = in.hi_h290(x, s2, L, hi2)
          +eim_2 = in.hi_eim(x, s2, L, hi2)
          +hriu = Equal.trans(Bool, Nat.is_lt(Mc.R.iu(), Lg.St.nregs(s2)), True{}, True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.iu(), z), Lg.St.nregs(s2), Mc.Mach.regs(), hnreg2), {==})
          +cu0 = Hp.Fd(2n, Lg.St.cells(s2), U32.add(16, Sd.Byte.to_u32(bv)))
          +hev3 = in.eval_cache_fd2(x, s2, bv, hib2, h290_2, eim_2)
          +s3 = Lg.St.set(s2, Mc.R.iu(), cu0)
          +ec3 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s3), Lg.St.cells(s2), Lg.St.cells(st), Lg.cells.set(s2, Mc.R.iu(), cu0), ec2)
          +en3 = Equal.trans(U32, Lg.St.next(s3), Lg.St.next(s2), Lg.St.next(st), Lg.next.set(s2, Mc.R.iu(), cu0), en2)
          +hfr3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.free()), Lg.Reg(s2, Mc.R.free()), Some{0}, in.set_reg_ne(s2, Mc.R.iu(), cu0, Mc.R.free(), hriu, {==}), hfr2)
          +hii3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.ii()), Lg.Reg(s2, Mc.R.ii()), Some{U32.from_nat(p)}, in.set_reg_ne(s2, Mc.R.iu(), cu0, Mc.R.ii(), hriu, {==}), hii2)
          +hib3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.ib()), Lg.Reg(s2, Mc.R.ib()), Some{Sd.Byte.to_u32(bv)}, in.set_reg_ne(s2, Mc.R.iu(), cu0, Mc.R.ib(), hriu, {==}), hib2)
          +hil3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.il()), Lg.Reg(s2, Mc.R.il()), Some{cl}, in.set_reg_ne(s2, Mc.R.iu(), cu0, Mc.R.il(), hriu, {==}), hil2)
          +hiu3 = in.set_reg_eq(s2, Mc.R.iu(), cu0, hriu)
          +ecu0_3 = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, U32.add(16, Sd.Byte.to_u32(bv))), Lg.St.cells(s2), Lg.St.cells(s3),
            Equal.sym(Cr.Cir.Cells, Lg.St.cells(s3), Lg.St.cells(s2), Lg.cells.set(s2, Mc.R.iu(), cu0)))
          +ein3 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(s3), Lg.St.input(s2), i, in.set_input(s2, Mc.R.iu(), cu0), ein2)
          +hh3 = Hp.h.set(x, s2, L, [Hp.Rt{cl, 0n, tl}], [], [], Mc.R.iu(), cu0, hh2, {==})
          +hfvc3 = Equal.trans(U32, Hp.Fv(Lg.St.cells(s3), cl), Hp.Fv(Lg.St.cells(st), cl), 0, Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fv(z, cl), Lg.St.cells(s3), Lg.St.cells(st), ec3), hfvc)
          +hcz0_3 = Equal.trans(Bool, in.CacheZero0(Lg.St.cells(s3)), in.CacheZero0(Lg.St.cells(st)), True{}, Equal.cong(Cr.Cir.Cells, Bool, z => in.CacheZero0(z), Lg.St.cells(s3), Lg.St.cells(st), ec3), hcz0)
          +hcok3 = in.cok_set_reg(x, s2, L, Mc.R.iu(), cu0, hcok2)
          +emul3 = Equal.cong(Cr.Cir.Cells, Nat, z => Nat.mul(24n, in.cached(256n, z, 16)), Lg.St.cells(st), Lg.St.cells(s3), Equal.sym(Cr.Cir.Cells, Lg.St.cells(s3), Lg.St.cells(st), ec3))
          +ers3 = Equal.trans(Nat, R.Stat(s3), R.Stat(st), Nat.mul(24n, in.cached(256n, Lg.St.cells(s3), 16)),
            Equal.trans(Nat, R.Stat(s3), R.Stat(s2), R.Stat(st), in.stat_set_reg(s2, Mc.R.iu(), cu0),
              Equal.trans(Nat, R.Stat(s2), R.Stat(s1), R.Stat(st), in.stat_set_reg(s1, Mc.R.ib(), Sd.Byte.to_u32(bv)), in.stat_set_reg(st, Mc.R.ii(), U32.from_nat(p)))),
            Equal.trans(Nat, R.Stat(st), Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)), Nat.mul(24n, in.cached(256n, Lg.St.cells(s3), 16)), ers, emul3))
          +evs3 = Equal.trans(Nat, Hp.V.stat(L, Lg.St.cells(s3)), Hp.V.stat(L, Lg.St.cells(st)), Nat.mul(24n, in.cached(256n, Lg.St.cells(s3), 16)),
            Equal.cong(Cr.Cir.Cells, Nat, z => Hp.V.stat(L, z), Lg.St.cells(s3), Lg.St.cells(st), ec3),
            Equal.trans(Nat, Hp.V.stat(L, Lg.St.cells(st)), Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)), Nat.mul(24n, in.cached(256n, Lg.St.cells(s3), 16)), evs, emul3))
          +hnx_step = in.outer_nx_step(nx0, first, List.length(&2, Word(8n), i), p, hp, hnx)
          +hnx_lim = N.le_trans(Nat.add(nx0, 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, Nat.sub(List.length(&2, Word(8n), i), p))),
            Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i))), hnx_step,
            N.add_mono(U32.to_nat(first), U32.to_nat(first), Nat.mul(27n, Nat.sub(List.length(&2, Word(8n), i), p)), Nat.mul(27n, List.length(&2, Word(8n), i)),
              N.le_refl(U32.to_nat(first)), in.nat_mul_mono_r(27n, Nat.sub(List.length(&2, Word(8n), i), p), List.length(&2, Word(8n), i), in.nat_sub_le(List.length(&2, Word(8n), i), p))))
          +enx3_nat = Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(s3), Lg.St.next(st), en3)
          +hnx_lim3 = N.le_rw_l(Nat.add(nx0, 27n), Nat.add(U32.to_nat(Lg.St.next(s3)), 27n), Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i))),
            Equal.cong(Nat, Nat, z => Nat.add(z, 27n), nx0, U32.to_nat(Lg.St.next(s3)), Equal.sym(Nat, U32.to_nat(Lg.St.next(s3)), nx0, enx3_nat)), hnx_lim)
          Lg.tot.of_wp(in.outer_body(), st, B, h => t => Q(t), Lg.No,
            Lg.wp.set(Mc.R.ii(), Mc.M.sub(Mc.M.g(Mc.R.ii()), Mc.M.c(1)), st, B,
              h => t => Lg.WP(Mc.M.do([
                Mc.M.set(Mc.R.ib(), Cr.Cir.Expr.byte{Mc.M.g(Mc.R.ii())}),
                Mc.M.set(Mc.R.iu(), Mc.M.f(2n, Mc.M.add(Mc.M.c(16), Mc.M.g(Mc.R.ib())))),
                in.cache_when(),
                Mc.M.make(Mc.R.t1(), Mc.M.c(842), Mc.M.g(Mc.R.il()), Mc.M.c(1), Mc.M.c(0)),
                Mc.M.make(Mc.R.t2(), Mc.M.c(842), Mc.M.g(Mc.R.iu()), Mc.M.g(Mc.R.t1()), Mc.M.c(0)),
                Mc.M.make(Mc.R.il(), Mc.M.c(842), Mc.M.c(3), Mc.M.g(Mc.R.t2()), Mc.M.c(0))]), B, k2 => y => Q(y), j => y => h(j, y), t),
              j => y => Lg.No(j, y), U32.from_nat(p), hev1, hrii,
              Lg.wp.set(Mc.R.ib(), Cr.Cir.Expr.byte{Mc.M.g(Mc.R.ii())}, s1, B,
                h => t => Lg.WP(Mc.M.do([
                  Mc.M.set(Mc.R.iu(), Mc.M.f(2n, Mc.M.add(Mc.M.c(16), Mc.M.g(Mc.R.ib())))),
                  in.cache_when(),
                  Mc.M.make(Mc.R.t1(), Mc.M.c(842), Mc.M.g(Mc.R.il()), Mc.M.c(1), Mc.M.c(0)),
                  Mc.M.make(Mc.R.t2(), Mc.M.c(842), Mc.M.g(Mc.R.iu()), Mc.M.g(Mc.R.t1()), Mc.M.c(0)),
                  Mc.M.make(Mc.R.il(), Mc.M.c(842), Mc.M.c(3), Mc.M.g(Mc.R.t2()), Mc.M.c(0))]), B, k2 => y => Q(y), j => y => h(j, y), t),
                j => y => Lg.No(j, y), Sd.Byte.to_u32(bv), hev2, hrib,
                Lg.wp.set(Mc.R.iu(), Mc.M.f(2n, Mc.M.add(Mc.M.c(16), Mc.M.g(Mc.R.ib()))), s2, B,
                  h => t => Lg.WP(Mc.M.do([
                    in.cache_when(),
                    Mc.M.make(Mc.R.t1(), Mc.M.c(842), Mc.M.g(Mc.R.il()), Mc.M.c(1), Mc.M.c(0)),
                    Mc.M.make(Mc.R.t2(), Mc.M.c(842), Mc.M.g(Mc.R.iu()), Mc.M.g(Mc.R.t1()), Mc.M.c(0)),
                    Mc.M.make(Mc.R.il(), Mc.M.c(842), Mc.M.c(3), Mc.M.g(Mc.R.t2()), Mc.M.c(0))]), B, k2 => y => Q(y), j => y => h(j, y), t),
                  j => y => Lg.No(j, y), cu0, hev3, hriu,
                  in.get_byte_cell(x, i, first, s3, L, cl, tl, U32.from_nat(p), bv, cu0,
                    h => t => Lg.WP(Mc.M.do([
                      Mc.M.make(Mc.R.t1(), Mc.M.c(842), Mc.M.g(Mc.R.il()), Mc.M.c(1), Mc.M.c(0)),
                      Mc.M.make(Mc.R.t2(), Mc.M.c(842), Mc.M.g(Mc.R.iu()), Mc.M.g(Mc.R.t1()), Mc.M.c(0)),
                      Mc.M.make(Mc.R.il(), Mc.M.c(842), Mc.M.c(3), Mc.M.g(Mc.R.t2()), Mc.M.c(0))]), B, k2 => y => Q(y), j => y => h(j, y), t),
                    j => y => Lg.No(j, y),
                    hfr3, hii3, hib3, hil3, hiu3, ecu0_3, ein3, hh3, hfvc3, hcz0_3, hcok3, ers3, evs3, hnx_lim3,
                    s4 => L4 => cu4 => hfr4 => hii4 => hil4 => hiu4 => ein4 => hh4 => hfvc4 => scu4 => hcz0_4 => hcok4 => ers4 => evs4 => hnx4 =>
                      +hnx4_0 = N.le_rw_r(U32.to_nat(Lg.St.next(s4)), Nat.add(U32.to_nat(Lg.St.next(s3)), 24n), Nat.add(nx0, 24n),
                        Equal.cong(Nat, Nat, z => Nat.add(z, 24n), U32.to_nat(Lg.St.next(s3)), nx0, enx3_nat), hnx4)
                      in.outer_m1(x, i, first, p, s4, L4, cl, cu4, bv, nx0, k2 => y => Q(y), j => y => Lg.No(j, y),
                        edrop, hfr4, hii4, hil4, hiu4, ein4, hh4, hfvc4, scu4, hcz0_4, hcok4, ers4, evs4, hnx4_0, hnx_step, hnx_lim, cont))))))

def in.outer_loop(+n: Nat, +x: Hp.Cx, +i: List<&2, Word(8n)>, +first: U32, +len: U32, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32,
  -Q: Cr.Cir.State -> Type,
  +elen: {List.length(&2, Word(8n), i) == U32.to_nat(len) : Nat},
  +hn: N.Le(n, List.length(&2, Word(8n), i)),
  inv: in.OutInv<x, i, first, n, st, L, cl>,
  cont: @+st2: Cr.Cir.State -> @+L2: List<&2, U32> -> @+cl2: U32 ->
    in.OutInv<x, i, first, 0n, st2, L2, cl2> -> Q(st2)) ->
  Lg.Tot(in.outer_while(), st, R.Input.budget(first, i), Q, Lg.No):
  match n:
    case 0n:
      match inv:
        case in.OutInv{+hfr, +hii, +hil, +ein, +hh, +hfvc, +hcz0, +hcok, +ers, +evs, +hnx}:
          Lg.tot.while.done(Mc.M.ne(Mc.M.g(Mc.R.ii()), Mc.M.c(0)), in.outer_body(), st, R.Input.budget(first, i), Q, Lg.No,
            0, in.eval_ne0(st, Mc.R.ii(), 0, hii), {==},
            cont(st, L, cl, in.OutInv{hfr, hii, hil, ein, hh, hfvc, hcz0, hcok, ers, evs, hnx}))
    case 1n+p:
      match inv:
        case in.OutInv{+hfr, +hii, +hil, +ein, +hh, +hfvc, +hcz0, +hcok, +ers, +evs, +hnx}:
          +hp_len = N.le_rw_r(1n+p, List.length(&2, Word(8n), i), U32.to_nat(len), elen, hn)
          +hnz = in.u32_from_nat_nz(p, len, hp_len)
          +hcond_nz = {(%Equal.sym(Bool, U32.is_zero(U32.from_nat(1n+p)), False{}, hnz) :
              {U32.is_zero(Bool.to_u32(Bool.not(_))) == False{} : Bool}; {==}) :
            {U32.is_zero(Bool.to_u32(Bool.not(U32.is_zero(U32.from_nat(1n+p))))) == False{} : Bool}}
          Lg.tot.while.step(Mc.M.ne(Mc.M.g(Mc.R.ii()), Mc.M.c(0)), in.outer_body(), st, R.Input.budget(first, i), Q, Lg.No,
            Bool.to_u32(Bool.not(U32.is_zero(U32.from_nat(1n+p)))),
            in.eval_ne0(st, Mc.R.ii(), U32.from_nat(1n+p), hii), hcond_nz,
            in.outer_step.of(x, i, first, len, p, st, L, cl,
              t => Lg.Tot(in.outer_while(), t, R.Input.budget(first, i), Q, Lg.No),
              elen, hn, in.OutInv{hfr, hii, hil, ein, hh, hfvc, hcz0, hcok, ers, evs, hnx},
              in.drop_get(p, i, hn),
              s2 => L2 => cl2 => inv2 =>
                in.outer_loop(p, x, i, first, len, s2, L2, cl2, Q, elen, N.weaken(p, List.length(&2, Word(8n), i), hn), inv2, cont)))

# Final focus allocation and postcondition assembly
def in.to_post(+x: Hp.Cx, +i: List<&2, Word(8n)>, +st: Cr.Cir.State, +L: List<&2, U32>, +cf: U32,
  +hfr:  {Lg.Reg(st, Mc.R.free()) == Some{0} : Maybe<&2, U32>},
  +hfoc: {Lg.Reg(st, Mc.R.focus()) == Some{cf} : Maybe<&2, U32>},
  +hh:   {Hp.H(x, st, L, [Hp.Rt{cf, 0n, Pg.Program.start(i)}], [], []) == True{} : Bool},
  +ers:  {R.Stat(st) == Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)) : Nat}) ->
  {R.MInv(x, R.Mode0(st), A.AS{False{}, Pg.Program.start(i), []}) &&
   Nat.is_le(R.Stat(R.Mode0(st)), 6144n) && U32.is_zero(Lg.St.reg(st, Mc.R.free())) == True{} : Bool}:
  +sm = R.Mode0(st)
  +hi = in.get_HInfo(x, st, L, cf, Pg.Program.start(i), hfr, hh)
  +hnreg = in.hi_hnreg(x, st, L, hi)
  +hrm = Equal.trans(Bool, Nat.is_lt(Mc.R.mode(), Lg.St.nregs(st)), True{}, True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.mode(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnreg), {==})
  +hm0 = in.set_reg_eq(st, Mc.R.mode(), 0, hrm)
  +hmode = Equal.trans(Bool, I.Mb.is(Lg.Reg(sm, Mc.R.mode()), 0), I.Mb.is(Some{0}, 0), True{},
    Equal.cong(Maybe<&2, U32>, Bool, z => I.Mb.is(z, 0), Lg.Reg(sm, Mc.R.mode()), Some{0}, hm0), {==})
  +hfoc_m = Equal.trans(Maybe<&2, U32>, Lg.Reg(sm, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()), Some{cf},
    in.set_reg_ne(st, Mc.R.mode(), 0, Mc.R.focus(), hrm, {==}), hfoc)
  +efoc = in.reg_some_eq(sm, Mc.R.focus(), cf, hfoc_m)
  +hh_m0 = Hp.h.live(x, sm, L, [Hp.Rt{cf, 0n, Pg.Program.start(i)}], [], [],
    Hp.h.set(x, st, L, [Hp.Rt{cf, 0n, Pg.Program.start(i)}], [], [], Mc.R.mode(), 0, hh, {==}))
  +hh_m = Equal.trans(Bool, Hp.H(x, sm, Hp.V.Live(sm), [Hp.Rt{Lg.St.reg(sm, Mc.R.focus()), 0n, Pg.Program.start(i)}], [], []),
    Hp.H(x, sm, Hp.V.Live(sm), [Hp.Rt{cf, 0n, Pg.Program.start(i)}], [], []), True{},
    Equal.cong(U32, Bool, z => Hp.H(x, sm, Hp.V.Live(sm), [Hp.Rt{z, 0n, Pg.Program.start(i)}], [], []), Lg.St.reg(sm, Mc.R.focus()), cf, efoc), hh_m0)
  +hminv = K.bool.and_i(R.MInv.mode(sm, False{}), Hp.H(x, sm, Hp.V.Live(sm), [Hp.Rt{Lg.St.reg(sm, Mc.R.focus()), 0n, Pg.Program.start(i)}], [], []), hmode, hh_m)
  +hstat_le = in.nat_mul_mono_r(24n, in.cached(256n, Lg.St.cells(st), 16), 256n, in.cached_le(256n, Lg.St.cells(st), 16))
  +ers_m = Equal.trans(Nat, R.Stat(sm), R.Stat(st), Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)), in.stat_set_reg(st, Mc.R.mode(), 0), ers)
  +hstat = in.nat_le_is_le(R.Stat(sm), 6144n,
    N.le_rw_l(Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)), R.Stat(sm), 6144n,
      Equal.sym(Nat, R.Stat(sm), Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)), ers_m), hstat_le))
  +hfree0 = Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.reg(st, Mc.R.free()), 0, in.reg_some_eq(st, Mc.R.free(), 0, hfr))
  K.bool.and_i(R.MInv(x, sm, A.AS{False{}, Pg.Program.start(i), []}) && Nat.is_le(R.Stat(sm), 6144n),
    U32.is_zero(Lg.St.reg(st, Mc.R.free())),
    K.bool.and_i(R.MInv(x, sm, A.AS{False{}, Pg.Program.start(i), []}), Nat.is_le(R.Stat(sm), 6144n), hminv, hstat),
    hfree0)

def in.finish_focus(+x: Hp.Cx, +i: List<&2, Word(8n)>, +first: U32, +st: Cr.Cir.State, +L: List<&2, U32>, +cl: U32,
  inv: in.OutInv<x, i, first, 0n, st, L, cl>) ->
  Lg.WP(Mc.M.make(Mc.R.focus(), Mc.M.c(U32.or(Mc.T.app(), 64)), Mc.M.c(Mc.I.ref_main()), Mc.M.g(Mc.R.il()), Mc.M.c(0)),
    R.Input.budget(first, i),
    h => t => {R.MInv(x, R.Mode0(t), A.AS{False{}, Pg.Program.start(i), []}) &&
      Nat.is_le(R.Stat(R.Mode0(t)), 6144n) && U32.is_zero(Lg.St.reg(t, Mc.R.free())) == True{} : Bool},
    Lg.No, st):
  match inv:
    case in.OutInv{+hfr, _, +hil, _, +hh, +hfvc, _, _, +ers, _, +hnx}:
      +B = R.Input.budget(first, i)
      +tl = Pg.Program.bytes(i)
      +hi = in.get_HInfo(x, st, L, cl, tl, hfr, hh)
      +sc15 = in.stat_c15(x, st, L, hi)
      +hfnst = in.hi_hfnst(x, st, L, hi)
      +hnreg = in.hi_hnreg(x, st, L, hi)
      +houtn = in.hi_houtn(x, st, L, hi)
      +hr_st = Equal.trans(Bool, Nat.is_lt(Mc.R.focus(), Lg.St.nregs(st)), True{}, True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.focus(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnreg), {==})
      +hnx0 = N.le_rw_r(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(first), Nat.mul(27n, Nat.sub(List.length(&2, Word(8n), i), 0n))),
        Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i))),
        Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(first), Nat.mul(27n, z)),
          Nat.sub(List.length(&2, Word(8n), i), 0n), List.length(&2, Word(8n), i), in.nat_sub_zero(List.length(&2, Word(8n), i))), hnx)
      +hb = in.budget_ok(Lg.St.next(st), first, i,
        N.le_rw_r(1n+U32.to_nat(Lg.St.next(st)), 1n+Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i))),
          Nat.add(U32.to_nat(first), Nat.add(1n, Nat.mul(27n, List.length(&2, Word(8n), i)))),
          Equal.sym(Nat, Nat.add(U32.to_nat(first), Nat.add(1n, Nat.mul(27n, List.length(&2, Word(8n), i)))),
            1n+Nat.add(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i))),
            N.add_succ_r(U32.to_nat(first), Nat.mul(27n, List.length(&2, Word(8n), i)))), hnx0))
      in.wp_make_bump(Mc.R.focus(), Mc.M.c(72), Mc.M.c(15), Mc.M.g(Mc.R.il()), Mc.M.c(0), 72, 15, cl, 0, st, B,
        h => t => {R.MInv(x, R.Mode0(t), A.AS{False{}, Pg.Program.start(i), []}) &&
          Nat.is_le(R.Stat(R.Mode0(t)), 6144n) && U32.is_zero(Lg.St.reg(t, Mc.R.free())) == True{} : Bool},
        Lg.No, hr_st, hfr, houtn, hfnst, hb,
        s => er => {==}, s => er => {==}, s => er => in.ev_get_after_alloc(Mc.R.il(), Mc.R.focus(), cl, st, s, {==}, hr_st, hil, er), s => er => {==},
        pg => hlt =>
          +res = in.bump_counted_app(x, st, L, cl, tl, Mc.R.focus(), pg, 15, Bk.Term.Ref{Pg.Program.name.main()},
            hfr, {==}, {==}, {==}, hlt, hfvc, hh, sc15)
          +nx = Lg.St.next(st)
          +v = {Cr.Cir.Cell{72, 1, 15, cl, 0} : Cr.Cir.Cell}
          +s2 = R.Alloc.put(Lg.St.alloc(st, Mc.R.focus(), pg), nx, v)
          +hh2 = in.bcr_hh(x, st, L, Mc.R.focus(), pg, 72, 15, cl, Pg.Program.start(i), res)
          +ers2 = in.bcr_ers(x, st, L, Mc.R.focus(), pg, 72, 15, cl, Pg.Program.start(i), res)
          +eca2 = in.bcr_eca(x, st, L, Mc.R.focus(), pg, 72, 15, cl, Pg.Program.start(i), res)
          +hfr2 = in.bcr_hfr(x, st, L, Mc.R.focus(), pg, 72, 15, cl, Pg.Program.start(i), res)
          +hfoc2 = in.bump_reg_eq(st, Mc.R.focus(), pg, v, hr_st)
          +emul = Equal.cong(Nat, Nat, z => Nat.mul(24n, z), in.cached(256n, Lg.St.cells(st), 16), in.cached(256n, Lg.St.cells(s2), 16),
            Equal.sym(Nat, in.cached(256n, Lg.St.cells(s2), 16), in.cached(256n, Lg.St.cells(st), 16), eca2))
          +ers_n = Equal.trans(Nat, R.Stat(s2), R.Stat(st), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)), ers2,
            Equal.trans(Nat, R.Stat(st), Nat.mul(24n, in.cached(256n, Lg.St.cells(st), 16)), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)), ers, emul))
          in.to_post(x, i, s2, Con{nx, L}, nx, hfr2, hfoc2, hh2, ers_n))

# Initial static root cell 11 (I.nil()) on st0
def in.init_root11.of(+x: Hp.Cx, +st0: Cr.Cir.State,
  +hH0: {Hp.H(x, st0, [], [], [], []) == True{} : Bool},
  sc11: in.StatCell<x, st0, [], 11, Pg.Program.bytes([])>) ->
  {Hp.H(x, st0, [], [Hp.Rt{11, 0n, Pg.Program.bytes([])}], [], []) == True{} : Bool} &
  {Hp.Fv(Lg.St.cells(st0), 11) == 0 : U32}:
  match sc11:
    case in.StatCell{+hvin, _, +hfv, +htm, +hrc, +hall}:
      +hha = K.bool.and_i(Hp.V.is(Hp.V.at(x, st0, 11, 0n), Pg.Program.bytes([])), Hp.V.rc(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), 11, 0n),
        in.v_is_of(Hp.V.at(x, st0, 11, 0n), Pg.Program.bytes([]), htm), hrc)
      +hc = K.bool.and_i(Hp.V.img(x, Lg.St.cells(st0), 11) && Hp.V.held.at(x, st0, 11, 0n, Pg.Program.bytes([])),
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), 11), x, st0, []),
        K.bool.and_i(Hp.V.img(x, Lg.St.cells(st0), 11), Hp.V.held.at(x, st0, 11, 0n, Pg.Program.bytes([])), hvin, hha), hall)
      (Hp.h.static_root(x, st0, [], [], [], [], 11, 0n, Pg.Program.bytes([]), hH0, hc), hfv)

def in.init_root11.fx(+x: Hp.Cx, +st0: Cr.Cir.State,
  +h290: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +himn: N.Le(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st0))),
  +hH0: {Hp.H(x, st0, [], [], [], []) == True{} : Bool},
  fx: in.ImgFixed<U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st0)>) ->
  {Hp.H(x, st0, [], [Hp.Rt{11, 0n, Pg.Program.bytes([])}], [], []) == True{} : Bool} &
  {Hp.Fv(Lg.St.cells(st0), 11) == 0 : U32}:
  match fx:
    case in.ImgFixed{_, _, _, +c11, _, _, _, _}:
      in.init_root11.of(x, st0, hH0, in.stat_of_img_ctor0(x, st0, [], 11, Pg.Program.name.nil(), h290, himn, c11))

def in.input_spec.of(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +m: U32, +k: U32, +len: U32,
  +pg: U32, +lim: U32, +first: U32,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +s: {I.Start(Mc.Img.cells(ds), i, m, k, len, pg, lim, first) == True{} : Bool},
  r11: {Hp.H(I.Cx.of(ds, k, first), I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i), [], [Hp.Rt{11, 0n, Pg.Program.bytes([])}], [], []) == True{} : Bool} &
    {Hp.Fv(Lg.St.cells(I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i)), 11) == 0 : U32}) ->
  Lg.Tot(Mc.M.input(), I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i), R.Input.budget(first, i),
    st => {R.MInv(I.Cx.of(ds, k, first), R.Mode0(st), A.AS{False{}, Pg.Program.start(i), []}) &&
      Nat.is_le(R.Stat(R.Mode0(st)), 6144n) && U32.is_zero(Lg.St.reg(st, Mc.R.free())) == True{} : Bool},
    Lg.No):
  match r11:
    case (+hh0a, +hfv0):
      +x = I.Cx.of(ds, k, first)
      +st0 = I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i)
      +B = R.Input.budget(first, i)
      +n0 = List.length(&2, Word(8n), i)
      +elen = in.len32_nat(i, len, in.start_len(Mc.Img.cells(ds), i, m, k, len, pg, lim, first, s))
      +hh0 = Equal.trans(Bool, Hp.H(x, st0, [], [Hp.Rt{11, 0n, Pg.Program.bytes(in.drop(n0, i))}], [], []),
        Hp.H(x, st0, [], [Hp.Rt{11, 0n, Pg.Program.bytes([])}], [], []), True{},
        Equal.cong(List<&2, Word(8n)>, Bool, z => Hp.H(x, st0, [], [Hp.Rt{11, 0n, Pg.Program.bytes(z)}], [], []),
          in.drop(n0, i), [], in.drop_len(i)), hh0a)
      +hcz0 = in.cz0_start(p, ds, rd, small)
      +hcok0 = in.cok_start(p, ds, i, k, pg, lim, first, rd, small)
      +eca0 = in.cached_zero(p, ds, rd, small, 256n, 16, 272, Unit{}, Unit{}, Unit{})
      +ers0 = Equal.trans(Nat, R.Stat(st0), 0n, Nat.mul(24n, in.cached(256n, Lg.St.cells(st0), 16)),
        Equal.cong(Nat, Nat, z => R.Stat.go(z, Lg.St.cells(st0), first), Nat.sub(U32.to_nat(first), U32.to_nat(first)), 0n, in.nat_sub_self(U32.to_nat(first))),
        Equal.cong(Nat, Nat, z => Nat.mul(24n, z), 0n, in.cached(256n, Lg.St.cells(st0), 16), Equal.sym(Nat, in.cached(256n, Lg.St.cells(st0), 16), 0n, eca0)))
      +evs0 = Equal.cong(Nat, Nat, z => Nat.mul(24n, z), 0n, in.cached(256n, Lg.St.cells(st0), 16), Equal.sym(Nat, in.cached(256n, Lg.St.cells(st0), 16), 0n, eca0))
      +s1 = Lg.St.set(st0, Mc.R.il(), 11)
      +ec1 = Lg.cells.set(st0, Mc.R.il(), 11)
      +en1 = Lg.next.set(st0, Mc.R.il(), 11)
      +hfr1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.free()), Lg.Reg(st0, Mc.R.free()), Some{0}, in.set_reg_ne(st0, Mc.R.il(), 11, Mc.R.free(), {==}, {==}), {==})
      +hil1 = in.set_reg_eq(st0, Mc.R.il(), 11, {==})
      +ein1 = in.set_input(st0, Mc.R.il(), 11)
      +hh1 = Hp.h.set(x, st0, [], [Hp.Rt{11, 0n, Pg.Program.bytes(in.drop(n0, i))}], [], [], Mc.R.il(), 11, hh0, {==})
      +hcok1 = in.cok_set_reg(x, st0, [], Mc.R.il(), 11, hcok0)
      +hnreg1 = in.hi_hnreg(x, s1, [], in.get_HInfo(x, s1, [], 11, Pg.Program.bytes(in.drop(n0, i)), hfr1, hh1))
      +hrii = Equal.trans(Bool, Nat.is_lt(Mc.R.ii(), Lg.St.nregs(s1)), True{}, True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.ii(), z), Lg.St.nregs(s1), Mc.Mach.regs(), hnreg1), {==})
      +hev_sz = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Cr.Cir.Expr.size{}, s1), Some{Cr.Wasm.encode.len(Word(8n), i)}, Some{U32.from_nat(n0)},
        Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Cr.Cir.Expr.size{}, s1), Some{Cr.Wasm.encode.len(Word(8n), Lg.St.input(s1))}, Some{Cr.Wasm.encode.len(Word(8n), i)},
          in.eval_size_eq(s1), Equal.cong(List<&2, Word(8n)>, Maybe<&2, U32>, z => Some{Cr.Wasm.encode.len(Word(8n), z)}, Lg.St.input(s1), i, ein1)),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Cr.Wasm.encode.len(Word(8n), i), U32.from_nat(n0),
          Equal.sym(U32, U32.from_nat(n0), Cr.Wasm.encode.len(Word(8n), i), in.enc_len_from(Word(8n), i))))
      +s2 = Lg.St.set(s1, Mc.R.ii(), U32.from_nat(n0))
      +ec2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(s1), Lg.St.cells(st0), Lg.cells.set(s1, Mc.R.ii(), U32.from_nat(n0)), ec1)
      +en2 = Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), first, Lg.next.set(s1, Mc.R.ii(), U32.from_nat(n0)), en1)
      +hfr2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.free()), Lg.Reg(s1, Mc.R.free()), Some{0}, in.set_reg_ne(s1, Mc.R.ii(), U32.from_nat(n0), Mc.R.free(), hrii, {==}), hfr1)
      +hii2 = in.set_reg_eq(s1, Mc.R.ii(), U32.from_nat(n0), hrii)
      +hil2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.il()), Lg.Reg(s1, Mc.R.il()), Some{11}, in.set_reg_ne(s1, Mc.R.ii(), U32.from_nat(n0), Mc.R.il(), hrii, {==}), hil1)
      +ein2 = Equal.trans(List<&2, Word(8n)>, Lg.St.input(s2), Lg.St.input(s1), i, in.set_input(s1, Mc.R.ii(), U32.from_nat(n0)), ein1)
      +hh2 = Hp.h.set(x, s1, [], [Hp.Rt{11, 0n, Pg.Program.bytes(in.drop(n0, i))}], [], [], Mc.R.ii(), U32.from_nat(n0), hh1, {==})
      +hfvc2 = Equal.trans(U32, Hp.Fv(Lg.St.cells(s2), 11), Hp.Fv(Lg.St.cells(st0), 11), 0, Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fv(z, 11), Lg.St.cells(s2), Lg.St.cells(st0), ec2), hfv0)
      +hcz0_2 = Equal.trans(Bool, in.CacheZero0(Lg.St.cells(s2)), in.CacheZero0(Lg.St.cells(st0)), True{}, Equal.cong(Cr.Cir.Cells, Bool, z => in.CacheZero0(z), Lg.St.cells(s2), Lg.St.cells(st0), ec2), hcz0)
      +hcok2 = in.cok_set_reg(x, s1, [], Mc.R.ii(), U32.from_nat(n0), hcok1)
      +emul2 = Equal.cong(Cr.Cir.Cells, Nat, z => Nat.mul(24n, in.cached(256n, z, 16)), Lg.St.cells(st0), Lg.St.cells(s2), Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(st0), ec2))
      +ers2 = Equal.trans(Nat, R.Stat(s2), R.Stat(st0), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)),
        Equal.trans(Nat, R.Stat(s2), R.Stat(s1), R.Stat(st0), in.stat_set_reg(s1, Mc.R.ii(), U32.from_nat(n0)), in.stat_set_reg(st0, Mc.R.il(), 11)),
        Equal.trans(Nat, R.Stat(st0), Nat.mul(24n, in.cached(256n, Lg.St.cells(st0), 16)), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)), ers0, emul2))
      +evs2 = Equal.trans(Nat, 0n, Nat.mul(24n, in.cached(256n, Lg.St.cells(st0), 16)), Nat.mul(24n, in.cached(256n, Lg.St.cells(s2), 16)), evs0, emul2)
      +hnx2 = N.le_rw_l(U32.to_nat(first), U32.to_nat(Lg.St.next(s2)), Nat.add(U32.to_nat(first), Nat.mul(27n, Nat.sub(n0, n0))),
        Equal.sym(Nat, U32.to_nat(Lg.St.next(s2)), U32.to_nat(first), Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(s2), first, en2)),
        N.le_add_r(U32.to_nat(first), Nat.mul(27n, Nat.sub(n0, n0))))
      Lg.tot.of_wp(Mc.M.input(), st0, B,
        h => t => {R.MInv(x, R.Mode0(t), A.AS{False{}, Pg.Program.start(i), []}) &&
          Nat.is_le(R.Stat(R.Mode0(t)), 6144n) && U32.is_zero(Lg.St.reg(t, Mc.R.free())) == True{} : Bool},
        Lg.No,
        Lg.wp.set(Mc.R.il(), Mc.M.c(11), st0, B,
          h => t => Lg.WP(Mc.M.do([
            Mc.M.set(Mc.R.ii(), Cr.Cir.Expr.size{}),
            in.outer_while(),
            Mc.M.make(Mc.R.focus(), Mc.M.c(72), Mc.M.c(15), Mc.M.g(Mc.R.il()), Mc.M.c(0))]), B,
            k2 => y => {R.MInv(x, R.Mode0(y), A.AS{False{}, Pg.Program.start(i), []}) &&
              Nat.is_le(R.Stat(R.Mode0(y)), 6144n) && U32.is_zero(Lg.St.reg(y, Mc.R.free())) == True{} : Bool},
            j => y => h(j, y), t),
          Lg.No, 11, {==}, {==},
          Lg.wp.set(Mc.R.ii(), Cr.Cir.Expr.size{}, s1, B,
            h => t => Lg.WP(Mc.M.do([
              in.outer_while(),
              Mc.M.make(Mc.R.focus(), Mc.M.c(72), Mc.M.c(15), Mc.M.g(Mc.R.il()), Mc.M.c(0))]), B,
              k2 => y => {R.MInv(x, R.Mode0(y), A.AS{False{}, Pg.Program.start(i), []}) &&
                Nat.is_le(R.Stat(R.Mode0(y)), 6144n) && U32.is_zero(Lg.St.reg(y, Mc.R.free())) == True{} : Bool},
              j => y => h(j, y), t),
            Lg.No, U32.from_nat(n0), hev_sz, hrii,
            Lg.wp.of_tot(in.outer_while(), s2, B,
              h => t => Lg.WP(Mc.M.do([Mc.M.make(Mc.R.focus(), Mc.M.c(72), Mc.M.c(15), Mc.M.g(Mc.R.il()), Mc.M.c(0))]), B,
                k2 => y => {R.MInv(x, R.Mode0(y), A.AS{False{}, Pg.Program.start(i), []}) &&
                  Nat.is_le(R.Stat(R.Mode0(y)), 6144n) && U32.is_zero(Lg.St.reg(y, Mc.R.free())) == True{} : Bool},
                j => y => h(j, y), t),
              Lg.No,
              in.outer_loop(n0, x, i, first, len, s2, [], 11,
                t => Lg.WP(Mc.M.make(Mc.R.focus(), Mc.M.c(72), Mc.M.c(15), Mc.M.g(Mc.R.il()), Mc.M.c(0)), B,
                  k2 => y => {R.MInv(x, R.Mode0(y), A.AS{False{}, Pg.Program.start(i), []}) &&
                    Nat.is_le(R.Stat(R.Mode0(y)), 6144n) && U32.is_zero(Lg.St.reg(y, Mc.R.free())) == True{} : Bool},
                  Lg.No, t),
                elen, N.le_refl(n0),
                in.OutInv{hfr2, hii2, hil2, ein2, hh2, hfvc2, hcz0_2, hcok2, ers2, evs2, hnx2},
                s3 => L3 => cl3 => inv3 => in.finish_focus(x, i, first, s3, L3, cl3, inv3))))))

def R.input.spec(p, ds, i, m, k, len, pg, lim, first, rd, small, s):
  +x = I.Cx.of(ds, k, first)
  +st0 = I.St0(Mc.Mach.regs(), Mc.Img.cells(ds), first, k, pg, lim, i)
  +himg = I.img.start(p, ds, i, m, k, len, pg, lim, first, rd, small, s)
  fb = in.start_first_bounds(p, ds, i, m, k, len, pg, lim, first, rd, small, s)
  +hH0 = in.start_H(p, ds, i, m, k, len, pg, lim, first, rd, small, s)
  +h290 = in.img_le_290(x, Lg.St.cells(st0), himg)
  +himn = N.weaken(U32.to_nat(k), U32.to_nat(first),
    in.pair_fst(N.Le(1n+U32.to_nat(k), U32.to_nat(first)), N.Le(U32.to_nat(first), U32.to_nat(214748364)), fb))
  +fx = in.img_fixed_parts(U32.to_nat(k), x, Lg.St.cells(st0), in.img_fixed_of(x, Lg.St.cells(st0), himg))
  in.input_spec.of(p, ds, i, m, k, len, pg, lim, first, rd, small, s, in.init_root11.fx(x, st0, h290, himn, hH0, fx))

