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

def in.nat_mul_succ_r(k: Nat, +p: Nat) -> {Nat.mul(k, 1n+p) == Nat.add(k, Nat.mul(k, p)) : Nat}:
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

def in.wd_inc0(n: Nat, w: Word(n)) -> {Cmp.is_eq(Word.cmp(n, w, in.wones(n))) == Cmp.is_eq(Word.cmp(n, Word.inc(n, w), Word.zero(n))) : Bool}:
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

def in.len32_if(b: Bool, +n: U32, rest: List<&2, Word(8n)>, +v: U32, eb: {U32.is_eq(n, 4294967295) == b : Bool},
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
    case Con{_, r}:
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
def in.t20(x: Nat) -> Nat:
  Nat.add(N.D(4n, x), N.D(2n, x))

def in.t20_mul(x: Nat) -> {Nat.mul(x, 20n) == in.t20(x) : Nat}:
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

def in.t20_mono(+a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(in.t20(a), in.t20(b)):
  N.add_mono(N.D(4n, a), N.D(4n, b), N.D(2n, a), N.D(2n, b),
    N.double_mono(N.D(3n, a), N.D(3n, b), N.double_mono(N.D(2n, a), N.D(2n, b),
      N.double_mono(N.D(1n, a), N.D(1n, b), N.double_mono(a, b, h)))),
    N.double_mono(N.D(1n, a), N.D(1n, b), N.double_mono(a, b, h)))

def in.le_double(a: Nat) -> N.Le(a, Nat.double(a)):
  match a:
    case 0n:
      Unit{}
    case 1n+p:
      N.le_succ(p, Nat.double(p), in.le_double(p))

def in.shl1_nat(+w: Word(32n), h: N.Le(1n+Nat.double(Word.to_nat(32n, w)), N.D(32n, 1n))) ->
  {Word.to_nat(32n, Word.shl.put(32n, False{}, w)) == Nat.double(Word.to_nat(32n, w)) : Nat}:
  +ep = PH.H.put(32n, False{}, w)
  +pf = DIV.pout.f(PH.H.pout(32n, False{}, w), False{}, w, N.D(32n, 1n), Equal.cong(Nat, Nat, z => N.D(32n, z), PH.H.bn(True{}), 1n, {==}),
    N.D(31n, 1n), Equal.sym(Nat, N.D(32n, 1n), Nat.double(N.D(31n, 1n)), DIV.dsucc(31n, 1n)),
    in.le_odd_even_inv(Word.to_nat(32n, w), N.D(31n, 1n), h), {==})
  +ep0 = {(%pf : {Nat.add(Word.to_nat(32n, Word.shl.put(32n, False{}, w)), N.D(32n, PH.H.bn(_))) == Nat.double(Word.to_nat(32n, w)) : Nat}; ep) :
    {Nat.add(Word.to_nat(32n, Word.shl.put(32n, False{}, w)), 0n) == Nat.double(Word.to_nat(32n, w)) : Nat}}
  Equal.trans(Nat, Word.to_nat(32n, Word.shl.put(32n, False{}, w)), Nat.add(Word.to_nat(32n, Word.shl.put(32n, False{}, w)), 0n),
    Nat.double(Word.to_nat(32n, w)),
    Equal.sym(Nat, Nat.add(Word.to_nat(32n, Word.shl.put(32n, False{}, w)), 0n), Word.to_nat(32n, Word.shl.put(32n, False{}, w)),
      N.add_zero(Word.to_nat(32n, Word.shl.put(32n, False{}, w)))),
    ep0)

def in.u32_shl1(+x: U32, h: N.Le(1n+Nat.double(U32.to_nat(x)), N.D(32n, 1n))) ->
  {U32.to_nat(U32.shl(x)) == Nat.double(U32.to_nat(x)) : Nat}:
  match x:
    case U32{w}:
      in.shl1_nat(w, h)

def in.shln_nat(+s: Nat, +x: U32, h: N.Le(1n+N.D(s, U32.to_nat(x)), N.D(32n, 1n))) ->
  {U32.to_nat(U32.shln(x, s)) == N.D(s, U32.to_nat(x)) : Nat}:
  match s:
    case 0n:
      {==}
    case 1n+p:
      +ih = in.shln_nat(p, x, N.le_trans(1n+N.D(p, U32.to_nat(x)), 1n+Nat.double(N.D(p, U32.to_nat(x))), N.D(32n, 1n),
        in.le_double(N.D(p, U32.to_nat(x))), h))
      +h2 = N.le_rw_l(1n+Nat.double(N.D(p, U32.to_nat(x))), 1n+Nat.double(U32.to_nat(U32.shln(x, p))), N.D(32n, 1n),
        Equal.cong(Nat, Nat, z => 1n+Nat.double(z), N.D(p, U32.to_nat(x)), U32.to_nat(U32.shln(x, p)),
          Equal.sym(Nat, U32.to_nat(U32.shln(x, p)), N.D(p, U32.to_nat(x)), ih)), h)
      Equal.trans(Nat, U32.to_nat(U32.shl(U32.shln(x, p))), Nat.double(U32.to_nat(U32.shln(x, p))), Nat.double(N.D(p, U32.to_nat(x))),
        in.u32_shl1(U32.shln(x, p), h2),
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

def in.u32_add_nat(+a: U32, +b: U32, h: N.Le(1n+Nat.add(U32.to_nat(a), U32.to_nat(b)), N.D(32n, 1n))) ->
  {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  match a b:
    case U32{+aw} U32{+bw}:
      in.u32_add_nat.go(PH.H.cout(32n, aw, bw, False{}), Word.to_nat(32n, aw), Word.to_nat(32n, bw),
        Word.to_nat(32n, Word.adc(32n, aw, bw, False{}, False{})), N.D(32n, 1n),
        Equal.cong(Nat, Nat, z => N.D(32n, z), PH.H.bn(True{}), 1n, {==}), h, PH.H.adc(32n, aw, bw, False{}))

# Cir.at(c) == 20 * c for c <= 214748364 (since 20 * 214748364 = 4294967280 < 2^32)
def in.cir_at_nat(+c: U32, h: N.Le(U32.to_nat(c), U32.to_nat(214748364))) -> {U32.to_nat(Cr.Cir.at(c)) == in.t20(U32.to_nat(c)) : Nat}:
  +h20 = N.le_trans(1n+in.t20(U32.to_nat(c)), 1n+in.t20(U32.to_nat(214748364)), N.D(32n, 1n), in.t20_mono(U32.to_nat(c), U32.to_nat(214748364), h), Unit{})
  +h4 = N.le_trans(1n+N.D(4n, U32.to_nat(c)), 1n+in.t20(U32.to_nat(c)), N.D(32n, 1n), N.le_add_r(N.D(4n, U32.to_nat(c)), N.D(2n, U32.to_nat(c))), h20)
  +h2 = N.le_trans(1n+N.D(2n, U32.to_nat(c)), 1n+in.t20(U32.to_nat(c)), N.D(32n, 1n), N.le_add_l(N.D(4n, U32.to_nat(c)), N.D(2n, U32.to_nat(c))), h20)
  +e4 = in.shln_nat(4n, c, h4)
  +e2 = in.shln_nat(2n, c, h2)
  +ha = N.le_rw_l(1n+in.t20(U32.to_nat(c)), 1n+Nat.add(U32.to_nat(U32.shln(c, 4n)), U32.to_nat(U32.shln(c, 2n))), N.D(32n, 1n),
    Equal.cong(Nat, Nat, z => 1n+z, in.t20(U32.to_nat(c)), Nat.add(U32.to_nat(U32.shln(c, 4n)), U32.to_nat(U32.shln(c, 2n))),
      Equal.trans(Nat, Nat.add(N.D(4n, U32.to_nat(c)), N.D(2n, U32.to_nat(c))),
        Nat.add(U32.to_nat(U32.shln(c, 4n)), N.D(2n, U32.to_nat(c))),
        Nat.add(U32.to_nat(U32.shln(c, 4n)), U32.to_nat(U32.shln(c, 2n))),
        Equal.cong(Nat, Nat, z => Nat.add(z, N.D(2n, U32.to_nat(c))), N.D(4n, U32.to_nat(c)), U32.to_nat(U32.shln(c, 4n)),
          Equal.sym(Nat, U32.to_nat(U32.shln(c, 4n)), N.D(4n, U32.to_nat(c)), e4)),
        Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(U32.shln(c, 4n)), z), N.D(2n, U32.to_nat(c)), U32.to_nat(U32.shln(c, 2n)),
          Equal.sym(Nat, U32.to_nat(U32.shln(c, 2n)), N.D(2n, U32.to_nat(c)), e2)))), h20)
  Equal.trans(Nat, U32.to_nat(Cr.Cir.at(c)), Nat.add(U32.to_nat(U32.shln(c, 4n)), U32.to_nat(U32.shln(c, 2n))), in.t20(U32.to_nat(c)),
    in.u32_add_nat(U32.shln(c, 4n), U32.shln(c, 2n), ha),
    Equal.trans(Nat, Nat.add(U32.to_nat(U32.shln(c, 4n)), U32.to_nat(U32.shln(c, 2n))),
      Nat.add(N.D(4n, U32.to_nat(c)), U32.to_nat(U32.shln(c, 2n))), in.t20(U32.to_nat(c)),
      Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(U32.shln(c, 2n))), U32.to_nat(U32.shln(c, 4n)), N.D(4n, U32.to_nat(c)), e4),
      Equal.cong(Nat, Nat, z => Nat.add(N.D(4n, U32.to_nat(c)), z), U32.to_nat(U32.shln(c, 2n)), N.D(2n, U32.to_nat(c)), e2)))

# Div by 20: q = U32.div(x, 20) satisfies q * 20 + r = x with r < 20
def in.mul20_lt_inv(a: Nat, b: Nat, h: N.Le(1n+Nat.mul(a, 20n), Nat.mul(b, 20n))) -> N.Le(1n+a, b):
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

def in.div20_bounds(+x: U32) ->
  &r:Nat -> {Nat.add(Nat.mul(U32.to_nat(U32.div(x, 20)), 20n), r) == U32.to_nat(x) : Nat} & N.Le(1n+r, 20n):
  match x:
    case U32{+xw}:
      in.div20_bounds.of(xw, DIV.dm(32n, xw, 20, N.D(32n, 1n), Equal.cong(Nat, Nat, z => N.D(32n, z), PH.H.bn(True{}), 1n, {==}),
        N.D(31n, 1n), Equal.sym(Nat, N.D(32n, 1n), Nat.double(N.D(31n, 1n)), DIV.dsucc(31n, 1n)), Unit{}, Unit{}))

# first bounds: k < first and first <= 214748364
def in.first_bounds.f(+k: U32, +E: U32, +first: U32,
  +hk214: N.Le(1n+U32.to_nat(k), U32.to_nat(214748364)),
  +einc_k: {U32.to_nat(U32.inc(k)) == 1n+U32.to_nat(k) : Nat},
  +hEmax: N.Le(U32.to_nat(E), U32.to_nat(4294967280)),
  +eb: {U32.is_ge(Cr.Cir.at(U32.inc(k)), E) == False{} : Bool},
  +ef: {first == U32.inc(U32.div(U32.sub(E, 1), 20)) : U32},
  db: &r:Nat -> {Nat.add(Nat.mul(U32.to_nat(U32.div(U32.sub(E, 1), 20)), 20n), r) == U32.to_nat(U32.sub(E, 1)) : Nat} & N.Le(1n+r, 20n)) ->
  N.Le(1n+U32.to_nat(k), U32.to_nat(first)) & N.Le(U32.to_nat(first), U32.to_nat(214748364)):
  (+r, (+eqr, +hr20)) = db
  +hlt = in.u32_nge_nat(Cr.Cir.at(U32.inc(k)), E, eb)
  +h1E = N.le_trans(1n, 1n+U32.to_nat(Cr.Cir.at(U32.inc(k))), U32.to_nat(E), N.le_zero(U32.to_nat(Cr.Cir.at(U32.inc(k)))), hlt)
  +esub = DIV.sub.nat(E, 1, h1E)
  +q = U32.div(U32.sub(E, 1), 20)
  +eqE1 = Equal.trans(Nat, Nat.add(Nat.mul(U32.to_nat(q), 20n), r), U32.to_nat(U32.sub(E, 1)), Nat.sub(U32.to_nat(E), 1n), eqr, esub)
  +eE = Equal.trans(Nat, 1n+Nat.add(Nat.mul(U32.to_nat(q), 20n), r), 1n+Nat.sub(U32.to_nat(E), 1n), U32.to_nat(E),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.mul(U32.to_nat(q), 20n), r), Nat.sub(U32.to_nat(E), 1n), eqE1),
    in.nat_add_1_sub_1(U32.to_nat(E), h1E))
  +h_q20_lt = N.le_trans(1n+Nat.mul(U32.to_nat(q), 20n), 1n+Nat.add(Nat.mul(U32.to_nat(q), 20n), r), Nat.mul(U32.to_nat(214748364), 20n),
    N.le_add_r(Nat.mul(U32.to_nat(q), 20n), r),
    N.le_rw_l(U32.to_nat(E), 1n+Nat.add(Nat.mul(U32.to_nat(q), 20n), r), Nat.mul(U32.to_nat(214748364), 20n),
      Equal.sym(Nat, 1n+Nat.add(Nat.mul(U32.to_nat(q), 20n), r), U32.to_nat(E), eE),
      N.le_rw_r(U32.to_nat(E), U32.to_nat(4294967280), Nat.mul(U32.to_nat(214748364), 20n),
        Equal.sym(Nat, Nat.mul(U32.to_nat(214748364), 20n), U32.to_nat(4294967280),
          Equal.trans(Nat, Nat.mul(U32.to_nat(214748364), 20n), in.t20(U32.to_nat(214748364)), U32.to_nat(4294967280),
            in.t20_mul(U32.to_nat(214748364)), {==})),
        hEmax)))
  +hq_lt = in.mul20_lt_inv(U32.to_nat(q), U32.to_nat(214748364), h_q20_lt)
  +einc_q = in.u32_inc_nat(q, 214748364, hq_lt)
  +ef_q = Equal.trans(Nat, U32.to_nat(first), U32.to_nat(U32.inc(q)), 1n+U32.to_nat(q),
    Equal.cong(U32, Nat, z => U32.to_nat(z), first, U32.inc(q), ef), einc_q)
  +eat = Equal.trans(Nat, U32.to_nat(Cr.Cir.at(U32.inc(k))), in.t20(U32.to_nat(U32.inc(k))), Nat.mul(1n+U32.to_nat(k), 20n),
    in.cir_at_nat(U32.inc(k), N.le_rw_l(1n+U32.to_nat(k), U32.to_nat(U32.inc(k)), U32.to_nat(214748364),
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
   N.le_rw_l(1n+U32.to_nat(q), U32.to_nat(first), U32.to_nat(214748364), Equal.sym(Nat, U32.to_nat(first), 1n+U32.to_nat(q), ef_q), hq_lt))

def in.first_bounds.of(b: Bool, +k: U32, +E: U32, +first: U32,
  +hkM: N.Le(1n+U32.to_nat(k), U32.to_nat(67108864)),
  +hEmax: N.Le(U32.to_nat(E), U32.to_nat(4294967280)),
  +eb: {U32.is_ge(Cr.Cir.at(U32.inc(k)), E) == b : Bool},
  +ef: {first == Bool.pick(U32, b, U32.inc(k), U32.inc(U32.div(U32.sub(E, 1), 20))) : U32}) ->
  N.Le(1n+U32.to_nat(k), U32.to_nat(first)) & N.Le(U32.to_nat(first), U32.to_nat(214748364)):
  match b:
    case True{}:
      +hk214 = N.le_trans(1n+U32.to_nat(k), U32.to_nat(67108864), U32.to_nat(214748364), hkM, Unit{})
      +einc_k = in.u32_inc_nat(k, 214748364, hk214)
      +ef2 = Equal.trans(Nat, U32.to_nat(first), U32.to_nat(U32.inc(k)), 1n+U32.to_nat(k),
        Equal.cong(U32, Nat, z => U32.to_nat(z), first, U32.inc(k), ef), einc_k)
      (N.le_rw_r(1n+U32.to_nat(k), 1n+U32.to_nat(k), U32.to_nat(first), Equal.sym(Nat, U32.to_nat(first), 1n+U32.to_nat(k), ef2),
         N.le_refl(1n+U32.to_nat(k))),
       N.le_rw_l(1n+U32.to_nat(k), U32.to_nat(first), U32.to_nat(214748364), Equal.sym(Nat, U32.to_nat(first), 1n+U32.to_nat(k), ef2), hk214))
    case False{}:
      +hk214 = N.le_trans(1n+U32.to_nat(k), U32.to_nat(67108864), U32.to_nat(214748364), hkM, Unit{})
      +einc_k = in.u32_inc_nat(k, 214748364, hk214)
      in.first_bounds.f(k, E, first, hk214, einc_k, hEmax, eb, ef, in.div20_bounds(U32.sub(E, 1)))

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
  in.first_bounds.of(U32.is_ge(Cr.Cir.at(U32.inc(k)), E), k, E, first, hkM, hEmax, {==}, ef)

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
def in.load_before(cs: List<&2, Cr.Cir.Cell>, +idx: U32, +m: Cr.Cir.Cells, +c: U32,
  +hb: N.Le(Nat.add(U32.to_nat(idx), List.length(&2, Cr.Cir.Cell, cs)), U32.to_nat(214748364)),
  +hlt: N.Le(1n+U32.to_nat(c), U32.to_nat(idx))) ->
  {Cr.Cir.Cells.get(Cr.Cir.load(cs, idx, m), c) == Cr.Cir.Cells.get(m, c) : Cr.Cir.Cell}:
  match cs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hsum = N.le_rw_l(Nat.add(U32.to_nat(idx), 1n+List.length(&2, Cr.Cir.Cell, rest)),
        1n+Nat.add(U32.to_nat(idx), List.length(&2, Cr.Cir.Cell, rest)), U32.to_nat(214748364),
        N.add_succ_r(U32.to_nat(idx), List.length(&2, Cr.Cir.Cell, rest)), hb)
      +hidx = N.le_trans(1n+U32.to_nat(idx), 1n+Nat.add(U32.to_nat(idx), List.length(&2, Cr.Cir.Cell, rest)), U32.to_nat(214748364),
        N.le_add_r(U32.to_nat(idx), List.length(&2, Cr.Cir.Cell, rest)), hsum)
      +einc = in.u32_inc_nat(idx, 214748364, hidx)
      +hb2 = N.le_rw_l(1n+Nat.add(U32.to_nat(idx), List.length(&2, Cr.Cir.Cell, rest)),
        Nat.add(U32.to_nat(U32.inc(idx)), List.length(&2, Cr.Cir.Cell, rest)), U32.to_nat(214748364),
        Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, Cr.Cir.Cell, rest)), 1n+U32.to_nat(idx), U32.to_nat(U32.inc(idx)),
          Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), einc)), hsum)
      +hlt2 = N.le_rw_r(1n+U32.to_nat(c), 1n+U32.to_nat(idx), U32.to_nat(U32.inc(idx)),
        Equal.sym(Nat, U32.to_nat(U32.inc(idx)), 1n+U32.to_nat(idx), einc), N.le_succ(1n+U32.to_nat(c), U32.to_nat(idx), hlt))
      +hne = in.u32_ne_of_gt(idx, c, hlt)
      Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.load(rest, U32.inc(idx), Cr.Cir.Cells.set(m, idx, x)), c),
        Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, idx, x), c), Cr.Cir.Cells.get(m, c),
        in.load_before(rest, U32.inc(idx), Cr.Cir.Cells.set(m, idx, x), c, hb2, hlt2),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, idx, x), c),
          Bool.pick(Cr.Cir.Cell, U32.is_eq(idx, c), x, Cr.Cir.Cells.get(m, c)), Cr.Cir.Cells.get(m, c),
          Lg.cells.get_set(m, idx, x, c),
          Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, x, Cr.Cir.Cells.get(m, c)), U32.is_eq(idx, c), False{}, hne)))

def in.blank_len(n: Nat, acc: List<&2, Cr.Cir.Cell>) ->
  {List.length(&2, Cr.Cir.Cell, Mc.Img.blank(n, acc)) == Nat.add(n, List.length(&2, Cr.Cir.Cell, acc)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.blank(p, acc)), Nat.add(p, List.length(&2, Cr.Cir.Cell, acc)),
        in.blank_len(p, acc))

def in.load_blank_go(n: Nat, +idx: U32, +rest: List<&2, Cr.Cir.Cell>, +m: Cr.Cir.Cells, +c: U32,
  +hb: N.Le(Nat.add(U32.to_nat(idx), Nat.add(n, List.length(&2, Cr.Cir.Cell, rest))), U32.to_nat(214748364)),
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
        1n+Nat.add(U32.to_nat(idx), Nat.add(p, List.length(&2, Cr.Cir.Cell, rest))), U32.to_nat(214748364),
        N.add_succ_r(U32.to_nat(idx), Nat.add(p, List.length(&2, Cr.Cir.Cell, rest))), hb)
      +hidx = N.le_trans(1n+U32.to_nat(idx), 1n+Nat.add(U32.to_nat(idx), Nat.add(p, List.length(&2, Cr.Cir.Cell, rest))), U32.to_nat(214748364),
        N.le_add_r(U32.to_nat(idx), Nat.add(p, List.length(&2, Cr.Cir.Cell, rest))), hsum)
      +einc = in.u32_inc_nat(idx, 214748364, hidx)
      +hb2 = N.le_rw_l(1n+Nat.add(U32.to_nat(idx), Nat.add(p, List.length(&2, Cr.Cir.Cell, rest))),
        Nat.add(U32.to_nat(U32.inc(idx)), Nat.add(p, List.length(&2, Cr.Cir.Cell, rest))), U32.to_nat(214748364),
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
            Nat.add(U32.to_nat(U32.inc(idx)), List.length(&2, Cr.Cir.Cell, Mc.Img.blank(p, rest))), U32.to_nat(214748364),
            Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(U32.inc(idx)), z), Nat.add(p, List.length(&2, Cr.Cir.Cell, rest)),
              List.length(&2, Cr.Cir.Cell, Mc.Img.blank(p, rest)),
              Equal.sym(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.blank(p, rest)), Nat.add(p, List.length(&2, Cr.Cir.Cell, rest)),
                in.blank_len(p, rest))), hb2)
          Equal.trans(Cr.Cir.Cell,
            Cr.Cir.Cells.get(Cr.Cir.load(Mc.Img.blank(p, rest), U32.inc(idx), Cr.Cir.Cells.set(m, idx, Cr.Cir.Cell.zero())), c),
            Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, idx, Cr.Cir.Cell.zero()), c), Cr.Cir.Cell.zero(),
            in.load_before(Mc.Img.blank(p, rest), U32.inc(idx), Cr.Cir.Cells.set(m, idx, Cr.Cir.Cell.zero()), c, hb_bl, hclt),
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
          in.load_blank_go(p, U32.inc(idx), rest, Cr.Cir.Cells.set(m, idx, Cr.Cir.Cell.zero()), c, hb2, hlo2, hhi2))

def in.load_blank(+p: List<&2, Word(8n)>, +ds: List<&2, Bk.Def>,
  +rd: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>},
  +small: {Mc.Img.small(p, 0) == True{} : Bool},
  +c: U32, +hlo: N.Le(16n, U32.to_nat(c)), +hhi: N.Le(1n+U32.to_nat(c), 272n)) ->
  {Cr.Cir.Cells.get(Cr.Cir.load(Mc.Img.cells(ds), 1, Cr.Cir.Cells.none{}), c) == Cr.Cir.Cell.zero() : Cr.Cir.Cell}:
  +es = Mc.Img.defs(ds, Mc.I.book())
  +ids = Mc.Img.ids(Mc.Img.known(Mc.Img.names.defs(ds)), 0, Mc.Img.Trie.none{})
  +bds = Mc.Img.bodies(ds, ids, Mc.Img.refs(es, Mc.Img.Trie.none{}), Mc.I.book())
  +hsm = MO.lt_le(List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)), U32.to_nat(67108864), PG.img.small.nat(p, ds, rd, small))
  # |Img.cells(ds)| = 15 + (256 + |Img.table(bds)|)
  +elen = Equal.trans(Nat, List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)),
    15n+List.length(&2, Cr.Cir.Cell, Mc.Img.blank(256n, Mc.Img.table(bds))),
    15n+Nat.add(256n, List.length(&2, Cr.Cir.Cell, Mc.Img.table(bds))),
    {==},
    Equal.cong(Nat, Nat, z => 15n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.blank(256n, Mc.Img.table(bds))),
      Nat.add(256n, List.length(&2, Cr.Cir.Cell, Mc.Img.table(bds))), in.blank_len(256n, Mc.Img.table(bds))))
  +hb = N.le_trans(Nat.add(16n, Nat.add(256n, List.length(&2, Cr.Cir.Cell, Mc.Img.table(bds)))),
    U32.to_nat(67108864), U32.to_nat(214748364),
    N.le_rw_l(1n+List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)),
      16n+Nat.add(256n, List.length(&2, Cr.Cir.Cell, Mc.Img.table(bds))), U32.to_nat(67108864),
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Cell, Mc.Img.cells(ds)),
        15n+Nat.add(256n, List.length(&2, Cr.Cir.Cell, Mc.Img.table(bds))), elen), hsm),
    Unit{})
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
    c, hb, hlo, hhi)

def R.input.spec(p, ds, i, m, k, len, pg, lim, first, rd, small, s):
  ?TODO
