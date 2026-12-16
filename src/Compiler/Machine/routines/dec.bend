# compiler: layer B4, the proofs of dec.spec, release_arg.spec and release_all.spec
# =================================================================================
#
# One def per law (the cascade of M.dec: one tot.while on the list fl (each
# cell on it has count 0, is live, and is no longer held); release.arg and
# release.all from it).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ./spec.bend as R
# import ../logic/impl.bend as LgP
# import ../header/impl.bend as HsP
# import ../canon/impl.bend as CP
# import ../am/impl.bend as AP
# import ../heap/view.bend as HpV
# import ../heap/count.bend as HpC
# import ../image/impl.bend as IP

# =============================================================================
# Section 1: Basic Bool, Nat, U32, List, Cells, State, Cir.eval helpers
# =============================================================================

def dec.fromT(b: Bool, h: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, h)

def dec.or_fl(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      h

def dec.or_fr(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.bool.tf({b == False{} : Bool}, h)

def dec.or_elim(a: Bool, b: Bool, -G: Type, +h: {Bool.or(a, b) == True{} : Bool},
  fa: @+ha: {a == True{} : Bool} -> G, fb: @+hb: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      fa({==})
    case False{}:
      fb(h)

def dec.not_f_inv(a: Bool, +h: {Bool.not(a) == False{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.bool.tf({False{} == True{} : Bool}, h)

def dec.some_eq(-A: Data, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, a), Some{a}, Some{b}, e)

def dec.none_ne_some(-A: Data, -G: Type, +a: A, +e: {None{} == Some{a} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%e : K.maybe.T(A, _); Unit{}))

# Nat helpers
# -----------

def dec.nat_add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, N.add_zero(b))
    case 1n+p:
      %Equal.sym(Nat, Nat.add(p, b), Nat.add(b, p), dec.nat_add_comm(p, b)) : {1n+_ == Nat.add(b, 1n+p) : Nat}
      Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), N.add_succ_r(b, p))

def dec.nat_add_assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), dec.nat_add_assoc(p, b, c))

def dec.nat_le_refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  dec.fromT(Nat.is_le(a, a), N.le_refl(a))

def dec.nat_le_trans(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool},
  +h2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  dec.fromT(Nat.is_le(a, c), N.le_trans(a, b, c, N.toLe(a, b, h1), N.toLe(b, c, h2)))

def dec.nat_add_le(+a: Nat, +b: Nat, +c: Nat, +d: Nat,
  h1: N.Le(a, b), h2: N.Le(c, d)) -> N.Le(Nat.add(a, c), Nat.add(b, d)):
  match a b:
    case 0n 0n:
      h2
    case 0n 1n+q:
      N.le_trans(c, d, 1n+Nat.add(q, d), h2, N.weaken(d, Nat.add(q, d),
        N.le_rw_r(Nat.add(d, q), Nat.add(q, d), d, dec.nat_add_comm(d, q), N.le_add_r(d, q))))
    case 1n+p 0n:
      Empty.absurd(N.Le(1n+Nat.add(p, c), d), h1)
    case 1n+p 1n+q:
      dec.nat_add_le(p, q, c, d, h1, h2)

def dec.nat_zero_add_l(a: Nat, +b: Nat, +h: {Nat.add(a, b) == 0n : Nat}) -> {a == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      K.bool.ff({1n+p == 0n : Nat}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+Nat.add(p, b), 0n, h))

def dec.nat_zero_add_r(a: Nat, +b: Nat, +h: {Nat.add(a, b) == 0n : Nat}) -> {b == 0n : Nat}:
  match a:
    case 0n:
      h
    case 1n+p:
      K.bool.ff({b == 0n : Nat}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+Nat.add(p, b), 0n, h))

def dec.nat_succ_inj(+a: Nat, +b: Nat, +h: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), 1n+a, 1n+b, h)

def dec.nat_sub_le(a: Nat, b: Nat) -> N.Le(Nat.sub(a, b), a):
  match a b:
    case 0n _:
      N.le_zero(0n)
    case 1n+p 0n:
      N.le_refl(1n+p)
    case 1n+p 1n+q:
      N.weaken(Nat.sub(p, q), p, dec.nat_sub_le(p, q))

def dec.nat_le_succ_of_lt(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      K.bool.ff(N.Le(1n, 0n), h)
    case 0n 1n+q:
      N.le_zero(q)
    case 1n+p 0n:
      K.bool.ff(N.Le(2n+p, 0n), h)
    case 1n+p 1n+q:
      dec.nat_le_succ_of_lt(p, q, h)

def dec.nat_lt_of_le_succ(a: Nat, b: Nat, h: N.Le(1n+a, b)) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 1n+p 1n+q:
      dec.nat_lt_of_le_succ(p, q, h)

def dec.nat_add_cancel_l(a: Nat, +b: Nat, +c: Nat, +h: {Nat.add(a, b) == Nat.add(a, c) : Nat}) -> {b == c : Nat}:
  match a:
    case 0n:
      h
    case 1n+p:
      dec.nat_add_cancel_l(p, b, c, dec.nat_succ_inj(Nat.add(p, b), Nat.add(p, c), h))

def dec.nat_lt_le(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool},
  +h2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  dec.nat_lt_of_le_succ(a, c, N.le_trans(1n+a, b, c, dec.nat_le_succ_of_lt(a, b, h1), N.toLe(b, c, h2)))

# U32 helpers
# -----------

def dec.cmp_eq_bit(ab: Bool, bb: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(ab, bb, c)) == True{} : Bool}) ->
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

def dec.cmp_eq_tail(ab: Bool, bb: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(ab, bb, c)) == True{} : Bool}) ->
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

def dec.word_eq_ok(+n: Nat, +a: Word(n), +b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) ->
  {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +eb = dec.cmp_eq_bit(ab, bb, Word.cmp(p, at, bt), h)
          +et = dec.word_eq_ok(p, at, bt, dec.cmp_eq_tail(ab, bb, Word.cmp(p, at, bt), h))
          %eb : {WCon{ab, at} == WCon{_, bt} : Word(1n+p)}
          %et : {WCon{ab, at} == WCon{ab, _} : Word(1n+p)}
          {==}

def dec.u32_eq_ok(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{aw} U32{bw}:
      Equal.cong(Word(32n), U32, w => U32{w}, aw, bw, dec.word_eq_ok(32n, aw, bw, h))

def dec.word_cmp_refl(+n: Nat, a: Word(n)) -> {Word.cmp(n, a, a) == EQ{} : Cmp}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          %Equal.sym(Cmp, Word.cmp(p, at, at), EQ{}, dec.word_cmp_refl(p, at)) :
            {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
          {==}
        case WCon{True{}, +at}:
          %Equal.sym(Cmp, Word.cmp(p, at, at), EQ{}, dec.word_cmp_refl(p, at)) :
            {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
          {==}

def dec.u32_eq_refl(a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{w}:
      Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, w, w), EQ{}, dec.word_cmp_refl(32n, w))

def dec.u32_eq_sym(+a: U32, +b: U32) -> {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool}:
  K.bool.case(U32.is_eq(a, b), {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool},
    ht => (
      +e = dec.u32_eq_ok(a, b, ht)
      %Equal.sym(U32, a, b, e) : {U32.is_eq(_, b) == U32.is_eq(b, _) : Bool}
      {==}),
    hf => (
      K.bool.case(U32.is_eq(b, a), {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool},
        ht2 => (
          +e = dec.u32_eq_ok(b, a, ht2)
          K.bool.tf2({U32.is_eq(a, b) == U32.is_eq(b, a) : Bool}, U32.is_eq(a, b),
            Equal.trans(Bool, U32.is_eq(a, b), U32.is_eq(b, b), True{},
              Equal.cong(U32, Bool, z => U32.is_eq(z, b), a, b, Equal.sym(U32, b, a, e)), dec.u32_eq_refl(b)), hf)),
        hf2 => Equal.trans(Bool, U32.is_eq(a, b), False{}, U32.is_eq(b, a), hf, Equal.sym(Bool, U32.is_eq(b, a), False{}, hf2)))))

def dec.u32_ne_sym(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(b, a), U32.is_eq(a, b), False{}, Equal.sym(Bool, U32.is_eq(a, b), U32.is_eq(b, a), dec.u32_eq_sym(a, b)), h)

def dec.cmp_lt_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: N.T(Cmp.is_lt(c))) -> N.Le(1n+x, y):
  match c:
    case LT{}:
      h
    case EQ{}:
      Empty.absurd(N.Le(1n+x, y), e)
    case GT{}:
      Empty.absurd(N.Le(1n+x, y), e)

def dec.cmp_le_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: N.T(Cmp.is_le(c))) -> N.Le(x, y):
  match c:
    case LT{}:
      N.weaken(x, y, h)
    case EQ{}:
      N.le_rw_r(x, y, x, h, N.le_refl(x))
    case GT{}:
      Empty.absurd(N.Le(x, y), e)

def dec.u32_lt_nat(+a: U32, +b: U32, +e: {U32.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  dec.cmp_lt_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_lt(a, b), e))

def dec.u32_le_nat(+a: U32, +b: U32, +e: {U32.is_le(a, b) == True{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  dec.cmp_le_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_le(a, b), e))

def dec.cmp_lt_of_nat(c: Cmp, +x: Nat, +y: Nat, hr: N.Rel(c, x, y), h: N.Le(1n+x, y)) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(y, x, 1n+x, Equal.sym(Nat, x, y, hr), h)))
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_trans(1n+x, y, x, h, N.weaken(y, x, hr))))

def dec.cmp_le_of_nat(c: Cmp, +x: Nat, +y: Nat, hr: N.Rel(c, x, y), h: N.Le(x, y)) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, hr, h)))

def dec.cmp_eq_of_nat(c: Cmp, +x: Nat, +y: Nat, hr: N.Rel(c, x, y), h: {x == y : Nat}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(y, x, 1n+x, Equal.sym(Nat, x, y, h), hr)))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_rw_r(x, y, 1n+y, h, hr)))

def dec.u32_eq_of_nat(+a: U32, +b: U32, +h: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  dec.u32_eq_ok(a, b, dec.cmp_eq_of_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h))

def dec.u32_lt_of_nat(+a: U32, +b: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) -> {U32.is_lt(a, b) == True{} : Bool}:
  dec.cmp_lt_of_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def dec.u32_le_of_nat(+a: U32, +b: U32, h: N.Le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_le(a, b) == True{} : Bool}:
  dec.cmp_le_of_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def dec.u32_lt_le_trans(+a: U32, +b: U32, +c: U32, +h1: {U32.is_lt(a, b) == True{} : Bool},
  +h2: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  dec.u32_lt_of_nat(a, c, N.le_trans(1n+U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
    dec.u32_lt_nat(a, b, h1), dec.u32_le_nat(b, c, h2)))

def dec.u32_le_lt_trans(+a: U32, +b: U32, +c: U32, +h1: {U32.is_le(a, b) == True{} : Bool},
  +h2: {U32.is_lt(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  dec.u32_lt_of_nat(a, c, N.le_trans(1n+U32.to_nat(a), 1n+U32.to_nat(b), U32.to_nat(c),
    dec.u32_le_nat(a, b, h1), dec.u32_lt_nat(b, c, h2)))

def dec.u32_le_trans(+a: U32, +b: U32, +c: U32, +h1: {U32.is_le(a, b) == True{} : Bool},
  +h2: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  dec.u32_le_of_nat(a, c, N.le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
    dec.u32_le_nat(a, b, h1), dec.u32_le_nat(b, c, h2)))

def dec.u32_lt_ne_zero(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_zero(b) == False{} : Bool}:
  K.bool.case(U32.is_zero(b), {U32.is_zero(b) == False{} : Bool},
    ht => (
      +eb = K.u32.is_zero_t(b, ht)
      +h1 = dec.u32_lt_nat(a, b, h)
      +h2 = N.le_rw_r(U32.to_nat(b), 0n, 1n+U32.to_nat(a), Equal.cong(U32, Nat, z => U32.to_nat(z), b, 0, eb), h1)
      Empty.absurd({U32.is_zero(b) == False{} : Bool}, h2)),
    hf => hf)

# Word / U32 subtraction by 1 when nonzero
def dec.adc_zero_t(+n: Nat, a: Word(n)) -> {Word.adc(n, a, N.ones(n, 0n), True{}, True{}) == a : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, at, N.ones(p, 0n), True{}, True{}), at, dec.adc_zero_t(p, at))
        case WCon{True{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, at, N.ones(p, 0n), True{}, True{}), at, dec.adc_zero_t(p, at))

def dec.nat_double_succ_inv(a: Nat, +k: Nat, +h: {Nat.double(a) == 1n+k : Nat}) ->
  &m:Nat -> {a == 1n+m : Nat}:
  match a:
    case 0n:
      K.bool.ff(&m:Nat -> {0n == 1n+m : Nat}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 1n+k), 0n, 1n+k, h))
    case 1n+m:
      (m, {==})

def dec.adc_sub1_f(+p: Nat, +at: Word(p), +k: Nat, +h: {Nat.double(Word.to_nat(p, at)) == 1n+k : Nat},
  pr: &m:Nat -> {Word.to_nat(p, at) == 1n+m : Nat},
  ih: @+m:Nat -> @+em:{Word.to_nat(p, at) == 1n+m : Nat} -> {Word.to_nat(p, Word.adc(p, at, N.ones(p, 0n), True{}, False{})) == m : Nat}) ->
  {1n+Nat.double(Word.to_nat(p, Word.adc(p, at, N.ones(p, 0n), True{}, False{}))) == k : Nat}:
  match pr:
    case (+m, +em):
      +e1 = Equal.cong(Nat, Nat, z => 1n+Nat.double(z),
        Word.to_nat(p, Word.adc(p, at, N.ones(p, 0n), True{}, False{})), m, ih(m, em))
      +e2 = Equal.trans(Nat, 2n+Nat.double(m), Nat.double(Word.to_nat(p, at)), 1n+k,
        Equal.cong(Nat, Nat, z => Nat.double(z), 1n+m, Word.to_nat(p, at), Equal.sym(Nat, Word.to_nat(p, at), 1n+m, em)), h)
      Equal.trans(Nat, 1n+Nat.double(Word.to_nat(p, Word.adc(p, at, N.ones(p, 0n), True{}, False{}))),
        1n+Nat.double(m), k, e1, dec.nat_succ_inj(1n+Nat.double(m), k, e2))

def dec.adc_sub1_nat(+n: Nat, a: Word(n), +k: Nat, +h: {Word.to_nat(n, a) == 1n+k : Nat}) ->
  {Word.to_nat(n, Word.adc(n, a, N.ones(n, 0n), True{}, False{})) == k : Nat}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          K.bool.ff({0n == k : Nat}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 1n+k), 0n, 1n+k, h))
    case 1n+p:
      match a:
        case WCon{True{}, +at}:
          +ea = dec.adc_zero_t(p, at)
          +e1 = Equal.cong(Word(p), Nat, z => Nat.double(Word.to_nat(p, z)),
            Word.adc(p, at, N.ones(p, 0n), True{}, True{}), at, ea)
          Equal.trans(Nat, Nat.double(Word.to_nat(p, Word.adc(p, at, N.ones(p, 0n), True{}, True{}))),
            Nat.double(Word.to_nat(p, at)), k, e1, dec.nat_succ_inj(Nat.double(Word.to_nat(p, at)), k, h))
        case WCon{False{}, +at}:
          dec.adc_sub1_f(p, at, k, h, dec.nat_double_succ_inv(Word.to_nat(p, at), k, h),
            m => em => dec.adc_sub1_nat(p, at, m, em))

def dec.word_sub1_nat(+p: Nat, a: Word(1n+p), +k: Nat, +h: {Word.to_nat(1n+p, a) == 1n+k : Nat}) ->
  {Word.to_nat(1n+p, Word.sub(1n+p, a, N.bit(1n+p, 0n))) == k : Nat}:
  match a:
    case WCon{True{}, +at}:
      +ea = dec.adc_zero_t(p, at)
      +e1 = Equal.cong(Word(p), Nat, z => Nat.double(Word.to_nat(p, z)),
        Word.adc(p, at, N.ones(p, 0n), True{}, True{}), at, ea)
      Equal.trans(Nat, Nat.double(Word.to_nat(p, Word.adc(p, at, N.ones(p, 0n), True{}, True{}))),
        Nat.double(Word.to_nat(p, at)), k, e1, dec.nat_succ_inj(Nat.double(Word.to_nat(p, at)), k, h))
    case WCon{False{}, +at}:
      dec.adc_sub1_f(p, at, k, h, dec.nat_double_succ_inv(Word.to_nat(p, at), k, h),
        m => em => dec.adc_sub1_nat(p, at, m, em))

def dec.u32_to_nat_sub1(a: U32, +k: Nat, +h: {U32.to_nat(a) == 1n+k : Nat}) ->
  {U32.to_nat(U32.sub(a, 1)) == k : Nat}:
  match a:
    case U32{w}:
      dec.word_sub1_nat(31n, w, k, h)

def dec.nat_double_zero(a: Nat, +h: {Nat.double(a) == 0n : Nat}) -> {a == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+m:
      K.bool.ff({1n+m == 0n : Nat}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 2n+Nat.double(m), 0n, h))

def dec.word_to_nat_zero(+n: Nat, w: Word(n), +h: {Word.to_nat(n, w) == 0n : Nat}) ->
  {w == K.word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{True{}, +wt}:
          K.bool.ff({WCon{True{}, wt} == K.word.zero(1n+p) : Word(1n+p)},
            Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+Nat.double(Word.to_nat(p, wt)), 0n, h))
        case WCon{False{}, +wt}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, wt, K.word.zero(p),
            dec.word_to_nat_zero(p, wt, dec.nat_double_zero(Word.to_nat(p, wt), h)))

def dec.u32_zero_of_nat(a: U32, +h: {U32.to_nat(a) == 0n : Nat}) -> {a == 0 : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, w, K.word.zero(32n), dec.word_to_nat_zero(32n, w, h))

def dec.u32_to_nat_pos.go(n: Nat, +a: U32, +en: {U32.to_nat(a) == n : Nat}, +hf: {U32.is_zero(a) == False{} : Bool}) ->
  &k:Nat -> {U32.to_nat(a) == 1n+k : Nat}:
  match n:
    case 0n:
      +ez = dec.u32_zero_of_nat(a, en)
      K.bool.tf2(&k:Nat -> {U32.to_nat(a) == 1n+k : Nat}, U32.is_zero(a),
        Equal.cong(U32, Bool, z => U32.is_zero(z), a, 0, ez), hf)
    case 1n+k:
      (k, en)

def dec.u32_to_nat_pos(+a: U32, +hf: {U32.is_zero(a) == False{} : Bool}) -> &k:Nat -> {U32.to_nat(a) == 1n+k : Nat}:
  dec.u32_to_nat_pos.go(U32.to_nat(a), a, {==}, hf)

# Table address is_cell helper: 272 + tg for tg < 19
def dec.tbl_add_le_at(+tg: U32, +v: U32, +e: {U32.to_nat(tg) == U32.to_nat(v) : Nat},
  +hok: {U32.is_ne(U32.add(Mc.I.table(), v), 0) && U32.is_le(U32.add(Mc.I.table(), v), 290) == True{} : Bool}) ->
  {U32.is_ne(U32.add(Mc.I.table(), tg), 0) && U32.is_le(U32.add(Mc.I.table(), tg), 290) == True{} : Bool}:
  +eq = dec.u32_eq_of_nat(tg, v, e)
  %Equal.sym(U32, tg, v, eq) : {U32.is_ne(U32.add(Mc.I.table(), _), 0) && U32.is_le(U32.add(Mc.I.table(), _), 290) == True{} : Bool}
  hok

def dec.tbl_add_le.go(n: Nat, +tg: U32, +en: {U32.to_nat(tg) == n : Nat}, +hlt: N.Le(1n+n, 19n)) ->
  {U32.is_ne(U32.add(Mc.I.table(), tg), 0) && U32.is_le(U32.add(Mc.I.table(), tg), 290) == True{} : Bool}:
  match n:
    case 0n:
      dec.tbl_add_le_at(tg, 0, en, {==})
    case 1n:
      dec.tbl_add_le_at(tg, 1, en, {==})
    case 2n:
      dec.tbl_add_le_at(tg, 2, en, {==})
    case 3n:
      dec.tbl_add_le_at(tg, 3, en, {==})
    case 4n:
      dec.tbl_add_le_at(tg, 4, en, {==})
    case 5n:
      dec.tbl_add_le_at(tg, 5, en, {==})
    case 6n:
      dec.tbl_add_le_at(tg, 6, en, {==})
    case 7n:
      dec.tbl_add_le_at(tg, 7, en, {==})
    case 8n:
      dec.tbl_add_le_at(tg, 8, en, {==})
    case 9n:
      dec.tbl_add_le_at(tg, 9, en, {==})
    case 10n:
      dec.tbl_add_le_at(tg, 10, en, {==})
    case 11n:
      dec.tbl_add_le_at(tg, 11, en, {==})
    case 12n:
      dec.tbl_add_le_at(tg, 12, en, {==})
    case 13n:
      dec.tbl_add_le_at(tg, 13, en, {==})
    case 14n:
      dec.tbl_add_le_at(tg, 14, en, {==})
    case 15n:
      dec.tbl_add_le_at(tg, 15, en, {==})
    case 16n:
      dec.tbl_add_le_at(tg, 16, en, {==})
    case 17n:
      dec.tbl_add_le_at(tg, 17, en, {==})
    case 18n:
      dec.tbl_add_le_at(tg, 18, en, {==})
    case 19n+_:
      Empty.absurd({U32.is_ne(U32.add(Mc.I.table(), tg), 0) && U32.is_le(U32.add(Mc.I.table(), tg), 290) == True{} : Bool}, hlt)

def dec.tbl_add_le(+tg: U32, +htg: {U32.is_lt(tg, 19) == True{} : Bool}) ->
  {U32.is_ne(U32.add(Mc.I.table(), tg), 0) && U32.is_le(U32.add(Mc.I.table(), tg), 290) == True{} : Bool}:
  dec.tbl_add_le.go(U32.to_nat(tg), tg, {==}, dec.u32_lt_nat(tg, 19, htg))

# List helpers (U32)
# ------------------

def dec.app_nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, []) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{h, z}, List.append(&2, A, t, []), t, dec.app_nil(A, t))

def dec.app_assoc(-A: Data, xs: List<&2, A>, ys: List<&2, A>, zs: List<&2, A>) ->
  {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{h, z},
        List.append(&2, A, List.append(&2, A, t, ys), zs), List.append(&2, A, t, List.append(&2, A, ys, zs)),
        dec.app_assoc(A, t, ys, zs))

def dec.len_app(-A: Data, xs: List<&2, A>, ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, t}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.append(&2, A, t, ys)),
        Nat.add(List.length(&2, A, t), List.length(&2, A, ys)), dec.len_app(A, t, ys))

def dec.mem_app(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32) ->
  {K.Mem(List.append(&2, U32, xs, ys), c) == Bool.or(K.Mem(xs, c), K.Mem(ys, c)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +ih = dec.mem_app(t, ys, c)
      K.bool.case(U32.is_eq(h, c),
        {Bool.or(U32.is_eq(h, c), K.Mem(List.append(&2, U32, t, ys), c)) ==
          Bool.or(Bool.or(U32.is_eq(h, c), K.Mem(t, c)), K.Mem(ys, c)) : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_eq(h, c), True{}, ht) :
            {Bool.or(_, K.Mem(List.append(&2, U32, t, ys), c)) == Bool.or(Bool.or(_, K.Mem(t, c)), K.Mem(ys, c)) : Bool}
          {==}),
        hf => (
          %Equal.sym(Bool, U32.is_eq(h, c), False{}, hf) :
            {Bool.or(_, K.Mem(List.append(&2, U32, t, ys), c)) == Bool.or(Bool.or(_, K.Mem(t, c)), K.Mem(ys, c)) : Bool}
          ih))

def dec.live_sub_mem(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +hs: {R.Live.sub(xs, ys) == True{} : Bool}, +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {K.Mem(ys, c) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Mem(ys, c) == True{} : Bool}, hm)
    case Con{+h, +t}:
      +hy = K.bool.and_l(K.Mem(ys, h), R.Live.sub(t, ys), hs)
      +ht = K.bool.and_r(K.Mem(ys, h), R.Live.sub(t, ys), hs)
      dec.or_elim(U32.is_eq(h, c), K.Mem(t, c), {K.Mem(ys, c) == True{} : Bool}, hm,
        eh => Equal.trans(Bool, K.Mem(ys, c), K.Mem(ys, h), True{},
          Equal.cong(U32, Bool, z => K.Mem(ys, z), c, h, Equal.sym(U32, h, c, dec.u32_eq_ok(h, c, eh))), hy),
        mt => dec.live_sub_mem(t, ys, c, ht, mt))

def dec.live_sub_con_r(xs: List<&2, U32>, +y: U32, +ys: List<&2, U32>,
  +hs: {R.Live.sub(xs, ys) == True{} : Bool}) -> {R.Live.sub(xs, Con{y, ys}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      K.bool.and_i(K.Mem(Con{y, ys}, h), R.Live.sub(t, Con{y, ys}),
        K.bool.or_r(U32.is_eq(y, h), K.Mem(ys, h), K.bool.and_l(K.Mem(ys, h), R.Live.sub(t, ys), hs)),
        dec.live_sub_con_r(t, y, ys, K.bool.and_r(K.Mem(ys, h), R.Live.sub(t, ys), hs)))

def dec.live_sub_refl(xs: List<&2, U32>) -> {R.Live.sub(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      K.bool.and_i(K.Mem(Con{h, t}, h), R.Live.sub(t, Con{h, t}),
        K.bool.or_l(U32.is_eq(h, h), K.Mem(t, h), dec.u32_eq_refl(h)),
        dec.live_sub_con_r(t, h, t, dec.live_sub_refl(t)))

def dec.live_sub_trans(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>,
  +h1: {R.Live.sub(xs, ys) == True{} : Bool}, +h2: {R.Live.sub(ys, zs) == True{} : Bool}) ->
  {R.Live.sub(xs, zs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      K.bool.and_i(K.Mem(zs, h), R.Live.sub(t, zs),
        dec.live_sub_mem(ys, zs, h, h2, K.bool.and_l(K.Mem(ys, h), R.Live.sub(t, ys), h1)),
        dec.live_sub_trans(t, ys, zs, K.bool.and_r(K.Mem(ys, h), R.Live.sub(t, ys), h1), h2))

def dec.shrunk_refl(L: List<&2, U32>) -> {R.Shrunk(L, L) == True{} : Bool}:
  K.bool.and_i(R.Live.sub(L, L), Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, L)),
    dec.live_sub_refl(L), dec.nat_le_refl(List.length(&2, U32, L)))

def dec.shrunk_trans(+L3: List<&2, U32>, +L2: List<&2, U32>, +L1: List<&2, U32>,
  +h1: {R.Shrunk(L3, L2) == True{} : Bool}, +h2: {R.Shrunk(L2, L1) == True{} : Bool}) ->
  {R.Shrunk(L3, L1) == True{} : Bool}:
  +s1 = K.bool.and_l(R.Live.sub(L3, L2), Nat.is_le(List.length(&2, U32, L3), List.length(&2, U32, L2)), h1)
  +l1 = K.bool.and_r(R.Live.sub(L3, L2), Nat.is_le(List.length(&2, U32, L3), List.length(&2, U32, L2)), h1)
  +s2 = K.bool.and_l(R.Live.sub(L2, L1), Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L1)), h2)
  +l2 = K.bool.and_r(R.Live.sub(L2, L1), Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L1)), h2)
  K.bool.and_i(R.Live.sub(L3, L1), Nat.is_le(List.length(&2, U32, L3), List.length(&2, U32, L1)),
    dec.live_sub_trans(L3, L2, L1, s1, s2),
    dec.nat_le_trans(List.length(&2, U32, L3), List.length(&2, U32, L2), List.length(&2, U32, L1), l1, l2))

# Remove first occurrence of c from xs
def dec.rm(xs: List<&2, U32>, +c: U32) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{+h, +t}:
      Bool.pick(List<&2, U32>, U32.is_eq(h, c), t, Con{h, dec.rm(t, c)})

def dec.rm_len(xs: List<&2, U32>, +c: U32, +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {List.length(&2, U32, xs) == 1n+List.length(&2, U32, dec.rm(xs, c)) : Nat}:
  match xs:
    case Nil{}:
      K.bool.ff({0n == 1n : Nat}, hm)
    case Con{+h, +t}:
      K.bool.case(U32.is_eq(h, c),
        {1n+List.length(&2, U32, t) == 1n+List.length(&2, U32, Bool.pick(List<&2, U32>, U32.is_eq(h, c), t, Con{h, dec.rm(t, c)})) : Nat},
        ht => (
          %Equal.sym(Bool, U32.is_eq(h, c), True{}, ht) :
            {1n+List.length(&2, U32, t) == 1n+List.length(&2, U32, Bool.pick(List<&2, U32>, _, t, Con{h, dec.rm(t, c)})) : Nat}
          {==}),
        hf => (
          %Equal.sym(Bool, U32.is_eq(h, c), False{}, hf) :
            {1n+List.length(&2, U32, t) == 1n+List.length(&2, U32, Bool.pick(List<&2, U32>, _, t, Con{h, dec.rm(t, c)})) : Nat}
          +hmt = Equal.trans(Bool, K.Mem(t, c), Bool.or(U32.is_eq(h, c), K.Mem(t, c)), True{},
            Equal.cong(Bool, Bool, z => Bool.or(z, K.Mem(t, c)), False{}, U32.is_eq(h, c), Equal.sym(Bool, U32.is_eq(h, c), False{}, hf)), hm)
          Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, t), 1n+List.length(&2, U32, dec.rm(t, c)), dec.rm_len(t, c, hmt))))

def dec.rm_mem_self(xs: List<&2, U32>, +c: U32, +hnd: {Hp.V.nodup(xs) == True{} : Bool}) ->
  {K.Mem(dec.rm(xs, c), c) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +hnh = K.bool.not_t(K.Mem(t, h), K.bool.and_l(Bool.not(K.Mem(t, h)), Hp.V.nodup(t), hnd))
      +hnt = K.bool.and_r(Bool.not(K.Mem(t, h)), Hp.V.nodup(t), hnd)
      K.bool.case(U32.is_eq(h, c),
        {K.Mem(Bool.pick(List<&2, U32>, U32.is_eq(h, c), t, Con{h, dec.rm(t, c)}), c) == False{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_eq(h, c), True{}, ht) :
            {K.Mem(Bool.pick(List<&2, U32>, _, t, Con{h, dec.rm(t, c)}), c) == False{} : Bool}
          Equal.trans(Bool, K.Mem(t, c), K.Mem(t, h), False{},
            Equal.cong(U32, Bool, z => K.Mem(t, z), c, h, Equal.sym(U32, h, c, dec.u32_eq_ok(h, c, ht))), hnh)),
        hf => (
          %Equal.sym(Bool, U32.is_eq(h, c), False{}, hf) :
            {K.Mem(Bool.pick(List<&2, U32>, _, t, Con{h, dec.rm(t, c)}), c) == False{} : Bool}
          K.bool.or_f(U32.is_eq(h, c), K.Mem(dec.rm(t, c), c), hf, dec.rm_mem_self(t, c, hnt))))

def dec.rm_mem_ne(xs: List<&2, U32>, +c: U32, +u: U32, +hne: {U32.is_eq(c, u) == False{} : Bool}) ->
  {K.Mem(dec.rm(xs, c), u) == K.Mem(xs, u) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      K.bool.case(U32.is_eq(h, c),
        {K.Mem(Bool.pick(List<&2, U32>, U32.is_eq(h, c), t, Con{h, dec.rm(t, c)}), u) ==
          Bool.or(U32.is_eq(h, u), K.Mem(t, u)) : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_eq(h, c), True{}, ht) :
            {K.Mem(Bool.pick(List<&2, U32>, _, t, Con{h, dec.rm(t, c)}), u) == Bool.or(U32.is_eq(h, u), K.Mem(t, u)) : Bool}
          +ehu = Equal.trans(Bool, U32.is_eq(h, u), U32.is_eq(c, u), False{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, u), h, c, dec.u32_eq_ok(h, c, ht)), hne)
          %Equal.sym(Bool, U32.is_eq(h, u), False{}, ehu) : {K.Mem(t, u) == Bool.or(_, K.Mem(t, u)) : Bool}
          {==}),
        hf => (
          %Equal.sym(Bool, U32.is_eq(h, c), False{}, hf) :
            {K.Mem(Bool.pick(List<&2, U32>, _, t, Con{h, dec.rm(t, c)}), u) == Bool.or(U32.is_eq(h, u), K.Mem(t, u)) : Bool}
          Equal.cong(Bool, Bool, z => Bool.or(U32.is_eq(h, u), z), K.Mem(dec.rm(t, c), u), K.Mem(t, u), dec.rm_mem_ne(t, c, u, hne))))

def dec.rm_mem_sub(xs: List<&2, U32>, +c: U32, +u: U32, +hm: {K.Mem(dec.rm(xs, c), u) == True{} : Bool}) ->
  {K.Mem(xs, u) == True{} : Bool}:
  match xs:
    case Nil{}:
      hm
    case Con{+h, +t}:
      K.bool.case(U32.is_eq(h, c), {K.Mem(Con{h, t}, u) == True{} : Bool},
        ht => (
          +hm2 = Equal.trans(Bool, K.Mem(t, u), K.Mem(dec.rm(Con{h, t}, c), u), True{},
            Equal.cong(Bool, Bool, z => K.Mem(Bool.pick(List<&2, U32>, z, t, Con{h, dec.rm(t, c)}), u),
              True{}, U32.is_eq(h, c), Equal.sym(Bool, U32.is_eq(h, c), True{}, ht)), hm)
          K.bool.or_r(U32.is_eq(h, u), K.Mem(t, u), hm2)),
        hf => (
          +hm2 = Equal.trans(Bool, Bool.or(U32.is_eq(h, u), K.Mem(dec.rm(t, c), u)), K.Mem(dec.rm(Con{h, t}, c), u), True{},
            Equal.cong(Bool, Bool, z => K.Mem(Bool.pick(List<&2, U32>, z, t, Con{h, dec.rm(t, c)}), u),
              False{}, U32.is_eq(h, c), Equal.sym(Bool, U32.is_eq(h, c), False{}, hf)), hm)
          dec.or_elim(U32.is_eq(h, u), K.Mem(dec.rm(t, c), u), {K.Mem(Con{h, t}, u) == True{} : Bool}, hm2,
            eh => K.bool.or_l(U32.is_eq(h, u), K.Mem(t, u), eh),
            mt => K.bool.or_r(U32.is_eq(h, u), K.Mem(t, u), dec.rm_mem_sub(t, c, u, mt)))))

def dec.rm_nodup(xs: List<&2, U32>, +c: U32, +hnd: {Hp.V.nodup(xs) == True{} : Bool}) ->
  {Hp.V.nodup(dec.rm(xs, c)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +hnh = K.bool.not_t(K.Mem(t, h), K.bool.and_l(Bool.not(K.Mem(t, h)), Hp.V.nodup(t), hnd))
      +hnt = K.bool.and_r(Bool.not(K.Mem(t, h)), Hp.V.nodup(t), hnd)
      K.bool.case(U32.is_eq(h, c),
        {Hp.V.nodup(Bool.pick(List<&2, U32>, U32.is_eq(h, c), t, Con{h, dec.rm(t, c)})) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_eq(h, c), True{}, ht) :
            {Hp.V.nodup(Bool.pick(List<&2, U32>, _, t, Con{h, dec.rm(t, c)})) == True{} : Bool}
          hnt),
        hf => (
          %Equal.sym(Bool, U32.is_eq(h, c), False{}, hf) :
            {Hp.V.nodup(Bool.pick(List<&2, U32>, _, t, Con{h, dec.rm(t, c)})) == True{} : Bool}
          +hch = dec.u32_ne_sym(h, c, hf)
          +hnm = Equal.trans(Bool, K.Mem(dec.rm(t, c), h), K.Mem(t, h), False{}, dec.rm_mem_ne(t, c, h, hch), hnh)
          K.bool.and_i(Bool.not(K.Mem(dec.rm(t, c), h)), Hp.V.nodup(dec.rm(t, c)),
            K.bool.not_f(K.Mem(dec.rm(t, c), h), hnm), dec.rm_nodup(t, c, hnt))))

def dec.rm_live_sub(xs: List<&2, U32>, +c: U32) -> {R.Live.sub(dec.rm(xs, c), xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      K.bool.case(U32.is_eq(h, c),
        {R.Live.sub(Bool.pick(List<&2, U32>, U32.is_eq(h, c), t, Con{h, dec.rm(t, c)}), Con{h, t}) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_eq(h, c), True{}, ht) :
            {R.Live.sub(Bool.pick(List<&2, U32>, _, t, Con{h, dec.rm(t, c)}), Con{h, t}) == True{} : Bool}
          dec.live_sub_con_r(t, h, t, dec.live_sub_refl(t))),
        hf => (
          %Equal.sym(Bool, U32.is_eq(h, c), False{}, hf) :
            {R.Live.sub(Bool.pick(List<&2, U32>, _, t, Con{h, dec.rm(t, c)}), Con{h, t}) == True{} : Bool}
          K.bool.and_i(K.Mem(Con{h, t}, h), R.Live.sub(dec.rm(t, c), Con{h, t}),
            K.bool.or_l(U32.is_eq(h, h), K.Mem(t, h), dec.u32_eq_refl(h)),
            dec.live_sub_con_r(dec.rm(t, c), h, t, dec.rm_live_sub(t, c)))))

def dec.rm_refs(xs: List<&2, U32>, +m: Cr.Cir.Cells, +c: U32, +u: U32,
  +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {Hp.V.refs(xs, m, u) == Nat.add(Hp.V.occ(Hp.Ptrs(m, c), u), Hp.V.refs(dec.rm(xs, c), m, u)) : Nat}:
  match xs:
    case Nil{}:
      K.bool.ff({0n == Nat.add(Hp.V.occ(Hp.Ptrs(m, c), u), 0n) : Nat}, hm)
    case Con{+h, +t}:
      K.bool.case(U32.is_eq(h, c),
        {Nat.add(Hp.V.occ(Hp.Ptrs(m, h), u), Hp.V.refs(t, m, u)) ==
          Nat.add(Hp.V.occ(Hp.Ptrs(m, c), u), Hp.V.refs(Bool.pick(List<&2, U32>, U32.is_eq(h, c), t, Con{h, dec.rm(t, c)}), m, u)) : Nat},
        ht => (
          %Equal.sym(Bool, U32.is_eq(h, c), True{}, ht) :
            {Nat.add(Hp.V.occ(Hp.Ptrs(m, h), u), Hp.V.refs(t, m, u)) ==
              Nat.add(Hp.V.occ(Hp.Ptrs(m, c), u), Hp.V.refs(Bool.pick(List<&2, U32>, _, t, Con{h, dec.rm(t, c)}), m, u)) : Nat}
          Equal.cong(U32, Nat, z => Nat.add(Hp.V.occ(Hp.Ptrs(m, z), u), Hp.V.refs(t, m, u)), h, c, dec.u32_eq_ok(h, c, ht))),
        hf => (
          %Equal.sym(Bool, U32.is_eq(h, c), False{}, hf) :
            {Nat.add(Hp.V.occ(Hp.Ptrs(m, h), u), Hp.V.refs(t, m, u)) ==
              Nat.add(Hp.V.occ(Hp.Ptrs(m, c), u), Hp.V.refs(Bool.pick(List<&2, U32>, _, t, Con{h, dec.rm(t, c)}), m, u)) : Nat}
          +hmt = Equal.trans(Bool, K.Mem(t, c), Bool.or(U32.is_eq(h, c), K.Mem(t, c)), True{},
            Equal.cong(Bool, Bool, z => Bool.or(z, K.Mem(t, c)), False{}, U32.is_eq(h, c), Equal.sym(Bool, U32.is_eq(h, c), False{}, hf)), hm)
          +ih = dec.rm_refs(t, m, c, u, hmt)
          +a = Hp.V.occ(Hp.Ptrs(m, h), u)
          +b = Hp.V.occ(Hp.Ptrs(m, c), u)
          +d = Hp.V.refs(dec.rm(t, c), m, u)
          Equal.trans(Nat, Nat.add(a, Hp.V.refs(t, m, u)), Nat.add(a, Nat.add(b, d)), Nat.add(b, Nat.add(a, d)),
            Equal.cong(Nat, Nat, z => Nat.add(a, z), Hp.V.refs(t, m, u), Nat.add(b, d), ih),
            Equal.trans(Nat, Nat.add(a, Nat.add(b, d)), Nat.add(Nat.add(a, b), d), Nat.add(b, Nat.add(a, d)),
              Equal.sym(Nat, Nat.add(Nat.add(a, b), d), Nat.add(a, Nat.add(b, d)), dec.nat_add_assoc(a, b, d)),
              Equal.trans(Nat, Nat.add(Nat.add(a, b), d), Nat.add(Nat.add(b, a), d), Nat.add(b, Nat.add(a, d)),
                Equal.cong(Nat, Nat, z => Nat.add(z, d), Nat.add(a, b), Nat.add(b, a), dec.nat_add_comm(a, b)),
                dec.nat_add_assoc(b, a, d))))))

def dec.refs_app(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +u: U32) ->
  {Hp.V.refs(List.append(&2, U32, xs, ys), m, u) == Nat.add(Hp.V.refs(xs, m, u), Hp.V.refs(ys, m, u)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(m, h), u), Hp.V.refs(List.append(&2, U32, t, ys), m, u)),
        Nat.add(Hp.V.occ(Hp.Ptrs(m, h), u), Nat.add(Hp.V.refs(t, m, u), Hp.V.refs(ys, m, u))),
        Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m, h), u), Hp.V.refs(t, m, u)), Hp.V.refs(ys, m, u)),
        Equal.cong(Nat, Nat, z => Nat.add(Hp.V.occ(Hp.Ptrs(m, h), u), z),
          Hp.V.refs(List.append(&2, U32, t, ys), m, u), Nat.add(Hp.V.refs(t, m, u), Hp.V.refs(ys, m, u)),
          dec.refs_app(t, ys, m, u)),
        Equal.sym(Nat, Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m, h), u), Hp.V.refs(t, m, u)), Hp.V.refs(ys, m, u)),
          Nat.add(Hp.V.occ(Hp.Ptrs(m, h), u), Nat.add(Hp.V.refs(t, m, u), Hp.V.refs(ys, m, u))),
          dec.nat_add_assoc(Hp.V.occ(Hp.Ptrs(m, h), u), Hp.V.refs(t, m, u), Hp.V.refs(ys, m, u))))

# Disjointness and nodup on append
def dec.disj_u(xs: List<&2, U32>, +ys: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Bool.not(K.Mem(ys, x)) && dec.disj_u(rest, ys)

def dec.disj_mem(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +hd: {dec.disj_u(xs, ys) == True{} : Bool}, +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {K.Mem(ys, c) == False{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Mem(ys, c) == False{} : Bool}, hm)
    case Con{+h, +t}:
      +hn = K.bool.not_t(K.Mem(ys, h), K.bool.and_l(Bool.not(K.Mem(ys, h)), dec.disj_u(t, ys), hd))
      +hr = K.bool.and_r(Bool.not(K.Mem(ys, h)), dec.disj_u(t, ys), hd)
      dec.or_elim(U32.is_eq(h, c), K.Mem(t, c), {K.Mem(ys, c) == False{} : Bool}, hm,
        eh => Equal.trans(Bool, K.Mem(ys, c), K.Mem(ys, h), False{},
          Equal.cong(U32, Bool, z => K.Mem(ys, z), c, h, Equal.sym(U32, h, c, dec.u32_eq_ok(h, c, eh))), hn),
        mt => dec.disj_mem(t, ys, c, hr, mt))

def dec.nodup_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +h: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}) ->
  {Hp.V.nodup(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      +hn = K.bool.not_t(K.Mem(List.append(&2, U32, t, ys), c), K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, t, ys), c)), Hp.V.nodup(List.append(&2, U32, t, ys)), h))
      +hr = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, t, ys), c)), Hp.V.nodup(List.append(&2, U32, t, ys)), h)
      +hn2 = Equal.trans(Bool, Bool.or(K.Mem(t, c), K.Mem(ys, c)), K.Mem(List.append(&2, U32, t, ys), c), False{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, t, ys), c), Bool.or(K.Mem(t, c), K.Mem(ys, c)), dec.mem_app(t, ys, c)), hn)
      K.bool.and_i(Bool.not(K.Mem(t, c)), Hp.V.nodup(t),
        K.bool.not_f(K.Mem(t, c), dec.or_fl(K.Mem(t, c), K.Mem(ys, c), hn2)),
        dec.nodup_app_l(t, ys, hr))

def dec.nodup_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +h: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}) ->
  {Hp.V.nodup(ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+c, +t}:
      dec.nodup_app_r(t, ys, K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, t, ys), c)), Hp.V.nodup(List.append(&2, U32, t, ys)), h))

def dec.nodup_app_disj(xs: List<&2, U32>, +ys: List<&2, U32>, +h: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}) ->
  {dec.disj_u(xs, ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +t}:
      +hn = K.bool.not_t(K.Mem(List.append(&2, U32, t, ys), c), K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, t, ys), c)), Hp.V.nodup(List.append(&2, U32, t, ys)), h))
      +hr = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, t, ys), c)), Hp.V.nodup(List.append(&2, U32, t, ys)), h)
      +hn2 = Equal.trans(Bool, Bool.or(K.Mem(t, c), K.Mem(ys, c)), K.Mem(List.append(&2, U32, t, ys), c), False{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, t, ys), c), Bool.or(K.Mem(t, c), K.Mem(ys, c)), dec.mem_app(t, ys, c)), hn)
      K.bool.and_i(Bool.not(K.Mem(ys, c)), dec.disj_u(t, ys),
        K.bool.not_f(K.Mem(ys, c), dec.or_fr(K.Mem(t, c), K.Mem(ys, c), hn2)),
        dec.nodup_app_disj(t, ys, hr))

def dec.nodup_app_i(xs: List<&2, U32>, +ys: List<&2, U32>,
  +hl: {Hp.V.nodup(xs) == True{} : Bool}, +hr: {Hp.V.nodup(ys) == True{} : Bool},
  +hd: {dec.disj_u(xs, ys) == True{} : Bool}) -> {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hr
    case Con{+c, +t}:
      +hnt = K.bool.not_t(K.Mem(t, c), K.bool.and_l(Bool.not(K.Mem(t, c)), Hp.V.nodup(t), hl))
      +hnd = K.bool.and_r(Bool.not(K.Mem(t, c)), Hp.V.nodup(t), hl)
      +hny = K.bool.not_t(K.Mem(ys, c), K.bool.and_l(Bool.not(K.Mem(ys, c)), dec.disj_u(t, ys), hd))
      +hd2 = K.bool.and_r(Bool.not(K.Mem(ys, c)), dec.disj_u(t, ys), hd)
      +hm = Equal.trans(Bool, K.Mem(List.append(&2, U32, t, ys), c), Bool.or(K.Mem(t, c), K.Mem(ys, c)), False{},
        dec.mem_app(t, ys, c), K.bool.or_f(K.Mem(t, c), K.Mem(ys, c), hnt, hny))
      K.bool.and_i(Bool.not(K.Mem(List.append(&2, U32, t, ys), c)), Hp.V.nodup(List.append(&2, U32, t, ys)),
        K.bool.not_f(K.Mem(List.append(&2, U32, t, ys), c), hm),
        dec.nodup_app_i(t, ys, hnd, hr, hd2))

def dec.disj_con_r(xs: List<&2, U32>, +y: U32, +ys: List<&2, U32>,
  +hn: {K.Mem(xs, y) == False{} : Bool}, +hd: {dec.disj_u(xs, ys) == True{} : Bool}) ->
  {dec.disj_u(xs, Con{y, ys}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +hne = dec.u32_ne_sym(h, y, dec.or_fl(U32.is_eq(h, y), K.Mem(t, y), hn))
      +hnt = dec.or_fr(U32.is_eq(h, y), K.Mem(t, y), hn)
      +hny = K.bool.not_t(K.Mem(ys, h), K.bool.and_l(Bool.not(K.Mem(ys, h)), dec.disj_u(t, ys), hd))
      +hd2 = K.bool.and_r(Bool.not(K.Mem(ys, h)), dec.disj_u(t, ys), hd)
      K.bool.and_i(Bool.not(K.Mem(Con{y, ys}, h)), dec.disj_u(t, Con{y, ys}),
        K.bool.not_f(K.Mem(Con{y, ys}, h), K.bool.or_f(U32.is_eq(y, h), K.Mem(ys, h), hne, hny)),
        dec.disj_con_r(t, y, ys, hnt, hd2))

def dec.disj_rm_l(xs: List<&2, U32>, +c: U32, +ys: List<&2, U32>,
  +hd: {dec.disj_u(xs, ys) == True{} : Bool}) -> {dec.disj_u(dec.rm(xs, c), ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +hny = K.bool.and_l(Bool.not(K.Mem(ys, h)), dec.disj_u(t, ys), hd)
      +hd2 = K.bool.and_r(Bool.not(K.Mem(ys, h)), dec.disj_u(t, ys), hd)
      K.bool.case(U32.is_eq(h, c),
        {dec.disj_u(Bool.pick(List<&2, U32>, U32.is_eq(h, c), t, Con{h, dec.rm(t, c)}), ys) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_eq(h, c), True{}, ht) :
            {dec.disj_u(Bool.pick(List<&2, U32>, _, t, Con{h, dec.rm(t, c)}), ys) == True{} : Bool}
          hd2),
        hf => (
          %Equal.sym(Bool, U32.is_eq(h, c), False{}, hf) :
            {dec.disj_u(Bool.pick(List<&2, U32>, _, t, Con{h, dec.rm(t, c)}), ys) == True{} : Bool}
          K.bool.and_i(Bool.not(K.Mem(ys, h)), dec.disj_u(dec.rm(t, c), ys), hny, dec.disj_rm_l(t, c, ys, hd2))))

# Move c from xs to head of ys: nodup(xs ++ ys) && Mem(xs, c) -> nodup(rm(xs, c) ++ Con{c, ys})
def dec.nodup_move(+xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +hnd: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool},
  +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {Hp.V.nodup(List.append(&2, U32, dec.rm(xs, c), Con{c, ys})) == True{} : Bool}:
  +hxl = dec.nodup_app_l(xs, ys, hnd)
  +hyr = dec.nodup_app_r(xs, ys, hnd)
  +hd = dec.nodup_app_disj(xs, ys, hnd)
  +hncy = dec.disj_mem(xs, ys, c, hd, hm)
  +hnd_cy = K.bool.and_i(Bool.not(K.Mem(ys, c)), Hp.V.nodup(ys), K.bool.not_f(K.Mem(ys, c), hncy), hyr)
  +hnd_rm = dec.rm_nodup(xs, c, hxl)
  +hd_rm = dec.disj_rm_l(xs, c, ys, hd)
  +hnc_rm = dec.rm_mem_self(xs, c, hxl)
  dec.nodup_app_i(dec.rm(xs, c), Con{c, ys}, hnd_rm, hnd_cy, dec.disj_con_r(dec.rm(xs, c), c, ys, hnc_rm, hd_rm))

def dec.all_own_app(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State) ->
  {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == Bool.and(Hp.V.all.own(xs, x, st), Hp.V.all.own(ys, x, st)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +ih = dec.all_own_app(t, ys, x, st)
      K.bool.case(Hp.V.own(x, st, h),
        {Bool.and(Hp.V.own(x, st, h), Hp.V.all.own(List.append(&2, U32, t, ys), x, st)) ==
          Bool.and(Bool.and(Hp.V.own(x, st, h), Hp.V.all.own(t, x, st)), Hp.V.all.own(ys, x, st)) : Bool},
        ht => (
          %Equal.sym(Bool, Hp.V.own(x, st, h), True{}, ht) :
            {Bool.and(_, Hp.V.all.own(List.append(&2, U32, t, ys), x, st)) ==
              Bool.and(Bool.and(_, Hp.V.all.own(t, x, st)), Hp.V.all.own(ys, x, st)) : Bool}
          ih),
        hf => (
          %Equal.sym(Bool, Hp.V.own(x, st, h), False{}, hf) :
            {Bool.and(_, Hp.V.all.own(List.append(&2, U32, t, ys), x, st)) ==
              Bool.and(Bool.and(_, Hp.V.all.own(t, x, st)), Hp.V.all.own(ys, x, st)) : Bool}
          {==}))

def dec.all_own_mem(xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +ho: {Hp.V.all.own(xs, x, st) == True{} : Bool}, +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({Hp.V.own(x, st, c) == True{} : Bool}, hm)
    case Con{+h, +t}:
      +h1 = K.bool.and_l(Hp.V.own(x, st, h), Hp.V.all.own(t, x, st), ho)
      +h2 = K.bool.and_r(Hp.V.own(x, st, h), Hp.V.all.own(t, x, st), ho)
      dec.or_elim(U32.is_eq(h, c), K.Mem(t, c), {Hp.V.own(x, st, c) == True{} : Bool}, hm,
        eh => Equal.trans(Bool, Hp.V.own(x, st, c), Hp.V.own(x, st, h), True{},
          Equal.cong(U32, Bool, z => Hp.V.own(x, st, z), c, h, Equal.sym(U32, h, c, dec.u32_eq_ok(h, c, eh))), h1),
        mt => dec.all_own_mem(t, x, st, c, h2, mt))

def dec.all_own_rm(xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +ho: {Hp.V.all.own(xs, x, st) == True{} : Bool}) -> {Hp.V.all.own(dec.rm(xs, c), x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +h1 = K.bool.and_l(Hp.V.own(x, st, h), Hp.V.all.own(t, x, st), ho)
      +h2 = K.bool.and_r(Hp.V.own(x, st, h), Hp.V.all.own(t, x, st), ho)
      K.bool.case(U32.is_eq(h, c),
        {Hp.V.all.own(Bool.pick(List<&2, U32>, U32.is_eq(h, c), t, Con{h, dec.rm(t, c)}), x, st) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_eq(h, c), True{}, ht) :
            {Hp.V.all.own(Bool.pick(List<&2, U32>, _, t, Con{h, dec.rm(t, c)}), x, st) == True{} : Bool}
          h2),
        hf => (
          %Equal.sym(Bool, U32.is_eq(h, c), False{}, hf) :
            {Hp.V.all.own(Bool.pick(List<&2, U32>, _, t, Con{h, dec.rm(t, c)}), x, st) == True{} : Bool}
          K.bool.and_i(Hp.V.own(x, st, h), Hp.V.all.own(dec.rm(t, c), x, st), h1, dec.all_own_rm(t, x, st, c, h2))))

def dec.all_own_move(+xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +ho: {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool},
  +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {Hp.V.all.own(List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), x, st) == True{} : Bool}:
  +h2 = Equal.trans(Bool, Bool.and(Hp.V.all.own(xs, x, st), Hp.V.all.own(ys, x, st)),
    Hp.V.all.own(List.append(&2, U32, xs, ys), x, st), True{},
    Equal.sym(Bool, Hp.V.all.own(List.append(&2, U32, xs, ys), x, st), Bool.and(Hp.V.all.own(xs, x, st), Hp.V.all.own(ys, x, st)),
      dec.all_own_app(xs, ys, x, st)), ho)
  +hox = K.bool.and_l(Hp.V.all.own(xs, x, st), Hp.V.all.own(ys, x, st), h2)
  +hoy = K.bool.and_r(Hp.V.all.own(xs, x, st), Hp.V.all.own(ys, x, st), h2)
  +hoc = dec.all_own_mem(xs, x, st, c, hox, hm)
  Equal.trans(Bool, Hp.V.all.own(List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), x, st),
    Bool.and(Hp.V.all.own(dec.rm(xs, c), x, st), Hp.V.all.own(Con{c, ys}, x, st)), True{},
    dec.all_own_app(dec.rm(xs, c), Con{c, ys}, x, st),
    K.bool.and_i(Hp.V.all.own(dec.rm(xs, c), x, st), Hp.V.all.own(Con{c, ys}, x, st),
      dec.all_own_rm(xs, x, st, c, hox),
      K.bool.and_i(Hp.V.own(x, st, c), Hp.V.all.own(ys, x, st), hoc, hoy)))

# Cells, State, Same, Kept, Stat, ImgOK.agree helpers
# ---------------------------------------------------

def dec.cells_get_set_same(+m: Cr.Cir.Cells, +c: U32, +v: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), c) == v : Cr.Cir.Cell}:
  +e1 = Lg.cells.get_set(m, c, v, c)
  +e2 = Equal.cong(Bool, Cr.Cir.Cell, z => Bool.pick(Cr.Cir.Cell, z, v, Cr.Cir.Cells.get(m, c)),
    U32.is_eq(c, c), True{}, dec.u32_eq_refl(c))
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), c),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(c, c), v, Cr.Cir.Cells.get(m, c)), v, e1, e2)

def dec.cells_get_set_ne(+m: Cr.Cir.Cells, +c: U32, +v: Cr.Cir.Cell, +j: U32, +hn: {U32.is_eq(c, j) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), j) == Cr.Cir.Cells.get(m, j) : Cr.Cir.Cell}:
  +e1 = Lg.cells.get_set(m, c, v, j)
  +e2 = Equal.cong(Bool, Cr.Cir.Cell, z => Bool.pick(Cr.Cir.Cell, z, v, Cr.Cir.Cells.get(m, j)),
    U32.is_eq(c, j), False{}, hn)
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), j),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(c, j), v, Cr.Cir.Cells.get(m, j)), Cr.Cir.Cells.get(m, j), e1, e2)

def dec.fd_store_same(+m: Cr.Cir.Cells, +c: U32, +k: Nat, +v: U32, +j: Nat,
  +hk: {Nat.is_le(k, 4n) == True{} : Bool}, +hj: {Nat.is_le(j, 4n) == True{} : Bool}) ->
  {Hp.Fd(j, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), c) ==
    Bool.pick(U32, Nat.is_eq(k, j), v, Hp.Fd(j, m, c)) : U32}:
  Equal.trans(U32,
    Cr.Cir.Cell.get(j, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), c)),
    Cr.Cir.Cell.get(j, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)),
    Bool.pick(U32, Nat.is_eq(k, j), v, Hp.Fd(j, m, c)),
    Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(j, z),
      Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), c),
      Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v),
      dec.cells_get_set_same(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v))),
    Lg.cell.get_set(k, Cr.Cir.Cells.get(m, c), v, j, hk, hj))

def dec.fd_store_ne(+m: Cr.Cir.Cells, +c: U32, +k: Nat, +v: U32, +j: Nat, +u: U32,
  +hn: {U32.is_eq(c, u) == False{} : Bool}) ->
  {Hp.Fd(j, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), u) == Hp.Fd(j, m, u) : U32}:
  Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(j, z),
    Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), u),
    Cr.Cir.Cells.get(m, u),
    dec.cells_get_set_ne(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v), u, hn))

# Same helpers
def dec.regs_kept_refl(rs: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat) ->
  {Lg.Regs.kept(rs, rs, ws, i) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+x, +xr}:
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(x, x), Lg.Regs.kept(xr, xr, ws, 1n+i),
        K.bool.or_r(K.Has(ws, i), U32.is_eq(x, x), dec.u32_eq_refl(x)),
        dec.regs_kept_refl(xr, ws, 1n+i))

def dec.regs_kept_trans(rs1: List<&2, U32>, rs2: List<&2, U32>, rs3: List<&2, U32>,
  +ws: List<&2, Nat>, +i: Nat,
  +h1: {Lg.Regs.kept(rs1, rs2, ws, i) == True{} : Bool},
  +h2: {Lg.Regs.kept(rs2, rs3, ws, i) == True{} : Bool}) ->
  {Lg.Regs.kept(rs1, rs3, ws, i) == True{} : Bool}:
  match rs1 rs2 rs3:
    case Nil{} Nil{} Nil{}:
      {==}
    case Con{+a, +ar} Con{+b, +br} Con{+c, +cr}:
      +ha = K.bool.and_l(K.Has(ws, i) || U32.is_eq(a, b), Lg.Regs.kept(ar, br, ws, 1n+i), h1)
      +h1r = K.bool.and_r(K.Has(ws, i) || U32.is_eq(a, b), Lg.Regs.kept(ar, br, ws, 1n+i), h1)
      +hb = K.bool.and_l(K.Has(ws, i) || U32.is_eq(b, c), Lg.Regs.kept(br, cr, ws, 1n+i), h2)
      +h2r = K.bool.and_r(K.Has(ws, i) || U32.is_eq(b, c), Lg.Regs.kept(br, cr, ws, 1n+i), h2)
      +hc = dec.or_elim(K.Has(ws, i), U32.is_eq(a, b), {K.Has(ws, i) || U32.is_eq(a, c) == True{} : Bool}, ha,
        hw => K.bool.or_l(K.Has(ws, i), U32.is_eq(a, c), hw),
        eab => dec.or_elim(K.Has(ws, i), U32.is_eq(b, c), {K.Has(ws, i) || U32.is_eq(a, c) == True{} : Bool}, hb,
          hw => K.bool.or_l(K.Has(ws, i), U32.is_eq(a, c), hw),
          ebc => K.bool.or_r(K.Has(ws, i), U32.is_eq(a, c),
            Equal.trans(Bool, U32.is_eq(a, c), U32.is_eq(b, c), True{},
              Equal.cong(U32, Bool, z => U32.is_eq(z, c), a, b, dec.u32_eq_ok(a, b, eab)), ebc))))
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(a, c), Lg.Regs.kept(ar, cr, ws, 1n+i), hc,
        dec.regs_kept_trans(ar, br, cr, ws, 1n+i, h1r, h2r))
    case Nil{} Con{_, _} _:
      K.bool.ff({Lg.Regs.kept(Nil{}, rs3, ws, i) == True{} : Bool}, h1)
    case Con{_, _} Nil{} _:
      K.bool.ff({Lg.Regs.kept(rs1, rs3, ws, i) == True{} : Bool}, h1)
    case Nil{} Nil{} Con{_, _}:
      K.bool.ff({Lg.Regs.kept(Nil{}, rs3, ws, i) == True{} : Bool}, h2)
    case Con{_, _} Con{_, _} Nil{}:
      K.bool.ff({Lg.Regs.kept(rs1, Nil{}, ws, i) == True{} : Bool}, h2)

def dec.regs_kept_sub(rs1: List<&2, U32>, rs2: List<&2, U32>, +ws1: List<&2, Nat>, +ws2: List<&2, Nat>, +i: Nat,
  +hsub: {K.Sub(ws1, ws2) == True{} : Bool}, +h: {Lg.Regs.kept(rs1, rs2, ws1, i) == True{} : Bool}) ->
  {Lg.Regs.kept(rs1, rs2, ws2, i) == True{} : Bool}:
  match rs1 rs2:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +ar} Con{+b, +br}:
      +ha = K.bool.and_l(K.Has(ws1, i) || U32.is_eq(a, b), Lg.Regs.kept(ar, br, ws1, 1n+i), h)
      +hr = K.bool.and_r(K.Has(ws1, i) || U32.is_eq(a, b), Lg.Regs.kept(ar, br, ws1, 1n+i), h)
      +hb = K.bool.case(K.Has(ws2, i), {K.Has(ws2, i) || U32.is_eq(a, b) == True{} : Bool},
        ht => K.bool.or_l(K.Has(ws2, i), U32.is_eq(a, b), ht),
        hf => (
          +h1 = K.sub.has(ws1, ws2, i, hsub, hf)
          +eab = Equal.trans(Bool, U32.is_eq(a, b), Bool.or(K.Has(ws1, i), U32.is_eq(a, b)), True{},
            Equal.cong(Bool, Bool, z => Bool.or(z, U32.is_eq(a, b)), False{}, K.Has(ws1, i), Equal.sym(Bool, K.Has(ws1, i), False{}, h1)), ha)
          K.bool.or_r(K.Has(ws2, i), U32.is_eq(a, b), eab)))
      K.bool.and_i(K.Has(ws2, i) || U32.is_eq(a, b), Lg.Regs.kept(ar, br, ws2, 1n+i), hb,
        dec.regs_kept_sub(ar, br, ws1, ws2, 1n+i, hsub, hr))
    case Nil{} Con{_, _}:
      h
    case Con{_, _} Nil{}:
      h

def dec.regs_kept_set(rs: List<&2, U32>, +r: Nat, +v: U32, +ws: List<&2, Nat>, +i: Nat,
  +hw: {K.Has(ws, Nat.add(i, r)) == True{} : Bool}) ->
  {Lg.Regs.kept(rs, List.set(&2, U32, rs, r, v), ws, i) == True{} : Bool}:
  match rs r:
    case Nil{} _:
      {==}
    case Con{+x, +xr} 0n:
      +hwi = Equal.trans(Bool, K.Has(ws, i), K.Has(ws, Nat.add(i, 0n)), True{},
        Equal.cong(Nat, Bool, z => K.Has(ws, z), i, Nat.add(i, 0n), Equal.sym(Nat, Nat.add(i, 0n), i, N.add_zero(i))), hw)
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(x, v), Lg.Regs.kept(xr, xr, ws, 1n+i),
        K.bool.or_l(K.Has(ws, i), U32.is_eq(x, v), hwi),
        dec.regs_kept_refl(xr, ws, 1n+i))
    case Con{+x, +xr} 1n+p:
      +hw2 = Equal.trans(Bool, K.Has(ws, Nat.add(1n+i, p)), K.Has(ws, Nat.add(i, 1n+p)), True{},
        Equal.cong(Nat, Bool, z => K.Has(ws, z), 1n+Nat.add(i, p), Nat.add(i, 1n+p),
          Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), N.add_succ_r(i, p))), hw)
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(x, x), Lg.Regs.kept(xr, List.set(&2, U32, xr, p, v), ws, 1n+i),
        K.bool.or_r(K.Has(ws, i), U32.is_eq(x, x), dec.u32_eq_refl(x)),
        dec.regs_kept_set(xr, p, v, ws, 1n+i, hw2))

def dec.regs_kept_get(rs1: List<&2, U32>, rs2: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat, +q: Nat,
  +hk: {Lg.Regs.kept(rs1, rs2, ws, i) == True{} : Bool},
  +hn: {K.Has(ws, Nat.add(i, q)) == False{} : Bool}) ->
  {List.get(&2, U32, rs2, q) == List.get(&2, U32, rs1, q) : Maybe<&2, U32>}:
  match rs1 rs2 q:
    case Nil{} Nil{} _:
      {==}
    case Con{+a, +ar} Con{+b, +br} 0n:
      +ha = K.bool.and_l(K.Has(ws, i) || U32.is_eq(a, b), Lg.Regs.kept(ar, br, ws, 1n+i), hk)
      +hni = Equal.trans(Bool, K.Has(ws, i), K.Has(ws, Nat.add(i, 0n)), False{},
        Equal.cong(Nat, Bool, z => K.Has(ws, z), i, Nat.add(i, 0n), Equal.sym(Nat, Nat.add(i, 0n), i, N.add_zero(i))), hn)
      +eab = Equal.trans(Bool, U32.is_eq(a, b), Bool.or(K.Has(ws, i), U32.is_eq(a, b)), True{},
        Equal.cong(Bool, Bool, z => Bool.or(z, U32.is_eq(a, b)), False{}, K.Has(ws, i), Equal.sym(Bool, K.Has(ws, i), False{}, hni)), ha)
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, b, a, Equal.sym(U32, a, b, dec.u32_eq_ok(a, b, eab)))
    case Con{+a, +ar} Con{+b, +br} 1n+p:
      +hr = K.bool.and_r(K.Has(ws, i) || U32.is_eq(a, b), Lg.Regs.kept(ar, br, ws, 1n+i), hk)
      +hn2 = Equal.trans(Bool, K.Has(ws, Nat.add(1n+i, p)), K.Has(ws, Nat.add(i, 1n+p)), False{},
        Equal.cong(Nat, Bool, z => K.Has(ws, z), 1n+Nat.add(i, p), Nat.add(i, 1n+p),
          Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), N.add_succ_r(i, p))), hn)
      dec.regs_kept_get(ar, br, ws, 1n+i, p, hr, hn2)
    case Nil{} Con{_, _} _:
      K.bool.ff({List.get(&2, U32, rs2, q) == List.get(&2, U32, Nil{}, q) : Maybe<&2, U32>}, hk)
    case Con{_, _} Nil{} _:
      K.bool.ff({List.get(&2, U32, Nil{}, q) == List.get(&2, U32, rs1, q) : Maybe<&2, U32>}, hk)

def dec.name_eq_refl(xs: List<&2, Word(8n)>) -> {Sd.Name.is_eq(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      K.bool.and_i(Cmp.is_eq(Word.cmp(8n, b, b)), Sd.Name.is_eq(t, t),
        Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(8n, b, b), EQ{}, dec.word_cmp_refl(8n, b)),
        dec.name_eq_refl(t))

def dec.name_eq_ok(xs: List<&2, Word(8n)>, ys: List<&2, Word(8n)>, +h: {Sd.Name.is_eq(xs, ys) == True{} : Bool}) ->
  {xs == ys : List<&2, Word(8n)>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +ar} Con{+b, +br}:
      +e1 = dec.word_eq_ok(8n, a, b, K.bool.and_l(Cmp.is_eq(Word.cmp(8n, a, b)), Sd.Name.is_eq(ar, br), h))
      +e2 = dec.name_eq_ok(ar, br, K.bool.and_r(Cmp.is_eq(Word.cmp(8n, a, b)), Sd.Name.is_eq(ar, br), h))
      %e1 : {Con{a, ar} == Con{_, br} : List<&2, Word(8n)>}
      %e2 : {Con{a, ar} == Con{a, _} : List<&2, Word(8n)>}
      {==}
    case Nil{} Con{_, _}:
      K.bool.ff({Nil{} == ys : List<&2, Word(8n)>}, h)
    case Con{_, _} Nil{}:
      K.bool.ff({xs == Nil{} : List<&2, Word(8n)>}, h)

def dec.same_refl(st: Cr.Cir.State, +ws: List<&2, Nat>) -> {R.Same(st, st, ws) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +h1 = dec.regs_kept_refl(regs, ws, 0n)
      +h2 = K.bool.and_i(Lg.Regs.kept(regs, regs, ws, 0n), U32.is_eq(limit, limit), h1, dec.u32_eq_refl(limit))
      +h3 = K.bool.and_i(Lg.Regs.kept(regs, regs, ws, 0n) && U32.is_eq(limit, limit), Sd.Name.is_eq(input, input), h2, dec.name_eq_refl(input))
      +h4 = K.bool.and_i(Lg.Regs.kept(regs, regs, ws, 0n) && U32.is_eq(limit, limit) && Sd.Name.is_eq(input, input), U32.is_eq(first, first), h3, dec.u32_eq_refl(first))
      +h5 = K.bool.and_i(Lg.Regs.kept(regs, regs, ws, 0n) && U32.is_eq(limit, limit) && Sd.Name.is_eq(input, input) && U32.is_eq(first, first), U32.is_eq(image, image), h4, dec.u32_eq_refl(image))
      +h6 = K.bool.and_i(Lg.Regs.kept(regs, regs, ws, 0n) && U32.is_eq(limit, limit) && Sd.Name.is_eq(input, input) && U32.is_eq(first, first) && U32.is_eq(image, image), U32.is_eq(outn, outn), h5, dec.u32_eq_refl(outn))
      K.bool.and_i(Lg.Regs.kept(regs, regs, ws, 0n) && U32.is_eq(limit, limit) && Sd.Name.is_eq(input, input) && U32.is_eq(first, first) && U32.is_eq(image, image) && U32.is_eq(outn, outn), Sd.Name.is_eq(out, out), h6, dec.name_eq_refl(out))

def dec.same_set(st: Cr.Cir.State, +r: Nat, +v: U32, +ws: List<&2, Nat>, +hw: {K.Has(ws, r) == True{} : Bool}) ->
  {R.Same(st, Lg.St.set(st, r, v), ws) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +h1 = dec.regs_kept_set(regs, r, v, ws, 0n, hw)
      +h2 = K.bool.and_i(Lg.Regs.kept(regs, List.set(&2, U32, regs, r, v), ws, 0n), U32.is_eq(limit, limit), h1, dec.u32_eq_refl(limit))
      +h3 = K.bool.and_i(Lg.Regs.kept(regs, List.set(&2, U32, regs, r, v), ws, 0n) && U32.is_eq(limit, limit), Sd.Name.is_eq(input, input), h2, dec.name_eq_refl(input))
      +h4 = K.bool.and_i(Lg.Regs.kept(regs, List.set(&2, U32, regs, r, v), ws, 0n) && U32.is_eq(limit, limit) && Sd.Name.is_eq(input, input), U32.is_eq(first, first), h3, dec.u32_eq_refl(first))
      +h5 = K.bool.and_i(Lg.Regs.kept(regs, List.set(&2, U32, regs, r, v), ws, 0n) && U32.is_eq(limit, limit) && Sd.Name.is_eq(input, input) && U32.is_eq(first, first), U32.is_eq(image, image), h4, dec.u32_eq_refl(image))
      +h6 = K.bool.and_i(Lg.Regs.kept(regs, List.set(&2, U32, regs, r, v), ws, 0n) && U32.is_eq(limit, limit) && Sd.Name.is_eq(input, input) && U32.is_eq(first, first) && U32.is_eq(image, image), U32.is_eq(outn, outn), h5, dec.u32_eq_refl(outn))
      K.bool.and_i(Lg.Regs.kept(regs, List.set(&2, U32, regs, r, v), ws, 0n) && U32.is_eq(limit, limit) && Sd.Name.is_eq(input, input) && U32.is_eq(first, first) && U32.is_eq(image, image) && U32.is_eq(outn, outn), Sd.Name.is_eq(out, out), h6, dec.name_eq_refl(out))

def dec.same_store(st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32, +ws: List<&2, Nat>) ->
  {R.Same(st, Lg.St.store(st, k, c, v), ws) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      dec.same_refl(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, ws)

def dec.same_trans(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +st3: Cr.Cir.State, +ws: List<&2, Nat>,
  +h1: {R.Same(st1, st2, ws) == True{} : Bool}, +h2: {R.Same(st2, st3, ws) == True{} : Bool}) ->
  {R.Same(st1, st3, ws) == True{} : Bool}:
  +a6 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st1)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st1)), h1)
  +ao1 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st1)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st1)), h1)
  +a5 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st1)), a6)
  +aon1 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st1)), a6)
  +a4 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)), a5)
  +aim1 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)), a5)
  +a3 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)), a4)
  +afi1 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)), a4)
  +a2 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)),
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)), a3)
  +ain1 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)),
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)), a3)
  +ar1 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)), a2)
  +ali1 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)), a2)
  +b6 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n) && U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st2)) &&
    Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st2)) && U32.is_eq(Lg.St.first(st3), Lg.St.first(st2)) &&
    U32.is_eq(Lg.St.image(st3), Lg.St.image(st2)) && U32.is_eq(Lg.St.outn(st3), Lg.St.outn(st2)),
    Sd.Name.is_eq(Lg.St.out(st3), Lg.St.out(st2)), h2)
  +bo2 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n) && U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st2)) &&
    Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st2)) && U32.is_eq(Lg.St.first(st3), Lg.St.first(st2)) &&
    U32.is_eq(Lg.St.image(st3), Lg.St.image(st2)) && U32.is_eq(Lg.St.outn(st3), Lg.St.outn(st2)),
    Sd.Name.is_eq(Lg.St.out(st3), Lg.St.out(st2)), h2)
  +b5 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n) && U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st2)) &&
    Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st2)) && U32.is_eq(Lg.St.first(st3), Lg.St.first(st2)) &&
    U32.is_eq(Lg.St.image(st3), Lg.St.image(st2)), U32.is_eq(Lg.St.outn(st3), Lg.St.outn(st2)), b6)
  +bon2 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n) && U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st2)) &&
    Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st2)) && U32.is_eq(Lg.St.first(st3), Lg.St.first(st2)) &&
    U32.is_eq(Lg.St.image(st3), Lg.St.image(st2)), U32.is_eq(Lg.St.outn(st3), Lg.St.outn(st2)), b6)
  +b4 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n) && U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st2)) &&
    Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st2)) && U32.is_eq(Lg.St.first(st3), Lg.St.first(st2)),
    U32.is_eq(Lg.St.image(st3), Lg.St.image(st2)), b5)
  +bim2 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n) && U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st2)) &&
    Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st2)) && U32.is_eq(Lg.St.first(st3), Lg.St.first(st2)),
    U32.is_eq(Lg.St.image(st3), Lg.St.image(st2)), b5)
  +b3 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n) && U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st2)) &&
    Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st2)), U32.is_eq(Lg.St.first(st3), Lg.St.first(st2)), b4)
  +bfi2 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n) && U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st2)) &&
    Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st2)), U32.is_eq(Lg.St.first(st3), Lg.St.first(st2)), b4)
  +b2 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n) && U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st2)),
    Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st2)), b3)
  +bin2 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n) && U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st2)),
    Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st2)), b3)
  +br2 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n), U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st2)), b2)
  +bli2 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n), U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st2)), b2)
  +hr = dec.regs_kept_trans(Lg.St.regs(st1), Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n, ar1, br2)
  +hli = Equal.trans(Bool, U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st1)), U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st2)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(Lg.St.limit(st3), z), Lg.St.limit(st1), Lg.St.limit(st2),
      Equal.sym(U32, Lg.St.limit(st2), Lg.St.limit(st1), dec.u32_eq_ok(Lg.St.limit(st2), Lg.St.limit(st1), ali1))), bli2)
  +hin = Equal.trans(Bool, Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st1)), Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st2)), True{},
    Equal.cong(List<&2, Word(8n)>, Bool, z => Sd.Name.is_eq(Lg.St.input(st3), z), Lg.St.input(st1), Lg.St.input(st2),
      Equal.sym(List<&2, Word(8n)>, Lg.St.input(st2), Lg.St.input(st1), dec.name_eq_ok(Lg.St.input(st2), Lg.St.input(st1), ain1))), bin2)
  +hfi = Equal.trans(Bool, U32.is_eq(Lg.St.first(st3), Lg.St.first(st1)), U32.is_eq(Lg.St.first(st3), Lg.St.first(st2)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(Lg.St.first(st3), z), Lg.St.first(st1), Lg.St.first(st2),
      Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st1), dec.u32_eq_ok(Lg.St.first(st2), Lg.St.first(st1), afi1))), bfi2)
  +him = Equal.trans(Bool, U32.is_eq(Lg.St.image(st3), Lg.St.image(st1)), U32.is_eq(Lg.St.image(st3), Lg.St.image(st2)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(Lg.St.image(st3), z), Lg.St.image(st1), Lg.St.image(st2),
      Equal.sym(U32, Lg.St.image(st2), Lg.St.image(st1), dec.u32_eq_ok(Lg.St.image(st2), Lg.St.image(st1), aim1))), bim2)
  +hon = Equal.trans(Bool, U32.is_eq(Lg.St.outn(st3), Lg.St.outn(st1)), U32.is_eq(Lg.St.outn(st3), Lg.St.outn(st2)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(Lg.St.outn(st3), z), Lg.St.outn(st1), Lg.St.outn(st2),
      Equal.sym(U32, Lg.St.outn(st2), Lg.St.outn(st1), dec.u32_eq_ok(Lg.St.outn(st2), Lg.St.outn(st1), aon1))), bon2)
  +ho = Equal.trans(Bool, Sd.Name.is_eq(Lg.St.out(st3), Lg.St.out(st1)), Sd.Name.is_eq(Lg.St.out(st3), Lg.St.out(st2)), True{},
    Equal.cong(List<&2, Word(8n)>, Bool, z => Sd.Name.is_eq(Lg.St.out(st3), z), Lg.St.out(st1), Lg.St.out(st2),
      Equal.sym(List<&2, Word(8n)>, Lg.St.out(st2), Lg.St.out(st1), dec.name_eq_ok(Lg.St.out(st2), Lg.St.out(st1), ao1))), bo2)
  +c2 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st3), ws, 0n), U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st1)), hr, hli)
  +c3 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st3), ws, 0n) && U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st1)),
    Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st1)), c2, hin)
  +c4 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st3), ws, 0n) && U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st1)), U32.is_eq(Lg.St.first(st3), Lg.St.first(st1)), c3, hfi)
  +c5 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st3), ws, 0n) && U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st3), Lg.St.first(st1)), U32.is_eq(Lg.St.image(st3), Lg.St.image(st1)), c4, him)
  +c6 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st3), ws, 0n) && U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st3), Lg.St.first(st1)) && U32.is_eq(Lg.St.image(st3), Lg.St.image(st1)),
    U32.is_eq(Lg.St.outn(st3), Lg.St.outn(st1)), c5, hon)
  K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st3), ws, 0n) && U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st3), Lg.St.first(st1)) && U32.is_eq(Lg.St.image(st3), Lg.St.image(st1)) &&
    U32.is_eq(Lg.St.outn(st3), Lg.St.outn(st1)), Sd.Name.is_eq(Lg.St.out(st3), Lg.St.out(st1)), c6, ho)

def dec.same_sub(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +ws1: List<&2, Nat>, +ws2: List<&2, Nat>,
  +hsub: {K.Sub(ws1, ws2) == True{} : Bool}, +h: {R.Same(st1, st2, ws1) == True{} : Bool}) ->
  {R.Same(st1, st2, ws2) == True{} : Bool}:
  +a6 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws1, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st1)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st1)), h)
  +ao = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws1, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st1)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st1)), h)
  +a5 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws1, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st1)), a6)
  +aon = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws1, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st1)), a6)
  +a4 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws1, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)), a5)
  +aim = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws1, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)), a5)
  +a3 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws1, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)), a4)
  +afi = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws1, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)), a4)
  +a2 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws1, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)),
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)), a3)
  +ain = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws1, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)),
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)), a3)
  +ar = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws1, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)), a2)
  +ali = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws1, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)), a2)
  +hr = dec.regs_kept_sub(Lg.St.regs(st1), Lg.St.regs(st2), ws1, ws2, 0n, hsub, ar)
  +c2 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws2, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)), hr, ali)
  +c3 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws2, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)),
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)), c2, ain)
  +c4 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws2, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)), c3, afi)
  +c5 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws2, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)), U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)), c4, aim)
  +c6 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws2, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)) && U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)),
    U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st1)), c5, aon)
  K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws2, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)) && U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)) &&
    U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st1)), Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st1)), c6, ao)

def dec.same_reg(st1: Cr.Cir.State, st2: Cr.Cir.State, +ws: List<&2, Nat>, +q: Nat,
  +hs: {R.Same(st1, st2, ws) == True{} : Bool}, +hn: {K.Has(ws, q) == False{} : Bool}) ->
  {Lg.Reg(st2, q) == Lg.Reg(st1, q) : Maybe<&2, U32>}:
  match st1 st2:
    case Cr.Cir.State{+r1, _, _, _, _, _, _, _, _, _} Cr.Cir.State{+r2, _, _, _, _, _, _, _, _, _}:
      +a6 = K.bool.and_l(Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
        Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)) &&
        U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st1)),
        Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st1)), hs)
      +a5 = K.bool.and_l(Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
        Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)) &&
        U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st1)), a6)
      +a4 = K.bool.and_l(Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
        Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)),
        U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)), a5)
      +a3 = K.bool.and_l(Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)) &&
        Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)), a4)
      +a2 = K.bool.and_l(Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)),
        Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)), a3)
      +ar = K.bool.and_l(Lg.Regs.kept(r1, r2, ws, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)), a2)
      dec.regs_kept_get(r1, r2, ws, 0n, q, ar, hn)

# Agree helpers
def dec.v_same_refl(+m: Cr.Cir.Cells, +c: U32) -> {Hp.V.same(m, m, c) == True{} : Bool}:
  +e0 = dec.u32_eq_refl(Hp.Fd(0n, m, c))
  +e2 = dec.u32_eq_refl(Hp.Fd(2n, m, c))
  +e3 = dec.u32_eq_refl(Hp.Fd(3n, m, c))
  +e4 = dec.u32_eq_refl(Hp.Fd(4n, m, c))
  +h2 = K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)), e0, e2)
  +h3 = K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)), h2, e3)
  K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)) &&
    U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m, c), Hp.Fd(4n, m, c)), h3, e4)

def dec.v_same_fd0(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}:
  +h3 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) &&
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h)
  +h2 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h3)
  dec.u32_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c),
    K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), h2))

def dec.v_same_fd2(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32}:
  +h3 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) &&
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h)
  +h2 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h3)
  dec.u32_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), h2))

def dec.v_same_fd3(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}:
  +h3 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) &&
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h)
  dec.u32_eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h3))

def dec.v_same_fd4(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(4n, m2, c) == Hp.Fd(4n, m, c) : U32}:
  dec.u32_eq_ok(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) &&
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h))

def dec.v_same_ptrs(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Ptrs(m2, c) == Hp.Ptrs(m, c) : List<&2, U32>}:
  +e0 = dec.v_same_fd0(m, m2, c, h)
  +e2 = dec.v_same_fd2(m, m2, c, h)
  +e3 = dec.v_same_fd3(m, m2, c, h)
  +e4 = dec.v_same_fd4(m, m2, c, h)
  +emk = Equal.cong(U32, U32, f0 => Bool.pick(U32, U32.is_ne(U32.and(f0, Mc.F.build()), 0),
    U32.and(Hs.Tbl.mask(U32.and(f0, 63)), U32.not(U32.shrn(U32.and(f0, 57344), 13n))), Hs.Tbl.mask(U32.and(f0, 63))),
    Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
  %Equal.sym(U32, Hp.V.mask(m2, c), Hp.V.mask(m, c), emk) :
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

def dec.v_same_trans(+m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells, +c: U32,
  +h1: {Hp.V.same(m1, m2, c) == True{} : Bool}, +h2: {Hp.V.same(m2, m3, c) == True{} : Bool}) ->
  {Hp.V.same(m1, m3, c) == True{} : Bool}:
  +e0 = Equal.trans(U32, Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), dec.v_same_fd0(m2, m3, c, h2), dec.v_same_fd0(m1, m2, c, h1))
  +e2 = Equal.trans(U32, Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c), dec.v_same_fd2(m2, m3, c, h2), dec.v_same_fd2(m1, m2, c, h1))
  +e3 = Equal.trans(U32, Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c), dec.v_same_fd3(m2, m3, c, h2), dec.v_same_fd3(m1, m2, c, h1))
  +e4 = Equal.trans(U32, Hp.Fd(4n, m3, c), Hp.Fd(4n, m2, c), Hp.Fd(4n, m1, c), dec.v_same_fd4(m2, m3, c, h2), dec.v_same_fd4(m1, m2, c, h1))
  +q0 = Equal.trans(Bool, U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(0n, m1, c), Hp.Fd(0n, m1, c)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(0n, m1, c)), Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c), e0), dec.u32_eq_refl(Hp.Fd(0n, m1, c)))
  +q2 = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)), U32.is_eq(Hp.Fd(2n, m1, c), Hp.Fd(2n, m1, c)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(2n, m1, c)), Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c), e2), dec.u32_eq_refl(Hp.Fd(2n, m1, c)))
  +q3 = Equal.trans(Bool, U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)), U32.is_eq(Hp.Fd(3n, m1, c), Hp.Fd(3n, m1, c)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(3n, m1, c)), Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c), e3), dec.u32_eq_refl(Hp.Fd(3n, m1, c)))
  +q4 = Equal.trans(Bool, U32.is_eq(Hp.Fd(4n, m3, c), Hp.Fd(4n, m1, c)), U32.is_eq(Hp.Fd(4n, m1, c), Hp.Fd(4n, m1, c)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(4n, m1, c)), Hp.Fd(4n, m3, c), Hp.Fd(4n, m1, c), e4), dec.u32_eq_refl(Hp.Fd(4n, m1, c)))
  +c2 = K.bool.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)), q0, q2)
  +c3 = K.bool.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)),
    U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)), c2, q3)
  K.bool.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)) &&
    U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)), U32.is_eq(Hp.Fd(4n, m3, c), Hp.Fd(4n, m1, c)), c3, q4)

def dec.agree_mem(cs: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {Hp.Agree(cs, m, m2) == True{} : Bool}, +hm: {K.Mem(cs, c) == True{} : Bool}) ->
  {Hp.V.same(m, m2, c) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.V.same(m, m2, c) == True{} : Bool}, hm)
    case Con{+h, +t}:
      +h1 = K.bool.and_l(Hp.V.same(m, m2, h), Hp.Agree(t, m, m2), ha)
      +h2 = K.bool.and_r(Hp.V.same(m, m2, h), Hp.Agree(t, m, m2), ha)
      dec.or_elim(U32.is_eq(h, c), K.Mem(t, c), {Hp.V.same(m, m2, c) == True{} : Bool}, hm,
        eh => Equal.trans(Bool, Hp.V.same(m, m2, c), Hp.V.same(m, m2, h), True{},
          Equal.cong(U32, Bool, z => Hp.V.same(m, m2, z), c, h, Equal.sym(U32, h, c, dec.u32_eq_ok(h, c, eh))), h1),
        mt => dec.agree_mem(t, m, m2, c, h2, mt))

def dec.agree_sub(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hs: {R.Live.sub(xs, ys) == True{} : Bool}, +ha: {Hp.Agree(ys, m, m2) == True{} : Bool}) ->
  {Hp.Agree(xs, m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      K.bool.and_i(Hp.V.same(m, m2, h), Hp.Agree(t, m, m2),
        dec.agree_mem(ys, m, m2, h, ha, K.bool.and_l(K.Mem(ys, h), R.Live.sub(t, ys), hs)),
        dec.agree_sub(t, ys, m, m2, K.bool.and_r(K.Mem(ys, h), R.Live.sub(t, ys), hs), ha))

def dec.agree_app(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells) ->
  {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == Bool.and(Hp.Agree(xs, m, m2), Hp.Agree(ys, m, m2)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +ih = dec.agree_app(t, ys, m, m2)
      K.bool.case(Hp.V.same(m, m2, h),
        {Bool.and(Hp.V.same(m, m2, h), Hp.Agree(List.append(&2, U32, t, ys), m, m2)) ==
          Bool.and(Bool.and(Hp.V.same(m, m2, h), Hp.Agree(t, m, m2)), Hp.Agree(ys, m, m2)) : Bool},
        ht => (
          %Equal.sym(Bool, Hp.V.same(m, m2, h), True{}, ht) :
            {Bool.and(_, Hp.Agree(List.append(&2, U32, t, ys), m, m2)) ==
              Bool.and(Bool.and(_, Hp.Agree(t, m, m2)), Hp.Agree(ys, m, m2)) : Bool}
          ih),
        hf => (
          %Equal.sym(Bool, Hp.V.same(m, m2, h), False{}, hf) :
            {Bool.and(_, Hp.Agree(List.append(&2, U32, t, ys), m, m2)) ==
              Bool.and(Bool.and(_, Hp.Agree(t, m, m2)), Hp.Agree(ys, m, m2)) : Bool}
          {==}))

def dec.refs_agree(cs: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +u: U32,
  +ha: {Hp.Agree(cs, m, m2) == True{} : Bool}) -> {Hp.V.refs(cs, m2, u) == Hp.V.refs(cs, m, u) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +h1 = K.bool.and_l(Hp.V.same(m, m2, h), Hp.Agree(t, m, m2), ha)
      +h2 = K.bool.and_r(Hp.V.same(m, m2, h), Hp.Agree(t, m, m2), ha)
      +ep = dec.v_same_ptrs(m, m2, h, h1)
      +ih = dec.refs_agree(t, m, m2, u, h2)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(m2, h), Hp.Ptrs(m, h), ep) :
        {Nat.add(Hp.V.occ(_, u), Hp.V.refs(t, m2, u)) == Nat.add(Hp.V.occ(Hp.Ptrs(m, h), u), Hp.V.refs(t, m, u)) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Hp.V.occ(Hp.Ptrs(m, h), u), z), Hp.V.refs(t, m2, u), Hp.V.refs(t, m, u), ih)

# Stat helpers
def dec.stat_go_store1(n: Nat, +m: Cr.Cir.Cells, +c: U32, +o: U32, +v: U32) ->
  {R.Stat.go(n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c) == R.Stat.go(n, m, c) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +ef = K.bool.case(U32.is_eq(o, c), {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32},
        ht => (
          +eo = dec.u32_eq_ok(o, c, ht)
          %Equal.sym(U32, o, c, eo) : {Hp.Fd(0n, Cr.Cir.Cells.set(m, _, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, _), v)), c) == Hp.Fd(0n, m, c) : U32}
          dec.fd_store_same(m, c, 1n, v, 0n, {==}, {==})),
        hf => dec.fd_store_ne(m, o, 1n, v, 0n, c, hf))
      +efl = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef)
      +ih = dec.stat_go_store1(k, m, U32.inc(c), o, v)
      %Equal.sym(Bool, Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), efl) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), R.Stat.go(k, m2, U32.inc(c))) ==
          Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), R.Stat.go(k, m, U32.inc(c))) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z),
        R.Stat.go(k, m2, U32.inc(c)), R.Stat.go(k, m, U32.inc(c)), ih)

def dec.stat_store1(st: Cr.Cir.State, +o: U32, +v: U32) ->
  {R.Stat(Lg.St.store(st, 1n, o, v)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, +cells, +next, +first, _, _, _, _, _, _}:
      dec.stat_go_store1(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, first, o, v)

def dec.stat_set(st: Cr.Cir.State, +r: Nat, +v: U32) ->
  {R.Stat(Lg.St.set(st, r, v)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def dec.stat_go_store_free(n: Nat, +m: Cr.Cir.Cells, +c: U32, +o: U32) ->
  N.Le(R.Stat.go(n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, o), Mc.K.free())), c), R.Stat.go(n, m, c)):
  match n:
    case 0n:
      N.le_zero(0n)
    case 1n+k:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, o), Mc.K.free()))
      +ih = dec.stat_go_store_free(k, m, U32.inc(c), o)
      +h1 = K.bool.case(U32.is_eq(o, c),
        N.Le(Bool.pick(Nat, Hp.Fl(m2, c, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)),
        ht => (
          +eo = dec.u32_eq_ok(o, c, ht)
          +ef = Equal.trans(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, c), Mc.K.free())), c), Mc.K.free(),
            Equal.cong(U32, U32, z => Hp.Fd(0n, Cr.Cir.Cells.set(m, z, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, z), Mc.K.free())), c), o, c, eo),
            dec.fd_store_same(m, c, 0n, Mc.K.free(), 0n, {==}, {==}))
          +efl = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, c), Mc.K.free(), ef)
          N.le_rw_l(0n, Bool.pick(Nat, Hp.Fl(m2, c, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n),
            Equal.cong(Bool, Nat, z => Bool.pick(Nat, z, 1n, 0n), False{}, Hp.Fl(m2, c, Mc.F.static()),
              Equal.sym(Bool, Hp.Fl(m2, c, Mc.F.static()), False{}, efl)),
            N.le_zero(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)))),
        hf => (
          +ef = dec.fd_store_ne(m, o, 0n, Mc.K.free(), 0n, c, hf)
          +efl = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef)
          N.le_rw_l(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m2, c, Mc.F.static()), 1n, 0n),
            Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n),
            Equal.cong(Bool, Nat, z => Bool.pick(Nat, z, 1n, 0n), Hp.Fl(m, c, Mc.F.static()), Hp.Fl(m2, c, Mc.F.static()),
              Equal.sym(Bool, Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), efl)),
            N.le_refl(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)))))
      dec.nat_add_le(Bool.pick(Nat, Hp.Fl(m2, c, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n),
        R.Stat.go(k, m2, U32.inc(c)), R.Stat.go(k, m, U32.inc(c)), h1, ih)

def dec.stat_store_free(st: Cr.Cir.State, +o: U32) ->
  {Nat.is_le(R.Stat(Lg.St.store(st, 0n, o, Mc.K.free())), R.Stat(st)) == True{} : Bool}:
  match st:
    case Cr.Cir.State{_, +cells, +next, +first, _, _, _, _, _, _}:
      +n = Nat.sub(U32.to_nat(next), U32.to_nat(first))
      dec.fromT(Nat.is_le(R.Stat.go(n, Cr.Cir.Cells.set(cells, o, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cells, o), Mc.K.free())), first),
        R.Stat.go(n, cells, first)),
        dec.stat_go_store_free(n, cells, first, o))

# ImgOK.agree helpers
def dec.img_agree_go_refl(n: Nat, +c: U32, +m: Cr.Cir.Cells) ->
  {I.ImgOK.agree.go(n, c, m, m) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      K.bool.and_i(Hp.V.same(m, m, c), I.ImgOK.agree.go(j, U32.inc(c), m, m),
        dec.v_same_refl(m, c), dec.img_agree_go_refl(j, U32.inc(c), m))

def dec.img_agree_refl(+x: Hp.Cx, +m: Cr.Cir.Cells) -> {I.ImgOK.agree(x, m, m) == True{} : Bool}:
  K.bool.or_r(U32.is_lt(Hp.Cx.im(x), 15),
    I.ImgOK.agree.go(15n, 1, m, m) && I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m, m),
    K.bool.and_i(I.ImgOK.agree.go(15n, 1, m, m), I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m, m),
      dec.img_agree_go_refl(15n, 1, m), dec.img_agree_go_refl(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m)))

def dec.img_agree_go_trans(n: Nat, +c: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h1: {I.ImgOK.agree.go(n, c, m1, m2) == True{} : Bool},
  +h2: {I.ImgOK.agree.go(n, c, m2, m3) == True{} : Bool}) ->
  {I.ImgOK.agree.go(n, c, m1, m3) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      K.bool.and_i(Hp.V.same(m1, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m3),
        dec.v_same_trans(m1, m2, m3, c,
          K.bool.and_l(Hp.V.same(m1, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m2), h1),
          K.bool.and_l(Hp.V.same(m2, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m2, m3), h2)),
        dec.img_agree_go_trans(j, U32.inc(c), m1, m2, m3,
          K.bool.and_r(Hp.V.same(m1, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m2), h1),
          K.bool.and_r(Hp.V.same(m2, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m2, m3), h2)))

def dec.img_agree_trans(+x: Hp.Cx, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h1: {I.ImgOK.agree(x, m1, m2) == True{} : Bool},
  +h2: {I.ImgOK.agree(x, m2, m3) == True{} : Bool}) ->
  {I.ImgOK.agree(x, m1, m3) == True{} : Bool}:
  dec.or_elim(U32.is_lt(Hp.Cx.im(x), 15),
    I.ImgOK.agree.go(15n, 1, m1, m2) && I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m1, m2),
    {I.ImgOK.agree(x, m1, m3) == True{} : Bool}, h1,
    hlt => K.bool.or_l(U32.is_lt(Hp.Cx.im(x), 15),
      I.ImgOK.agree.go(15n, 1, m1, m3) && I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m1, m3), hlt),
    ha1 => dec.or_elim(U32.is_lt(Hp.Cx.im(x), 15),
      I.ImgOK.agree.go(15n, 1, m2, m3) && I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m2, m3),
      {I.ImgOK.agree(x, m1, m3) == True{} : Bool}, h2,
      hlt => K.bool.or_l(U32.is_lt(Hp.Cx.im(x), 15),
        I.ImgOK.agree.go(15n, 1, m1, m3) && I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m1, m3), hlt),
      ha2 => K.bool.or_r(U32.is_lt(Hp.Cx.im(x), 15),
        I.ImgOK.agree.go(15n, 1, m1, m3) && I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m1, m3),
        K.bool.and_i(I.ImgOK.agree.go(15n, 1, m1, m3), I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m1, m3),
          dec.img_agree_go_trans(15n, 1, m1, m2, m3,
            K.bool.and_l(I.ImgOK.agree.go(15n, 1, m1, m2), I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m1, m2), ha1),
            K.bool.and_l(I.ImgOK.agree.go(15n, 1, m2, m3), I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m2, m3), ha2)),
          dec.img_agree_go_trans(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m1, m2, m3,
            K.bool.and_r(I.ImgOK.agree.go(15n, 1, m1, m2), I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m1, m2), ha1),
            K.bool.and_r(I.ImgOK.agree.go(15n, 1, m2, m3), I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m2, m3), ha2))))))

# Cir.eval helpers
def dec.eval_field_g(+k: Nat, +r: Nat, st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.f(k, Mc.M.g(r)), st) == Some{Hp.Fd(k, Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, regs, r), Some{c}, hr) :
        {Cr.Cir.eval.field(k, _, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) == Some{Hp.Fd(k, cells, c)} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(c, image, first, next), True{}, hc) :
        {Cr.Cir.eval.field.if(_, k, cells, c) == Some{Hp.Fd(k, cells, c)} : Maybe<&2, U32>}
      {==}

def dec.eval_op(+o: Wa.Wasm.Op, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32, +vb: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval(b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Cr.Cir.Expr.op{o, a, b}, st) == Some{Wa.Wasm.op(o, va, vb)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st), Some{va}, ha) :
    {Cr.Cir.eval.op(o, _, Cr.Cir.eval(b, st)) == Some{Wa.Wasm.op(o, va, vb)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(b, st), Some{vb}, hb) :
    {Cr.Cir.eval.op(o, Some{va}, _) == Some{Wa.Wasm.op(o, va, vb)} : Maybe<&2, U32>}
  {==}

def dec.eval_eqz(+a: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{va} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Cr.Cir.Expr.eqz{a}, st) == Some{Bool.to_u32(U32.is_zero(va))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st), Some{va}, ha) :
    {Cr.Cir.eval.eqz(_) == Some{Bool.to_u32(U32.is_zero(va))} : Maybe<&2, U32>}
  {==}

def dec.eval_not_flag(+r: Nat, +fl: U32, +st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), fl)), st) ==
    Some{Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(Lg.St.cells(st), c, fl))))} : Maybe<&2, U32>}:
  +ef0 = dec.eval_field_g(0n, r, st, c, hr, hc)
  +eand = dec.eval_op(Wa.Wasm.Op.and{}, Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(fl), st, Hp.Fd(0n, Lg.St.cells(st), c), fl, ef0, {==})
  +ene = dec.eval_op(Wa.Wasm.Op.ne{}, Mc.M.and(Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(fl)), Mc.M.c(0), st,
    U32.and(Hp.Fd(0n, Lg.St.cells(st), c), fl), 0, eand, {==})
  dec.eval_eqz(Mc.M.flag(Mc.M.g(r), fl), st, Bool.to_u32(Hp.Fl(Lg.St.cells(st), c, fl)), ene)

def dec.eval_field_e(+k: Nat, +e: Cr.Cir.Expr, st: Cr.Cir.State, +idx: U32,
  +he: {Cr.Cir.eval(e, st) == Some{idx} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, idx) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.f(k, e), st) == Some{Hp.Fd(k, Lg.St.cells(st), idx)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(e, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}), Some{idx}, he) :
        {Cr.Cir.eval.field(k, _, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) == Some{Hp.Fd(k, cells, idx)} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(idx, image, first, next), True{}, hc) :
        {Cr.Cir.eval.field.if(_, k, cells, idx) == Some{Hp.Fd(k, cells, idx)} : Maybe<&2, U32>}
      {==}

def dec.eval_entry2(+r: Nat, +st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, c) == True{} : Bool},
  +ht: {Lg.St.is_cell(st, U32.add(Mc.I.table(), Hp.Tg(Lg.St.cells(st), c))) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.entry(2n, Mc.M.g(r)), st) == Some{Hp.Fd(2n, Lg.St.cells(st), U32.add(Mc.I.table(), Hp.Tg(Lg.St.cells(st), c)))} : Maybe<&2, U32>}:
  +ef0 = dec.eval_field_g(0n, r, st, c, hr, hc)
  +etg = dec.eval_op(Wa.Wasm.Op.and{}, Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(63), st, Hp.Fd(0n, Lg.St.cells(st), c), 63, ef0, {==})
  +ead = dec.eval_op(Wa.Wasm.Op.add{}, Mc.M.c(Mc.I.table()), Mc.M.tag(Mc.M.g(r)), st, Mc.I.table(), Hp.Tg(Lg.St.cells(st), c), {==}, etg)
  dec.eval_field_e(2n, Mc.M.add(Mc.M.c(Mc.I.table()), Mc.M.tag(Mc.M.g(r))), st, U32.add(Mc.I.table(), Hp.Tg(Lg.St.cells(st), c)), ead, ht)

# Open goals (Sections 2-4 next)

def R.dec.spec(x, st, L, rs, fs, chs, r, c, d, t, hs, hr, hw):
  ?TODO

def R.release_arg.spec(x, st, L, rs, fs, chs, a, c, ag, as, hs, hr, hw):
  ?TODO

def R.release_all.spec(x, st, L, rs, fs, chs, l, c, as, hs, hr, hw):
  ?TODO
