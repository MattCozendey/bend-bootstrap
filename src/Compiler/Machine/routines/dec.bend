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
import ../logic/impl.bend as LgP
import ../header/impl.bend as HsP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC
import ../image/impl.bend as IP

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

def dec.nat_le_refl(+a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  dec.fromT(Nat.is_le(a, a), N.le_refl(a))

def dec.nat_le_trans(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool},
  +h2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  dec.fromT(Nat.is_le(a, c), N.le_trans(a, b, c, N.toLe(a, b, h1), N.toLe(b, c, h2)))

def dec.nat_add_le(+a: Nat, +b: Nat, +c: Nat, +d: Nat,
  h1: N.Le(a, b), h2: N.Le(c, d)) -> N.Le(Nat.add(a, c), Nat.add(b, d)):
  N.add_mono(a, b, c, d, h1, h2)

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

def dec.nat_pred(z: Nat) -> Nat:
  match z:
    case 0n:
      0n
    case 1n+p:
      p

def dec.nat_succ_inj(+a: Nat, +b: Nat, +h: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, z => dec.nat_pred(z), 1n+a, 1n+b, h)

def dec.nat_sub_le(+a: Nat, +b: Nat) -> N.Le(Nat.sub(a, b), a):
  match a b:
    case 0n _:
      N.le_zero(0n)
    case 1n+p 0n:
      N.le_refl(1n+p)
    case 1n+p 1n+q:
      N.le_succ(Nat.sub(p, q), p, dec.nat_sub_le(p, q))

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

def dec.nat_add_cancel_l(+a: Nat, +b: Nat, +c: Nat, +h: {Nat.add(a, b) == Nat.add(a, c) : Nat}) -> {b == c : Nat}:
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
      N.le_rw_r(x, x, y, h, N.le_refl(x))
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
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, hr), h)))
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
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, h), hr)))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_rw_r(1n+y, x, y, h, hr)))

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
      +h2 = N.le_rw_r(1n+U32.to_nat(a), U32.to_nat(b), 0n, Equal.cong(U32, Nat, z => U32.to_nat(z), b, 0, eb), h1)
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

def dec.adc_sub1_f(+p: Nat, +at: Word(p), +k: Nat, +h: {Nat.double(Word.to_nat(p, at)) == 1n+k : Nat},
  w: Nat, +ew: {Word.to_nat(p, at) == w : Nat},
  ih: @+m:Nat -> @+em:{Word.to_nat(p, at) == 1n+m : Nat} -> {Word.to_nat(p, Word.adc(p, at, N.ones(p, 0n), True{}, False{})) == m : Nat}) ->
  {1n+Nat.double(Word.to_nat(p, Word.adc(p, at, N.ones(p, 0n), True{}, False{}))) == k : Nat}:
  match w:
    case 0n:
      +ez = Equal.trans(Nat, 0n, Nat.double(Word.to_nat(p, at)), 1n+k,
        Equal.cong(Nat, Nat, z => Nat.double(z), 0n, Word.to_nat(p, at), Equal.sym(Nat, Word.to_nat(p, at), 0n, ew)), h)
      K.bool.tf({1n+Nat.double(Word.to_nat(p, Word.adc(p, at, N.ones(p, 0n), True{}, False{}))) == k : Nat},
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, 1n+k, ez))
    case 1n++m:
      +e1 = Equal.cong(Nat, Nat, z => 1n+Nat.double(z),
        Word.to_nat(p, Word.adc(p, at, N.ones(p, 0n), True{}, False{})), m, ih(m, ew))
      +e2 = Equal.trans(Nat, 2n+Nat.double(m), Nat.double(Word.to_nat(p, at)), 1n+k,
        Equal.cong(Nat, Nat, z => Nat.double(z), 1n+m, Word.to_nat(p, at), Equal.sym(Nat, Word.to_nat(p, at), 1n+m, ew)), h)
      Equal.trans(Nat, 1n+Nat.double(Word.to_nat(p, Word.adc(p, at, N.ones(p, 0n), True{}, False{}))),
        1n+Nat.double(m), k, e1, dec.nat_succ_inj(1n+Nat.double(m), k, e2))

def dec.adc_sub1_nat(+n: Nat, a: Word(n), +k: Nat, +h: {Word.to_nat(n, a) == 1n+k : Nat}) ->
  {Word.to_nat(n, Word.adc(n, a, N.ones(n, 0n), True{}, False{})) == k : Nat}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          K.bool.tf({0n == k : Nat}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, 1n+k, h))
    case 1n+p:
      match a:
        case WCon{True{}, +at}:
          +ea = dec.adc_zero_t(p, at)
          +e1 = Equal.cong(Word(p), Nat, z => Nat.double(Word.to_nat(p, z)),
            Word.adc(p, at, N.ones(p, 0n), True{}, True{}), at, ea)
          Equal.trans(Nat, Nat.double(Word.to_nat(p, Word.adc(p, at, N.ones(p, 0n), True{}, True{}))),
            Nat.double(Word.to_nat(p, at)), k, e1, dec.nat_succ_inj(Nat.double(Word.to_nat(p, at)), k, h))
        case WCon{False{}, +at}:
          dec.adc_sub1_f(p, at, k, h, Word.to_nat(p, at), {==}, m => em => dec.adc_sub1_nat(p, at, m, em))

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
      dec.adc_sub1_f(p, at, k, h, Word.to_nat(p, at), {==}, m => em => dec.adc_sub1_nat(p, at, m, em))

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

def dec.shrunk_refl(+L: List<&2, U32>) -> {R.Shrunk(L, L) == True{} : Bool}:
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

def dec.same_reg(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>, +q: Nat,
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

def dec.stat_go_store_free(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +o: U32) ->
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

# =============================================================================
# Section 2: Tags, Fix, Part, V.tm, V.cells, and V.held helpers
# =============================================================================

# Tag separation helpers
# ----------------------

def dec.v_tag_lt19(t: Bk.Term) -> {U32.is_lt(Hp.V.tag(t), 19) == True{} : Bool}:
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

def dec.fk_tag_nlt19(k: A.FK) -> {U32.is_lt(A.FK.tag(k), 19) == False{} : Bool}:
  match k:
    case A.FK.arg{}:
      {==}
    case A.FK.val{}:
      {==}
    case A.FK.fun{}:
      {==}
    case A.FK.let{}:
      {==}
    case A.FK.tupb{}:
      {==}
    case A.FK.tupa{}:
      {==}
    case A.FK.rwt{}:
      {==}
    case A.FK.minb{}:
      {==}
    case A.FK.mina{}:
      {==}

def dec.fk_tag_ne_arg(k: A.FK) -> {U32.is_eq(Mc.K.arg(), A.FK.tag(k)) == False{} : Bool}:
  match k:
    case A.FK.arg{}:
      {==}
    case A.FK.val{}:
      {==}
    case A.FK.fun{}:
      {==}
    case A.FK.let{}:
      {==}
    case A.FK.tupb{}:
      {==}
    case A.FK.tupa{}:
      {==}
    case A.FK.rwt{}:
      {==}
    case A.FK.minb{}:
      {==}
    case A.FK.mina{}:
      {==}

def dec.fk_tag_ne_lt19(-G: Type, +k: A.FK, +tg: U32, +hlt: {U32.is_lt(tg, 19) == True{} : Bool},
  +heq: {U32.is_eq(tg, A.FK.tag(k)) == True{} : Bool}) -> G:
  +et = dec.u32_eq_ok(tg, A.FK.tag(k), heq)
  +h2 = Equal.trans(Bool, U32.is_lt(A.FK.tag(k), 19), U32.is_lt(tg, 19), True{},
    Equal.cong(U32, Bool, z => U32.is_lt(z, 19), A.FK.tag(k), tg, Equal.sym(U32, tg, A.FK.tag(k), et)), hlt)
  K.bool.tf2(G, U32.is_lt(A.FK.tag(k), 19), h2, dec.fk_tag_nlt19(k))

def dec.arg_ne_lt19(-G: Type, +tg: U32, +hlt: {U32.is_lt(tg, 19) == True{} : Bool},
  +heq: {U32.is_eq(tg, Mc.K.arg()) == True{} : Bool}) -> G:
  +et = dec.u32_eq_ok(tg, Mc.K.arg(), heq)
  +h2 = Equal.trans(Bool, U32.is_lt(Mc.K.arg(), 19), U32.is_lt(tg, 19), True{},
    Equal.cong(U32, Bool, z => U32.is_lt(z, 19), Mc.K.arg(), tg, Equal.sym(U32, tg, Mc.K.arg(), et)), hlt)
  K.bool.ff(G, h2)

# Fix accessors & is_cell helpers
# -------------------------------

def dec.fix_parts(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}, -G: Type,
  k: @+himg:{Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool} ->
     @+eim:{Hp.Cx.im(x) == Lg.St.image(st) : U32} ->
     @+efi:{Hp.Cx.fi(x) == Lg.St.first(st) : U32} ->
     @+himfi:{U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool} ->
     @+hfinx:{U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool} ->
     @+hnxmax:{U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool} ->
     @+hnr:{Lg.St.nregs(st) == Mc.Mach.regs() : Nat} ->
     @+hon:{U32.is_zero(Lg.St.outn(st)) == True{} : Bool} ->
     @+ho:{Hp.V.no_out(Lg.St.out(st)) == True{} : Bool} ->
     @+hfr:{U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool} -> G) -> G:
  +p1 = Hp.ImgOK(x, Lg.St.cells(st))
  +p2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +p3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +p4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +p5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +p6 = U32.is_le(Lg.St.next(st), 214748364)
  +p7 = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +p8 = U32.is_zero(Lg.St.outn(st))
  +p9 = Hp.V.no_out(Lg.St.out(st))
  +p10 = U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +a9 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8 && p9, p10, hf)
  +h10 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8 && p9, p10, hf)
  +a8 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8, p9, a9)
  +h9 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8, p9, a9)
  +a7 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, a8)
  +h8 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, a8)
  +a6 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, a7)
  +h7 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, a7)
  +a5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, a6)
  +h6 = K.bool.and_r(p1 && p2 && p3 && p4 && p5, p6, a6)
  +a4 = K.bool.and_l(p1 && p2 && p3 && p4, p5, a5)
  +h5 = K.bool.and_r(p1 && p2 && p3 && p4, p5, a5)
  +a3 = K.bool.and_l(p1 && p2 && p3, p4, a4)
  +h4 = K.bool.and_r(p1 && p2 && p3, p4, a4)
  +a2 = K.bool.and_l(p1 && p2, p3, a3)
  +h3 = K.bool.and_r(p1 && p2, p3, a3)
  +h1 = K.bool.and_l(p1, p2, a2)
  +h2 = K.bool.and_r(p1, p2, a2)
  k(h1, dec.u32_eq_ok(Hp.Cx.im(x), Lg.St.image(st), h2), dec.u32_eq_ok(Hp.Cx.fi(x), Lg.St.first(st), h3),
    h4, h5, h6, K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(), h7), h8, h9, h10)

def dec.fix_mk(+x: Hp.Cx, +st: Cr.Cir.State,
  +himg: {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool},
  +eim: {Hp.Cx.im(x) == Lg.St.image(st) : U32},
  +efi: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfinx: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +hnxmax: {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool},
  +hnr: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +hon: {U32.is_zero(Lg.St.outn(st)) == True{} : Bool},
  +ho: {Hp.V.no_out(Lg.St.out(st)) == True{} : Bool},
  +hfr: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}) ->
  {Hp.Fix(x, st) == True{} : Bool}:
  +h2 = Equal.trans(Bool, U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Lg.St.image(st), Lg.St.image(st)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Lg.St.image(st)), Hp.Cx.im(x), Lg.St.image(st), eim), dec.u32_eq_refl(Lg.St.image(st)))
  +h3 = Equal.trans(Bool, U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), U32.is_eq(Lg.St.first(st), Lg.St.first(st)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Lg.St.first(st)), Hp.Cx.fi(x), Lg.St.first(st), efi), dec.u32_eq_refl(Lg.St.first(st)))
  +h7 = Equal.trans(Bool, Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), Nat.is_eq(Mc.Mach.regs(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_eq(z, Mc.Mach.regs()), Lg.St.nregs(st), Mc.Mach.regs(), hnr), {==})
  +p1 = Hp.ImgOK(x, Lg.St.cells(st))
  +p2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +p3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +p4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +p5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +p6 = U32.is_le(Lg.St.next(st), 214748364)
  +p7 = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +p8 = U32.is_zero(Lg.St.outn(st))
  +p9 = Hp.V.no_out(Lg.St.out(st))
  +p10 = U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +c2 = K.bool.and_i(p1, p2, himg, h2)
  +c3 = K.bool.and_i(p1 && p2, p3, c2, h3)
  +c4 = K.bool.and_i(p1 && p2 && p3, p4, c3, himfi)
  +c5 = K.bool.and_i(p1 && p2 && p3 && p4, p5, c4, hfinx)
  +c6 = K.bool.and_i(p1 && p2 && p3 && p4 && p5, p6, c5, hnxmax)
  +c7 = K.bool.and_i(p1 && p2 && p3 && p4 && p5 && p6, p7, c6, h7)
  +c8 = K.bool.and_i(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, c7, hon)
  +c9 = K.bool.and_i(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8, p9, c8, ho)
  K.bool.and_i(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8 && p9, p10, c9, hfr)

def dec.imgok_290(+x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK(x, m) == True{} : Bool}) ->
  {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool}:
  +a = K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) &&
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book()), h)
  +b = K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), a)
  K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)), Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m), b)

def dec.fix_own_is_cell(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +ho: {Hp.V.own(x, st, c) == True{} : Bool}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  dec.fix_parts(x, st, hf, {Lg.St.is_cell(st, c) == True{} : Bool},
    himg => eim => efi => himfi => hfinx => hnxmax => hnr => hon => hout => hfr => (
      +h1 = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), ho)
      +h2 = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), ho)
      +h1s = Equal.trans(Bool, U32.is_le(Lg.St.first(st), c), U32.is_le(Hp.Cx.fi(x), c), True{},
        Equal.cong(U32, Bool, z => U32.is_le(z, c), Lg.St.first(st), Hp.Cx.fi(x), Equal.sym(U32, Hp.Cx.fi(x), Lg.St.first(st), efi)), h1)
      K.bool.or_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
        U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)),
        K.bool.and_i(U32.is_le(Lg.St.first(st), c), U32.is_lt(c, Lg.St.next(st)), h1s, h2))))

def dec.fix_own_nz(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +ho: {Hp.V.own(x, st, c) == True{} : Bool}) ->
  {U32.is_zero(c) == False{} : Bool}:
  dec.fix_parts(x, st, hf, {U32.is_zero(c) == False{} : Bool},
    himg => eim => efi => himfi => hfinx => hnxmax => hnr => hon => hout => hfr => (
      +h290 = dec.imgok_290(x, Lg.St.cells(st), himg)
      +hfic = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), ho)
      +hlt = dec.u32_le_lt_trans(290, Hp.Cx.im(x), Hp.Cx.fi(x), h290, himfi)
      dec.u32_lt_ne_zero(290, c, dec.u32_lt_le_trans(290, Hp.Cx.fi(x), c, hlt, hfic))))

def dec.fix_own_gt_im(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +ho: {Hp.V.own(x, st, c) == True{} : Bool}) ->
  {U32.is_lt(Hp.Cx.im(x), c) == True{} : Bool}:
  dec.fix_parts(x, st, hf, {U32.is_lt(Hp.Cx.im(x), c) == True{} : Bool},
    himg => eim => efi => himfi => hfinx => hnxmax => hnr => hon => hout => hfr => (
      +hfic = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), ho)
      dec.u32_lt_le_trans(Hp.Cx.im(x), Hp.Cx.fi(x), c, himfi, hfic)))

def dec.fix_img_is_cell(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +hi: {Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  dec.fix_parts(x, st, hf, {Lg.St.is_cell(st, c) == True{} : Bool},
    himg => eim => efi => himfi => hfinx => hnxmax => hnr => hon => hout => hfr => (
      +a = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), hi)
      +h1 = K.bool.and_l(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), a)
      +h2 = K.bool.and_r(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), a)
      +h2s = Equal.trans(Bool, U32.is_le(c, Lg.St.image(st)), U32.is_le(c, Hp.Cx.im(x)), True{},
        Equal.cong(U32, Bool, z => U32.is_le(c, z), Lg.St.image(st), Hp.Cx.im(x), Equal.sym(U32, Hp.Cx.im(x), Lg.St.image(st), eim)), h2)
      K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
        U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)),
        K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Lg.St.image(st)), h1, h2s))))

def dec.fix_tbl_is_cell(+x: Hp.Cx, +st: Cr.Cir.State, +tg: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +htg: {U32.is_lt(tg, 19) == True{} : Bool}) ->
  {Lg.St.is_cell(st, U32.add(Mc.I.table(), tg)) == True{} : Bool}:
  dec.fix_parts(x, st, hf, {Lg.St.is_cell(st, U32.add(Mc.I.table(), tg)) == True{} : Bool},
    himg => eim => efi => himfi => hfinx => hnxmax => hnr => hon => hout => hfr => (
      +u = U32.add(Mc.I.table(), tg)
      +hb = dec.tbl_add_le(tg, htg)
      +hne = K.bool.and_l(U32.is_ne(u, 0), U32.is_le(u, 290), hb)
      +hle = K.bool.and_r(U32.is_ne(u, 0), U32.is_le(u, 290), hb)
      +h290 = dec.imgok_290(x, Lg.St.cells(st), himg)
      +him = dec.u32_le_trans(u, 290, Hp.Cx.im(x), hle, h290)
      +hims = Equal.trans(Bool, U32.is_le(u, Lg.St.image(st)), U32.is_le(u, Hp.Cx.im(x)), True{},
        Equal.cong(U32, Bool, z => U32.is_le(u, z), Lg.St.image(st), Hp.Cx.im(x), Equal.sym(U32, Hp.Cx.im(x), Lg.St.image(st), eim)), him)
      K.bool.or_l(Bool.not(U32.is_zero(u)) && U32.is_le(u, Lg.St.image(st)),
        U32.is_le(Lg.St.first(st), u) && U32.is_lt(u, Lg.St.next(st)),
        K.bool.and_i(Bool.not(U32.is_zero(u)), U32.is_le(u, Lg.St.image(st)), hne, hims))))

def dec.fix_next_nz(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_zero(Lg.St.next(st)) == False{} : Bool}:
  dec.fix_parts(x, st, hf, {U32.is_zero(Lg.St.next(st)) == False{} : Bool},
    himg => eim => efi => himfi => hfinx => hnxmax => hnr => hon => hout => hfr => (
      +h290 = dec.imgok_290(x, Lg.St.cells(st), himg)
      +hlt = dec.u32_le_lt_trans(290, Hp.Cx.im(x), Hp.Cx.fi(x), h290, himfi)
      dec.u32_lt_ne_zero(290, Lg.St.next(st), dec.u32_lt_le_trans(290, Hp.Cx.fi(x), Lg.St.next(st), hlt, hfinx))))

def dec.fix_next_pos.go(n: Nat, +a: U32, +en: {U32.to_nat(a) == n : Nat}, +hf: {U32.is_zero(a) == False{} : Bool},
  -G: Type, k: @+f:Nat -> @+ef:{U32.to_nat(a) == 1n+f : Nat} -> G) -> G:
  match n:
    case 0n:
      +ez = dec.u32_zero_of_nat(a, en)
      K.bool.tf2(G, U32.is_zero(a), Equal.cong(U32, Bool, z => U32.is_zero(z), a, 0, ez), hf)
    case 1n++f:
      k(f, en)

def dec.fix_next_pos(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}, -G: Type,
  k: @+f:Nat -> @+ef:{U32.to_nat(Lg.St.next(st)) == 1n+f : Nat} -> G) -> G:
  +hnz = dec.fix_next_nz(x, st, hf)
  dec.fix_next_pos.go(U32.to_nat(Lg.St.next(st)), Lg.St.next(st), {==}, hnz, G, k)

# Part & Free.list helpers
# ------------------------

def dec.part_elim(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {Hp.Part.of(r, x, st, L) == True{} : Bool}, -G: Type,
  k: @+F:List<&2, U32> ->
     @+er:{r == Some{F} : Maybe<&2, List<&2, U32>>} ->
     @+hnd:{Hp.V.nodup(List.append(&2, U32, L, F)) == True{} : Bool} ->
     @+ho:{Hp.V.all.own(List.append(&2, U32, L, F), x, st) == True{} : Bool} ->
     @+hl:{List.length(&2, U32, List.append(&2, U32, L, F)) == Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))) : Nat} -> G) -> G:
  match r:
    case None{}:
      K.bool.ff(G, hp)
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      +a = K.bool.and_l(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)
      +hl = K.bool.and_r(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)
      +hnd = K.bool.and_l(Hp.V.nodup(all), Hp.V.all.own(all, x, st), a)
      +ho = K.bool.and_r(Hp.V.nodup(all), Hp.V.all.own(all, x, st), a)
      k(F, {==}, hnd, ho, K.nat.is_eq_ok(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), hl))

def dec.part_mk(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +F: List<&2, U32>,
  +ef: {Hp.V.free(st) == Some{F} : Maybe<&2, List<&2, U32>>},
  +hnd: {Hp.V.nodup(List.append(&2, U32, L, F)) == True{} : Bool},
  +ho: {Hp.V.all.own(List.append(&2, U32, L, F), x, st) == True{} : Bool},
  +hl: {List.length(&2, U32, List.append(&2, U32, L, F)) == Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))) : Nat}) ->
  {Hp.Part(x, st, L) == True{} : Bool}:
  %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(st), Some{F}, ef) : {Hp.Part.of(_, x, st, L) == True{} : Bool}
  +all = List.append(&2, U32, L, F)
  +h1 = K.bool.and_i(Hp.V.nodup(all), Hp.V.all.own(all, x, st), hnd, ho)
  +h2 = Equal.trans(Bool, Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))),
    Nat.is_eq(Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_eq(z, Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))),
      List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), hl),
    K.nat.is_eq_refl(Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))))
  K.bool.and_i(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
    Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), h1, h2)

def dec.v_cons_some(+c: U32, r: Maybe<&2, List<&2, U32>>, +F: List<&2, U32>,
  +h: {Hp.V.cons(c, r) == Some{F} : Maybe<&2, List<&2, U32>>}, -G: Type,
  k: @+Fr:List<&2, U32> -> @+er:{r == Some{Fr} : Maybe<&2, List<&2, U32>>} -> @+ef:{F == Con{c, Fr} : List<&2, U32>} -> G) -> G:
  match r:
    case None{}:
      dec.none_ne_some(List<&2, U32>, G, F, h)
    case Some{+Fr}:
      k(Fr, {==}, Equal.sym(List<&2, U32>, Con{c, Fr}, F, dec.some_eq(List<&2, U32>, Con{c, Fr}, F, h)))

def dec.fd01_agree(cs: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+c, rest}:
      U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)) && dec.fd01_agree(rest, m, m2)

def dec.fd01_store_out(cs: List<&2, U32>, +m: Cr.Cir.Cells, +o: U32, +k: Nat, +v: U32,
  +hn: {K.Mem(cs, o) == False{} : Bool}) ->
  {dec.fd01_agree(cs, m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +hne = dec.u32_ne_sym(c, o, dec.or_fl(U32.is_eq(c, o), K.Mem(rest, o), hn))
      +hnr = dec.or_fr(U32.is_eq(c, o), K.Mem(rest, o), hn)
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
      +e0 = Equal.trans(Bool, U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(0n, m, c)), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), dec.fd_store_ne(m, o, k, v, 0n, c, hne)),
        dec.u32_eq_refl(Hp.Fd(0n, m, c)))
      +e1 = Equal.trans(Bool, U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)), U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(1n, m, c)), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), dec.fd_store_ne(m, o, k, v, 1n, c, hne)),
        dec.u32_eq_refl(Hp.Fd(1n, m, c)))
      K.bool.and_i(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)),
        dec.fd01_agree(rest, m, m2),
        K.bool.and_i(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)), e0, e1),
        dec.fd01_store_out(rest, m, o, k, v, hnr))

def dec.free_list_frame(+n: Nat, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>,
  +hf: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
  +ha: {dec.fd01_agree(F, m, m2) == True{} : Bool}) ->
  {Hp.Free.list(n, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      hf
    case 1n+k:
      K.bool.case(U32.is_zero(c), {Hp.Free.list(1n+k, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +hf2 = Equal.trans(Maybe<&2, List<&2, U32>>, Some{[]}, Hp.Free.list(1n+k, m, c), Some{F},
            Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(z, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
              True{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), True{}, hz)), hf)
          %Equal.sym(Bool, U32.is_zero(c), True{}, hz) :
            {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m2, c), Mc.K.free()), c, Hp.Free.list(k, m2, Hp.Fd(1n, m2, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
          hf2),
        hnz => (
          K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()), {Hp.Free.list(1n+k, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>},
            hfr => (
              +hstep = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.cons(c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))), Hp.Free.list(1n+k, m, c), Some{F},
                Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.cons(c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                  Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                  Hp.Free.list(1n+k, m, c),
                  Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(False{}, z, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                    True{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), True{}, hfr)),
                  Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(z, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                    False{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), False{}, hnz))), hf)
              dec.v_cons_some(c, Hp.Free.list(k, m, Hp.Fd(1n, m, c)), F, hstep, {Hp.Free.list(1n+k, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>},
                Fr => efr => eF => (
                  +ha2 = Equal.trans(Bool, dec.fd01_agree(Con{c, Fr}, m, m2), dec.fd01_agree(F, m, m2), True{},
                    Equal.cong(List<&2, U32>, Bool, z => dec.fd01_agree(z, m, m2), Con{c, Fr}, F, Equal.sym(List<&2, U32>, F, Con{c, Fr}, eF)), ha)
                  +hc01 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)), dec.fd01_agree(Fr, m, m2), ha2)
                  +har = K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)), dec.fd01_agree(Fr, m, m2), ha2)
                  +e0 = dec.u32_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)), hc01))
                  +e1 = dec.u32_eq_ok(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)), hc01))
                  +hfr2 = Equal.trans(Bool, U32.is_eq(Hp.Tg(m2, c), Mc.K.free()), U32.is_eq(Hp.Tg(m, c), Mc.K.free()), True{},
                    Equal.cong(U32, Bool, z => U32.is_eq(U32.and(z, 63), Mc.K.free()), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0), hfr)
                  +ih = dec.free_list_frame(k, m, m2, Hp.Fd(1n, m, c), Fr, efr, har)
                  %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
                    {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m2, c), Mc.K.free()), c, Hp.Free.list(k, m2, Hp.Fd(1n, m2, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
                  %Equal.sym(Bool, U32.is_eq(Hp.Tg(m2, c), Mc.K.free()), True{}, hfr2) :
                    {Hp.V.free.step(False{}, _, c, Hp.Free.list(k, m2, Hp.Fd(1n, m2, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
                  %Equal.sym(U32, Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), e1) :
                    {Hp.V.cons(c, Hp.Free.list(k, m2, _)) == Some{F} : Maybe<&2, List<&2, U32>>}
                  %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(k, m2, Hp.Fd(1n, m, c)), Some{Fr}, ih) :
                    {Hp.V.cons(c, _) == Some{F} : Maybe<&2, List<&2, U32>>}
                  Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, Con{c, Fr}, F, Equal.sym(List<&2, U32>, F, Con{c, Fr}, eF))))),
            hnfr => (
              +hbad = Equal.trans(Maybe<&2, List<&2, U32>>, None{}, Hp.Free.list(1n+k, m, c), Some{F},
                Equal.trans(Maybe<&2, List<&2, U32>>, None{},
                  Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                  Hp.Free.list(1n+k, m, c),
                  Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(False{}, z, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                    False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), False{}, hnfr)),
                  Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(z, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                    False{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), False{}, hnz))), hf)
              dec.none_ne_some(List<&2, U32>, {Hp.Free.list(1n+k, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F, hbad)))))

def dec.free_list_more(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>,
  +hf: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  {Hp.Free.list(1n+n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      K.bool.case(U32.is_zero(c), {Hp.Free.list(1n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +hf2 = Equal.trans(Maybe<&2, List<&2, U32>>, Some{[]}, Hp.Free.list(0n, m, c), Some{F},
            Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Bool.pick(Maybe<&2, List<&2, U32>>, z, Some{[]}, None{}),
              True{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), True{}, hz)), hf)
          %Equal.sym(Bool, U32.is_zero(c), True{}, hz) :
            {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(0n, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
          hf2),
        hnz => (
          +hbad = Equal.trans(Maybe<&2, List<&2, U32>>, None{}, Hp.Free.list(0n, m, c), Some{F},
            Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Bool.pick(Maybe<&2, List<&2, U32>>, z, Some{[]}, None{}),
              False{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), False{}, hnz)), hf)
          dec.none_ne_some(List<&2, U32>, {Hp.Free.list(1n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F, hbad)))
    case 1n+k:
      K.bool.case(U32.is_zero(c), {Hp.Free.list(2n+k, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +hf2 = Equal.trans(Maybe<&2, List<&2, U32>>, Some{[]}, Hp.Free.list(1n+k, m, c), Some{F},
            Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(z, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
              True{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), True{}, hz)), hf)
          %Equal.sym(Bool, U32.is_zero(c), True{}, hz) :
            {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(1n+k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
          hf2),
        hnz => (
          K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()), {Hp.Free.list(2n+k, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
            hfr => (
              +hstep = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.cons(c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))), Hp.Free.list(1n+k, m, c), Some{F},
                Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.cons(c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                  Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                  Hp.Free.list(1n+k, m, c),
                  Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(False{}, z, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                    True{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), True{}, hfr)),
                  Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(z, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                    False{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), False{}, hnz))), hf)
              dec.v_cons_some(c, Hp.Free.list(k, m, Hp.Fd(1n, m, c)), F, hstep, {Hp.Free.list(2n+k, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
                Fr => efr => eF => (
                  +ih = dec.free_list_more(k, m, Hp.Fd(1n, m, c), Fr, efr)
                  %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
                    {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(1n+k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
                  %Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), True{}, hfr) :
                    {Hp.V.free.step(False{}, _, c, Hp.Free.list(1n+k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
                  %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(1n+k, m, Hp.Fd(1n, m, c)), Some{Fr}, ih) :
                    {Hp.V.cons(c, _) == Some{F} : Maybe<&2, List<&2, U32>>}
                  Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, Con{c, Fr}, F, Equal.sym(List<&2, U32>, F, Con{c, Fr}, eF))))),
            hnfr => (
              +hbad = Equal.trans(Maybe<&2, List<&2, U32>>, None{}, Hp.Free.list(1n+k, m, c), Some{F},
                Equal.trans(Maybe<&2, List<&2, U32>>, None{},
                  Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                  Hp.Free.list(1n+k, m, c),
                  Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(False{}, z, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                    False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), False{}, hnfr)),
                  Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(z, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                    False{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), False{}, hnz))), hf)
              dec.none_ne_some(List<&2, U32>, {Hp.Free.list(2n+k, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F, hbad)))))

def dec.free_list_len(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>,
  +hf: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      K.bool.case(U32.is_zero(c), {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +hf2 = Equal.trans(Maybe<&2, List<&2, U32>>, Some{[]}, Hp.Free.list(0n, m, c), Some{F},
            Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Bool.pick(Maybe<&2, List<&2, U32>>, z, Some{[]}, None{}),
              True{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), True{}, hz)), hf)
          +eF = dec.some_eq(List<&2, U32>, [], F, hf2)
          %eF : {Hp.Free.list(List.length(&2, U32, _), m, c) == Some{_} : Maybe<&2, List<&2, U32>>}
          %Equal.sym(Bool, U32.is_zero(c), True{}, hz) : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{[]} : Maybe<&2, List<&2, U32>>}
          {==}),
        hnz => (
          +hbad = Equal.trans(Maybe<&2, List<&2, U32>>, None{}, Hp.Free.list(0n, m, c), Some{F},
            Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Bool.pick(Maybe<&2, List<&2, U32>>, z, Some{[]}, None{}),
              False{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), False{}, hnz)), hf)
          dec.none_ne_some(List<&2, U32>, {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F, hbad)))
    case 1n+k:
      K.bool.case(U32.is_zero(c), {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +hf2 = Equal.trans(Maybe<&2, List<&2, U32>>, Some{[]}, Hp.Free.list(1n+k, m, c), Some{F},
            Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(z, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
              True{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), True{}, hz)), hf)
          +eF = dec.some_eq(List<&2, U32>, [], F, hf2)
          %eF : {Hp.Free.list(List.length(&2, U32, _), m, c) == Some{_} : Maybe<&2, List<&2, U32>>}
          %Equal.sym(Bool, U32.is_zero(c), True{}, hz) : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{[]} : Maybe<&2, List<&2, U32>>}
          {==}),
        hnz => (
          K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()), {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
            hfr => (
              +hstep = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.cons(c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))), Hp.Free.list(1n+k, m, c), Some{F},
                Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.cons(c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                  Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                  Hp.Free.list(1n+k, m, c),
                  Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(False{}, z, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                    True{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), True{}, hfr)),
                  Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(z, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                    False{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), False{}, hnz))), hf)
              dec.v_cons_some(c, Hp.Free.list(k, m, Hp.Fd(1n, m, c)), F, hstep, {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
                Fr => efr => eF => (
                  +ih = dec.free_list_len(k, m, Hp.Fd(1n, m, c), Fr, efr)
                  %Equal.sym(List<&2, U32>, F, Con{c, Fr}, eF) : {Hp.Free.list(List.length(&2, U32, _), m, c) == Some{_} : Maybe<&2, List<&2, U32>>}
                  %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
                    {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(List.length(&2, U32, Fr), m, Hp.Fd(1n, m, c))) == Some{Con{c, Fr}} : Maybe<&2, List<&2, U32>>}
                  %Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), True{}, hfr) :
                    {Hp.V.free.step(False{}, _, c, Hp.Free.list(List.length(&2, U32, Fr), m, Hp.Fd(1n, m, c))) == Some{Con{c, Fr}} : Maybe<&2, List<&2, U32>>}
                  %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(List.length(&2, U32, Fr), m, Hp.Fd(1n, m, c)), Some{Fr}, ih) :
                    {Hp.V.cons(c, _) == Some{Con{c, Fr}} : Maybe<&2, List<&2, U32>>}
                  {==}))),
            hnfr => (
              +hbad = Equal.trans(Maybe<&2, List<&2, U32>>, None{}, Hp.Free.list(1n+k, m, c), Some{F},
                Equal.trans(Maybe<&2, List<&2, U32>>, None{},
                  Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                  Hp.Free.list(1n+k, m, c),
                  Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(False{}, z, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                    False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), False{}, hnfr)),
                  Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(z, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
                    False{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), False{}, hnz))), hf)
              dec.none_ne_some(List<&2, U32>, {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F, hbad)))))

def dec.nat_le_of_le_succ_ne(a: Nat, q: Nat, h: N.Le(a, 1n+q), +hne: {Nat.is_eq(a, 1n+q) == False{} : Bool}) -> N.Le(a, q):
  match a q:
    case 0n _:
      N.le_zero(q)
    case 1n 0n:
      K.bool.tf(N.Le(1n, 0n), hne)
    case 2n+r 0n:
      Empty.absurd(N.Le(2n+r, 0n), h)
    case 1n+p 1n+r:
      dec.nat_le_of_le_succ_ne(p, r, h, hne)

def dec.free_list_le(+b: Nat, +a: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>,
  h: N.Le(a, b), +hf: {Hp.Free.list(a, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  {Hp.Free.list(b, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match b:
    case 0n:
      match a:
        case 0n:
          hf
        case 1n+p:
          Empty.absurd({Hp.Free.list(0n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, h)
    case 1n++q:
      K.bool.case(Nat.is_eq(a, 1n+q), {Hp.Free.list(1n+q, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        heq => (
          +ea = K.nat.is_eq_ok(a, 1n+q, heq)
          Equal.trans(Maybe<&2, List<&2, U32>>, Hp.Free.list(1n+q, m, c), Hp.Free.list(a, m, c), Some{F},
            Equal.cong(Nat, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(z, m, c), 1n+q, a, Equal.sym(Nat, a, 1n+q, ea)), hf)),
        hne => (
          +hq = dec.nat_le_of_le_succ_ne(a, q, h, hne)
          dec.free_list_more(q, m, c, F, dec.free_list_le(q, a, m, c, F, hq, hf))))

# V.tm, V.cells, size, static, closure, and agree helpers
# -------------------------------------------------------

def dec.v_mask_nobuild(+m: Cr.Cir.Cells, +c: U32, +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}) ->
  {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}:
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hnb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 57344), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) ==
      Hs.Tbl.mask(Hp.Tg(m, c)) : U32}
  {==}

def dec.v_tm_some_nz(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +he: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {U32.is_zero(c) == False{} : Bool}:
  match g:
    case 0n:
      dec.none_ne_some(Bk.Term, {U32.is_zero(c) == False{} : Bool}, t, he)
    case 1n+f:
      K.bool.case(U32.is_zero(c), {U32.is_zero(c) == False{} : Bool},
        hz => (
          +hbad = Equal.trans(Maybe<&2, Bk.Term>, None{}, Hp.V.tm(1n+f, x, m, c, d), Some{t},
            Equal.cong(Bool, Maybe<&2, Bk.Term>, z => Hp.V.keep(z,
              Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e),
                e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e)),
              x, m, c, d), True{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), True{}, hz)), he)
          dec.none_ne_some(Bk.Term, {U32.is_zero(c) == False{} : Bool}, t, hbad)),
        hf => hf)

def dec.v_tm_some_nobuild(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +he: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  +hchk = Hp.view.chk(g, x, m, c, d, t, he)
  +p1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +p2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +p3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +p4 = Hp.V.q.ok(Hp.Qn(m, c), t)
  +p5 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t)
  +p6 = Hp.V.fv.ok(m, c)
  +p7 = Hp.V.st.ok(m, c)
  +a6 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, hchk)
  +a5 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, a6)
  +a4 = K.bool.and_l(p1 && p2 && p3 && p4, p5, a5)
  +a3 = K.bool.and_l(p1 && p2 && p3, p4, a4)
  +a2 = K.bool.and_l(p1 && p2, p3, a3)
  K.bool.not_t(Hp.Fl(m, c, Mc.F.build()), K.bool.and_l(p1, p2, a2))

def dec.v_tm_some_st_ok(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +he: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {Hp.V.st.ok(m, c) == True{} : Bool}:
  +hchk = Hp.view.chk(g, x, m, c, d, t, he)
  +p1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +p2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +p3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +p4 = Hp.V.q.ok(Hp.Qn(m, c), t)
  +p5 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t)
  +p6 = Hp.V.fv.ok(m, c)
  +p7 = Hp.V.st.ok(m, c)
  K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, hchk)

def dec.v_tm_some_tg_lt19(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +he: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {U32.is_lt(Hp.Tg(m, c), 19) == True{} : Bool}:
  +etg = Hp.view.tag(g, x, m, c, d, t, he)
  Equal.trans(Bool, U32.is_lt(Hp.Tg(m, c), 19), U32.is_lt(Hp.V.tag(t), 19), True{},
    Equal.cong(U32, Bool, z => U32.is_lt(z, 19), Hp.Tg(m, c), Hp.V.tag(t), etg), dec.v_tag_lt19(t))

def dec.v_is_elim(r: Maybe<&2, Bk.Term>, +t: Bk.Term, +h: {Hp.V.is(r, t) == True{} : Bool}, -G: Type,
  k: @+u:Bk.Term -> @+er:{r == Some{u} : Maybe<&2, Bk.Term>} -> @+eq:{C.Term.is_eq(u, t) == True{} : Bool} -> G) -> G:
  match r:
    case None{}:
      K.bool.ff(G, h)
    case Some{+u}:
      k(u, {==}, h)

def dec.all_static_mem(cs: List<&2, U32>, +m: Cr.Cir.Cells, +u: U32,
  +hs: {Hp.V.all.static(cs, m) == True{} : Bool}, +hm: {K.Mem(cs, u) == True{} : Bool}) ->
  {Hp.Fl(m, u, Mc.F.static()) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.Fl(m, u, Mc.F.static()) == True{} : Bool}, hm)
    case Con{+h, +t}:
      +h1 = K.bool.and_l(Hp.Fl(m, h, Mc.F.static()), Hp.V.all.static(t, m), hs)
      +h2 = K.bool.and_r(Hp.Fl(m, h, Mc.F.static()), Hp.V.all.static(t, m), hs)
      dec.or_elim(U32.is_eq(h, u), K.Mem(t, u), {Hp.Fl(m, u, Mc.F.static()) == True{} : Bool}, hm,
        eh => Equal.trans(Bool, Hp.Fl(m, u, Mc.F.static()), Hp.Fl(m, h, Mc.F.static()), True{},
          Equal.cong(U32, Bool, z => Hp.Fl(m, z, Mc.F.static()), u, h, Equal.sym(U32, h, u, dec.u32_eq_ok(h, u, eh))), h1),
        mt => dec.all_static_mem(t, m, u, h2, mt))

def dec.st_ok_ptr(+m: Cr.Cir.Cells, +c: U32, +u: U32,
  +hs: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +hok: {Hp.V.st.ok(m, c) == True{} : Bool},
  +hm: {K.Mem(Hp.Ptrs(m, c), u) == True{} : Bool}) -> {Hp.Fl(m, u, Mc.F.static()) == True{} : Bool}:
  +hbody = Equal.trans(Bool, Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c)))),
    Hp.V.st.ok(m, c), True{},
    Equal.cong(Bool, Bool, z => Bool.or(Bool.not(z), Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))))),
      True{}, Hp.Fl(m, c, Mc.F.static()), Equal.sym(Bool, Hp.Fl(m, c, Mc.F.static()), True{}, hs)), hok)
  +has = K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m, c), m), Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))), hbody)
  dec.all_static_mem(Hp.Ptrs(m, c), m, u, has, hm)

def dec.mb_size(r: Maybe<&2, Bk.Term>) -> Nat:
  match r:
    case None{}:
      0n
    case Some{u}:
      Pg.Term.size(u)

def dec.term_size_kids(+t: Bk.Term) ->
  {Pg.Term.size(t) == 1n+Nat.add(dec.mb_size(Hp.V.kid(t, 2n)), Nat.add(dec.mb_size(Hp.V.kid(t, 3n)), dec.mb_size(Hp.V.kid(t, 4n)))) : Nat}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{+a, +b}:
      Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a), z), Pg.Term.size(b), Nat.add(Pg.Term.size(b), 0n),
        Equal.sym(Nat, Nat.add(Pg.Term.size(b), 0n), Pg.Term.size(b), N.add_zero(Pg.Term.size(b))))
    case Bk.Term.Let{_, +a, +b}:
      Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a), z), Pg.Term.size(b), Nat.add(Pg.Term.size(b), 0n),
        Equal.sym(Nat, Nat.add(Pg.Term.size(b), 0n), Pg.Term.size(b), N.add_zero(Pg.Term.size(b))))
    case Bk.Term.Typ{+a}:
      Equal.cong(Nat, Nat, z => 1n+z, Pg.Term.size(a), Nat.add(Pg.Term.size(a), 0n),
        Equal.sym(Nat, Nat.add(Pg.Term.size(a), 0n), Pg.Term.size(a), N.add_zero(Pg.Term.size(a))))
    case Bk.Term.Min{+a, +b}:
      Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a), z), Pg.Term.size(b), Nat.add(Pg.Term.size(b), 0n),
        Equal.sym(Nat, Nat.add(Pg.Term.size(b), 0n), Pg.Term.size(b), N.add_zero(Pg.Term.size(b))))
    case Bk.Term.All{_, +a, +b}:
      Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a), z), Pg.Term.size(b), Nat.add(Pg.Term.size(b), 0n),
        Equal.sym(Nat, Nat.add(Pg.Term.size(b), 0n), Pg.Term.size(b), N.add_zero(Pg.Term.size(b))))
    case Bk.Term.Lam{_, +a}:
      Equal.cong(Nat, Nat, z => 1n+z, Pg.Term.size(a), Nat.add(Pg.Term.size(a), 0n),
        Equal.sym(Nat, Nat.add(Pg.Term.size(a), 0n), Pg.Term.size(a), N.add_zero(Pg.Term.size(a))))
    case Bk.Term.App{_, +a, +b}:
      Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a), z), Pg.Term.size(b), Nat.add(Pg.Term.size(b), 0n),
        Equal.sym(Nat, Nat.add(Pg.Term.size(b), 0n), Pg.Term.size(b), N.add_zero(Pg.Term.size(b))))
    case Bk.Term.Sig{_, +a, +b}:
      Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a), z), Pg.Term.size(b), Nat.add(Pg.Term.size(b), 0n),
        Equal.sym(Nat, Nat.add(Pg.Term.size(b), 0n), Pg.Term.size(b), N.add_zero(Pg.Term.size(b))))
    case Bk.Term.Tup{_, +a, +b}:
      Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a), z), Pg.Term.size(b), Nat.add(Pg.Term.size(b), 0n),
        Equal.sym(Nat, Nat.add(Pg.Term.size(b), 0n), Pg.Term.size(b), N.add_zero(Pg.Term.size(b))))
    case Bk.Term.Prj{+a}:
      Equal.cong(Nat, Nat, z => 1n+z, Pg.Term.size(a), Nat.add(Pg.Term.size(a), 0n),
        Equal.sym(Nat, Nat.add(Pg.Term.size(a), 0n), Pg.Term.size(a), N.add_zero(Pg.Term.size(a))))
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

def dec.v_kid_none_2(t: Bk.Term, +hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 1)) == True{} : Bool}) ->
  {Hp.V.kid(t, 2n) == None{} : Maybe<&2, Bk.Term>}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      K.bool.ff({Hp.V.kid(t, 2n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff({Hp.V.kid(t, 2n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Typ{_}:
      K.bool.ff({Hp.V.kid(t, 2n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Min{_, _}:
      K.bool.ff({Hp.V.kid(t, 2n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.All{_, _, _}:
      K.bool.ff({Hp.V.kid(t, 2n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Lam{_, _}:
      K.bool.ff({Hp.V.kid(t, 2n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.App{_, _, _}:
      K.bool.ff({Hp.V.kid(t, 2n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff({Hp.V.kid(t, 2n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff({Hp.V.kid(t, 2n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Prj{_}:
      K.bool.ff({Hp.V.kid(t, 2n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff({Hp.V.kid(t, 2n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff({Hp.V.kid(t, 2n) == None{} : Maybe<&2, Bk.Term>}, hz)

def dec.v_kid_none_3(t: Bk.Term, +hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 2)) == True{} : Bool}) ->
  {Hp.V.kid(t, 3n) == None{} : Maybe<&2, Bk.Term>}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      K.bool.ff({Hp.V.kid(t, 3n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff({Hp.V.kid(t, 3n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      K.bool.ff({Hp.V.kid(t, 3n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.All{_, _, _}:
      K.bool.ff({Hp.V.kid(t, 3n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      K.bool.ff({Hp.V.kid(t, 3n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff({Hp.V.kid(t, 3n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff({Hp.V.kid(t, 3n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      K.bool.ff({Hp.V.kid(t, 3n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff({Hp.V.kid(t, 3n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff({Hp.V.kid(t, 3n) == None{} : Maybe<&2, Bk.Term>}, hz)

def dec.v_kid_none_4(t: Bk.Term, +hz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 4)) == True{} : Bool}) ->
  {Hp.V.kid(t, 4n) == None{} : Maybe<&2, Bk.Term>}:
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
      K.bool.ff({Hp.V.kid(t, 4n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      K.bool.ff({Hp.V.kid(t, 4n) == None{} : Maybe<&2, Bk.Term>}, hz)
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      K.bool.ff({Hp.V.kid(t, 4n) == None{} : Maybe<&2, Bk.Term>}, hz)

def dec.v_kid_some_2(+t: Bk.Term, +hnz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 1)) == False{} : Bool}, -G: Type,
  k: @+u:Bk.Term -> @+ek:{Hp.V.kid(t, 2n) == Some{u} : Maybe<&2, Bk.Term>} -> @hs:N.Le(1n+Pg.Term.size(u), Pg.Term.size(t)) -> G) -> G:
  match t:
    case Bk.Term.Var{_}:
      K.bool.tf(G, hnz)
    case Bk.Term.Ref{_}:
      K.bool.tf(G, hnz)
    case Bk.Term.Ann{+a, +b}:
      k(a, {==}, N.le_add_r(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Let{_, +a, +b}:
      k(a, {==}, N.le_add_r(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Typ{+a}:
      k(a, {==}, N.le_refl(Pg.Term.size(a)))
    case Bk.Term.Min{+a, +b}:
      k(a, {==}, N.le_add_r(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.All{_, +a, +b}:
      k(a, {==}, N.le_add_r(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Lam{_, +a}:
      k(a, {==}, N.le_refl(Pg.Term.size(a)))
    case Bk.Term.App{_, +a, +b}:
      k(a, {==}, N.le_add_r(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Sig{_, +a, +b}:
      k(a, {==}, N.le_add_r(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Tup{_, +a, +b}:
      k(a, {==}, N.le_add_r(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Prj{+a}:
      k(a, {==}, N.le_refl(Pg.Term.size(a)))
    case Bk.Term.Enu{_}:
      K.bool.tf(G, hnz)
    case Bk.Term.Lab{_}:
      K.bool.tf(G, hnz)
    case Bk.Term.Mat{_, _, _}:
      K.bool.tf(G, hnz)
    case Bk.Term.Efq{}:
      K.bool.tf(G, hnz)
    case Bk.Term.Eql{+a, +b, +c}:
      k(a, {==}, N.le_add_r(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c))))
    case Bk.Term.Rfl{}:
      K.bool.tf(G, hnz)
    case Bk.Term.Rwt{+a, +b, +c}:
      k(a, {==}, N.le_add_r(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c))))

def dec.v_kid_some_3(+t: Bk.Term, +hnz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 2)) == False{} : Bool}, -G: Type,
  k: @+u:Bk.Term -> @+ek:{Hp.V.kid(t, 3n) == Some{u} : Maybe<&2, Bk.Term>} -> @hs:N.Le(1n+Pg.Term.size(u), Pg.Term.size(t)) -> G) -> G:
  match t:
    case Bk.Term.Var{_}:
      K.bool.tf(G, hnz)
    case Bk.Term.Ref{_}:
      K.bool.tf(G, hnz)
    case Bk.Term.Ann{+a, +b}:
      k(b, {==}, N.le_add_l(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Let{_, +a, +b}:
      k(b, {==}, N.le_add_l(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Typ{_}:
      K.bool.tf(G, hnz)
    case Bk.Term.Min{+a, +b}:
      k(b, {==}, N.le_add_l(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.All{_, +a, +b}:
      k(b, {==}, N.le_add_l(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Lam{_, _}:
      K.bool.tf(G, hnz)
    case Bk.Term.App{_, +a, +b}:
      k(b, {==}, N.le_add_l(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Sig{_, +a, +b}:
      k(b, {==}, N.le_add_l(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Tup{_, +a, +b}:
      k(b, {==}, N.le_add_l(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Prj{_}:
      K.bool.tf(G, hnz)
    case Bk.Term.Enu{_}:
      K.bool.tf(G, hnz)
    case Bk.Term.Lab{_}:
      K.bool.tf(G, hnz)
    case Bk.Term.Mat{_, +a, +b}:
      k(a, {==}, N.le_add_r(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Efq{}:
      K.bool.tf(G, hnz)
    case Bk.Term.Eql{+a, +b, +c}:
      k(b, {==}, N.le_trans(Pg.Term.size(b), Nat.add(Pg.Term.size(b), Pg.Term.size(c)),
        Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c))),
        N.le_add_r(Pg.Term.size(b), Pg.Term.size(c)), N.le_add_l(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c)))))
    case Bk.Term.Rfl{}:
      K.bool.tf(G, hnz)
    case Bk.Term.Rwt{+a, +b, +c}:
      k(b, {==}, N.le_trans(Pg.Term.size(b), Nat.add(Pg.Term.size(b), Pg.Term.size(c)),
        Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c))),
        N.le_add_r(Pg.Term.size(b), Pg.Term.size(c)), N.le_add_l(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c)))))

def dec.v_kid_some_4(+t: Bk.Term, +hnz: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 4)) == False{} : Bool}, -G: Type,
  k: @+u:Bk.Term -> @+ek:{Hp.V.kid(t, 4n) == Some{u} : Maybe<&2, Bk.Term>} -> @hs:N.Le(1n+Pg.Term.size(u), Pg.Term.size(t)) -> G) -> G:
  match t:
    case Bk.Term.Var{_}:
      K.bool.tf(G, hnz)
    case Bk.Term.Ref{_}:
      K.bool.tf(G, hnz)
    case Bk.Term.Ann{_, _}:
      K.bool.tf(G, hnz)
    case Bk.Term.Let{_, _, _}:
      K.bool.tf(G, hnz)
    case Bk.Term.Typ{_}:
      K.bool.tf(G, hnz)
    case Bk.Term.Min{_, _}:
      K.bool.tf(G, hnz)
    case Bk.Term.All{_, _, _}:
      K.bool.tf(G, hnz)
    case Bk.Term.Lam{_, _}:
      K.bool.tf(G, hnz)
    case Bk.Term.App{_, _, _}:
      K.bool.tf(G, hnz)
    case Bk.Term.Sig{_, _, _}:
      K.bool.tf(G, hnz)
    case Bk.Term.Tup{_, _, _}:
      K.bool.tf(G, hnz)
    case Bk.Term.Prj{_}:
      K.bool.tf(G, hnz)
    case Bk.Term.Enu{_}:
      K.bool.tf(G, hnz)
    case Bk.Term.Lab{_}:
      K.bool.tf(G, hnz)
    case Bk.Term.Mat{_, +a, +b}:
      k(b, {==}, N.le_add_l(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Efq{}:
      K.bool.tf(G, hnz)
    case Bk.Term.Eql{+a, +b, +c}:
      k(c, {==}, N.le_trans(Pg.Term.size(c), Nat.add(Pg.Term.size(b), Pg.Term.size(c)),
        Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c))),
        N.le_add_l(Pg.Term.size(b), Pg.Term.size(c)), N.le_add_l(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c)))))
    case Bk.Term.Rfl{}:
      K.bool.tf(G, hnz)
    case Bk.Term.Rwt{+a, +b, +c}:
      k(c, {==}, N.le_trans(Pg.Term.size(c), Nat.add(Pg.Term.size(b), Pg.Term.size(c)),
        Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c))),
        N.le_add_l(Pg.Term.size(b), Pg.Term.size(c)), N.le_add_l(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c)))))

def dec.v_tm_kid2(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +he: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool}, -G: Type,
  k: @+u:Bk.Term -> @+hu:{Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Some{u} : Maybe<&2, Bk.Term>} ->
     @hs:N.Le(1n+Pg.Term.size(u), Pg.Term.size(t)) -> G) -> G:
  +etg = Hp.view.tag(1n+f, x, m, c, d, t, he)
  +hb2 = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 1)), U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)), False{},
    Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 1)), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hb)
  +ekid = Hp.view.kid(f, x, m, c, d, 2n, t, he, hb)
  dec.v_kid_some_2(t, hb2, G, u => eu => hs =>
    k(u, Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
      Hp.V.kid(t, 2n), Some{u}, ekid, eu), hs))

def dec.v_tm_kid3(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +he: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool}, -G: Type,
  k: @+u:Bk.Term -> @+hu:{Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Some{u} : Maybe<&2, Bk.Term>} ->
     @hs:N.Le(1n+Pg.Term.size(u), Pg.Term.size(t)) -> G) -> G:
  +etg = Hp.view.tag(1n+f, x, m, c, d, t, he)
  +hb2 = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 2)), U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)), False{},
    Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 2)), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hb)
  +ekid = Hp.view.kid(f, x, m, c, d, 3n, t, he, hb)
  dec.v_kid_some_3(t, hb2, G, u => eu => hs =>
    k(u, Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
      Hp.V.kid(t, 3n), Some{u}, ekid, eu), hs))

def dec.v_tm_kid4(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +he: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4)) == False{} : Bool}, -G: Type,
  k: @+u:Bk.Term -> @+hu:{Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))) == Some{u} : Maybe<&2, Bk.Term>} ->
     @hs:N.Le(1n+Pg.Term.size(u), Pg.Term.size(t)) -> G) -> G:
  +etg = Hp.view.tag(1n+f, x, m, c, d, t, he)
  +hb2 = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 4)), U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4)), False{},
    Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 4)), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)), hb)
  +ekid = Hp.view.kid(f, x, m, c, d, 4n, t, he, hb)
  dec.v_kid_some_4(t, hb2, G, u => eu => hs =>
    k(u, Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))),
      Hp.V.kid(t, 4n), Some{u}, ekid, eu), hs))

def dec.v_tm_size_indep(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat, +t1: Bk.Term, +t2: Bk.Term,
  +h1: {Hp.V.tm(g, x, m, c, d1) == Some{t1} : Maybe<&2, Bk.Term>},
  +h2: {Hp.V.tm(g, x, m, c, d2) == Some{t2} : Maybe<&2, Bk.Term>}) -> {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}:
  match g:
    case 0n:
      dec.none_ne_some(Bk.Term, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, t1, h1)
    case 1n+f:
      +et1 = Hp.view.tag(1n+f, x, m, c, d1, t1, h1)
      +et2 = Hp.view.tag(1n+f, x, m, c, d2, t2, h2)
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      +e2 = K.bool.case(U32.is_zero(U32.and(mk, 1)), {dec.mb_size(Hp.V.kid(t1, 2n)) == dec.mb_size(Hp.V.kid(t2, 2n)) : Nat},
        hz => (
          +hz1 = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t1)), 1)), U32.is_zero(U32.and(mk, 1)), True{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 1)), Hp.V.tag(t1), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t1), et1)), hz)
          +hz2 = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t2)), 1)), U32.is_zero(U32.and(mk, 1)), True{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 1)), Hp.V.tag(t2), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t2), et2)), hz)
          Equal.trans(Nat, dec.mb_size(Hp.V.kid(t1, 2n)), 0n, dec.mb_size(Hp.V.kid(t2, 2n)),
            Equal.cong(Maybe<&2, Bk.Term>, Nat, z => dec.mb_size(z), Hp.V.kid(t1, 2n), None{}, dec.v_kid_none_2(t1, hz1)),
            Equal.sym(Nat, dec.mb_size(Hp.V.kid(t2, 2n)), 0n,
              Equal.cong(Maybe<&2, Bk.Term>, Nat, z => dec.mb_size(z), Hp.V.kid(t2, 2n), None{}, dec.v_kid_none_2(t2, hz2))))),
        hnz => (
          +ek1 = Hp.view.kid(f, x, m, c, d1, 2n, t1, h1, hnz)
          +ek2 = Hp.view.kid(f, x, m, c, d2, 2n, t2, h2, hnz)
          dec.v_tm_kid2(f, x, m, c, d1, t1, h1, hnz, {dec.mb_size(Hp.V.kid(t1, 2n)) == dec.mb_size(Hp.V.kid(t2, 2n)) : Nat},
            u1 => hu1 => _ => dec.v_tm_kid2(f, x, m, c, d2, t2, h2, hnz, {dec.mb_size(Hp.V.kid(t1, 2n)) == dec.mb_size(Hp.V.kid(t2, 2n)) : Nat},
              u2 => hu2 => _ => (
                +ih = dec.v_tm_size_indep(f, x, m, Hp.Fd(2n, m, c), Nat.add(d1, Hs.Tbl.bind(Hp.Tg(m, c), 2n)),
                  Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u1, u2, hu1, hu2)
                +s1 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.kid(t1, 2n), Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d1, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), Some{u1},
                  Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d1, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), Hp.V.kid(t1, 2n), ek1), hu1)
                +s2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.kid(t2, 2n), Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), Some{u2},
                  Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), Hp.V.kid(t2, 2n), ek2), hu2)
                Equal.trans(Nat, dec.mb_size(Hp.V.kid(t1, 2n)), Pg.Term.size(u1), dec.mb_size(Hp.V.kid(t2, 2n)),
                  Equal.cong(Maybe<&2, Bk.Term>, Nat, z => dec.mb_size(z), Hp.V.kid(t1, 2n), Some{u1}, s1),
                  Equal.trans(Nat, Pg.Term.size(u1), Pg.Term.size(u2), dec.mb_size(Hp.V.kid(t2, 2n)), ih,
                    Equal.sym(Nat, dec.mb_size(Hp.V.kid(t2, 2n)), Pg.Term.size(u2),
                      Equal.cong(Maybe<&2, Bk.Term>, Nat, z => dec.mb_size(z), Hp.V.kid(t2, 2n), Some{u2}, s2)))))))))
      +e3 = K.bool.case(U32.is_zero(U32.and(mk, 2)), {dec.mb_size(Hp.V.kid(t1, 3n)) == dec.mb_size(Hp.V.kid(t2, 3n)) : Nat},
        hz => (
          +hz1 = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t1)), 2)), U32.is_zero(U32.and(mk, 2)), True{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 2)), Hp.V.tag(t1), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t1), et1)), hz)
          +hz2 = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t2)), 2)), U32.is_zero(U32.and(mk, 2)), True{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 2)), Hp.V.tag(t2), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t2), et2)), hz)
          Equal.trans(Nat, dec.mb_size(Hp.V.kid(t1, 3n)), 0n, dec.mb_size(Hp.V.kid(t2, 3n)),
            Equal.cong(Maybe<&2, Bk.Term>, Nat, z => dec.mb_size(z), Hp.V.kid(t1, 3n), None{}, dec.v_kid_none_3(t1, hz1)),
            Equal.sym(Nat, dec.mb_size(Hp.V.kid(t2, 3n)), 0n,
              Equal.cong(Maybe<&2, Bk.Term>, Nat, z => dec.mb_size(z), Hp.V.kid(t2, 3n), None{}, dec.v_kid_none_3(t2, hz2))))),
        hnz => (
          +ek1 = Hp.view.kid(f, x, m, c, d1, 3n, t1, h1, hnz)
          +ek2 = Hp.view.kid(f, x, m, c, d2, 3n, t2, h2, hnz)
          dec.v_tm_kid3(f, x, m, c, d1, t1, h1, hnz, {dec.mb_size(Hp.V.kid(t1, 3n)) == dec.mb_size(Hp.V.kid(t2, 3n)) : Nat},
            u1 => hu1 => _ => dec.v_tm_kid3(f, x, m, c, d2, t2, h2, hnz, {dec.mb_size(Hp.V.kid(t1, 3n)) == dec.mb_size(Hp.V.kid(t2, 3n)) : Nat},
              u2 => hu2 => _ => (
                +ih = dec.v_tm_size_indep(f, x, m, Hp.Fd(3n, m, c), Nat.add(d1, Hs.Tbl.bind(Hp.Tg(m, c), 3n)),
                  Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u1, u2, hu1, hu2)
                +s1 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.kid(t1, 3n), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d1, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), Some{u1},
                  Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d1, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), Hp.V.kid(t1, 3n), ek1), hu1)
                +s2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.kid(t2, 3n), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), Some{u2},
                  Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), Hp.V.kid(t2, 3n), ek2), hu2)
                Equal.trans(Nat, dec.mb_size(Hp.V.kid(t1, 3n)), Pg.Term.size(u1), dec.mb_size(Hp.V.kid(t2, 3n)),
                  Equal.cong(Maybe<&2, Bk.Term>, Nat, z => dec.mb_size(z), Hp.V.kid(t1, 3n), Some{u1}, s1),
                  Equal.trans(Nat, Pg.Term.size(u1), Pg.Term.size(u2), dec.mb_size(Hp.V.kid(t2, 3n)), ih,
                    Equal.sym(Nat, dec.mb_size(Hp.V.kid(t2, 3n)), Pg.Term.size(u2),
                      Equal.cong(Maybe<&2, Bk.Term>, Nat, z => dec.mb_size(z), Hp.V.kid(t2, 3n), Some{u2}, s2)))))))))
      +e4 = K.bool.case(U32.is_zero(U32.and(mk, 4)), {dec.mb_size(Hp.V.kid(t1, 4n)) == dec.mb_size(Hp.V.kid(t2, 4n)) : Nat},
        hz => (
          +hz1 = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t1)), 4)), U32.is_zero(U32.and(mk, 4)), True{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 4)), Hp.V.tag(t1), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t1), et1)), hz)
          +hz2 = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t2)), 4)), U32.is_zero(U32.and(mk, 4)), True{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 4)), Hp.V.tag(t2), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t2), et2)), hz)
          Equal.trans(Nat, dec.mb_size(Hp.V.kid(t1, 4n)), 0n, dec.mb_size(Hp.V.kid(t2, 4n)),
            Equal.cong(Maybe<&2, Bk.Term>, Nat, z => dec.mb_size(z), Hp.V.kid(t1, 4n), None{}, dec.v_kid_none_4(t1, hz1)),
            Equal.sym(Nat, dec.mb_size(Hp.V.kid(t2, 4n)), 0n,
              Equal.cong(Maybe<&2, Bk.Term>, Nat, z => dec.mb_size(z), Hp.V.kid(t2, 4n), None{}, dec.v_kid_none_4(t2, hz2))))),
        hnz => (
          +ek1 = Hp.view.kid(f, x, m, c, d1, 4n, t1, h1, hnz)
          +ek2 = Hp.view.kid(f, x, m, c, d2, 4n, t2, h2, hnz)
          dec.v_tm_kid4(f, x, m, c, d1, t1, h1, hnz, {dec.mb_size(Hp.V.kid(t1, 4n)) == dec.mb_size(Hp.V.kid(t2, 4n)) : Nat},
            u1 => hu1 => _ => dec.v_tm_kid4(f, x, m, c, d2, t2, h2, hnz, {dec.mb_size(Hp.V.kid(t1, 4n)) == dec.mb_size(Hp.V.kid(t2, 4n)) : Nat},
              u2 => hu2 => _ => (
                +ih = dec.v_tm_size_indep(f, x, m, Hp.Fd(4n, m, c), Nat.add(d1, Hs.Tbl.bind(Hp.Tg(m, c), 4n)),
                  Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), u1, u2, hu1, hu2)
                +s1 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.kid(t1, 4n), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d1, Hs.Tbl.bind(Hp.Tg(m, c), 4n))), Some{u1},
                  Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d1, Hs.Tbl.bind(Hp.Tg(m, c), 4n))), Hp.V.kid(t1, 4n), ek1), hu1)
                +s2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.kid(t2, 4n), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 4n))), Some{u2},
                  Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d2, Hs.Tbl.bind(Hp.Tg(m, c), 4n))), Hp.V.kid(t2, 4n), ek2), hu2)
                Equal.trans(Nat, dec.mb_size(Hp.V.kid(t1, 4n)), Pg.Term.size(u1), dec.mb_size(Hp.V.kid(t2, 4n)),
                  Equal.cong(Maybe<&2, Bk.Term>, Nat, z => dec.mb_size(z), Hp.V.kid(t1, 4n), Some{u1}, s1),
                  Equal.trans(Nat, Pg.Term.size(u1), Pg.Term.size(u2), dec.mb_size(Hp.V.kid(t2, 4n)), ih,
                    Equal.sym(Nat, dec.mb_size(Hp.V.kid(t2, 4n)), Pg.Term.size(u2),
                      Equal.cong(Maybe<&2, Bk.Term>, Nat, z => dec.mb_size(z), Hp.V.kid(t2, 4n), Some{u2}, s2)))))))))
      +es1 = dec.term_size_kids(t1)
      +es2 = dec.term_size_kids(t2)
      +e34 = Equal.trans(Nat, Nat.add(dec.mb_size(Hp.V.kid(t1, 3n)), dec.mb_size(Hp.V.kid(t1, 4n))),
        Nat.add(dec.mb_size(Hp.V.kid(t2, 3n)), dec.mb_size(Hp.V.kid(t1, 4n))),
        Nat.add(dec.mb_size(Hp.V.kid(t2, 3n)), dec.mb_size(Hp.V.kid(t2, 4n))),
        Equal.cong(Nat, Nat, z => Nat.add(z, dec.mb_size(Hp.V.kid(t1, 4n))), dec.mb_size(Hp.V.kid(t1, 3n)), dec.mb_size(Hp.V.kid(t2, 3n)), e3),
        Equal.cong(Nat, Nat, z => Nat.add(dec.mb_size(Hp.V.kid(t2, 3n)), z), dec.mb_size(Hp.V.kid(t1, 4n)), dec.mb_size(Hp.V.kid(t2, 4n)), e4))
      +e234 = Equal.trans(Nat, Nat.add(dec.mb_size(Hp.V.kid(t1, 2n)), Nat.add(dec.mb_size(Hp.V.kid(t1, 3n)), dec.mb_size(Hp.V.kid(t1, 4n)))),
        Nat.add(dec.mb_size(Hp.V.kid(t2, 2n)), Nat.add(dec.mb_size(Hp.V.kid(t1, 3n)), dec.mb_size(Hp.V.kid(t1, 4n)))),
        Nat.add(dec.mb_size(Hp.V.kid(t2, 2n)), Nat.add(dec.mb_size(Hp.V.kid(t2, 3n)), dec.mb_size(Hp.V.kid(t2, 4n)))),
        Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(dec.mb_size(Hp.V.kid(t1, 3n)), dec.mb_size(Hp.V.kid(t1, 4n)))),
          dec.mb_size(Hp.V.kid(t1, 2n)), dec.mb_size(Hp.V.kid(t2, 2n)), e2),
        Equal.cong(Nat, Nat, z => Nat.add(dec.mb_size(Hp.V.kid(t2, 2n)), z),
          Nat.add(dec.mb_size(Hp.V.kid(t1, 3n)), dec.mb_size(Hp.V.kid(t1, 4n))),
          Nat.add(dec.mb_size(Hp.V.kid(t2, 3n)), dec.mb_size(Hp.V.kid(t2, 4n))), e34))
      Equal.trans(Nat, Pg.Term.size(t1), 1n+Nat.add(dec.mb_size(Hp.V.kid(t1, 2n)), Nat.add(dec.mb_size(Hp.V.kid(t1, 3n)), dec.mb_size(Hp.V.kid(t1, 4n)))),
        Pg.Term.size(t2), es1,
        Equal.trans(Nat, 1n+Nat.add(dec.mb_size(Hp.V.kid(t1, 2n)), Nat.add(dec.mb_size(Hp.V.kid(t1, 3n)), dec.mb_size(Hp.V.kid(t1, 4n)))),
          1n+Nat.add(dec.mb_size(Hp.V.kid(t2, 2n)), Nat.add(dec.mb_size(Hp.V.kid(t2, 3n)), dec.mb_size(Hp.V.kid(t2, 4n)))),
          Pg.Term.size(t2),
          Equal.cong(Nat, Nat, z => 1n+z,
            Nat.add(dec.mb_size(Hp.V.kid(t1, 2n)), Nat.add(dec.mb_size(Hp.V.kid(t1, 3n)), dec.mb_size(Hp.V.kid(t1, 4n)))),
            Nat.add(dec.mb_size(Hp.V.kid(t2, 2n)), Nat.add(dec.mb_size(Hp.V.kid(t2, 3n)), dec.mb_size(Hp.V.kid(t2, 4n)))), e234),
          Equal.sym(Nat, Pg.Term.size(t2), 1n+Nat.add(dec.mb_size(Hp.V.kid(t2, 2n)), Nat.add(dec.mb_size(Hp.V.kid(t2, 3n)), dec.mb_size(Hp.V.kid(t2, 4n)))), es2)))

def dec.v_opt_mem.go(z: Bool, +b: U32, +v: U32, +rest: List<&2, U32>, +w: U32,
  +ez: {U32.is_zero(b) == z : Bool},
  +hm: {K.Mem(Hp.V.opt(b, v, rest), w) == True{} : Bool}, -G: Type,
  fv: @+hb:{U32.is_zero(b) == False{} : Bool} -> @+ev:{v == w : U32} -> G,
  fr: @+hr:{K.Mem(rest, w) == True{} : Bool} -> G) -> G:
  match z:
    case True{}:
      fr(Equal.trans(Bool, K.Mem(rest, w), K.Mem(Hp.V.opt(b, v, rest), w), True{},
        Equal.cong(Bool, Bool, q => K.Mem(Bool.pick(List<&2, U32>, q, rest, Con{v, rest}), w),
          True{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), True{}, ez)), hm))
    case False{}:
      +hm2 = Equal.trans(Bool, U32.is_eq(v, w) || K.Mem(rest, w), K.Mem(Hp.V.opt(b, v, rest), w), True{},
        Equal.cong(Bool, Bool, q => K.Mem(Bool.pick(List<&2, U32>, q, rest, Con{v, rest}), w),
          False{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), False{}, ez)), hm)
      dec.or_elim(U32.is_eq(v, w), K.Mem(rest, w), G, hm2,
        heq => fv(ez, dec.u32_eq_ok(v, w, heq)),
        hr => fr(hr))

def dec.v_opt_mem(+b: U32, +v: U32, +rest: List<&2, U32>, +w: U32,
  +hm: {K.Mem(Hp.V.opt(b, v, rest), w) == True{} : Bool}, -G: Type,
  fv: @+hb:{U32.is_zero(b) == False{} : Bool} -> @+ev:{v == w : U32} -> G,
  fr: @+hr:{K.Mem(rest, w) == True{} : Bool} -> G) -> G:
  dec.v_opt_mem.go(U32.is_zero(b), b, v, rest, w, {==}, hm, G, fv, fr)

def dec.v_app_mem.go(z: Bool, +b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +w: U32,
  +ez: {U32.is_zero(b) == z : Bool},
  +hm: {K.Mem(Hp.V.app(b, xs, rest), w) == True{} : Bool}, -G: Type,
  fx: @+hb:{U32.is_zero(b) == False{} : Bool} -> @+hx:{K.Mem(xs, w) == True{} : Bool} -> G,
  fr: @+hr:{K.Mem(rest, w) == True{} : Bool} -> G) -> G:
  match z:
    case True{}:
      fr(Equal.trans(Bool, K.Mem(rest, w), K.Mem(Hp.V.app(b, xs, rest), w), True{},
        Equal.cong(Bool, Bool, q => K.Mem(Bool.pick(List<&2, U32>, q, rest, List.append(&2, U32, xs, rest)), w),
          True{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), True{}, ez)), hm))
    case False{}:
      +hm2 = Equal.trans(Bool, K.Mem(List.append(&2, U32, xs, rest), w), K.Mem(Hp.V.app(b, xs, rest), w), True{},
        Equal.cong(Bool, Bool, q => K.Mem(Bool.pick(List<&2, U32>, q, rest, List.append(&2, U32, xs, rest)), w),
          False{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), False{}, ez)), hm)
      +hm3 = Equal.trans(Bool, Bool.or(K.Mem(xs, w), K.Mem(rest, w)), K.Mem(List.append(&2, U32, xs, rest), w), True{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, xs, rest), w), Bool.or(K.Mem(xs, w), K.Mem(rest, w)), dec.mem_app(xs, rest, w)), hm2)
      dec.or_elim(K.Mem(xs, w), K.Mem(rest, w), G, hm3,
        hx => fx(ez, hx),
        hr => fr(hr))

def dec.v_app_mem(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +w: U32,
  +hm: {K.Mem(Hp.V.app(b, xs, rest), w) == True{} : Bool}, -G: Type,
  fx: @+hb:{U32.is_zero(b) == False{} : Bool} -> @+hx:{K.Mem(xs, w) == True{} : Bool} -> G,
  fr: @+hr:{K.Mem(rest, w) == True{} : Bool} -> G) -> G:
  dec.v_app_mem.go(U32.is_zero(b), b, xs, rest, w, {==}, hm, G, fx, fr)

def dec.v_app_mem_l(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +w: U32,
  +hb: {U32.is_zero(b) == False{} : Bool}, +hx: {K.Mem(xs, w) == True{} : Bool}) ->
  {K.Mem(Hp.V.app(b, xs, rest), w) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_zero(b), False{}, hb) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), w) == True{} : Bool}
  Equal.trans(Bool, K.Mem(List.append(&2, U32, xs, rest), w), Bool.or(K.Mem(xs, w), K.Mem(rest, w)), True{},
    dec.mem_app(xs, rest, w), K.bool.or_l(K.Mem(xs, w), K.Mem(rest, w), hx))

def dec.v_app_mem_r(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +w: U32,
  +hr: {K.Mem(rest, w) == True{} : Bool}) -> {K.Mem(Hp.V.app(b, xs, rest), w) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {K.Mem(Hp.V.app(b, xs, rest), w) == True{} : Bool},
    hz => (
      %Equal.sym(Bool, U32.is_zero(b), True{}, hz) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), w) == True{} : Bool}
      hr),
    hnz => (
      %Equal.sym(Bool, U32.is_zero(b), False{}, hnz) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), w) == True{} : Bool}
      Equal.trans(Bool, K.Mem(List.append(&2, U32, xs, rest), w), Bool.or(K.Mem(xs, w), K.Mem(rest, w)), True{},
        dec.mem_app(xs, rest, w), K.bool.or_r(K.Mem(xs, w), K.Mem(rest, w), hr))))

def dec.v_opt_mem_l(+b: U32, +v: U32, +rest: List<&2, U32>, +hb: {U32.is_zero(b) == False{} : Bool}) ->
  {K.Mem(Hp.V.opt(b, v, rest), v) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_zero(b), False{}, hb) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{v, rest}), v) == True{} : Bool}
  K.bool.or_l(U32.is_eq(v, v), K.Mem(rest, v), dec.u32_eq_refl(v))

def dec.v_opt_mem_r(+b: U32, +v: U32, +rest: List<&2, U32>, +w: U32, +hr: {K.Mem(rest, w) == True{} : Bool}) ->
  {K.Mem(Hp.V.opt(b, v, rest), w) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {K.Mem(Hp.V.opt(b, v, rest), w) == True{} : Bool},
    hz => (
      %Equal.sym(Bool, U32.is_zero(b), True{}, hz) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{v, rest}), w) == True{} : Bool}
      hr),
    hnz => (
      %Equal.sym(Bool, U32.is_zero(b), False{}, hnz) : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{v, rest}), w) == True{} : Bool}
      K.bool.or_r(U32.is_eq(v, w), K.Mem(rest, w), hr)))

type dec.TmLtWit<-g: Nat, -x: Hp.Cx, -m: Cr.Cir.Cells, -w: U32, -sz: Nat> is Data:
  dec.TmLtWit{dw: Nat, tw: Bk.Term, hw: {Hp.V.tm(g, x, m, w, dw) == Some{tw} : Maybe<&2, Bk.Term>}, hs: N.Le(1n+Pg.Term.size(tw), sz)}

type dec.TmLeWit<-g: Nat, -x: Hp.Cx, -m: Cr.Cir.Cells, -w: U32, -sz: Nat> is Data:
  dec.TmLeWit{dw: Nat, tw: Bk.Term, hw: {Hp.V.tm(g, x, m, w, dw) == Some{tw} : Maybe<&2, Bk.Term>}, hs: N.Le(Pg.Term.size(tw), sz)}

type dec.ParentWit<-g: Nat, -m: Cr.Cir.Cells, -c: U32, -u: U32> is Data:
  dec.ParentWit{p: U32, hmp: {K.Mem(Hp.V.cells(g, m, c), p) == True{} : Bool}, hpu: {K.Mem(Hp.Ptrs(m, p), u) == True{} : Bool}}

def dec.v_tm_kid_ptr(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +w: U32,
  +he: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hm: {K.Mem(Hp.Ptrs(m, c), w) == True{} : Bool}) -> dec.TmLtWit<f, x, m, w, Pg.Term.size(t)>:
  +emk = dec.v_mask_nobuild(m, c, dec.v_tm_some_nobuild(1n+f, x, m, c, d, t, he))
  +mk = Hs.Tbl.mask(Hp.Tg(m, c))
  +hm2 = Equal.trans(Bool,
    K.Mem(Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []))), w),
    K.Mem(Hp.Ptrs(m, c), w), True{},
    Equal.cong(U32, Bool, z => K.Mem(Hp.V.opt(U32.and(z, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(z, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(z, 4), Hp.Fd(4n, m, c), []))), w),
      mk, Hp.V.mask(m, c), Equal.sym(U32, Hp.V.mask(m, c), mk, emk)), hm)
  dec.v_opt_mem(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), w, hm2,
    dec.TmLtWit<f, x, m, w, Pg.Term.size(t)>,
    hb1 => ev1 => dec.v_tm_kid2(f, x, m, c, d, t, he, hb1, dec.TmLtWit<f, x, m, w, Pg.Term.size(t)>, u => hu => hs =>
      dec.TmLtWit{Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u,
        Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, w, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
          Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), Some{u},
          Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(f, x, m, z, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), w, Hp.Fd(2n, m, c), Equal.sym(U32, Hp.Fd(2n, m, c), w, ev1)), hu), hs}),
    hr1 => dec.v_opt_mem(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []), w, hr1,
      dec.TmLtWit<f, x, m, w, Pg.Term.size(t)>,
      hb2 => ev2 => dec.v_tm_kid3(f, x, m, c, d, t, he, hb2, dec.TmLtWit<f, x, m, w, Pg.Term.size(t)>, u => hu => hs =>
        dec.TmLtWit{Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u,
          Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, w, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
            Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), Some{u},
            Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(f, x, m, z, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), w, Hp.Fd(3n, m, c), Equal.sym(U32, Hp.Fd(3n, m, c), w, ev2)), hu), hs}),
      hr2 => dec.v_opt_mem(U32.and(mk, 4), Hp.Fd(4n, m, c), [], w, hr2, dec.TmLtWit<f, x, m, w, Pg.Term.size(t)>,
        hb4 => ev4 => dec.v_tm_kid4(f, x, m, c, d, t, he, hb4, dec.TmLtWit<f, x, m, w, Pg.Term.size(t)>, u => hu => hs =>
          dec.TmLtWit{Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), u,
            Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, w, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))),
              Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))), Some{u},
              Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(f, x, m, z, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))), w, Hp.Fd(4n, m, c), Equal.sym(U32, Hp.Fd(4n, m, c), w, ev4)), hu), hs}),
        hr4 => K.bool.ff(dec.TmLtWit<f, x, m, w, Pg.Term.size(t)>, hr4))))

def dec.v_tm_more1(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +he: {Hp.V.tm(f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f, x, m, c, d), Hp.V.tm(Nat.add(f, 1n), x, m, c, d), Some{t},
    Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m, c, d), 1n+f, Nat.add(f, 1n),
      Equal.sym(Nat, Nat.add(f, 1n), 1n+f, dec.nat_add_comm(f, 1n))),
    Hp.view.more(f, 1n, x, m, c, d, t, he))

def dec.tm_le_lift(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +u: U32, +sz1: Nat, +sz2: Nat,
  h12: N.Le(sz1, sz2), w: dec.TmLeWit<f, x, m, u, sz1>) -> dec.TmLeWit<1n+f, x, m, u, sz2>:
  match w:
    case dec.TmLeWit{+du, +tu, +hu, hsu}:
      dec.TmLeWit{du, tu, dec.v_tm_more1(f, x, m, u, du, tu, hu), N.le_trans(Pg.Term.size(tu), sz1, sz2, hsu, h12)}

def dec.v_cells_in_tm(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +u: U32,
  +he: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hm: {K.Mem(Hp.V.cells(g, m, c), u) == True{} : Bool}) -> dec.TmLeWit<g, x, m, u, Pg.Term.size(t)>:
  match g:
    case 0n:
      K.bool.ff(dec.TmLeWit<0n, x, m, u, Pg.Term.size(t)>, hm)
    case 1n+f:
      +emk = dec.v_mask_nobuild(m, c, dec.v_tm_some_nobuild(1n+f, x, m, c, d, t, he))
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      dec.or_elim(U32.is_eq(c, u),
        K.Mem(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), u),
        dec.TmLeWit<1n+f, x, m, u, Pg.Term.size(t)>, hm,
        heq => (
          +ec = dec.u32_eq_ok(c, u, heq)
          dec.TmLeWit{d, t, Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f, x, m, u, d), Hp.V.tm(1n+f, x, m, c, d), Some{t},
            Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(1n+f, x, m, z, d), u, c, Equal.sym(U32, c, u, ec)), he),
            N.le_refl(Pg.Term.size(t))}),
        hr => (
          +hr2 = Equal.trans(Bool,
            K.Mem(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
                Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), u),
            K.Mem(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
                Hp.V.app(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), u), True{},
            Equal.cong(U32, Bool, z => K.Mem(Hp.V.app(U32.and(z, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(z, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
                Hp.V.app(U32.and(z, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), u),
              mk, Hp.V.mask(m, c), Equal.sym(U32, Hp.V.mask(m, c), mk, emk)), hr)
          dec.v_app_mem(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
              Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), u, hr2,
            dec.TmLeWit<1n+f, x, m, u, Pg.Term.size(t)>,
            hb1 => hm1 => dec.v_tm_kid2(f, x, m, c, d, t, he, hb1, dec.TmLeWit<1n+f, x, m, u, Pg.Term.size(t)>, tk => htk => hsk =>
              dec.tm_le_lift(f, x, m, u, Pg.Term.size(tk), Pg.Term.size(t), N.weaken(Pg.Term.size(tk), Pg.Term.size(t), hsk),
                dec.v_cells_in_tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), tk, u, htk, hm1))),
            hr1 => dec.v_app_mem(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
              Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), u, hr1,
              dec.TmLeWit<1n+f, x, m, u, Pg.Term.size(t)>,
              hb2 => hm2 => dec.v_tm_kid3(f, x, m, c, d, t, he, hb2, dec.TmLeWit<1n+f, x, m, u, Pg.Term.size(t)>, tk => htk => hsk =>
                dec.tm_le_lift(f, x, m, u, Pg.Term.size(tk), Pg.Term.size(t), N.weaken(Pg.Term.size(tk), Pg.Term.size(t), hsk),
                  dec.v_cells_in_tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), tk, u, htk, hm2))),
              hr2 => dec.v_app_mem(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], u, hr2,
                dec.TmLeWit<1n+f, x, m, u, Pg.Term.size(t)>,
                hb4 => hm4 => dec.v_tm_kid4(f, x, m, c, d, t, he, hb4, dec.TmLeWit<1n+f, x, m, u, Pg.Term.size(t)>, tk => htk => hsk =>
                  dec.tm_le_lift(f, x, m, u, Pg.Term.size(tk), Pg.Term.size(t), N.weaken(Pg.Term.size(tk), Pg.Term.size(t), hsk),
                    dec.v_cells_in_tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), tk, u, htk, hm4))),
                hr4 => K.bool.ff(dec.TmLeWit<1n+f, x, m, u, Pg.Term.size(t)>, hr4))))))

def dec.v_cells_static(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +u: U32,
  +he: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hs: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +hm: {K.Mem(Hp.V.cells(g, m, c), u) == True{} : Bool}) -> {Hp.Fl(m, u, Mc.F.static()) == True{} : Bool}:
  match g:
    case 0n:
      K.bool.ff({Hp.Fl(m, u, Mc.F.static()) == True{} : Bool}, hm)
    case 1n+f:
      +emk = dec.v_mask_nobuild(m, c, dec.v_tm_some_nobuild(1n+f, x, m, c, d, t, he))
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      +hst = dec.v_tm_some_st_ok(1n+f, x, m, c, d, t, he)
      dec.or_elim(U32.is_eq(c, u),
        K.Mem(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), u),
        {Hp.Fl(m, u, Mc.F.static()) == True{} : Bool}, hm,
        heq => Equal.trans(Bool, Hp.Fl(m, u, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), True{},
          Equal.cong(U32, Bool, z => Hp.Fl(m, z, Mc.F.static()), u, c, Equal.sym(U32, c, u, dec.u32_eq_ok(c, u, heq))), hs),
        hr => (
          +hr2 = Equal.trans(Bool,
            K.Mem(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
                Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), u),
            K.Mem(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
                Hp.V.app(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), u), True{},
            Equal.cong(U32, Bool, z => K.Mem(Hp.V.app(U32.and(z, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(z, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
                Hp.V.app(U32.and(z, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), u),
              mk, Hp.V.mask(m, c), Equal.sym(U32, Hp.V.mask(m, c), mk, emk)), hr)
          dec.v_app_mem(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
              Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), u, hr2, {Hp.Fl(m, u, Mc.F.static()) == True{} : Bool},
            hb1 => hm1 => (
              +hp1 = Equal.trans(Bool, K.Mem(Hp.Ptrs(m, c), Hp.Fd(2n, m, c)),
                K.Mem(Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []))), Hp.Fd(2n, m, c)),
                True{},
                Equal.cong(U32, Bool, z => K.Mem(Hp.V.opt(U32.and(z, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(z, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(z, 4), Hp.Fd(4n, m, c), []))), Hp.Fd(2n, m, c)),
                  Hp.V.mask(m, c), mk, emk),
                dec.v_opt_mem_l(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), hb1))
              dec.v_tm_kid2(f, x, m, c, d, t, he, hb1, {Hp.Fl(m, u, Mc.F.static()) == True{} : Bool},
                tk => htk => _ => dec.v_cells_static(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), tk, u, htk,
                  dec.st_ok_ptr(m, c, Hp.Fd(2n, m, c), hs, hst, hp1), hm1))),
            hr1 => dec.v_app_mem(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
              Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), u, hr1, {Hp.Fl(m, u, Mc.F.static()) == True{} : Bool},
              hb2 => hm2 => (
                +hp2 = Equal.trans(Bool, K.Mem(Hp.Ptrs(m, c), Hp.Fd(3n, m, c)),
                  K.Mem(Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []))), Hp.Fd(3n, m, c)),
                  True{},
                  Equal.cong(U32, Bool, z => K.Mem(Hp.V.opt(U32.and(z, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(z, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(z, 4), Hp.Fd(4n, m, c), []))), Hp.Fd(3n, m, c)),
                    Hp.V.mask(m, c), mk, emk),
                  dec.v_opt_mem_r(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), Hp.Fd(3n, m, c),
                    dec.v_opt_mem_l(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []), hb2)))
                dec.v_tm_kid3(f, x, m, c, d, t, he, hb2, {Hp.Fl(m, u, Mc.F.static()) == True{} : Bool},
                  tk => htk => _ => dec.v_cells_static(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), tk, u, htk,
                    dec.st_ok_ptr(m, c, Hp.Fd(3n, m, c), hs, hst, hp2), hm2))),
              hr2 => dec.v_app_mem(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], u, hr2, {Hp.Fl(m, u, Mc.F.static()) == True{} : Bool},
                hb4 => hm4 => (
                  +hp4 = Equal.trans(Bool, K.Mem(Hp.Ptrs(m, c), Hp.Fd(4n, m, c)),
                    K.Mem(Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []))), Hp.Fd(4n, m, c)),
                    True{},
                    Equal.cong(U32, Bool, z => K.Mem(Hp.V.opt(U32.and(z, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(z, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(z, 4), Hp.Fd(4n, m, c), []))), Hp.Fd(4n, m, c)),
                      Hp.V.mask(m, c), mk, emk),
                    dec.v_opt_mem_r(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), Hp.Fd(4n, m, c),
                      dec.v_opt_mem_r(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []), Hp.Fd(4n, m, c),
                        dec.v_opt_mem_l(U32.and(mk, 4), Hp.Fd(4n, m, c), [], hb4))))
                  dec.v_tm_kid4(f, x, m, c, d, t, he, hb4, {Hp.Fl(m, u, Mc.F.static()) == True{} : Bool},
                    tk => htk => _ => dec.v_cells_static(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), tk, u, htk,
                      dec.st_ok_ptr(m, c, Hp.Fd(4n, m, c), hs, hst, hp4), hm4))),
                hr4 => K.bool.ff({Hp.Fl(m, u, Mc.F.static()) == True{} : Bool}, hr4))))))

def dec.v_cells_head(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +he: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {K.Mem(Hp.V.cells(g, m, c), c) == True{} : Bool}:
  match g:
    case 0n:
      dec.none_ne_some(Bk.Term, {K.Mem(Hp.V.cells(0n, m, c), c) == True{} : Bool}, t, he)
    case 1n+f:
      K.bool.or_l(U32.is_eq(c, c),
        K.Mem(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), c),
        dec.u32_eq_refl(c))

def dec.v_cells_closed(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +p: U32, +w: U32,
  +he: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hm: {K.Mem(Hp.V.cells(g, m, c), p) == True{} : Bool},
  +hp: {K.Mem(Hp.Ptrs(m, p), w) == True{} : Bool}) -> {K.Mem(Hp.V.cells(g, m, c), w) == True{} : Bool}:
  match g:
    case 0n:
      K.bool.ff({K.Mem(Hp.V.cells(0n, m, c), w) == True{} : Bool}, hm)
    case 1n+f:
      +emk = dec.v_mask_nobuild(m, c, dec.v_tm_some_nobuild(1n+f, x, m, c, d, t, he))
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      +rest_cells = Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))
      +rest_mk = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))
      +erest = Equal.cong(U32, List<&2, U32>, z => Hp.V.app(U32.and(z, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(z, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(z, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), Hp.V.mask(m, c), mk, emk)
      K.bool.or_r(U32.is_eq(c, w), K.Mem(rest_cells, w),
        Equal.trans(Bool, K.Mem(rest_cells, w), K.Mem(rest_mk, w), True{},
          Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, w), rest_cells, rest_mk, erest),
          dec.or_elim(U32.is_eq(c, p), K.Mem(rest_cells, p), {K.Mem(rest_mk, w) == True{} : Bool}, hm,
            heq => (
              +ec = dec.u32_eq_ok(c, p, heq)
              +hpc = Equal.trans(Bool, K.Mem(Hp.Ptrs(m, c), w), K.Mem(Hp.Ptrs(m, p), w), True{},
                Equal.cong(U32, Bool, z => K.Mem(Hp.Ptrs(m, z), w), c, p, ec), hp)
              +hpc2 = Equal.trans(Bool,
                K.Mem(Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []))), w),
                K.Mem(Hp.Ptrs(m, c), w), True{},
                Equal.cong(U32, Bool, z => K.Mem(Hp.V.opt(U32.and(z, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(z, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(z, 4), Hp.Fd(4n, m, c), []))), w),
                  mk, Hp.V.mask(m, c), Equal.sym(U32, Hp.V.mask(m, c), mk, emk)), hpc)
              dec.v_opt_mem(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), w, hpc2,
                {K.Mem(rest_mk, w) == True{} : Bool},
                hb1 => ev1 => dec.v_tm_kid2(f, x, m, c, d, t, he, hb1, {K.Mem(rest_mk, w) == True{} : Bool},
                  tk => htk => _ => dec.v_app_mem_l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
                    Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), w, hb1,
                    Equal.trans(Bool, K.Mem(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), w), K.Mem(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.Fd(2n, m, c)), True{},
                      Equal.cong(U32, Bool, z => K.Mem(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), z), w, Hp.Fd(2n, m, c), Equal.sym(U32, Hp.Fd(2n, m, c), w, ev1)),
                      dec.v_cells_head(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), tk, htk)))),
                hr1 => dec.v_opt_mem(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []), w, hr1,
                  {K.Mem(rest_mk, w) == True{} : Bool},
                  hb2 => ev2 => dec.v_tm_kid3(f, x, m, c, d, t, he, hb2, {K.Mem(rest_mk, w) == True{} : Bool},
                    tk => htk => _ => dec.v_app_mem_r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
                      Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), w,
                      dec.v_app_mem_l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), w, hb2,
                        Equal.trans(Bool, K.Mem(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), w), K.Mem(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.Fd(3n, m, c)), True{},
                          Equal.cong(U32, Bool, z => K.Mem(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), z), w, Hp.Fd(3n, m, c), Equal.sym(U32, Hp.Fd(3n, m, c), w, ev2)),
                          dec.v_cells_head(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), tk, htk))))),
                  hr2 => dec.v_opt_mem(U32.and(mk, 4), Hp.Fd(4n, m, c), [], w, hr2,
                    {K.Mem(rest_mk, w) == True{} : Bool},
                    hb4 => ev4 => dec.v_tm_kid4(f, x, m, c, d, t, he, hb4, {K.Mem(rest_mk, w) == True{} : Bool},
                      tk => htk => _ => dec.v_app_mem_r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
                        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), w,
                        dec.v_app_mem_r(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), w,
                          dec.v_app_mem_l(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], w, hb4,
                            Equal.trans(Bool, K.Mem(Hp.V.cells(f, m, Hp.Fd(4n, m, c)), w), K.Mem(Hp.V.cells(f, m, Hp.Fd(4n, m, c)), Hp.Fd(4n, m, c)), True{},
                              Equal.cong(U32, Bool, z => K.Mem(Hp.V.cells(f, m, Hp.Fd(4n, m, c)), z), w, Hp.Fd(4n, m, c), Equal.sym(U32, Hp.Fd(4n, m, c), w, ev4)),
                              dec.v_cells_head(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), tk, htk)))))),
                    hr4 => K.bool.ff({K.Mem(rest_mk, w) == True{} : Bool}, hr4))))),
            hr => (
              +hr2 = Equal.trans(Bool, K.Mem(rest_mk, p), K.Mem(rest_cells, p), True{},
                Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, p), rest_mk, rest_cells, Equal.sym(List<&2, U32>, rest_cells, rest_mk, erest)), hr)
              dec.v_app_mem(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
                Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), p, hr2,
                {K.Mem(rest_mk, w) == True{} : Bool},
                hb1 => hm1 => dec.v_tm_kid2(f, x, m, c, d, t, he, hb1, {K.Mem(rest_mk, w) == True{} : Bool},
                  tk => htk => _ => dec.v_app_mem_l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
                    Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), w, hb1,
                    dec.v_cells_closed(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), tk, p, w, htk, hm1, hp))),
                hr1 => dec.v_app_mem(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
                  Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), p, hr1,
                  {K.Mem(rest_mk, w) == True{} : Bool},
                  hb2 => hm2 => dec.v_tm_kid3(f, x, m, c, d, t, he, hb2, {K.Mem(rest_mk, w) == True{} : Bool},
                    tk => htk => _ => dec.v_app_mem_r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
                      Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), w,
                      dec.v_app_mem_l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), w, hb2,
                        dec.v_cells_closed(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), tk, p, w, htk, hm2, hp)))),
                  hr2 => dec.v_app_mem(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], p, hr2,
                    {K.Mem(rest_mk, w) == True{} : Bool},
                    hb4 => hm4 => dec.v_tm_kid4(f, x, m, c, d, t, he, hb4, {K.Mem(rest_mk, w) == True{} : Bool},
                      tk => htk => _ => dec.v_app_mem_r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
                        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), w,
                        dec.v_app_mem_r(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), w,
                          dec.v_app_mem_l(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], w, hb4,
                            dec.v_cells_closed(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), tk, p, w, htk, hm4, hp))))),
                    hr4 => K.bool.ff({K.Mem(rest_mk, w) == True{} : Bool}, hr4))))))))

def dec.parent_lift1(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +u: U32,
  +emk: {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32},
  +hb1: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool},
  w: dec.ParentWit<f, m, Hp.Fd(2n, m, c), u>) -> dec.ParentWit<1n+f, m, c, u>:
  match w:
    case dec.ParentWit{+p, +hmp, +hpu}:
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      +rest_cells = Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))
      +rest_mk = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))
      +erest = Equal.cong(U32, List<&2, U32>, z => Hp.V.app(U32.and(z, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(z, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(z, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), Hp.V.mask(m, c), mk, emk)
      dec.ParentWit{p, K.bool.or_r(U32.is_eq(c, p), K.Mem(rest_cells, p),
        Equal.trans(Bool, K.Mem(rest_cells, p), K.Mem(rest_mk, p), True{},
          Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, p), rest_cells, rest_mk, erest),
          dec.v_app_mem_l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), p, hb1, hmp))), hpu}

def dec.parent_lift2(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +u: U32,
  +emk: {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32},
  +hb2: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool},
  w: dec.ParentWit<f, m, Hp.Fd(3n, m, c), u>) -> dec.ParentWit<1n+f, m, c, u>:
  match w:
    case dec.ParentWit{+p, +hmp, +hpu}:
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      +rest_cells = Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))
      +rest_mk = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))
      +erest = Equal.cong(U32, List<&2, U32>, z => Hp.V.app(U32.and(z, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(z, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(z, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), Hp.V.mask(m, c), mk, emk)
      dec.ParentWit{p, K.bool.or_r(U32.is_eq(c, p), K.Mem(rest_cells, p),
        Equal.trans(Bool, K.Mem(rest_cells, p), K.Mem(rest_mk, p), True{},
          Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, p), rest_cells, rest_mk, erest),
          dec.v_app_mem_r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), p,
            dec.v_app_mem_l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), p, hb2, hmp)))), hpu}

def dec.parent_lift4(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +u: U32,
  +emk: {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32},
  +hb4: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4)) == False{} : Bool},
  w: dec.ParentWit<f, m, Hp.Fd(4n, m, c), u>) -> dec.ParentWit<1n+f, m, c, u>:
  match w:
    case dec.ParentWit{+p, +hmp, +hpu}:
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      +rest_cells = Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))
      +rest_mk = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))
      +erest = Equal.cong(U32, List<&2, U32>, z => Hp.V.app(U32.and(z, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(z, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(z, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), Hp.V.mask(m, c), mk, emk)
      dec.ParentWit{p, K.bool.or_r(U32.is_eq(c, p), K.Mem(rest_cells, p),
        Equal.trans(Bool, K.Mem(rest_cells, p), K.Mem(rest_mk, p), True{},
          Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, p), rest_cells, rest_mk, erest),
          dec.v_app_mem_r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), p,
            dec.v_app_mem_r(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), p,
              dec.v_app_mem_l(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], p, hb4, hmp))))), hpu}

def dec.v_cells_parent(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +u: U32,
  +he: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hm: {K.Mem(Hp.V.cells(g, m, c), u) == True{} : Bool},
  +hne: {U32.is_eq(c, u) == False{} : Bool}) -> dec.ParentWit<g, m, c, u>:
  match g:
    case 0n:
      K.bool.ff(dec.ParentWit<0n, m, c, u>, hm)
    case 1n+f:
      +emk = dec.v_mask_nobuild(m, c, dec.v_tm_some_nobuild(1n+f, x, m, c, d, t, he))
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      +rest_cells = Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))
      +rest_mk = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))
      +erest = Equal.cong(U32, List<&2, U32>, z => Hp.V.app(U32.and(z, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(z, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(z, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), Hp.V.mask(m, c), mk, emk)
      +hr = Equal.trans(Bool, K.Mem(rest_cells, u), Bool.or(U32.is_eq(c, u), K.Mem(rest_cells, u)), True{},
        Equal.cong(Bool, Bool, z => Bool.or(z, K.Mem(rest_cells, u)), False{}, U32.is_eq(c, u), Equal.sym(Bool, U32.is_eq(c, u), False{}, hne)), hm)
      +hr2 = Equal.trans(Bool, K.Mem(rest_mk, u), K.Mem(rest_cells, u), True{},
        Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, u), rest_mk, rest_cells, Equal.sym(List<&2, U32>, rest_cells, rest_mk, erest)), hr)
      dec.v_app_mem(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), u, hr2,
        dec.ParentWit<1n+f, m, c, u>,
        hb1 => hm1 => K.bool.case(U32.is_eq(Hp.Fd(2n, m, c), u), dec.ParentWit<1n+f, m, c, u>,
          eq1 => (
            +eu = dec.u32_eq_ok(Hp.Fd(2n, m, c), u, eq1)
            +hp1 = Equal.trans(Bool, K.Mem(Hp.Ptrs(m, c), u),
              K.Mem(Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []))), Hp.Fd(2n, m, c)),
              True{},
              Equal.trans(Bool, K.Mem(Hp.Ptrs(m, c), u), K.Mem(Hp.Ptrs(m, c), Hp.Fd(2n, m, c)),
                K.Mem(Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []))), Hp.Fd(2n, m, c)),
                Equal.cong(U32, Bool, z => K.Mem(Hp.Ptrs(m, c), z), u, Hp.Fd(2n, m, c), Equal.sym(U32, Hp.Fd(2n, m, c), u, eu)),
                Equal.cong(U32, Bool, z => K.Mem(Hp.V.opt(U32.and(z, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(z, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(z, 4), Hp.Fd(4n, m, c), []))), Hp.Fd(2n, m, c)),
                  Hp.V.mask(m, c), mk, emk)),
              dec.v_opt_mem_l(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), hb1))
            dec.ParentWit{c, dec.v_cells_head(1n+f, x, m, c, d, t, he), hp1}),
          ne1 => dec.v_tm_kid2(f, x, m, c, d, t, he, hb1, dec.ParentWit<1n+f, m, c, u>, tk => htk => _ =>
            dec.parent_lift1(f, m, c, u, emk, hb1,
              dec.v_cells_parent(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), tk, u, htk, hm1, ne1)))),
        hr1 => dec.v_app_mem(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), u, hr1,
          dec.ParentWit<1n+f, m, c, u>,
          hb2 => hm2 => K.bool.case(U32.is_eq(Hp.Fd(3n, m, c), u), dec.ParentWit<1n+f, m, c, u>,
            eq2 => (
              +eu = dec.u32_eq_ok(Hp.Fd(3n, m, c), u, eq2)
              +hp2 = Equal.trans(Bool, K.Mem(Hp.Ptrs(m, c), u),
                K.Mem(Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []))), Hp.Fd(3n, m, c)),
                True{},
                Equal.trans(Bool, K.Mem(Hp.Ptrs(m, c), u), K.Mem(Hp.Ptrs(m, c), Hp.Fd(3n, m, c)),
                  K.Mem(Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []))), Hp.Fd(3n, m, c)),
                  Equal.cong(U32, Bool, z => K.Mem(Hp.Ptrs(m, c), z), u, Hp.Fd(3n, m, c), Equal.sym(U32, Hp.Fd(3n, m, c), u, eu)),
                  Equal.cong(U32, Bool, z => K.Mem(Hp.V.opt(U32.and(z, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(z, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(z, 4), Hp.Fd(4n, m, c), []))), Hp.Fd(3n, m, c)),
                    Hp.V.mask(m, c), mk, emk)),
                dec.v_opt_mem_r(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), Hp.Fd(3n, m, c),
                  dec.v_opt_mem_l(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []), hb2)))
              dec.ParentWit{c, dec.v_cells_head(1n+f, x, m, c, d, t, he), hp2}),
            ne2 => dec.v_tm_kid3(f, x, m, c, d, t, he, hb2, dec.ParentWit<1n+f, m, c, u>, tk => htk => _ =>
              dec.parent_lift2(f, m, c, u, emk, hb2,
                dec.v_cells_parent(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), tk, u, htk, hm2, ne2)))),
          hr2 => dec.v_app_mem(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], u, hr2,
            dec.ParentWit<1n+f, m, c, u>,
            hb4 => hm4 => K.bool.case(U32.is_eq(Hp.Fd(4n, m, c), u), dec.ParentWit<1n+f, m, c, u>,
              eq4 => (
                +eu = dec.u32_eq_ok(Hp.Fd(4n, m, c), u, eq4)
                +hp4 = Equal.trans(Bool, K.Mem(Hp.Ptrs(m, c), u),
                  K.Mem(Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []))), Hp.Fd(4n, m, c)),
                  True{},
                  Equal.trans(Bool, K.Mem(Hp.Ptrs(m, c), u), K.Mem(Hp.Ptrs(m, c), Hp.Fd(4n, m, c)),
                    K.Mem(Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []))), Hp.Fd(4n, m, c)),
                    Equal.cong(U32, Bool, z => K.Mem(Hp.Ptrs(m, c), z), u, Hp.Fd(4n, m, c), Equal.sym(U32, Hp.Fd(4n, m, c), u, eu)),
                    Equal.cong(U32, Bool, z => K.Mem(Hp.V.opt(U32.and(z, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(z, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(z, 4), Hp.Fd(4n, m, c), []))), Hp.Fd(4n, m, c)),
                      Hp.V.mask(m, c), mk, emk)),
                  dec.v_opt_mem_r(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), [])), Hp.Fd(4n, m, c),
                    dec.v_opt_mem_r(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []), Hp.Fd(4n, m, c),
                      dec.v_opt_mem_l(U32.and(mk, 4), Hp.Fd(4n, m, c), [], hb4))))
                dec.ParentWit{c, dec.v_cells_head(1n+f, x, m, c, d, t, he), hp4}),
              ne4 => dec.v_tm_kid4(f, x, m, c, d, t, he, hb4, dec.ParentWit<1n+f, m, c, u>, tk => htk => _ =>
                dec.parent_lift4(f, m, c, u, emk, hb4,
                  dec.v_cells_parent(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), tk, u, htk, hm4, ne4)))),
            hr4 => K.bool.ff(dec.ParentWit<1n+f, m, c, u>, hr4))))

def dec.agree_v_app_l(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hb: {U32.is_zero(b) == False{} : Bool}, +ha: {Hp.Agree(Hp.V.app(b, xs, rest), m, m2) == True{} : Bool}) ->
  {Hp.Agree(xs, m, m2) == True{} : Bool}:
  +ha2 = Equal.trans(Bool, Hp.Agree(List.append(&2, U32, xs, rest), m, m2), Hp.Agree(Hp.V.app(b, xs, rest), m, m2), True{},
    Equal.cong(Bool, Bool, z => Hp.Agree(Bool.pick(List<&2, U32>, z, rest, List.append(&2, U32, xs, rest)), m, m2),
      False{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), False{}, hb)), ha)
  +ha3 = Equal.trans(Bool, Bool.and(Hp.Agree(xs, m, m2), Hp.Agree(rest, m, m2)), Hp.Agree(List.append(&2, U32, xs, rest), m, m2), True{},
    Equal.sym(Bool, Hp.Agree(List.append(&2, U32, xs, rest), m, m2), Bool.and(Hp.Agree(xs, m, m2), Hp.Agree(rest, m, m2)), dec.agree_app(xs, rest, m, m2)), ha2)
  K.bool.and_l(Hp.Agree(xs, m, m2), Hp.Agree(rest, m, m2), ha3)

def dec.agree_v_app_r(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha: {Hp.Agree(Hp.V.app(b, xs, rest), m, m2) == True{} : Bool}) ->
  {Hp.Agree(rest, m, m2) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {Hp.Agree(rest, m, m2) == True{} : Bool},
    hz => Equal.trans(Bool, Hp.Agree(rest, m, m2), Hp.Agree(Hp.V.app(b, xs, rest), m, m2), True{},
      Equal.cong(Bool, Bool, z => Hp.Agree(Bool.pick(List<&2, U32>, z, rest, List.append(&2, U32, xs, rest)), m, m2),
        True{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), True{}, hz)), ha),
    hnz => (
      +ha2 = Equal.trans(Bool, Hp.Agree(List.append(&2, U32, xs, rest), m, m2), Hp.Agree(Hp.V.app(b, xs, rest), m, m2), True{},
        Equal.cong(Bool, Bool, z => Hp.Agree(Bool.pick(List<&2, U32>, z, rest, List.append(&2, U32, xs, rest)), m, m2),
          False{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), False{}, hnz)), ha)
      +ha3 = Equal.trans(Bool, Bool.and(Hp.Agree(xs, m, m2), Hp.Agree(rest, m, m2)), Hp.Agree(List.append(&2, U32, xs, rest), m, m2), True{},
        Equal.sym(Bool, Hp.Agree(List.append(&2, U32, xs, rest), m, m2), Bool.and(Hp.Agree(xs, m, m2), Hp.Agree(rest, m, m2)), dec.agree_app(xs, rest, m, m2)), ha2)
      K.bool.and_r(Hp.Agree(xs, m, m2), Hp.Agree(rest, m, m2), ha3)))

def dec.v_cells_agree(+g: Nat, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {Hp.Agree(Hp.V.cells(g, m, c), m, m2) == True{} : Bool}) ->
  {Hp.V.cells(g, m2, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      {==}
    case 1n+f:
      +mk = Hp.V.mask(m, c)
      +r3 = Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])
      +r2 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r3)
      +r1 = Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r2)
      +hs = K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(r1, m, m2), ha)
      +har1 = K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(r1, m, m2), ha)
      +har2 = dec.agree_v_app_r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r2, m, m2, har1)
      +har3 = dec.agree_v_app_r(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r3, m, m2, har2)
      +e0 = dec.v_same_fd0(m, m2, c, hs)
      +e2 = dec.v_same_fd2(m, m2, c, hs)
      +e3 = dec.v_same_fd3(m, m2, c, hs)
      +e4 = dec.v_same_fd4(m, m2, c, hs)
      +emk = Equal.cong(U32, U32, f0 => Bool.pick(U32, U32.is_ne(U32.and(f0, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(f0, 63)), U32.not(U32.shrn(U32.and(f0, 57344), 13n))), Hs.Tbl.mask(U32.and(f0, 63))),
        Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
      +ec3 = K.bool.case(U32.is_zero(U32.and(mk, 4)),
        {Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), []) == r3 : List<&2, U32>},
        hz => (
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 4)), True{}, hz) :
            {Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), [])) ==
              Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])) : List<&2, U32>}
          {==}),
        hnz => Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 4), z, []),
          Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), Hp.V.cells(f, m, Hp.Fd(4n, m, c)),
          dec.v_cells_agree(f, m, m2, Hp.Fd(4n, m, c), dec.agree_v_app_l(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], m, m2, hnz, har3))))
      +ec2 = K.bool.case(U32.is_zero(U32.and(mk, 2)),
        {Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), [])) == r2 : List<&2, U32>},
        hz => (
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, hz) :
            {Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), []),
              List.append(&2, U32, Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), []))) ==
              Bool.pick(List<&2, U32>, _, r3, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r3)) : List<&2, U32>}
          ec3),
        hnz => Equal.trans(List<&2, U32>,
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), [])),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), [])),
          r2,
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 2), z, Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), [])),
            Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            dec.v_cells_agree(f, m, m2, Hp.Fd(3n, m, c), dec.agree_v_app_l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r3, m, m2, hnz, har2))),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), z),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), []), r3, ec3)))
      +ec1 = K.bool.case(U32.is_zero(U32.and(mk, 1)),
        {Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), []))) == r1 : List<&2, U32>},
        hz => (
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), True{}, hz) :
            {Bool.pick(List<&2, U32>, _,
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), [])),
              List.append(&2, U32, Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
                Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), [])))) ==
              Bool.pick(List<&2, U32>, _, r2, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r2)) : List<&2, U32>}
          ec2),
        hnz => Equal.trans(List<&2, U32>,
          Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), []))),
          Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), []))),
          r1,
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 1), z,
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), []))),
            Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            dec.v_cells_agree(f, m, m2, Hp.Fd(2n, m, c), dec.agree_v_app_l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r2, m, m2, hnz, har1))),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), z),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), [])), r2, ec2)))
      %Equal.sym(U32, Hp.V.mask(m2, c), mk, emk) :
        {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)), Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} ==
          Con{c, r1} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2) :
        {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, _),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} ==
          Con{c, r1} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), e3) :
        {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, _), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} ==
          Con{c, r1} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), e4) :
        {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, _), [])))} ==
          Con{c, r1} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), []))),
        r1, ec1)

# ==============================================================================
# Section 2c: fd1_agree, Frame/Chain Ptrs, V.held Frame/Closure/RefCount, V.stat
# ==============================================================================

def dec.and_assoc(a: Bool, -b: Bool, -c: Bool) -> {Bool.and(Bool.and(a, b), c) == Bool.and(a, Bool.and(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}
def dec.and3_1(+a: Bool, +b: Bool, +c: Bool, +h: {Bool.and(Bool.and(a, b), c) == True{} : Bool}) -> {a == True{} : Bool}:
  K.bool.and_l(a, b, K.bool.and_l(Bool.and(a, b), c, h))

def dec.and3_2(+a: Bool, +b: Bool, +c: Bool, +h: {Bool.and(Bool.and(a, b), c) == True{} : Bool}) -> {b == True{} : Bool}:
  K.bool.and_r(a, b, K.bool.and_l(Bool.and(a, b), c, h))

def dec.and3_3(+a: Bool, +b: Bool, +c: Bool, +h: {Bool.and(Bool.and(a, b), c) == True{} : Bool}) -> {c == True{} : Bool}:
  K.bool.and_r(Bool.and(a, b), c, h)

def dec.and3_i(+a: Bool, +b: Bool, +c: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}, +hc: {c == True{} : Bool}) ->
  {Bool.and(Bool.and(a, b), c) == True{} : Bool}:
  K.bool.and_i(Bool.and(a, b), c, K.bool.and_i(a, b, ha, hb), hc)

def dec.and4_1(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +h: {Bool.and(Bool.and(Bool.and(a, b), c), d) == True{} : Bool}) -> {a == True{} : Bool}:
  dec.and3_1(a, b, c, K.bool.and_l(Bool.and(Bool.and(a, b), c), d, h))

def dec.and4_2(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +h: {Bool.and(Bool.and(Bool.and(a, b), c), d) == True{} : Bool}) -> {b == True{} : Bool}:
  dec.and3_2(a, b, c, K.bool.and_l(Bool.and(Bool.and(a, b), c), d, h))

def dec.and4_3(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +h: {Bool.and(Bool.and(Bool.and(a, b), c), d) == True{} : Bool}) -> {c == True{} : Bool}:
  dec.and3_3(a, b, c, K.bool.and_l(Bool.and(Bool.and(a, b), c), d, h))

def dec.and4_4(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +h: {Bool.and(Bool.and(Bool.and(a, b), c), d) == True{} : Bool}) -> {d == True{} : Bool}:
  K.bool.and_r(Bool.and(Bool.and(a, b), c), d, h)

def dec.and4_i(+a: Bool, +b: Bool, +c: Bool, +d: Bool,
  +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}, +hc: {c == True{} : Bool}, +hd: {d == True{} : Bool}) ->
  {Bool.and(Bool.and(Bool.and(a, b), c), d) == True{} : Bool}:
  K.bool.and_i(Bool.and(Bool.and(a, b), c), d, dec.and3_i(a, b, c, ha, hb, hc), hd)

def dec.and5_1(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e) == True{} : Bool}) -> {a == True{} : Bool}:
  dec.and4_1(a, b, c, d, K.bool.and_l(Bool.and(Bool.and(Bool.and(a, b), c), d), e, h))

def dec.and5_2(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e) == True{} : Bool}) -> {b == True{} : Bool}:
  dec.and4_2(a, b, c, d, K.bool.and_l(Bool.and(Bool.and(Bool.and(a, b), c), d), e, h))

def dec.and5_3(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e) == True{} : Bool}) -> {c == True{} : Bool}:
  dec.and4_3(a, b, c, d, K.bool.and_l(Bool.and(Bool.and(Bool.and(a, b), c), d), e, h))

def dec.and5_4(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e) == True{} : Bool}) -> {d == True{} : Bool}:
  dec.and4_4(a, b, c, d, K.bool.and_l(Bool.and(Bool.and(Bool.and(a, b), c), d), e, h))

def dec.and5_5(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e) == True{} : Bool}) -> {e == True{} : Bool}:
  K.bool.and_r(Bool.and(Bool.and(Bool.and(a, b), c), d), e, h)

def dec.and5_i(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool,
  +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}, +hc: {c == True{} : Bool}, +hd: {d == True{} : Bool}, +he: {e == True{} : Bool}) ->
  {Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e) == True{} : Bool}:
  K.bool.and_i(Bool.and(Bool.and(Bool.and(a, b), c), d), e, dec.and4_i(a, b, c, d, ha, hb, hc, hd), he)

def dec.and6_1(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f) == True{} : Bool}) -> {a == True{} : Bool}:
  dec.and5_1(a, b, c, d, e, K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f, h))

def dec.and6_2(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f) == True{} : Bool}) -> {b == True{} : Bool}:
  dec.and5_2(a, b, c, d, e, K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f, h))

def dec.and6_3(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f) == True{} : Bool}) -> {c == True{} : Bool}:
  dec.and5_3(a, b, c, d, e, K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f, h))

def dec.and6_4(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f) == True{} : Bool}) -> {d == True{} : Bool}:
  dec.and5_4(a, b, c, d, e, K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f, h))

def dec.and6_5(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f) == True{} : Bool}) -> {e == True{} : Bool}:
  dec.and5_5(a, b, c, d, e, K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f, h))

def dec.and6_6(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f) == True{} : Bool}) -> {f == True{} : Bool}:
  K.bool.and_r(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f, h)

def dec.and6_i(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool,
  +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}, +hc: {c == True{} : Bool},
  +hd: {d == True{} : Bool}, +he: {e == True{} : Bool}, +hf: {f == True{} : Bool}) ->
  {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f) == True{} : Bool}:
  K.bool.and_i(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f, dec.and5_i(a, b, c, d, e, ha, hb, hc, hd, he), hf)

def dec.and7_1(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g) == True{} : Bool}) -> {a == True{} : Bool}:
  dec.and6_1(a, b, c, d, e, f, K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g, h))

def dec.and7_2(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g) == True{} : Bool}) -> {b == True{} : Bool}:
  dec.and6_2(a, b, c, d, e, f, K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g, h))

def dec.and7_3(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g) == True{} : Bool}) -> {c == True{} : Bool}:
  dec.and6_3(a, b, c, d, e, f, K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g, h))

def dec.and7_4(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g) == True{} : Bool}) -> {d == True{} : Bool}:
  dec.and6_4(a, b, c, d, e, f, K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g, h))

def dec.and7_5(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g) == True{} : Bool}) -> {e == True{} : Bool}:
  dec.and6_5(a, b, c, d, e, f, K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g, h))

def dec.and7_6(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g) == True{} : Bool}) -> {f == True{} : Bool}:
  dec.and6_6(a, b, c, d, e, f, K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g, h))

def dec.and7_7(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g) == True{} : Bool}) -> {g == True{} : Bool}:
  K.bool.and_r(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g, h)

def dec.and7_i(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool,
  +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}, +hc: {c == True{} : Bool},
  +hd: {d == True{} : Bool}, +he: {e == True{} : Bool}, +hf: {f == True{} : Bool}, +hg: {g == True{} : Bool}) ->
  {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g) == True{} : Bool}:
  K.bool.and_i(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g, dec.and6_i(a, b, c, d, e, f, ha, hb, hc, hd, he, hf), hg)

def dec.and8_1(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool, +k: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g), k) == True{} : Bool}) -> {a == True{} : Bool}:
  dec.and7_1(a, b, c, d, e, f, g, K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g), k, h))

def dec.and8_2(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool, +k: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g), k) == True{} : Bool}) -> {b == True{} : Bool}:
  dec.and7_2(a, b, c, d, e, f, g, K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g), k, h))

def dec.and8_3(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool, +k: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g), k) == True{} : Bool}) -> {c == True{} : Bool}:
  dec.and7_3(a, b, c, d, e, f, g, K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g), k, h))

def dec.and8_4(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool, +k: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g), k) == True{} : Bool}) -> {d == True{} : Bool}:
  dec.and7_4(a, b, c, d, e, f, g, K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g), k, h))

def dec.and8_5(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool, +k: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g), k) == True{} : Bool}) -> {e == True{} : Bool}:
  dec.and7_5(a, b, c, d, e, f, g, K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g), k, h))

def dec.and8_6(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool, +k: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g), k) == True{} : Bool}) -> {f == True{} : Bool}:
  dec.and7_6(a, b, c, d, e, f, g, K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g), k, h))

def dec.and8_7(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool, +k: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g), k) == True{} : Bool}) -> {g == True{} : Bool}:
  dec.and7_7(a, b, c, d, e, f, g, K.bool.and_l(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g), k, h))

def dec.and8_8(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool, +k: Bool,
  +h: {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g), k) == True{} : Bool}) -> {k == True{} : Bool}:
  K.bool.and_r(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g), k, h)

def dec.and8_i(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool, +k: Bool,
  +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}, +hc: {c == True{} : Bool}, +hd: {d == True{} : Bool},
  +he: {e == True{} : Bool}, +hf: {f == True{} : Bool}, +hg: {g == True{} : Bool}, +hk: {k == True{} : Bool}) ->
  {Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g), k) == True{} : Bool}:
  K.bool.and_i(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(Bool.and(a, b), c), d), e), f), g), k, dec.and7_i(a, b, c, d, e, f, g, ha, hb, hc, hd, he, hf, hg), hk)


def dec.or_fr_t(a: Bool, -b: Bool, +ha: {a == False{} : Bool}, +h: {Bool.or(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      K.bool.tf({b == True{} : Bool}, ha)
    case False{}:
      h

def dec.or_fl_t(a: Bool, -b: Bool, +hb: {b == False{} : Bool}, +h: {Bool.or(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.bool.tf({False{} == True{} : Bool}, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, h), hb))

def dec.fd1_agree(cs: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+c, +rest}:
      U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)) && dec.fd1_agree(rest, m, m2)

def dec.fd1_agree_refl(cs: List<&2, U32>, +m: Cr.Cir.Cells) ->
  {dec.fd1_agree(cs, m, m) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)), dec.fd1_agree(rest, m, m),
        dec.u32_eq_refl(Hp.Fd(1n, m, c)), dec.fd1_agree_refl(rest, m))

def dec.fd1_agree_trans(cs: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h12: {dec.fd1_agree(cs, m1, m2) == True{} : Bool}, +h23: {dec.fd1_agree(cs, m2, m3) == True{} : Bool}) ->
  {dec.fd1_agree(cs, m1, m3) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +e12 = dec.u32_eq_ok(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c),
        K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), dec.fd1_agree(rest, m1, m2), h12))
      +e23 = dec.u32_eq_ok(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c),
        K.bool.and_l(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)), dec.fd1_agree(rest, m2, m3), h23))
      +e13 = Equal.trans(U32, Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c), e23, e12)
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)), dec.fd1_agree(rest, m1, m3),
        Equal.trans(Bool, U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)), U32.is_eq(Hp.Fd(1n, m1, c), Hp.Fd(1n, m1, c)), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(1n, m1, c)), Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c), e13),
          dec.u32_eq_refl(Hp.Fd(1n, m1, c))),
        dec.fd1_agree_trans(rest, m1, m2, m3,
          K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), dec.fd1_agree(rest, m1, m2), h12),
          K.bool.and_r(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)), dec.fd1_agree(rest, m2, m3), h23)))

def dec.fd1_agree_app(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells) ->
  {dec.fd1_agree(List.append(&2, U32, xs, ys), m, m2) == Bool.and(dec.fd1_agree(xs, m, m2), dec.fd1_agree(ys, m, m2)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      Equal.trans(Bool,
        Bool.and(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)), dec.fd1_agree(List.append(&2, U32, rest, ys), m, m2)),
        Bool.and(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)), Bool.and(dec.fd1_agree(rest, m, m2), dec.fd1_agree(ys, m, m2))),
        Bool.and(Bool.and(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)), dec.fd1_agree(rest, m, m2)), dec.fd1_agree(ys, m, m2)),
        Equal.cong(Bool, Bool, z => Bool.and(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)), z),
          dec.fd1_agree(List.append(&2, U32, rest, ys), m, m2),
          Bool.and(dec.fd1_agree(rest, m, m2), dec.fd1_agree(ys, m, m2)), dec.fd1_agree_app(rest, ys, m, m2)),
        Equal.sym(Bool,
          Bool.and(Bool.and(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)), dec.fd1_agree(rest, m, m2)), dec.fd1_agree(ys, m, m2)),
          Bool.and(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)), Bool.and(dec.fd1_agree(rest, m, m2), dec.fd1_agree(ys, m, m2))),
          dec.and_assoc(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)), dec.fd1_agree(rest, m, m2), dec.fd1_agree(ys, m, m2))))

def dec.fd1_agree_store_out(cs: List<&2, U32>, +m: Cr.Cir.Cells, +o: U32, +k: Nat, +v: U32,
  +hnm: {K.Mem(cs, o) == False{} : Bool}) ->
  {dec.fd1_agree(cs, m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
      +hne = dec.or_fl(U32.is_eq(c, o), K.Mem(rest, o), hnm)
      +hneo = dec.u32_ne_sym(c, o, hne)
      +e1 = dec.fd_store_ne(m, o, k, v, 1n, c, hneo)
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)), dec.fd1_agree(rest, m, m2),
        Equal.trans(Bool, U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)), U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(1n, m, c)), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), e1),
          dec.u32_eq_refl(Hp.Fd(1n, m, c))),
        dec.fd1_agree_store_out(rest, m, o, k, v, dec.or_fr(U32.is_eq(c, o), K.Mem(rest, o), hnm)))

def dec.fd1_agree_store0(cs: List<&2, U32>, +m: Cr.Cir.Cells, +o: U32, +v: U32) ->
  {dec.fd1_agree(cs, m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, o), v))) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, o), v))
      +e1 = K.bool.case(U32.is_eq(o, c), {Hp.Fd(1n, m2, c) == Hp.Fd(1n, m, c) : U32},
        heq => (
          +ec = dec.u32_eq_ok(o, c, heq)
          %ec : {Hp.Fd(1n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, o), v)), _) == Hp.Fd(1n, m, _) : U32}
          dec.fd_store_same(m, o, 0n, v, 1n, {==}, {==})),
        hne => dec.fd_store_ne(m, o, 0n, v, 1n, c, hne))
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)), dec.fd1_agree(rest, m, m2),
        Equal.trans(Bool, U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c)), U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(1n, m, c)), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), e1),
          dec.u32_eq_refl(Hp.Fd(1n, m, c))),
        dec.fd1_agree_store0(rest, m, o, v))

def dec.all_nobuild(cs: List<&2, U32>, +m: Cr.Cir.Cells) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+c, +rest}:
      Bool.not(Hp.Fl(m, c, Mc.F.build())) && dec.all_nobuild(rest, m)

def dec.all_nobuild_app(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells) ->
  {dec.all_nobuild(List.append(&2, U32, xs, ys), m) == Bool.and(dec.all_nobuild(xs, m), dec.all_nobuild(ys, m)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      Equal.trans(Bool,
        Bool.and(Bool.not(Hp.Fl(m, c, Mc.F.build())), dec.all_nobuild(List.append(&2, U32, rest, ys), m)),
        Bool.and(Bool.not(Hp.Fl(m, c, Mc.F.build())), Bool.and(dec.all_nobuild(rest, m), dec.all_nobuild(ys, m))),
        Bool.and(Bool.and(Bool.not(Hp.Fl(m, c, Mc.F.build())), dec.all_nobuild(rest, m)), dec.all_nobuild(ys, m)),
        Equal.cong(Bool, Bool, z => Bool.and(Bool.not(Hp.Fl(m, c, Mc.F.build())), z),
          dec.all_nobuild(List.append(&2, U32, rest, ys), m),
          Bool.and(dec.all_nobuild(rest, m), dec.all_nobuild(ys, m)), dec.all_nobuild_app(rest, ys, m)),
        Equal.sym(Bool,
          Bool.and(Bool.and(Bool.not(Hp.Fl(m, c, Mc.F.build())), dec.all_nobuild(rest, m)), dec.all_nobuild(ys, m)),
          Bool.and(Bool.not(Hp.Fl(m, c, Mc.F.build())), Bool.and(dec.all_nobuild(rest, m), dec.all_nobuild(ys, m))),
          dec.and_assoc(Bool.not(Hp.Fl(m, c, Mc.F.build())), dec.all_nobuild(rest, m), dec.all_nobuild(ys, m))))

def dec.cov_go_nobuild(cs: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>, +u: U32,
  +hcg: {Hp.Cov.go(cs, m, hs) == True{} : Bool}, +hm: {K.Mem(cs, u) == True{} : Bool}) ->
  {Hp.Fl(m, u, Mc.F.build()) == False{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.tf({Hp.Fl(m, u, Mc.F.build()) == False{} : Bool}, Equal.sym(Bool, False{}, True{}, hm))
    case Con{+c, +rest}:
      +hc1 = dec.and4_1(Bool.not(Hp.Fl(m, c, Mc.F.build())), Bool.or(Hp.Fl(m, c, Mc.F.static()), K.Mem(hs, c)),
        Hp.V.st.ok(m, c), Hp.Cov.go(rest, m, hs), hcg)
      +hrest = dec.and4_4(Bool.not(Hp.Fl(m, c, Mc.F.build())), Bool.or(Hp.Fl(m, c, Mc.F.static()), K.Mem(hs, c)),
        Hp.V.st.ok(m, c), Hp.Cov.go(rest, m, hs), hcg)
      K.bool.case(U32.is_eq(c, u), {Hp.Fl(m, u, Mc.F.build()) == False{} : Bool},
        heq => (
          +eu = dec.u32_eq_ok(c, u, heq)
          %eu : {Hp.Fl(m, _, Mc.F.build()) == False{} : Bool}
          K.bool.not_t(Hp.Fl(m, c, Mc.F.build()), hc1)),
        hne => dec.cov_go_nobuild(rest, m, hs, u, hrest, dec.or_fr_t(U32.is_eq(c, u), K.Mem(rest, u), hne, hm)))

def dec.cov_go_st_ok(cs: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>, +u: U32,
  +hcg: {Hp.Cov.go(cs, m, hs) == True{} : Bool}, +hm: {K.Mem(cs, u) == True{} : Bool}) ->
  {Hp.V.st.ok(m, u) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.tf({Hp.V.st.ok(m, u) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, hm))
    case Con{+c, +rest}:
      +hc3 = dec.and4_3(Bool.not(Hp.Fl(m, c, Mc.F.build())), Bool.or(Hp.Fl(m, c, Mc.F.static()), K.Mem(hs, c)),
        Hp.V.st.ok(m, c), Hp.Cov.go(rest, m, hs), hcg)
      +hrest = dec.and4_4(Bool.not(Hp.Fl(m, c, Mc.F.build())), Bool.or(Hp.Fl(m, c, Mc.F.static()), K.Mem(hs, c)),
        Hp.V.st.ok(m, c), Hp.Cov.go(rest, m, hs), hcg)
      K.bool.case(U32.is_eq(c, u), {Hp.V.st.ok(m, u) == True{} : Bool},
        heq => (
          +eu = dec.u32_eq_ok(c, u, heq)
          %eu : {Hp.V.st.ok(m, _) == True{} : Bool}
          hc3),
        hne => dec.cov_go_st_ok(rest, m, hs, u, hrest,
          dec.or_fr_t(U32.is_eq(c, u), K.Mem(rest, u), hne, hm)))

def dec.cov_go_held(cs: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>, +u: U32,
  +hcg: {Hp.Cov.go(cs, m, hs) == True{} : Bool}, +hm: {K.Mem(cs, u) == True{} : Bool}) ->
  {Bool.or(Hp.Fl(m, u, Mc.F.static()), K.Mem(hs, u)) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.tf({Bool.or(Hp.Fl(m, u, Mc.F.static()), K.Mem(hs, u)) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, hm))
    case Con{+c, +rest}:
      +hc2 = dec.and4_2(Bool.not(Hp.Fl(m, c, Mc.F.build())), Bool.or(Hp.Fl(m, c, Mc.F.static()), K.Mem(hs, c)),
        Hp.V.st.ok(m, c), Hp.Cov.go(rest, m, hs), hcg)
      +hrest = dec.and4_4(Bool.not(Hp.Fl(m, c, Mc.F.build())), Bool.or(Hp.Fl(m, c, Mc.F.static()), K.Mem(hs, c)),
        Hp.V.st.ok(m, c), Hp.Cov.go(rest, m, hs), hcg)
      K.bool.case(U32.is_eq(c, u), {Bool.or(Hp.Fl(m, u, Mc.F.static()), K.Mem(hs, u)) == True{} : Bool},
        heq => (
          +eu = dec.u32_eq_ok(c, u, heq)
          %eu : {Bool.or(Hp.Fl(m, _, Mc.F.static()), K.Mem(hs, _)) == True{} : Bool}
          hc2),
        hne => dec.cov_go_held(rest, m, hs, u, hrest,
          dec.or_fr_t(U32.is_eq(c, u), K.Mem(rest, u), hne, hm)))

def dec.v_in_own_mem(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hfx: {Hp.Fix(x, st) == True{} : Bool}, +hown: {Hp.V.own(x, st, c) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool}) -> {K.Mem(L, c) == True{} : Bool}:
  K.bool.case(K.Mem(L, c), {K.Mem(L, c) == True{} : Bool},
    hm => hm,
    hnm => (
      +himg = dec.or_fr_t(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), hnm, hin)
      +hle = dec.and3_2(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), himg)
      +hgt = dec.fix_own_gt_im(x, st, c, hfx, hown)
      Empty.absurd({K.Mem(L, c) == True{} : Bool},
        N.not_succ_le(U32.to_nat(Hp.Cx.im(x)),
          N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(c), U32.to_nat(Hp.Cx.im(x)),
            dec.u32_lt_nat(Hp.Cx.im(x), c, hgt), dec.u32_le_nat(c, Hp.Cx.im(x), hle))))))

def dec.v_all_in_mem(ps: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +p: U32,
  +ha: {Hp.V.all.in(ps, x, st, L) == True{} : Bool}, +hm: {K.Mem(ps, p) == True{} : Bool}) ->
  {Hp.V.in(x, st, L, p) == True{} : Bool}:
  match ps:
    case Nil{}:
      K.bool.tf({Hp.V.in(x, st, L, p) == True{} : Bool}, Equal.sym(Bool, False{}, True{}, hm))
    case Con{+c, +rest}:
      K.bool.case(U32.is_eq(c, p), {Hp.V.in(x, st, L, p) == True{} : Bool},
        heq => (
          +ep = dec.u32_eq_ok(c, p, heq)
          %ep : {Hp.V.in(x, st, L, _) == True{} : Bool}
          K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), ha)),
        hne => dec.v_all_in_mem(rest, x, st, L, p,
          K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), ha),
          dec.or_fr_t(U32.is_eq(c, p), K.Mem(rest, p), hne, hm)))

def dec.v_all_in_app(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>) ->
  {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == Bool.and(Hp.V.all.in(xs, x, st, L), Hp.V.all.in(ys, x, st, L)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      Equal.trans(Bool,
        Bool.and(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L)),
        Bool.and(Hp.V.in(x, st, L, c), Bool.and(Hp.V.all.in(rest, x, st, L), Hp.V.all.in(ys, x, st, L))),
        Bool.and(Bool.and(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L)), Hp.V.all.in(ys, x, st, L)),
        Equal.cong(Bool, Bool, z => Bool.and(Hp.V.in(x, st, L, c), z),
          Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L),
          Bool.and(Hp.V.all.in(rest, x, st, L), Hp.V.all.in(ys, x, st, L)), dec.v_all_in_app(rest, ys, x, st, L)),
        Equal.sym(Bool,
          Bool.and(Bool.and(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L)), Hp.V.all.in(ys, x, st, L)),
          Bool.and(Hp.V.in(x, st, L, c), Bool.and(Hp.V.all.in(rest, x, st, L), Hp.V.all.in(ys, x, st, L))),
          dec.and_assoc(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), Hp.V.all.in(ys, x, st, L))))

def dec.v_all_in_agree(ps: List<&2, U32>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>,
  +ha: {Hp.Agree(ps, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hin: {Hp.V.all.in(ps, x, st1, L) == True{} : Bool}) -> {Hp.V.all.in(ps, x, st2, L) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +hs = K.bool.and_l(Hp.V.same(Lg.St.cells(st1), Lg.St.cells(st2), p), Hp.Agree(rest, Lg.St.cells(st1), Lg.St.cells(st2)), ha)
      +e0 = dec.v_same_fd0(Lg.St.cells(st1), Lg.St.cells(st2), p, hs)
      +hp1 = K.bool.and_l(Hp.V.in(x, st1, L, p), Hp.V.all.in(rest, x, st1, L), hin)
      +hp2 = Equal.trans(Bool, Hp.V.in(x, st2, L, p), Hp.V.in(x, st1, L, p), True{},
        Equal.cong(U32, Bool, f0 => Bool.or(K.Mem(L, p), Bool.and(Bool.and(Bool.not(U32.is_zero(p)), U32.is_le(p, Hp.Cx.im(x))), U32.is_ne(U32.and(f0, Mc.F.static()), 0))),
          Hp.Fd(0n, Lg.St.cells(st2), p), Hp.Fd(0n, Lg.St.cells(st1), p), e0), hp1)
      K.bool.and_i(Hp.V.in(x, st2, L, p), Hp.V.all.in(rest, x, st2, L), hp2,
        dec.v_all_in_agree(rest, x, st1, st2, L,
          K.bool.and_r(Hp.V.same(Lg.St.cells(st1), Lg.St.cells(st2), p), Hp.Agree(rest, Lg.St.cells(st1), Lg.St.cells(st2)), ha),
          K.bool.and_r(Hp.V.in(x, st1, L, p), Hp.V.all.in(rest, x, st1, L), hin)))

def dec.v_all_in_rm(ps: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +o: U32,
  +hnm: {K.Mem(ps, o) == False{} : Bool}, +hin: {Hp.V.all.in(ps, x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(ps, x, st, dec.rm(L, o)) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +hne = dec.or_fl(U32.is_eq(p, o), K.Mem(rest, o), hnm)
      +hneo = dec.u32_ne_sym(p, o, hne)
      +hp1 = K.bool.and_l(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), hin)
      +hp2 = Equal.trans(Bool, Hp.V.in(x, st, dec.rm(L, o), p), Hp.V.in(x, st, L, p), True{},
        Equal.cong(Bool, Bool, z => Bool.or(z, Hp.V.img(x, Lg.St.cells(st), p)),
          K.Mem(dec.rm(L, o), p), K.Mem(L, p), dec.rm_mem_ne(L, o, p, hneo)), hp1)
      K.bool.and_i(Hp.V.in(x, st, dec.rm(L, o), p), Hp.V.all.in(rest, x, st, dec.rm(L, o)), hp2,
        dec.v_all_in_rm(rest, x, st, L, o, dec.or_fr(U32.is_eq(p, o), K.Mem(rest, o), hnm),
          K.bool.and_r(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), hin)))

def dec.v_all_in_sub(ps: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L1: List<&2, U32>, +L2: List<&2, U32>,
  +hsub: {R.Live.sub(L1, L2) == True{} : Bool}, +hin: {Hp.V.all.in(ps, x, st, L1) == True{} : Bool}) ->
  {Hp.V.all.in(ps, x, st, L2) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +hp1 = K.bool.and_l(Hp.V.in(x, st, L1, p), Hp.V.all.in(rest, x, st, L1), hin)
      +hp2 = K.bool.case(K.Mem(L1, p), {Hp.V.in(x, st, L2, p) == True{} : Bool},
        hm1 => K.bool.or_l(K.Mem(L2, p), Hp.V.img(x, Lg.St.cells(st), p), dec.live_sub_mem(L1, L2, p, hsub, hm1)),
        hnm1 => K.bool.or_r(K.Mem(L2, p), Hp.V.img(x, Lg.St.cells(st), p), dec.or_fr_t(K.Mem(L1, p), Hp.V.img(x, Lg.St.cells(st), p), hnm1, hp1)))
      K.bool.and_i(Hp.V.in(x, st, L2, p), Hp.V.all.in(rest, x, st, L2), hp2,
        dec.v_all_in_sub(rest, x, st, L1, L2, hsub, K.bool.and_r(Hp.V.in(x, st, L1, p), Hp.V.all.in(rest, x, st, L1), hin)))

def dec.fk_ptrs_val(k: A.FK, +m: Cr.Cir.Cells, +c: U32) -> List<&2, U32>:
  match k:
    case A.FK.rwt{}:
      [Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)]
    case _:
      [Hp.Fd(2n, m, c)]

def dec.fk_tbl_ptrs(k: A.FK, +m: Cr.Cir.Cells, +c: U32) ->
  {Hp.V.opt(U32.and(Hs.Tbl.mask(A.FK.tag(k)), 1), Hp.Fd(2n, m, c),
    Hp.V.opt(U32.and(Hs.Tbl.mask(A.FK.tag(k)), 2), Hp.Fd(3n, m, c),
      Hp.V.opt(U32.and(Hs.Tbl.mask(A.FK.tag(k)), 4), Hp.Fd(4n, m, c), []))) == dec.fk_ptrs_val(k, m, c) : List<&2, U32>}:
  match k:
    case A.FK.arg{}:
      {==}
    case A.FK.val{}:
      {==}
    case A.FK.fun{}:
      {==}
    case A.FK.let{}:
      {==}
    case A.FK.tupb{}:
      {==}
    case A.FK.tupa{}:
      {==}
    case A.FK.rwt{}:
      {==}
    case A.FK.minb{}:
      {==}
    case A.FK.mina{}:
      {==}

def dec.fk_mask_rwt(+k: A.FK, +m: Cr.Cir.Cells, +c: U32, +htg: {Hp.Tg(m, c) == A.FK.tag(k) : U32},
  +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}) ->
  {Hp.Ptrs(m, c) == dec.fk_ptrs_val(k, m, c) : List<&2, U32>}:
  +emk = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), Hs.Tbl.mask(A.FK.tag(k)),
    dec.v_mask_nobuild(m, c, hnb), Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), A.FK.tag(k), htg))
  %Equal.sym(U32, Hp.V.mask(m, c), Hs.Tbl.mask(A.FK.tag(k)), emk) :
    {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(_, 4), Hp.Fd(4n, m, c), []))) ==
      dec.fk_ptrs_val(k, m, c) : List<&2, U32>}
  dec.fk_tbl_ptrs(k, m, c)

def dec.arg_ptrs(+m: Cr.Cir.Cells, +c: U32, +htg: {Hp.Tg(m, c) == Mc.K.arg() : U32},
  +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}) ->
  {Hp.Ptrs(m, c) == [Hp.Fd(2n, m, c)] : List<&2, U32>}:
  +emk = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), Hs.Tbl.mask(Mc.K.arg()),
    dec.v_mask_nobuild(m, c, hnb), Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), Mc.K.arg(), htg))
  %Equal.sym(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Mc.K.arg()), emk) :
    {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(_, 4), Hp.Fd(4n, m, c), []))) ==
      [Hp.Fd(2n, m, c)] : List<&2, U32>}
  {==}

def dec.frs_nodes_tag(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +o: U32,
  +hf: {Hp.Frs.go(fs, x, st, c) == True{} : Bool},
  +hm: {K.Mem(Hp.Frs.nodes(fs, Lg.St.cells(st), c), o) == True{} : Bool},
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19) == True{} : Bool}) -> Empty:
  match fs:
    case Nil{}:
      K.bool.tf(Empty, Equal.sym(Bool, False{}, True{}, hm))
    case Con{A.AF{+kind, +q, +k, +a, +b}, +rest}:
      +m = Lg.St.cells(st)
      +hfr = dec.and4_3(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Hp.V.frame(x, st, c, A.AF{kind, q, k, a, b}), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hf)
      +hrest = dec.and4_4(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Hp.V.frame(x, st, c, A.AF{kind, q, k, a, b}), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hf)
      K.bool.case(U32.is_eq(c, o), Empty,
        heq => (
          +eo = dec.u32_eq_ok(c, o, heq)
          +htgc = dec.and6_2(Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)),
            U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
            Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b), hfr)
          +htgo = Equal.trans(Bool, U32.is_eq(Hp.Tg(m, o), A.FK.tag(kind)), U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)), True{},
            Equal.cong(U32, Bool, z => U32.is_eq(Hp.Tg(m, z), A.FK.tag(kind)), o, c, Equal.sym(U32, c, o, eo)), htgc)
          dec.fk_tag_ne_lt19(Empty, kind, Hp.Tg(m, o), hlt, htgo)),
        hne => dec.frs_nodes_tag(rest, x, st, Hp.Fd(1n, m, c), o, hrest,
          dec.or_fr_t(U32.is_eq(c, o), K.Mem(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), o), hne, hm), hlt))

def dec.frs_nodes_not_lt19(+fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +o: U32,
  +hf: {Hp.Frs.go(fs, x, st, c) == True{} : Bool}, +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19) == True{} : Bool}) ->
  {K.Mem(Hp.Frs.nodes(fs, Lg.St.cells(st), c), o) == False{} : Bool}:
  K.bool.case(K.Mem(Hp.Frs.nodes(fs, Lg.St.cells(st), c), o), {K.Mem(Hp.Frs.nodes(fs, Lg.St.cells(st), c), o) == False{} : Bool},
    hm => Empty.absurd({K.Mem(Hp.Frs.nodes(fs, Lg.St.cells(st), c), o) == False{} : Bool}, dec.frs_nodes_tag(fs, x, st, c, o, hf, hm, hlt)),
    hnm => hnm)

def dec.chs_nodes_go_tag(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +o: U32,
  +hc: {Hp.Chs.go(as, x, st, c) == True{} : Bool},
  +hm: {K.Mem(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), o) == True{} : Bool},
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19) == True{} : Bool}) -> Empty:
  match as:
    case Nil{}:
      K.bool.tf(Empty, Equal.sym(Bool, False{}, True{}, hm))
    case Con{+ag, +rest}:
      +m = Lg.St.cells(st)
      +htgc = dec.and8_4(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hc)
      +hrest = dec.and8_8(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hc)
      K.bool.case(U32.is_eq(c, o), Empty,
        heq => (
          +eo = dec.u32_eq_ok(c, o, heq)
          +htgo = Equal.trans(Bool, U32.is_eq(Hp.Tg(m, o), Mc.K.arg()), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), True{},
            Equal.cong(U32, Bool, z => U32.is_eq(Hp.Tg(m, z), Mc.K.arg()), o, c, Equal.sym(U32, c, o, eo)), htgc)
          dec.arg_ne_lt19(Empty, Hp.Tg(m, o), hlt, htgo)),
        hne => dec.chs_nodes_go_tag(rest, x, st, Hp.Fd(1n, m, c), o, hrest,
          dec.or_fr_t(U32.is_eq(c, o), K.Mem(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), o), hne, hm), hlt))

def dec.chs_nodes_tag(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +o: U32,
  +hc: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hm: {K.Mem(Hp.Chs.nodes(chs, Lg.St.cells(st)), o) == True{} : Bool},
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19) == True{} : Bool}) -> Empty:
  match chs:
    case Nil{}:
      K.bool.tf(Empty, Equal.sym(Bool, False{}, True{}, hm))
    case Con{Hp.Ch{+c, +as}, +rest}:
      +m = Lg.St.cells(st)
      +hm2 = Equal.trans(Bool, Bool.or(K.Mem(Hp.Chs.nodes.go(as, m, c), o), K.Mem(Hp.Chs.nodes(rest, m), o)),
        K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m)), o), True{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m)), o),
          Bool.or(K.Mem(Hp.Chs.nodes.go(as, m, c), o), K.Mem(Hp.Chs.nodes(rest, m), o)),
          dec.mem_app(Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m), o)), hm)
      K.bool.case(K.Mem(Hp.Chs.nodes.go(as, m, c), o), Empty,
        hl => dec.chs_nodes_go_tag(as, x, st, c, o, K.bool.and_l(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hc), hl, hlt),
        hnl => dec.chs_nodes_tag(rest, x, st, o, K.bool.and_r(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hc),
          dec.or_fr_t(K.Mem(Hp.Chs.nodes.go(as, m, c), o), K.Mem(Hp.Chs.nodes(rest, m), o), hnl, hm2), hlt))

def dec.chs_nodes_not_lt19(+chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +o: U32,
  +hc: {Hp.Chs.all(chs, x, st) == True{} : Bool}, +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19) == True{} : Bool}) ->
  {K.Mem(Hp.Chs.nodes(chs, Lg.St.cells(st)), o) == False{} : Bool}:
  K.bool.case(K.Mem(Hp.Chs.nodes(chs, Lg.St.cells(st)), o), {K.Mem(Hp.Chs.nodes(chs, Lg.St.cells(st)), o) == False{} : Bool},
    hm => Empty.absurd({K.Mem(Hp.Chs.nodes(chs, Lg.St.cells(st)), o) == False{} : Bool}, dec.chs_nodes_tag(chs, x, st, o, hc, hm, hlt)),
    hnm => hnm)

def dec.frs_nodes_nobuild(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs: List<&2, U32>, +c: U32,
  +hfx: {Hp.Fix(x, st) == True{} : Bool}, +hfg: {Hp.Frs.go(fs, x, st, c) == True{} : Bool},
  +hai: {Hp.V.all.in(Hp.Frs.cells(fs, st, c), x, st, L) == True{} : Bool},
  +hcg: {Hp.Cov.go(L, Lg.St.cells(st), hs) == True{} : Bool}) ->
  {dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st), c), Lg.St.cells(st)) == True{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+fr, +rest}:
      +m = Lg.St.cells(st)
      +hown = dec.and4_1(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Hp.V.frame(x, st, c, fr), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfg)
      +hfg_r = dec.and4_4(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Hp.V.frame(x, st, c, fr), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfg)
      +hinc = K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), x, st, L), hai)
      +hair1 = K.bool.and_r(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), x, st, L), hai)
      +hair2 = Equal.trans(Bool,
        Bool.and(Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L), Hp.V.all.in(Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), x, st, L)),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), x, st, L), True{},
        Equal.sym(Bool,
          Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))), x, st, L),
          Bool.and(Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L), Hp.V.all.in(Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), x, st, L)),
          dec.v_all_in_app(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), x, st, L)), hair1)
      +hmc = dec.v_in_own_mem(x, st, L, c, hfx, hown, hinc)
      +hnb = dec.cov_go_nobuild(L, m, hs, c, hcg, hmc)
      K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())), dec.all_nobuild(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), m),
        Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m, c, Mc.F.build()), False{}, hnb),
        dec.frs_nodes_nobuild(rest, x, st, L, hs, Hp.Fd(1n, m, c), hfx, hfg_r,
          K.bool.and_r(Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L), Hp.V.all.in(Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c)), x, st, L), hair2), hcg))

def dec.chs_nodes_go_nobuild(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs: List<&2, U32>, +c: U32,
  +hfx: {Hp.Fix(x, st) == True{} : Bool}, +hcg0: {Hp.Chs.go(as, x, st, c) == True{} : Bool},
  +hai: {Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L) == True{} : Bool},
  +hcg: {Hp.Cov.go(L, Lg.St.cells(st), hs) == True{} : Bool}) ->
  {dec.all_nobuild(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), Lg.St.cells(st)) == True{} : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      +m = Lg.St.cells(st)
      +hown = dec.and8_1(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hcg0)
      +hrest = dec.and8_8(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hcg0)
      +hinc = K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hai)
      +hair1 = K.bool.and_r(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hai)
      +hair2 = Equal.trans(Bool,
        Bool.and(Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L), Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L)),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), True{},
        Equal.sym(Bool,
          Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L),
          Bool.and(Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L), Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L)),
          dec.v_all_in_app(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L)), hair1)
      +hmc = dec.v_in_own_mem(x, st, L, c, hfx, hown, hinc)
      +hnb = dec.cov_go_nobuild(L, m, hs, c, hcg, hmc)
      K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())), dec.all_nobuild(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), m),
        Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m, c, Mc.F.build()), False{}, hnb),
        dec.chs_nodes_go_nobuild(rest, x, st, L, hs, Hp.Fd(1n, m, c), hfx, hrest,
          K.bool.and_r(Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L), Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L), hair2), hcg))

def dec.chs_nodes_nobuild(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs: List<&2, U32>,
  +hfx: {Hp.Fix(x, st) == True{} : Bool}, +hca: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hai: {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool},
  +hcg: {Hp.Cov.go(L, Lg.St.cells(st), hs) == True{} : Bool}) ->
  {dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st)), Lg.St.cells(st)) == True{} : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +m = Lg.St.cells(st)
      +hai2 = Equal.trans(Bool,
        Bool.and(Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L), Hp.V.all.in(Hp.Chs.cells(rest, st), x, st, L)),
        Hp.V.all.in(List.append(&2, U32, Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st)), x, st, L), True{},
        Equal.sym(Bool,
          Hp.V.all.in(List.append(&2, U32, Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st)), x, st, L),
          Bool.and(Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L), Hp.V.all.in(Hp.Chs.cells(rest, st), x, st, L)),
          dec.v_all_in_app(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), x, st, L)), hai)
      Equal.trans(Bool,
        dec.all_nobuild(List.append(&2, U32, Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m)), m),
        Bool.and(dec.all_nobuild(Hp.Chs.nodes.go(as, m, c), m), dec.all_nobuild(Hp.Chs.nodes(rest, m), m)), True{},
        dec.all_nobuild_app(Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m), m),
        K.bool.and_i(dec.all_nobuild(Hp.Chs.nodes.go(as, m, c), m), dec.all_nobuild(Hp.Chs.nodes(rest, m), m),
          dec.chs_nodes_go_nobuild(as, x, st, L, hs, c, hfx,
            K.bool.and_l(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hca),
            K.bool.and_l(Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L), Hp.V.all.in(Hp.Chs.cells(rest, st), x, st, L), hai2), hcg),
          dec.chs_nodes_nobuild(rest, x, st, L, hs, hfx,
            K.bool.and_r(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hca),
            K.bool.and_r(Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L), Hp.V.all.in(Hp.Chs.cells(rest, st), x, st, L), hai2), hcg)))

def dec.v_held_at_frame(+x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  +enx: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +ha: {Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hh: {Hp.V.held.at(x, st1, c, d, t) == True{} : Bool}) -> {Hp.V.held.at(x, st2, c, d, t) == True{} : Bool}:
  +g = U32.to_nat(Lg.St.next(st1))
  +m1 = Lg.St.cells(st1)
  +m2 = Lg.St.cells(st2)
  +his = K.bool.and_l(Hp.V.is(Hp.V.at(x, st1, c, d), t), Hp.V.rc(g, m1, c, d), hh)
  +hrc = K.bool.and_r(Hp.V.is(Hp.V.at(x, st1, c, d), t), Hp.V.rc(g, m1, c, d), hh)
  +etm = Hp.view.frame(g, x, m1, m2, c, d, ha)
  +erc = Hp.view.rc_frame(g, m1, m2, c, d, ha)
  +eg = Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(st2), Lg.St.next(st1), enx)
  %Equal.sym(Nat, U32.to_nat(Lg.St.next(st2)), g, eg) :
    {Bool.and(Hp.V.is(Hp.V.tm(_, x, m2, c, d), t), Hp.V.rc(_, m2, c, d)) == True{} : Bool}
  K.bool.and_i(Hp.V.is(Hp.V.tm(g, x, m2, c, d), t), Hp.V.rc(g, m2, c, d),
    Equal.trans(Bool, Hp.V.is(Hp.V.tm(g, x, m2, c, d), t), Hp.V.is(Hp.V.tm(g, x, m1, c, d), t), True{},
      Equal.cong(Maybe<&2, Bk.Term>, Bool, z => Hp.V.is(z, t), Hp.V.tm(g, x, m2, c, d), Hp.V.tm(g, x, m1, c, d), etm), his),
    Equal.trans(Bool, Hp.V.rc(g, m2, c, d), Hp.V.rc(g, m1, c, d), True{}, erc, hrc))

def dec.v_cells_ptrs_agree(ps: List<&2, U32>, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +enx: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +ha: {Hp.Agree(Hp.V.cells.ptrs(ps, st1), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool}) ->
  {Hp.V.cells.ptrs(ps, st2) == Hp.V.cells.ptrs(ps, st1) : List<&2, U32>}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +g = U32.to_nat(Lg.St.next(st1))
      +m1 = Lg.St.cells(st1)
      +m2 = Lg.St.cells(st2)
      +ha2 = Equal.trans(Bool,
        Bool.and(Hp.Agree(Hp.V.cells(g, m1, p), m1, m2), Hp.Agree(Hp.V.cells.ptrs(rest, st1), m1, m2)),
        Hp.Agree(List.append(&2, U32, Hp.V.cells(g, m1, p), Hp.V.cells.ptrs(rest, st1)), m1, m2), True{},
        Equal.sym(Bool,
          Hp.Agree(List.append(&2, U32, Hp.V.cells(g, m1, p), Hp.V.cells.ptrs(rest, st1)), m1, m2),
          Bool.and(Hp.Agree(Hp.V.cells(g, m1, p), m1, m2), Hp.Agree(Hp.V.cells.ptrs(rest, st1), m1, m2)),
          dec.agree_app(Hp.V.cells(g, m1, p), Hp.V.cells.ptrs(rest, st1), m1, m2)), ha)
      +ec = dec.v_cells_agree(g, m1, m2, p,
        K.bool.and_l(Hp.Agree(Hp.V.cells(g, m1, p), m1, m2), Hp.Agree(Hp.V.cells.ptrs(rest, st1), m1, m2), ha2))
      +er = dec.v_cells_ptrs_agree(rest, st1, st2, enx,
        K.bool.and_r(Hp.Agree(Hp.V.cells(g, m1, p), m1, m2), Hp.Agree(Hp.V.cells.ptrs(rest, st1), m1, m2), ha2))
      +eg = Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(st2), Lg.St.next(st1), enx)
      %Equal.sym(Nat, U32.to_nat(Lg.St.next(st2)), g, eg) :
        {List.append(&2, U32, Hp.V.cells(_, m2, p), Hp.V.cells.ptrs(rest, st2)) == List.append(&2, U32, Hp.V.cells(g, m1, p), Hp.V.cells.ptrs(rest, st1)) : List<&2, U32>}
      Equal.trans(List<&2, U32>,
        List.append(&2, U32, Hp.V.cells(g, m2, p), Hp.V.cells.ptrs(rest, st2)),
        List.append(&2, U32, Hp.V.cells(g, m1, p), Hp.V.cells.ptrs(rest, st2)),
        List.append(&2, U32, Hp.V.cells(g, m1, p), Hp.V.cells.ptrs(rest, st1)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.V.cells.ptrs(rest, st2)), Hp.V.cells(g, m2, p), Hp.V.cells(g, m1, p), ec),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(g, m1, p), z), Hp.V.cells.ptrs(rest, st2), Hp.V.cells.ptrs(rest, st1), er))

def dec.rts_cells_agree(rs: List<&2, Hp.Rt>, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +enx: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +ha: {Hp.Agree(Hp.Rts.cells(rs, st1), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool}) ->
  {Hp.Rts.cells(rs, st2) == Hp.Rts.cells(rs, st1) : List<&2, U32>}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, _, _}, +rest}:
      +g = U32.to_nat(Lg.St.next(st1))
      +m1 = Lg.St.cells(st1)
      +m2 = Lg.St.cells(st2)
      +ha2 = Equal.trans(Bool,
        Bool.and(Hp.Agree(Hp.V.cells(g, m1, c), m1, m2), Hp.Agree(Hp.Rts.cells(rest, st1), m1, m2)),
        Hp.Agree(List.append(&2, U32, Hp.V.cells(g, m1, c), Hp.Rts.cells(rest, st1)), m1, m2), True{},
        Equal.sym(Bool,
          Hp.Agree(List.append(&2, U32, Hp.V.cells(g, m1, c), Hp.Rts.cells(rest, st1)), m1, m2),
          Bool.and(Hp.Agree(Hp.V.cells(g, m1, c), m1, m2), Hp.Agree(Hp.Rts.cells(rest, st1), m1, m2)),
          dec.agree_app(Hp.V.cells(g, m1, c), Hp.Rts.cells(rest, st1), m1, m2)), ha)
      +ec = dec.v_cells_agree(g, m1, m2, c,
        K.bool.and_l(Hp.Agree(Hp.V.cells(g, m1, c), m1, m2), Hp.Agree(Hp.Rts.cells(rest, st1), m1, m2), ha2))
      +er = dec.rts_cells_agree(rest, st1, st2, enx,
        K.bool.and_r(Hp.Agree(Hp.V.cells(g, m1, c), m1, m2), Hp.Agree(Hp.Rts.cells(rest, st1), m1, m2), ha2))
      +eg = Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(st2), Lg.St.next(st1), enx)
      %Equal.sym(Nat, U32.to_nat(Lg.St.next(st2)), g, eg) :
        {List.append(&2, U32, Hp.V.cells(_, m2, c), Hp.Rts.cells(rest, st2)) == List.append(&2, U32, Hp.V.cells(g, m1, c), Hp.Rts.cells(rest, st1)) : List<&2, U32>}
      Equal.trans(List<&2, U32>,
        List.append(&2, U32, Hp.V.cells(g, m2, c), Hp.Rts.cells(rest, st2)),
        List.append(&2, U32, Hp.V.cells(g, m1, c), Hp.Rts.cells(rest, st2)),
        List.append(&2, U32, Hp.V.cells(g, m1, c), Hp.Rts.cells(rest, st1)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Rts.cells(rest, st2)), Hp.V.cells(g, m2, c), Hp.V.cells(g, m1, c), ec),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(g, m1, c), z), Hp.Rts.cells(rest, st2), Hp.Rts.cells(rest, st1), er))

def dec.rts_frame(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +enx: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +efi: {Lg.St.first(st2) == Lg.St.first(st1) : U32},
  +eim: {Lg.St.image(st2) == Lg.St.image(st1) : U32},
  +ha: {Hp.Agree(Hp.Rts.cells(rs, st1), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hr: {Hp.Rts(rs, x, st1) == True{} : Bool}) -> {Hp.Rts(rs, x, st2) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      +g = U32.to_nat(Lg.St.next(st1))
      +m1 = Lg.St.cells(st1)
      +m2 = Lg.St.cells(st2)
      +ha2 = Equal.trans(Bool,
        Bool.and(Hp.Agree(Hp.V.cells(g, m1, c), m1, m2), Hp.Agree(Hp.Rts.cells(rest, st1), m1, m2)),
        Hp.Agree(List.append(&2, U32, Hp.V.cells(g, m1, c), Hp.Rts.cells(rest, st1)), m1, m2), True{},
        Equal.sym(Bool,
          Hp.Agree(List.append(&2, U32, Hp.V.cells(g, m1, c), Hp.Rts.cells(rest, st1)), m1, m2),
          Bool.and(Hp.Agree(Hp.V.cells(g, m1, c), m1, m2), Hp.Agree(Hp.Rts.cells(rest, st1), m1, m2)),
          dec.agree_app(Hp.V.cells(g, m1, c), Hp.Rts.cells(rest, st1), m1, m2)), ha)
      +hac = K.bool.and_l(Hp.Agree(Hp.V.cells(g, m1, c), m1, m2), Hp.Agree(Hp.Rts.cells(rest, st1), m1, m2), ha2)
      +har = K.bool.and_r(Hp.Agree(Hp.V.cells(g, m1, c), m1, m2), Hp.Agree(Hp.Rts.cells(rest, st1), m1, m2), ha2)
      +h1 = dec.and4_1(Bool.or(Hp.V.own(x, st1, c), Hp.V.img(x, m1, c)),
        Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)), Hp.V.held.at(x, st1, c, d, t), Hp.Rts(rest, x, st1), hr)
      +h2 = dec.and4_2(Bool.or(Hp.V.own(x, st1, c), Hp.V.img(x, m1, c)),
        Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)), Hp.V.held.at(x, st1, c, d, t), Hp.Rts(rest, x, st1), hr)
      +h3 = dec.and4_3(Bool.or(Hp.V.own(x, st1, c), Hp.V.img(x, m1, c)),
        Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)), Hp.V.held.at(x, st1, c, d, t), Hp.Rts(rest, x, st1), hr)
      +h4 = dec.and4_4(Bool.or(Hp.V.own(x, st1, c), Hp.V.img(x, m1, c)),
        Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)), Hp.V.held.at(x, st1, c, d, t), Hp.Rts(rest, x, st1), hr)
      +his = K.bool.and_l(Hp.V.is(Hp.V.at(x, st1, c, d), t), Hp.V.rc(g, m1, c, d), h3)
      +hmc = dec.v_is_elim(Hp.V.at(x, st1, c, d), t, his, {K.Mem(Hp.V.cells(g, m1, c), c) == True{} : Bool},
        u => hu => _ => dec.v_cells_head(g, x, m1, c, d, u, hu))
      +e0 = dec.v_same_fd0(m1, m2, c, dec.agree_mem(Hp.V.cells(g, m1, c), m1, m2, c, hac, hmc))
      +h1b = Equal.trans(Bool, Bool.or(Hp.V.own(x, st2, c), Hp.V.img(x, m2, c)), Bool.or(Hp.V.own(x, st1, c), Hp.V.img(x, m1, c)), True{},
        Equal.trans(Bool,
          Bool.or(Bool.and(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st2))), Hp.V.img(x, m2, c)),
          Bool.or(Bool.and(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st1))), Hp.V.img(x, m2, c)),
          Bool.or(Bool.and(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st1))), Hp.V.img(x, m1, c)),
          Equal.cong(U32, Bool, z => Bool.or(Bool.and(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, z)), Hp.V.img(x, m2, c)), Lg.St.next(st2), Lg.St.next(st1), enx),
          Equal.cong(U32, Bool, f0 => Bool.or(Hp.V.own(x, st1, c), Bool.and(Bool.and(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x))), U32.is_ne(U32.and(f0, Mc.F.static()), 0))),
            Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), e0)), h1)
      +h2b = Equal.trans(Bool, Cr.Cir.is_cell(c, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
        Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)), True{},
        Equal.trans(Bool,
          Cr.Cir.is_cell(c, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
          Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st2), Lg.St.next(st2)),
          Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)),
          Equal.cong(U32, Bool, z => Cr.Cir.is_cell(c, z, Lg.St.first(st2), Lg.St.next(st2)), Lg.St.image(st2), Lg.St.image(st1), eim),
          Equal.trans(Bool,
            Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st2), Lg.St.next(st2)),
            Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st2)),
            Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)),
            Equal.cong(U32, Bool, z => Cr.Cir.is_cell(c, Lg.St.image(st1), z, Lg.St.next(st2)), Lg.St.first(st2), Lg.St.first(st1), efi),
            Equal.cong(U32, Bool, z => Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), z), Lg.St.next(st2), Lg.St.next(st1), enx))), h2)
      +h3b = dec.v_held_at_frame(x, st1, st2, c, d, t, enx, hac, h3)
      +h4b = dec.rts_frame(rest, x, st1, st2, enx, efi, eim, har, h4)
      dec.and4_i(Bool.or(Hp.V.own(x, st2, c), Hp.V.img(x, m2, c)),
        Cr.Cir.is_cell(c, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)), Hp.V.held.at(x, st2, c, d, t), Hp.Rts(rest, x, st2),
        h1b, h2b, h3b, h4b)

def dec.frs_nodes_agree(fs: List<&2, A.AF>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +hf1: {dec.fd1_agree(Hp.Frs.nodes(fs, m1, c), m1, m2) == True{} : Bool}) ->
  {Hp.Frs.nodes(fs, m2, c) == Hp.Frs.nodes(fs, m1, c) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +e1 = dec.u32_eq_ok(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c),
        K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), dec.fd1_agree(Hp.Frs.nodes(rest, m1, Hp.Fd(1n, m1, c)), m1, m2), hf1))
      +hr = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), dec.fd1_agree(Hp.Frs.nodes(rest, m1, Hp.Fd(1n, m1, c)), m1, m2), hf1)
      %Equal.sym(U32, Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c), e1) :
        {Con{c, Hp.Frs.nodes(rest, m2, _)} == Con{c, Hp.Frs.nodes(rest, m1, Hp.Fd(1n, m1, c))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.Frs.nodes(rest, m2, Hp.Fd(1n, m1, c)), Hp.Frs.nodes(rest, m1, Hp.Fd(1n, m1, c)),
        dec.frs_nodes_agree(rest, m1, m2, Hp.Fd(1n, m1, c), hr))

def dec.frs_cells_agree(fs: List<&2, A.AF>, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32,
  +enx: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +ha: {Hp.Agree(Hp.Frs.cells(fs, st1, c), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hf1: {dec.fd1_agree(Hp.Frs.nodes(fs, Lg.St.cells(st1), c), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool}) ->
  {Hp.Frs.cells(fs, st2, c) == Hp.Frs.cells(fs, st1, c) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +m1 = Lg.St.cells(st1)
      +m2 = Lg.St.cells(st2)
      +hsc = K.bool.and_l(Hp.V.same(m1, m2, c),
        Hp.Agree(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c))), m1, m2), ha)
      +har1 = K.bool.and_r(Hp.V.same(m1, m2, c),
        Hp.Agree(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c))), m1, m2), ha)
      +har2 = Equal.trans(Bool,
        Bool.and(Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), Hp.Agree(Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c)), m1, m2)),
        Hp.Agree(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c))), m1, m2), True{},
        Equal.sym(Bool,
          Hp.Agree(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c))), m1, m2),
          Bool.and(Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), Hp.Agree(Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c)), m1, m2)),
          dec.agree_app(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c)), m1, m2)), har1)
      +e1 = dec.u32_eq_ok(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c),
        K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), dec.fd1_agree(Hp.Frs.nodes(rest, m1, Hp.Fd(1n, m1, c)), m1, m2), hf1))
      +hfr = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), dec.fd1_agree(Hp.Frs.nodes(rest, m1, Hp.Fd(1n, m1, c)), m1, m2), hf1)
      +ep = dec.v_same_ptrs(m1, m2, c, hsc)
      +ecp = dec.v_cells_ptrs_agree(Hp.Ptrs(m1, c), st1, st2, enx,
        K.bool.and_l(Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), Hp.Agree(Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c)), m1, m2), har2))
      +ecr = dec.frs_cells_agree(rest, st1, st2, Hp.Fd(1n, m1, c), enx,
        K.bool.and_r(Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), Hp.Agree(Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c)), m1, m2), har2), hfr)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(m2, c), Hp.Ptrs(m1, c), ep) :
        {Con{c, List.append(&2, U32, Hp.V.cells.ptrs(_, st2), Hp.Frs.cells(rest, st2, Hp.Fd(1n, m2, c)))} ==
          Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c)))} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c), e1) :
        {Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st2), Hp.Frs.cells(rest, st2, _))} ==
          Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st2), Hp.Frs.cells(rest, st2, Hp.Fd(1n, m1, c))),
        List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c))),
        Equal.trans(List<&2, U32>,
          List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st2), Hp.Frs.cells(rest, st2, Hp.Fd(1n, m1, c))),
          List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Frs.cells(rest, st2, Hp.Fd(1n, m1, c))),
          List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c))),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Frs.cells(rest, st2, Hp.Fd(1n, m1, c))),
            Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st2), Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), ecp),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), z),
            Hp.Frs.cells(rest, st2, Hp.Fd(1n, m1, c)), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c)), ecr)))

def dec.v_frame_b_frame(k: A.FK, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32, +b: Bk.Term,
  +enx: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +hs: {Hp.V.same(Lg.St.cells(st1), Lg.St.cells(st2), c) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st1), c) == A.FK.tag(k) : U32},
  +hnb: {Hp.Fl(Lg.St.cells(st1), c, Mc.F.build()) == False{} : Bool},
  +hap: {Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st1), c), st1), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hb: {Hp.V.frame.b(k, x, st1, Hp.Fd(3n, Lg.St.cells(st1), c), b) == True{} : Bool}) ->
  {Hp.V.frame.b(k, x, st2, Hp.Fd(3n, Lg.St.cells(st2), c), b) == True{} : Bool}:
  match k:
    case A.FK.rwt{}:
      +m1 = Lg.St.cells(st1)
      +m2 = Lg.St.cells(st2)
      +g = U32.to_nat(Lg.St.next(st1))
      +e3 = dec.v_same_fd3(m1, m2, c, hs)
      %Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c), e3) : {Hp.V.frame.b(A.FK.rwt{}, x, st2, _, b) == True{} : Bool}
      +ep = dec.fk_mask_rwt(A.FK.rwt{}, m1, c, htg, hnb)
      +hap2 = Equal.trans(Bool,
        Hp.Agree(Hp.V.cells.ptrs([Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c)], st1), m1, m2),
        Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.Agree(Hp.V.cells.ptrs(z, st1), m1, m2),
          [Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c)], Hp.Ptrs(m1, c), Equal.sym(List<&2, U32>, Hp.Ptrs(m1, c), [Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c)], ep)), hap)
      +hap3 = Equal.trans(Bool,
        Bool.and(Hp.Agree(Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), m1, m2), Hp.Agree(List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(3n, m1, c)), []), m1, m2)),
        Hp.Agree(List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(3n, m1, c)), [])), m1, m2), True{},
        Equal.sym(Bool,
          Hp.Agree(List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(3n, m1, c)), [])), m1, m2),
          Bool.and(Hp.Agree(Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), m1, m2), Hp.Agree(List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(3n, m1, c)), []), m1, m2)),
          dec.agree_app(Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(3n, m1, c)), []), m1, m2)), hap2)
      +ha3a = K.bool.and_r(Hp.Agree(Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), m1, m2), Hp.Agree(List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(3n, m1, c)), []), m1, m2), hap3)
      +ha3 = Equal.trans(Bool, Hp.Agree(Hp.V.cells(g, m1, Hp.Fd(3n, m1, c)), m1, m2),
        Hp.Agree(List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(3n, m1, c)), []), m1, m2), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.Agree(z, m1, m2),
          Hp.V.cells(g, m1, Hp.Fd(3n, m1, c)), List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(3n, m1, c)), []),
          Equal.sym(List<&2, U32>, List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(3n, m1, c)), []), Hp.V.cells(g, m1, Hp.Fd(3n, m1, c)),
            dec.app_nil(U32, Hp.V.cells(g, m1, Hp.Fd(3n, m1, c))))), ha3a)
      dec.v_held_at_frame(x, st1, st2, Hp.Fd(3n, m1, c), 0n, b, enx, ha3, hb)
    case A.FK.arg{}:
      {==}
    case A.FK.val{}:
      {==}
    case A.FK.fun{}:
      {==}
    case A.FK.let{}:
      {==}
    case A.FK.tupb{}:
      {==}
    case A.FK.tupa{}:
      {==}
    case A.FK.minb{}:
      {==}
    case A.FK.mina{}:
      {==}

def dec.fk_agree_fd2_1(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32,
  +ep: {Hp.Ptrs(Lg.St.cells(st1), c) == [Hp.Fd(2n, Lg.St.cells(st1), c)] : List<&2, U32>},
  +hap: {Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st1), c), st1), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool}) ->
  {Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), Hp.Fd(2n, Lg.St.cells(st1), c)), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool}:
  +m1 = Lg.St.cells(st1)
  +m2 = Lg.St.cells(st2)
  +g = U32.to_nat(Lg.St.next(st1))
  +hap2 = Equal.trans(Bool, Hp.Agree(Hp.V.cells.ptrs([Hp.Fd(2n, m1, c)], st1), m1, m2),
    Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.Agree(Hp.V.cells.ptrs(z, st1), m1, m2),
      [Hp.Fd(2n, m1, c)], Hp.Ptrs(m1, c), Equal.sym(List<&2, U32>, Hp.Ptrs(m1, c), [Hp.Fd(2n, m1, c)], ep)), hap)
  Equal.trans(Bool, Hp.Agree(Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), m1, m2),
    Hp.Agree(List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), []), m1, m2), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.Agree(z, m1, m2),
      Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), []),
      Equal.sym(List<&2, U32>, List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), []), Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)),
        dec.app_nil(U32, Hp.V.cells(g, m1, Hp.Fd(2n, m1, c))))), hap2)

def dec.fk_agree_fd2(k: A.FK, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32,
  +htg: {Hp.Tg(Lg.St.cells(st1), c) == A.FK.tag(k) : U32},
  +hnb: {Hp.Fl(Lg.St.cells(st1), c, Mc.F.build()) == False{} : Bool},
  +hap: {Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st1), c), st1), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool}) ->
  {Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), Hp.Fd(2n, Lg.St.cells(st1), c)), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool}:
  match k:
    case A.FK.rwt{}:
      +m1 = Lg.St.cells(st1)
      +m2 = Lg.St.cells(st2)
      +g = U32.to_nat(Lg.St.next(st1))
      +ep = dec.fk_mask_rwt(A.FK.rwt{}, m1, c, htg, hnb)
      +hap2 = Equal.trans(Bool, Hp.Agree(Hp.V.cells.ptrs([Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c)], st1), m1, m2),
        Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.Agree(Hp.V.cells.ptrs(z, st1), m1, m2),
          [Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c)], Hp.Ptrs(m1, c), Equal.sym(List<&2, U32>, Hp.Ptrs(m1, c), [Hp.Fd(2n, m1, c), Hp.Fd(3n, m1, c)], ep)), hap)
      +hap3 = Equal.trans(Bool,
        Bool.and(Hp.Agree(Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), m1, m2), Hp.Agree(Hp.V.cells.ptrs([Hp.Fd(3n, m1, c)], st1), m1, m2)),
        Hp.Agree(List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), Hp.V.cells.ptrs([Hp.Fd(3n, m1, c)], st1)), m1, m2), True{},
        Equal.sym(Bool,
          Hp.Agree(List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), Hp.V.cells.ptrs([Hp.Fd(3n, m1, c)], st1)), m1, m2),
          Bool.and(Hp.Agree(Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), m1, m2), Hp.Agree(Hp.V.cells.ptrs([Hp.Fd(3n, m1, c)], st1), m1, m2)),
          dec.agree_app(Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), Hp.V.cells.ptrs([Hp.Fd(3n, m1, c)], st1), m1, m2)), hap2)
      K.bool.and_l(Hp.Agree(Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), m1, m2), Hp.Agree(Hp.V.cells.ptrs([Hp.Fd(3n, m1, c)], st1), m1, m2), hap3)
    case A.FK.arg{}:
      dec.fk_agree_fd2_1(st1, st2, c, dec.fk_mask_rwt(A.FK.arg{}, Lg.St.cells(st1), c, htg, hnb), hap)
    case A.FK.val{}:
      dec.fk_agree_fd2_1(st1, st2, c, dec.fk_mask_rwt(A.FK.val{}, Lg.St.cells(st1), c, htg, hnb), hap)
    case A.FK.fun{}:
      dec.fk_agree_fd2_1(st1, st2, c, dec.fk_mask_rwt(A.FK.fun{}, Lg.St.cells(st1), c, htg, hnb), hap)
    case A.FK.let{}:
      dec.fk_agree_fd2_1(st1, st2, c, dec.fk_mask_rwt(A.FK.let{}, Lg.St.cells(st1), c, htg, hnb), hap)
    case A.FK.tupb{}:
      dec.fk_agree_fd2_1(st1, st2, c, dec.fk_mask_rwt(A.FK.tupb{}, Lg.St.cells(st1), c, htg, hnb), hap)
    case A.FK.tupa{}:
      dec.fk_agree_fd2_1(st1, st2, c, dec.fk_mask_rwt(A.FK.tupa{}, Lg.St.cells(st1), c, htg, hnb), hap)
    case A.FK.minb{}:
      dec.fk_agree_fd2_1(st1, st2, c, dec.fk_mask_rwt(A.FK.minb{}, Lg.St.cells(st1), c, htg, hnb), hap)
    case A.FK.mina{}:
      dec.fk_agree_fd2_1(st1, st2, c, dec.fk_mask_rwt(A.FK.mina{}, Lg.St.cells(st1), c, htg, hnb), hap)

def dec.frs_go_frame(fs: List<&2, A.AF>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32,
  +enx: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +efi: {Lg.St.first(st2) == Lg.St.first(st1) : U32},
  +eim: {Lg.St.image(st2) == Lg.St.image(st1) : U32},
  +ha: {Hp.Agree(Hp.Frs.cells(fs, st1, c), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hf1: {dec.fd1_agree(Hp.Frs.nodes(fs, Lg.St.cells(st1), c), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hnb: {dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st1), c), Lg.St.cells(st1)) == True{} : Bool},
  +hfg: {Hp.Frs.go(fs, x, st1, c) == True{} : Bool}) -> {Hp.Frs.go(fs, x, st2, c) == True{} : Bool}:
  match fs:
    case Nil{}:
      hfg
    case Con{A.AF{+kind, +q, +k, +a, +b}, +rest}:
      +m1 = Lg.St.cells(st1)
      +m2 = Lg.St.cells(st2)
      +hsc = K.bool.and_l(Hp.V.same(m1, m2, c),
        Hp.Agree(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c))), m1, m2), ha)
      +har1 = K.bool.and_r(Hp.V.same(m1, m2, c),
        Hp.Agree(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c))), m1, m2), ha)
      +har2 = Equal.trans(Bool,
        Bool.and(Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), Hp.Agree(Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c)), m1, m2)),
        Hp.Agree(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c))), m1, m2), True{},
        Equal.sym(Bool,
          Hp.Agree(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c))), m1, m2),
          Bool.and(Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), Hp.Agree(Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c)), m1, m2)),
          dec.agree_app(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c)), m1, m2)), har1)
      +hap = K.bool.and_l(Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), Hp.Agree(Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c)), m1, m2), har2)
      +har = K.bool.and_r(Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), Hp.Agree(Hp.Frs.cells(rest, st1, Hp.Fd(1n, m1, c)), m1, m2), har2)
      +e1 = dec.u32_eq_ok(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c),
        K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), dec.fd1_agree(Hp.Frs.nodes(rest, m1, Hp.Fd(1n, m1, c)), m1, m2), hf1))
      +hfr1 = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), dec.fd1_agree(Hp.Frs.nodes(rest, m1, Hp.Fd(1n, m1, c)), m1, m2), hf1)
      +hnbc = K.bool.not_t(Hp.Fl(m1, c, Mc.F.build()),
        K.bool.and_l(Bool.not(Hp.Fl(m1, c, Mc.F.build())), dec.all_nobuild(Hp.Frs.nodes(rest, m1, Hp.Fd(1n, m1, c)), m1), hnb))
      +hnbr = K.bool.and_r(Bool.not(Hp.Fl(m1, c, Mc.F.build())), dec.all_nobuild(Hp.Frs.nodes(rest, m1, Hp.Fd(1n, m1, c)), m1), hnb)
      +hown1 = dec.and4_1(Hp.V.own(x, st1, c), Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)),
        Hp.V.frame(x, st1, c, A.AF{kind, q, k, a, b}), Hp.Frs.go(rest, x, st1, Hp.Fd(1n, m1, c)), hfg)
      +hic1 = dec.and4_2(Hp.V.own(x, st1, c), Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)),
        Hp.V.frame(x, st1, c, A.AF{kind, q, k, a, b}), Hp.Frs.go(rest, x, st1, Hp.Fd(1n, m1, c)), hfg)
      +hfr = dec.and4_3(Hp.V.own(x, st1, c), Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)),
        Hp.V.frame(x, st1, c, A.AF{kind, q, k, a, b}), Hp.Frs.go(rest, x, st1, Hp.Fd(1n, m1, c)), hfg)
      +hrest = dec.and4_4(Hp.V.own(x, st1, c), Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)),
        Hp.V.frame(x, st1, c, A.AF{kind, q, k, a, b}), Hp.Frs.go(rest, x, st1, Hp.Fd(1n, m1, c)), hfg)
      +f1 = dec.and6_1(Bool.not(Hp.Fl(m1, c, Mc.F.static())), U32.is_eq(Hp.Tg(m1, c), A.FK.tag(kind)),
        U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), k),
        Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st1, Hp.Fd(3n, m1, c), b), hfr)
      +f2 = dec.and6_2(Bool.not(Hp.Fl(m1, c, Mc.F.static())), U32.is_eq(Hp.Tg(m1, c), A.FK.tag(kind)),
        U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), k),
        Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st1, Hp.Fd(3n, m1, c), b), hfr)
      +f3 = dec.and6_3(Bool.not(Hp.Fl(m1, c, Mc.F.static())), U32.is_eq(Hp.Tg(m1, c), A.FK.tag(kind)),
        U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), k),
        Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st1, Hp.Fd(3n, m1, c), b), hfr)
      +f4 = dec.and6_4(Bool.not(Hp.Fl(m1, c, Mc.F.static())), U32.is_eq(Hp.Tg(m1, c), A.FK.tag(kind)),
        U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), k),
        Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st1, Hp.Fd(3n, m1, c), b), hfr)
      +f5 = dec.and6_5(Bool.not(Hp.Fl(m1, c, Mc.F.static())), U32.is_eq(Hp.Tg(m1, c), A.FK.tag(kind)),
        U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), k),
        Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st1, Hp.Fd(3n, m1, c), b), hfr)
      +f6 = dec.and6_6(Bool.not(Hp.Fl(m1, c, Mc.F.static())), U32.is_eq(Hp.Tg(m1, c), A.FK.tag(kind)),
        U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), k),
        Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st1, Hp.Fd(3n, m1, c), b), hfr)
      +e0 = dec.v_same_fd0(m1, m2, c, hsc)
      +e2 = dec.v_same_fd2(m1, m2, c, hsc)
      +hown2 = Equal.trans(Bool, Hp.V.own(x, st2, c), Hp.V.own(x, st1, c), True{},
        Equal.cong(U32, Bool, z => Bool.and(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, z)), Lg.St.next(st2), Lg.St.next(st1), enx), hown1)
      +hic2 = Equal.trans(Bool, Cr.Cir.is_cell(c, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
        Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)), True{},
        Equal.trans(Bool,
          Cr.Cir.is_cell(c, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
          Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st2), Lg.St.next(st2)),
          Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)),
          Equal.cong(U32, Bool, z => Cr.Cir.is_cell(c, z, Lg.St.first(st2), Lg.St.next(st2)), Lg.St.image(st2), Lg.St.image(st1), eim),
          Equal.trans(Bool,
            Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st2), Lg.St.next(st2)),
            Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st2)),
            Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)),
            Equal.cong(U32, Bool, z => Cr.Cir.is_cell(c, Lg.St.image(st1), z, Lg.St.next(st2)), Lg.St.first(st2), Lg.St.first(st1), efi),
            Equal.cong(U32, Bool, z => Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), z), Lg.St.next(st2), Lg.St.next(st1), enx))), hic1)
      +hf1b = Equal.trans(Bool, Bool.not(Hp.Fl(m2, c, Mc.F.static())), Bool.not(Hp.Fl(m1, c, Mc.F.static())), True{},
        Equal.cong(U32, Bool, z => Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)), Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), e0), f1)
      +hf2b = Equal.trans(Bool, U32.is_eq(Hp.Tg(m2, c), A.FK.tag(kind)), U32.is_eq(Hp.Tg(m1, c), A.FK.tag(kind)), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(U32.and(z, 63), A.FK.tag(kind)), Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), e0), f2)
      +hf3b = Equal.trans(Bool, U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(q)), U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(q)), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(U32.and(U32.shrn(z, 6n), 3), Mc.Img.quan(q)), Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), e0), f3)
      +hf4b = Equal.trans(Bool, Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), k), Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), k), True{},
        Equal.cong(U32, Bool, z => Hp.V.beq(U32.is_ne(U32.and(z, Mc.F.known()), 0), k), Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), e0), f4)
      +hf5b = Equal.trans(Bool, Hp.V.held.at(x, st2, Hp.Fd(2n, m2, c), Hp.V.FK.depth(kind), a),
        Hp.V.held.at(x, st2, Hp.Fd(2n, m1, c), Hp.V.FK.depth(kind), a), True{},
        Equal.cong(U32, Bool, z => Hp.V.held.at(x, st2, z, Hp.V.FK.depth(kind), a), Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c), e2),
        dec.v_held_at_frame(x, st1, st2, Hp.Fd(2n, m1, c), Hp.V.FK.depth(kind), a, enx,
          dec.fk_agree_fd2(kind, st1, st2, c, dec.u32_eq_ok(Hp.Tg(m1, c), A.FK.tag(kind), f2), hnbc, hap), f5))
      +hf6b = dec.v_frame_b_frame(kind, x, st1, st2, c, b, enx, hsc, dec.u32_eq_ok(Hp.Tg(m1, c), A.FK.tag(kind), f2), hnbc, hap, f6)
      +hfr2 = dec.and6_i(Bool.not(Hp.Fl(m2, c, Mc.F.static())), U32.is_eq(Hp.Tg(m2, c), A.FK.tag(kind)),
        U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), k),
        Hp.V.held.at(x, st2, Hp.Fd(2n, m2, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st2, Hp.Fd(3n, m2, c), b),
        hf1b, hf2b, hf3b, hf4b, hf5b, hf6b)
      +hrest2 = Equal.trans(Bool, Hp.Frs.go(rest, x, st2, Hp.Fd(1n, m2, c)), Hp.Frs.go(rest, x, st2, Hp.Fd(1n, m1, c)), True{},
        Equal.cong(U32, Bool, z => Hp.Frs.go(rest, x, st2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c), e1),
        dec.frs_go_frame(rest, x, st1, st2, Hp.Fd(1n, m1, c), enx, efi, eim, har, hfr1, hnbr, hrest))
      dec.and4_i(Hp.V.own(x, st2, c), Cr.Cir.is_cell(c, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
        Hp.V.frame(x, st2, c, A.AF{kind, q, k, a, b}), Hp.Frs.go(rest, x, st2, Hp.Fd(1n, m2, c)),
        hown2, hic2, hfr2, hrest2)

def dec.frs_frame(+fs: List<&2, A.AF>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +enx: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +efi: {Lg.St.first(st2) == Lg.St.first(st1) : U32},
  +eim: {Lg.St.image(st2) == Lg.St.image(st1) : U32},
  +esp: {Lg.St.reg(st2, Mc.R.sp()) == Lg.St.reg(st1, Mc.R.sp()) : U32},
  +ha: {Hp.Agree(Hp.Frs.cells(fs, st1, Lg.St.reg(st1, Mc.R.sp())), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hf1: {dec.fd1_agree(Hp.Frs.nodes(fs, Lg.St.cells(st1), Lg.St.reg(st1, Mc.R.sp())), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hnb: {dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st1), Lg.St.reg(st1, Mc.R.sp())), Lg.St.cells(st1)) == True{} : Bool},
  +hfs: {Hp.Frs(fs, x, st1) == True{} : Bool}) -> {Hp.Frs(fs, x, st2) == True{} : Bool}:
  +sp1 = Lg.St.reg(st1, Mc.R.sp())
  +m1 = Lg.St.cells(st1)
  +m2 = Lg.St.cells(st2)
  +hfg = K.bool.and_l(Hp.Frs.go(fs, x, st1, sp1), Hp.V.nodup(Hp.Frs.nodes(fs, m1, sp1)), hfs)
  +hnd = K.bool.and_r(Hp.Frs.go(fs, x, st1, sp1), Hp.V.nodup(Hp.Frs.nodes(fs, m1, sp1)), hfs)
  %Equal.sym(U32, Lg.St.reg(st2, Mc.R.sp()), sp1, esp) :
    {Bool.and(Hp.Frs.go(fs, x, st2, _), Hp.V.nodup(Hp.Frs.nodes(fs, m2, _))) == True{} : Bool}
  K.bool.and_i(Hp.Frs.go(fs, x, st2, sp1), Hp.V.nodup(Hp.Frs.nodes(fs, m2, sp1)),
    dec.frs_go_frame(fs, x, st1, st2, sp1, enx, efi, eim, ha, hf1, hnb, hfg),
    Equal.trans(Bool, Hp.V.nodup(Hp.Frs.nodes(fs, m2, sp1)), Hp.V.nodup(Hp.Frs.nodes(fs, m1, sp1)), True{},
      Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), Hp.Frs.nodes(fs, m2, sp1), Hp.Frs.nodes(fs, m1, sp1),
        dec.frs_nodes_agree(fs, m1, m2, sp1, hf1)), hnd))

def dec.chs_nodes_go_agree(as: List<&2, A.Ag>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +hc1: {dec.fd1_agree(Hp.Chs.nodes.go(as, m1, c), m1, m2) == True{} : Bool}) ->
  {Hp.Chs.nodes.go(as, m2, c) == Hp.Chs.nodes.go(as, m1, c) : List<&2, U32>}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +e1 = dec.u32_eq_ok(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c),
        K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), dec.fd1_agree(Hp.Chs.nodes.go(rest, m1, Hp.Fd(1n, m1, c)), m1, m2), hc1))
      +hr = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), dec.fd1_agree(Hp.Chs.nodes.go(rest, m1, Hp.Fd(1n, m1, c)), m1, m2), hc1)
      %Equal.sym(U32, Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c), e1) :
        {Con{c, Hp.Chs.nodes.go(rest, m2, _)} == Con{c, Hp.Chs.nodes.go(rest, m1, Hp.Fd(1n, m1, c))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.Chs.nodes.go(rest, m2, Hp.Fd(1n, m1, c)), Hp.Chs.nodes.go(rest, m1, Hp.Fd(1n, m1, c)),
        dec.chs_nodes_go_agree(rest, m1, m2, Hp.Fd(1n, m1, c), hr))

def dec.chs_nodes_agree(chs: List<&2, Hp.Ch>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hc1: {dec.fd1_agree(Hp.Chs.nodes(chs, m1), m1, m2) == True{} : Bool}) ->
  {Hp.Chs.nodes(chs, m2) == Hp.Chs.nodes(chs, m1) : List<&2, U32>}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +hc2 = Equal.trans(Bool,
        Bool.and(dec.fd1_agree(Hp.Chs.nodes.go(as, m1, c), m1, m2), dec.fd1_agree(Hp.Chs.nodes(rest, m1), m1, m2)),
        dec.fd1_agree(List.append(&2, U32, Hp.Chs.nodes.go(as, m1, c), Hp.Chs.nodes(rest, m1)), m1, m2), True{},
        Equal.sym(Bool,
          dec.fd1_agree(List.append(&2, U32, Hp.Chs.nodes.go(as, m1, c), Hp.Chs.nodes(rest, m1)), m1, m2),
          Bool.and(dec.fd1_agree(Hp.Chs.nodes.go(as, m1, c), m1, m2), dec.fd1_agree(Hp.Chs.nodes(rest, m1), m1, m2)),
          dec.fd1_agree_app(Hp.Chs.nodes.go(as, m1, c), Hp.Chs.nodes(rest, m1), m1, m2)), hc1)
      +ea = dec.chs_nodes_go_agree(as, m1, m2, c,
        K.bool.and_l(dec.fd1_agree(Hp.Chs.nodes.go(as, m1, c), m1, m2), dec.fd1_agree(Hp.Chs.nodes(rest, m1), m1, m2), hc2))
      +er = dec.chs_nodes_agree(rest, m1, m2,
        K.bool.and_r(dec.fd1_agree(Hp.Chs.nodes.go(as, m1, c), m1, m2), dec.fd1_agree(Hp.Chs.nodes(rest, m1), m1, m2), hc2))
      Equal.trans(List<&2, U32>,
        List.append(&2, U32, Hp.Chs.nodes.go(as, m2, c), Hp.Chs.nodes(rest, m2)),
        List.append(&2, U32, Hp.Chs.nodes.go(as, m1, c), Hp.Chs.nodes(rest, m2)),
        List.append(&2, U32, Hp.Chs.nodes.go(as, m1, c), Hp.Chs.nodes(rest, m1)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.nodes(rest, m2)),
          Hp.Chs.nodes.go(as, m2, c), Hp.Chs.nodes.go(as, m1, c), ea),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.nodes.go(as, m1, c), z),
          Hp.Chs.nodes(rest, m2), Hp.Chs.nodes(rest, m1), er))

def dec.chs_cells_go_agree(as: List<&2, A.Ag>, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32,
  +enx: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +ha: {Hp.Agree(Hp.Chs.cells.go(as, st1, c), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hc1: {dec.fd1_agree(Hp.Chs.nodes.go(as, Lg.St.cells(st1), c), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool}) ->
  {Hp.Chs.cells.go(as, st2, c) == Hp.Chs.cells.go(as, st1, c) : List<&2, U32>}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +m1 = Lg.St.cells(st1)
      +m2 = Lg.St.cells(st2)
      +hsc = K.bool.and_l(Hp.V.same(m1, m2, c),
        Hp.Agree(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c))), m1, m2), ha)
      +har1 = K.bool.and_r(Hp.V.same(m1, m2, c),
        Hp.Agree(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c))), m1, m2), ha)
      +har2 = Equal.trans(Bool,
        Bool.and(Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), Hp.Agree(Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c)), m1, m2)),
        Hp.Agree(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c))), m1, m2), True{},
        Equal.sym(Bool,
          Hp.Agree(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c))), m1, m2),
          Bool.and(Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), Hp.Agree(Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c)), m1, m2)),
          dec.agree_app(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c)), m1, m2)), har1)
      +e1 = dec.u32_eq_ok(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c),
        K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), dec.fd1_agree(Hp.Chs.nodes.go(rest, m1, Hp.Fd(1n, m1, c)), m1, m2), hc1))
      +hcr = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), dec.fd1_agree(Hp.Chs.nodes.go(rest, m1, Hp.Fd(1n, m1, c)), m1, m2), hc1)
      +ep = dec.v_same_ptrs(m1, m2, c, hsc)
      +ecp = dec.v_cells_ptrs_agree(Hp.Ptrs(m1, c), st1, st2, enx,
        K.bool.and_l(Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), Hp.Agree(Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c)), m1, m2), har2))
      +ecr = dec.chs_cells_go_agree(rest, st1, st2, Hp.Fd(1n, m1, c), enx,
        K.bool.and_r(Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), Hp.Agree(Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c)), m1, m2), har2), hcr)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(m2, c), Hp.Ptrs(m1, c), ep) :
        {Con{c, List.append(&2, U32, Hp.V.cells.ptrs(_, st2), Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m2, c)))} ==
          Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c)))} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c), e1) :
        {Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st2), Hp.Chs.cells.go(rest, st2, _))} ==
          Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st2), Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m1, c))),
        List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c))),
        Equal.trans(List<&2, U32>,
          List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st2), Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m1, c))),
          List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m1, c))),
          List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c))),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m1, c))),
            Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st2), Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), ecp),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), z),
            Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m1, c)), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c)), ecr)))

def dec.chs_cells_agree(chs: List<&2, Hp.Ch>, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +enx: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +ha: {Hp.Agree(Hp.Chs.cells(chs, st1), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hc1: {dec.fd1_agree(Hp.Chs.nodes(chs, Lg.St.cells(st1)), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool}) ->
  {Hp.Chs.cells(chs, st2) == Hp.Chs.cells(chs, st1) : List<&2, U32>}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +m1 = Lg.St.cells(st1)
      +m2 = Lg.St.cells(st2)
      +ha2 = Equal.trans(Bool,
        Bool.and(Hp.Agree(Hp.Chs.cells.go(as, st1, c), m1, m2), Hp.Agree(Hp.Chs.cells(rest, st1), m1, m2)),
        Hp.Agree(List.append(&2, U32, Hp.Chs.cells.go(as, st1, c), Hp.Chs.cells(rest, st1)), m1, m2), True{},
        Equal.sym(Bool,
          Hp.Agree(List.append(&2, U32, Hp.Chs.cells.go(as, st1, c), Hp.Chs.cells(rest, st1)), m1, m2),
          Bool.and(Hp.Agree(Hp.Chs.cells.go(as, st1, c), m1, m2), Hp.Agree(Hp.Chs.cells(rest, st1), m1, m2)),
          dec.agree_app(Hp.Chs.cells.go(as, st1, c), Hp.Chs.cells(rest, st1), m1, m2)), ha)
      +hc2 = Equal.trans(Bool,
        Bool.and(dec.fd1_agree(Hp.Chs.nodes.go(as, m1, c), m1, m2), dec.fd1_agree(Hp.Chs.nodes(rest, m1), m1, m2)),
        dec.fd1_agree(List.append(&2, U32, Hp.Chs.nodes.go(as, m1, c), Hp.Chs.nodes(rest, m1)), m1, m2), True{},
        Equal.sym(Bool,
          dec.fd1_agree(List.append(&2, U32, Hp.Chs.nodes.go(as, m1, c), Hp.Chs.nodes(rest, m1)), m1, m2),
          Bool.and(dec.fd1_agree(Hp.Chs.nodes.go(as, m1, c), m1, m2), dec.fd1_agree(Hp.Chs.nodes(rest, m1), m1, m2)),
          dec.fd1_agree_app(Hp.Chs.nodes.go(as, m1, c), Hp.Chs.nodes(rest, m1), m1, m2)), hc1)
      +ea = dec.chs_cells_go_agree(as, st1, st2, c, enx,
        K.bool.and_l(Hp.Agree(Hp.Chs.cells.go(as, st1, c), m1, m2), Hp.Agree(Hp.Chs.cells(rest, st1), m1, m2), ha2),
        K.bool.and_l(dec.fd1_agree(Hp.Chs.nodes.go(as, m1, c), m1, m2), dec.fd1_agree(Hp.Chs.nodes(rest, m1), m1, m2), hc2))
      +er = dec.chs_cells_agree(rest, st1, st2, enx,
        K.bool.and_r(Hp.Agree(Hp.Chs.cells.go(as, st1, c), m1, m2), Hp.Agree(Hp.Chs.cells(rest, st1), m1, m2), ha2),
        K.bool.and_r(dec.fd1_agree(Hp.Chs.nodes.go(as, m1, c), m1, m2), dec.fd1_agree(Hp.Chs.nodes(rest, m1), m1, m2), hc2))
      Equal.trans(List<&2, U32>,
        List.append(&2, U32, Hp.Chs.cells.go(as, st2, c), Hp.Chs.cells(rest, st2)),
        List.append(&2, U32, Hp.Chs.cells.go(as, st1, c), Hp.Chs.cells(rest, st2)),
        List.append(&2, U32, Hp.Chs.cells.go(as, st1, c), Hp.Chs.cells(rest, st1)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.cells(rest, st2)),
          Hp.Chs.cells.go(as, st2, c), Hp.Chs.cells.go(as, st1, c), ea),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.cells.go(as, st1, c), z),
          Hp.Chs.cells(rest, st2), Hp.Chs.cells(rest, st1), er))

def dec.chs_go_frame(as: List<&2, A.Ag>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32,
  +enx: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +efi: {Lg.St.first(st2) == Lg.St.first(st1) : U32},
  +eim: {Lg.St.image(st2) == Lg.St.image(st1) : U32},
  +ha: {Hp.Agree(Hp.Chs.cells.go(as, st1, c), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hc1: {dec.fd1_agree(Hp.Chs.nodes.go(as, Lg.St.cells(st1), c), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hnb: {dec.all_nobuild(Hp.Chs.nodes.go(as, Lg.St.cells(st1), c), Lg.St.cells(st1)) == True{} : Bool},
  +hcg: {Hp.Chs.go(as, x, st1, c) == True{} : Bool}) -> {Hp.Chs.go(as, x, st2, c) == True{} : Bool}:
  match as:
    case Nil{}:
      hcg
    case Con{+ag, +rest}:
      +m1 = Lg.St.cells(st1)
      +m2 = Lg.St.cells(st2)
      +g = U32.to_nat(Lg.St.next(st1))
      +hsc = K.bool.and_l(Hp.V.same(m1, m2, c),
        Hp.Agree(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c))), m1, m2), ha)
      +har1 = K.bool.and_r(Hp.V.same(m1, m2, c),
        Hp.Agree(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c))), m1, m2), ha)
      +har2 = Equal.trans(Bool,
        Bool.and(Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), Hp.Agree(Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c)), m1, m2)),
        Hp.Agree(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c))), m1, m2), True{},
        Equal.sym(Bool,
          Hp.Agree(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c))), m1, m2),
          Bool.and(Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), Hp.Agree(Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c)), m1, m2)),
          dec.agree_app(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c)), m1, m2)), har1)
      +hap = K.bool.and_l(Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), Hp.Agree(Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c)), m1, m2), har2)
      +har = K.bool.and_r(Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), Hp.Agree(Hp.Chs.cells.go(rest, st1, Hp.Fd(1n, m1, c)), m1, m2), har2)
      +e1 = dec.u32_eq_ok(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c),
        K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), dec.fd1_agree(Hp.Chs.nodes.go(rest, m1, Hp.Fd(1n, m1, c)), m1, m2), hc1))
      +hcr1 = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), dec.fd1_agree(Hp.Chs.nodes.go(rest, m1, Hp.Fd(1n, m1, c)), m1, m2), hc1)
      +hnbc = K.bool.not_t(Hp.Fl(m1, c, Mc.F.build()),
        K.bool.and_l(Bool.not(Hp.Fl(m1, c, Mc.F.build())), dec.all_nobuild(Hp.Chs.nodes.go(rest, m1, Hp.Fd(1n, m1, c)), m1), hnb))
      +hnbr = K.bool.and_r(Bool.not(Hp.Fl(m1, c, Mc.F.build())), dec.all_nobuild(Hp.Chs.nodes.go(rest, m1, Hp.Fd(1n, m1, c)), m1), hnb)
      +c1 = dec.and8_1(Hp.V.own(x, st1, c), Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)),
        Bool.not(Hp.Fl(m1, c, Mc.F.static())), U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st1, Hp.Fd(1n, m1, c)), hcg)
      +c2 = dec.and8_2(Hp.V.own(x, st1, c), Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)),
        Bool.not(Hp.Fl(m1, c, Mc.F.static())), U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st1, Hp.Fd(1n, m1, c)), hcg)
      +c3 = dec.and8_3(Hp.V.own(x, st1, c), Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)),
        Bool.not(Hp.Fl(m1, c, Mc.F.static())), U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st1, Hp.Fd(1n, m1, c)), hcg)
      +c4 = dec.and8_4(Hp.V.own(x, st1, c), Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)),
        Bool.not(Hp.Fl(m1, c, Mc.F.static())), U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st1, Hp.Fd(1n, m1, c)), hcg)
      +c5 = dec.and8_5(Hp.V.own(x, st1, c), Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)),
        Bool.not(Hp.Fl(m1, c, Mc.F.static())), U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st1, Hp.Fd(1n, m1, c)), hcg)
      +c6 = dec.and8_6(Hp.V.own(x, st1, c), Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)),
        Bool.not(Hp.Fl(m1, c, Mc.F.static())), U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st1, Hp.Fd(1n, m1, c)), hcg)
      +c7 = dec.and8_7(Hp.V.own(x, st1, c), Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)),
        Bool.not(Hp.Fl(m1, c, Mc.F.static())), U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st1, Hp.Fd(1n, m1, c)), hcg)
      +c8 = dec.and8_8(Hp.V.own(x, st1, c), Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)),
        Bool.not(Hp.Fl(m1, c, Mc.F.static())), U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st1, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st1, Hp.Fd(1n, m1, c)), hcg)
      +e0 = dec.v_same_fd0(m1, m2, c, hsc)
      +e2 = dec.v_same_fd2(m1, m2, c, hsc)
      +ep = dec.arg_ptrs(m1, c, dec.u32_eq_ok(Hp.Tg(m1, c), Mc.K.arg(), c4), hnbc)
      +hap2 = Equal.trans(Bool, Hp.Agree(Hp.V.cells.ptrs([Hp.Fd(2n, m1, c)], st1), m1, m2),
        Hp.Agree(Hp.V.cells.ptrs(Hp.Ptrs(m1, c), st1), m1, m2), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.Agree(Hp.V.cells.ptrs(z, st1), m1, m2),
          [Hp.Fd(2n, m1, c)], Hp.Ptrs(m1, c), Equal.sym(List<&2, U32>, Hp.Ptrs(m1, c), [Hp.Fd(2n, m1, c)], ep)), hap)
      +ha2 = Equal.trans(Bool, Hp.Agree(Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), m1, m2),
        Hp.Agree(List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), []), m1, m2), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.Agree(z, m1, m2),
          Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), []),
          Equal.sym(List<&2, U32>, List.append(&2, U32, Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)), []), Hp.V.cells(g, m1, Hp.Fd(2n, m1, c)),
            dec.app_nil(U32, Hp.V.cells(g, m1, Hp.Fd(2n, m1, c))))), hap2)
      +c1b = Equal.trans(Bool, Hp.V.own(x, st2, c), Hp.V.own(x, st1, c), True{},
        Equal.cong(U32, Bool, z => Bool.and(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, z)), Lg.St.next(st2), Lg.St.next(st1), enx), c1)
      +c2b = Equal.trans(Bool, Cr.Cir.is_cell(c, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
        Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)), True{},
        Equal.trans(Bool,
          Cr.Cir.is_cell(c, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
          Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st2), Lg.St.next(st2)),
          Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)),
          Equal.cong(U32, Bool, z => Cr.Cir.is_cell(c, z, Lg.St.first(st2), Lg.St.next(st2)), Lg.St.image(st2), Lg.St.image(st1), eim),
          Equal.trans(Bool,
            Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st2), Lg.St.next(st2)),
            Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st2)),
            Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), Lg.St.next(st1)),
            Equal.cong(U32, Bool, z => Cr.Cir.is_cell(c, Lg.St.image(st1), z, Lg.St.next(st2)), Lg.St.first(st2), Lg.St.first(st1), efi),
            Equal.cong(U32, Bool, z => Cr.Cir.is_cell(c, Lg.St.image(st1), Lg.St.first(st1), z), Lg.St.next(st2), Lg.St.next(st1), enx))), c2)
      +c3b = Equal.trans(Bool, Bool.not(Hp.Fl(m2, c, Mc.F.static())), Bool.not(Hp.Fl(m1, c, Mc.F.static())), True{},
        Equal.cong(U32, Bool, z => Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)), Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), e0), c3)
      +c4b = Equal.trans(Bool, U32.is_eq(Hp.Tg(m2, c), Mc.K.arg()), U32.is_eq(Hp.Tg(m1, c), Mc.K.arg()), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(U32.and(z, 63), Mc.K.arg()), Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), e0), c4)
      +c5b = Equal.trans(Bool, U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(Hp.V.ag.q(ag))), U32.is_eq(Hp.Qn(m1, c), Mc.Img.quan(Hp.V.ag.q(ag))), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(U32.and(U32.shrn(z, 6n), 3), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), e0), c5)
      +c6b = Equal.trans(Bool, Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.beq(Hp.Fl(m1, c, Mc.F.known()), Hp.V.ag.k(ag)), True{},
        Equal.cong(U32, Bool, z => Hp.V.beq(U32.is_ne(U32.and(z, Mc.F.known()), 0), Hp.V.ag.k(ag)), Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), e0), c6)
      +c7b = Equal.trans(Bool, Hp.V.held.at(x, st2, Hp.Fd(2n, m2, c), 0n, Hp.V.ag.t(ag)), Hp.V.held.at(x, st2, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag)), True{},
        Equal.cong(U32, Bool, z => Hp.V.held.at(x, st2, z, 0n, Hp.V.ag.t(ag)), Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c), e2),
        dec.v_held_at_frame(x, st1, st2, Hp.Fd(2n, m1, c), 0n, Hp.V.ag.t(ag), enx, ha2, c7))
      +c8b = Equal.trans(Bool, Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m2, c)), Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m1, c)), True{},
        Equal.cong(U32, Bool, z => Hp.Chs.go(rest, x, st2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c), e1),
        dec.chs_go_frame(rest, x, st1, st2, Hp.Fd(1n, m1, c), enx, efi, eim, har, hcr1, hnbr, c8))
      dec.and8_i(Hp.V.own(x, st2, c), Cr.Cir.is_cell(c, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
        Bool.not(Hp.Fl(m2, c, Mc.F.static())), U32.is_eq(Hp.Tg(m2, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st2, Hp.Fd(2n, m2, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m2, c)),
        c1b, c2b, c3b, c4b, c5b, c6b, c7b, c8b)

def dec.chs_all_frame(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +enx: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +efi: {Lg.St.first(st2) == Lg.St.first(st1) : U32},
  +eim: {Lg.St.image(st2) == Lg.St.image(st1) : U32},
  +ha: {Hp.Agree(Hp.Chs.cells(chs, st1), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hc1: {dec.fd1_agree(Hp.Chs.nodes(chs, Lg.St.cells(st1)), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hnb: {dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st1)), Lg.St.cells(st1)) == True{} : Bool},
  +hca: {Hp.Chs.all(chs, x, st1) == True{} : Bool}) -> {Hp.Chs.all(chs, x, st2) == True{} : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +m1 = Lg.St.cells(st1)
      +m2 = Lg.St.cells(st2)
      +ha2 = Equal.trans(Bool,
        Bool.and(Hp.Agree(Hp.Chs.cells.go(as, st1, c), m1, m2), Hp.Agree(Hp.Chs.cells(rest, st1), m1, m2)),
        Hp.Agree(List.append(&2, U32, Hp.Chs.cells.go(as, st1, c), Hp.Chs.cells(rest, st1)), m1, m2), True{},
        Equal.sym(Bool,
          Hp.Agree(List.append(&2, U32, Hp.Chs.cells.go(as, st1, c), Hp.Chs.cells(rest, st1)), m1, m2),
          Bool.and(Hp.Agree(Hp.Chs.cells.go(as, st1, c), m1, m2), Hp.Agree(Hp.Chs.cells(rest, st1), m1, m2)),
          dec.agree_app(Hp.Chs.cells.go(as, st1, c), Hp.Chs.cells(rest, st1), m1, m2)), ha)
      +hc2 = Equal.trans(Bool,
        Bool.and(dec.fd1_agree(Hp.Chs.nodes.go(as, m1, c), m1, m2), dec.fd1_agree(Hp.Chs.nodes(rest, m1), m1, m2)),
        dec.fd1_agree(List.append(&2, U32, Hp.Chs.nodes.go(as, m1, c), Hp.Chs.nodes(rest, m1)), m1, m2), True{},
        Equal.sym(Bool,
          dec.fd1_agree(List.append(&2, U32, Hp.Chs.nodes.go(as, m1, c), Hp.Chs.nodes(rest, m1)), m1, m2),
          Bool.and(dec.fd1_agree(Hp.Chs.nodes.go(as, m1, c), m1, m2), dec.fd1_agree(Hp.Chs.nodes(rest, m1), m1, m2)),
          dec.fd1_agree_app(Hp.Chs.nodes.go(as, m1, c), Hp.Chs.nodes(rest, m1), m1, m2)), hc1)
      +hnb2 = Equal.trans(Bool,
        Bool.and(dec.all_nobuild(Hp.Chs.nodes.go(as, m1, c), m1), dec.all_nobuild(Hp.Chs.nodes(rest, m1), m1)),
        dec.all_nobuild(List.append(&2, U32, Hp.Chs.nodes.go(as, m1, c), Hp.Chs.nodes(rest, m1)), m1), True{},
        Equal.sym(Bool,
          dec.all_nobuild(List.append(&2, U32, Hp.Chs.nodes.go(as, m1, c), Hp.Chs.nodes(rest, m1)), m1),
          Bool.and(dec.all_nobuild(Hp.Chs.nodes.go(as, m1, c), m1), dec.all_nobuild(Hp.Chs.nodes(rest, m1), m1)),
          dec.all_nobuild_app(Hp.Chs.nodes.go(as, m1, c), Hp.Chs.nodes(rest, m1), m1)), hnb)
      K.bool.and_i(Hp.Chs.go(as, x, st2, c), Hp.Chs.all(rest, x, st2),
        dec.chs_go_frame(as, x, st1, st2, c, enx, efi, eim,
          K.bool.and_l(Hp.Agree(Hp.Chs.cells.go(as, st1, c), m1, m2), Hp.Agree(Hp.Chs.cells(rest, st1), m1, m2), ha2),
          K.bool.and_l(dec.fd1_agree(Hp.Chs.nodes.go(as, m1, c), m1, m2), dec.fd1_agree(Hp.Chs.nodes(rest, m1), m1, m2), hc2),
          K.bool.and_l(dec.all_nobuild(Hp.Chs.nodes.go(as, m1, c), m1), dec.all_nobuild(Hp.Chs.nodes(rest, m1), m1), hnb2),
          K.bool.and_l(Hp.Chs.go(as, x, st1, c), Hp.Chs.all(rest, x, st1), hca)),
        dec.chs_all_frame(rest, x, st1, st2, enx, efi, eim,
          K.bool.and_r(Hp.Agree(Hp.Chs.cells.go(as, st1, c), m1, m2), Hp.Agree(Hp.Chs.cells(rest, st1), m1, m2), ha2),
          K.bool.and_r(dec.fd1_agree(Hp.Chs.nodes.go(as, m1, c), m1, m2), dec.fd1_agree(Hp.Chs.nodes(rest, m1), m1, m2), hc2),
          K.bool.and_r(dec.all_nobuild(Hp.Chs.nodes.go(as, m1, c), m1), dec.all_nobuild(Hp.Chs.nodes(rest, m1), m1), hnb2),
          K.bool.and_r(Hp.Chs.go(as, x, st1, c), Hp.Chs.all(rest, x, st1), hca)))

def dec.chs_frame(+chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +enx: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +efi: {Lg.St.first(st2) == Lg.St.first(st1) : U32},
  +eim: {Lg.St.image(st2) == Lg.St.image(st1) : U32},
  +ha: {Hp.Agree(Hp.Chs.cells(chs, st1), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hc1: {dec.fd1_agree(Hp.Chs.nodes(chs, Lg.St.cells(st1)), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hnb: {dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st1)), Lg.St.cells(st1)) == True{} : Bool},
  +hchs: {Hp.Chs(chs, x, st1) == True{} : Bool}) -> {Hp.Chs(chs, x, st2) == True{} : Bool}:
  +m1 = Lg.St.cells(st1)
  +m2 = Lg.St.cells(st2)
  +hca = K.bool.and_l(Hp.Chs.all(chs, x, st1), Hp.V.nodup(Hp.Chs.nodes(chs, m1)), hchs)
  +hnd = K.bool.and_r(Hp.Chs.all(chs, x, st1), Hp.V.nodup(Hp.Chs.nodes(chs, m1)), hchs)
  K.bool.and_i(Hp.Chs.all(chs, x, st2), Hp.V.nodup(Hp.Chs.nodes(chs, m2)),
    dec.chs_all_frame(chs, x, st1, st2, enx, efi, eim, ha, hc1, hnb, hca),
    Equal.trans(Bool, Hp.V.nodup(Hp.Chs.nodes(chs, m2)), Hp.V.nodup(Hp.Chs.nodes(chs, m1)), True{},
      Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), Hp.Chs.nodes(chs, m2), Hp.Chs.nodes(chs, m1),
        dec.chs_nodes_agree(chs, m1, m2, hc1)), hnd))

def dec.v_held_agree(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +enx: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +esp: {Lg.St.reg(st2, Mc.R.sp()) == Lg.St.reg(st1, Mc.R.sp()) : U32},
  +ha: {Hp.Agree(Hp.V.held(st1, rs, fs, chs), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hf1: {dec.fd1_agree(Hp.Frs.nodes(fs, Lg.St.cells(st1), Lg.St.reg(st1, Mc.R.sp())), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hc1: {dec.fd1_agree(Hp.Chs.nodes(chs, Lg.St.cells(st1)), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool}) ->
  {Hp.V.held(st2, rs, fs, chs) == Hp.V.held(st1, rs, fs, chs) : List<&2, U32>}:
  +m1 = Lg.St.cells(st1)
  +m2 = Lg.St.cells(st2)
  +sp1 = Lg.St.reg(st1, Mc.R.sp())
  +ha1 = Equal.trans(Bool,
    Bool.and(Hp.Agree(Hp.Rts.cells(rs, st1), m1, m2), Hp.Agree(List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1)), m1, m2)),
    Hp.Agree(Hp.V.held(st1, rs, fs, chs), m1, m2), True{},
    Equal.sym(Bool, Hp.Agree(Hp.V.held(st1, rs, fs, chs), m1, m2),
      Bool.and(Hp.Agree(Hp.Rts.cells(rs, st1), m1, m2), Hp.Agree(List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1)), m1, m2)),
      dec.agree_app(Hp.Rts.cells(rs, st1), List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1)), m1, m2)), ha)
  +ha_r = K.bool.and_l(Hp.Agree(Hp.Rts.cells(rs, st1), m1, m2), Hp.Agree(List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1)), m1, m2), ha1)
  +ha_fc = Equal.trans(Bool,
    Bool.and(Hp.Agree(Hp.Frs.cells(fs, st1, sp1), m1, m2), Hp.Agree(Hp.Chs.cells(chs, st1), m1, m2)),
    Hp.Agree(List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1)), m1, m2), True{},
    Equal.sym(Bool, Hp.Agree(List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1)), m1, m2),
      Bool.and(Hp.Agree(Hp.Frs.cells(fs, st1, sp1), m1, m2), Hp.Agree(Hp.Chs.cells(chs, st1), m1, m2)),
      dec.agree_app(Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1), m1, m2)),
    K.bool.and_r(Hp.Agree(Hp.Rts.cells(rs, st1), m1, m2), Hp.Agree(List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1)), m1, m2), ha1))
  +er = dec.rts_cells_agree(rs, st1, st2, enx, ha_r)
  +ef = dec.frs_cells_agree(fs, st1, st2, sp1, enx, K.bool.and_l(Hp.Agree(Hp.Frs.cells(fs, st1, sp1), m1, m2), Hp.Agree(Hp.Chs.cells(chs, st1), m1, m2), ha_fc), hf1)
  +ec = dec.chs_cells_agree(chs, st1, st2, enx, K.bool.and_r(Hp.Agree(Hp.Frs.cells(fs, st1, sp1), m1, m2), Hp.Agree(Hp.Chs.cells(chs, st1), m1, m2), ha_fc), hc1)
  %Equal.sym(U32, Lg.St.reg(st2, Mc.R.sp()), sp1, esp) :
    {List.append(&2, U32, Hp.Rts.cells(rs, st2), List.append(&2, U32, Hp.Frs.cells(fs, st2, _), Hp.Chs.cells(chs, st2))) ==
      Hp.V.held(st1, rs, fs, chs) : List<&2, U32>}
  Equal.trans(List<&2, U32>,
    List.append(&2, U32, Hp.Rts.cells(rs, st2), List.append(&2, U32, Hp.Frs.cells(fs, st2, sp1), Hp.Chs.cells(chs, st2))),
    List.append(&2, U32, Hp.Rts.cells(rs, st1), List.append(&2, U32, Hp.Frs.cells(fs, st2, sp1), Hp.Chs.cells(chs, st2))),
    List.append(&2, U32, Hp.Rts.cells(rs, st1), List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1))),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, List.append(&2, U32, Hp.Frs.cells(fs, st2, sp1), Hp.Chs.cells(chs, st2))),
      Hp.Rts.cells(rs, st2), Hp.Rts.cells(rs, st1), er),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Rts.cells(rs, st1), z),
      List.append(&2, U32, Hp.Frs.cells(fs, st2, sp1), Hp.Chs.cells(chs, st2)),
      List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1)),
      Equal.trans(List<&2, U32>,
        List.append(&2, U32, Hp.Frs.cells(fs, st2, sp1), Hp.Chs.cells(chs, st2)),
        List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st2)),
        List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.cells(chs, st2)),
          Hp.Frs.cells(fs, st2, sp1), Hp.Frs.cells(fs, st1, sp1), ef),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), z),
          Hp.Chs.cells(chs, st2), Hp.Chs.cells(chs, st1), ec))))

# Closure of V.held under Ptrs
# ----------------------------

def dec.rts_cells_closed(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +p: U32, +w: U32,
  +hr: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hm: {K.Mem(Hp.Rts.cells(rs, st), p) == True{} : Bool},
  +hpw: {K.Mem(Hp.Ptrs(Lg.St.cells(st), p), w) == True{} : Bool}) ->
  {K.Mem(Hp.Rts.cells(rs, st), w) == True{} : Bool}:
  match rs:
    case Nil{}:
      K.bool.tf({False{} == True{} : Bool}, Equal.sym(Bool, False{}, True{}, hm))
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      +hm2 = Equal.trans(Bool, Bool.or(K.Mem(Hp.V.cells(g, m, c), p), K.Mem(Hp.Rts.cells(rest, st), p)),
        K.Mem(List.append(&2, U32, Hp.V.cells(g, m, c), Hp.Rts.cells(rest, st)), p), True{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, Hp.V.cells(g, m, c), Hp.Rts.cells(rest, st)), p),
          Bool.or(K.Mem(Hp.V.cells(g, m, c), p), K.Mem(Hp.Rts.cells(rest, st), p)),
          dec.mem_app(Hp.V.cells(g, m, c), Hp.Rts.cells(rest, st), p)), hm)
      +hh = dec.and4_3(Bool.or(Hp.V.own(x, st, c), Hp.V.img(x, m, c)),
        Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), Hp.V.held.at(x, st, c, d, t), Hp.Rts(rest, x, st), hr)
      +hrest = dec.and4_4(Bool.or(Hp.V.own(x, st, c), Hp.V.img(x, m, c)),
        Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), Hp.V.held.at(x, st, c, d, t), Hp.Rts(rest, x, st), hr)
      Equal.trans(Bool, K.Mem(List.append(&2, U32, Hp.V.cells(g, m, c), Hp.Rts.cells(rest, st)), w),
        Bool.or(K.Mem(Hp.V.cells(g, m, c), w), K.Mem(Hp.Rts.cells(rest, st), w)), True{},
        dec.mem_app(Hp.V.cells(g, m, c), Hp.Rts.cells(rest, st), w),
        K.bool.case(K.Mem(Hp.V.cells(g, m, c), p), {Bool.or(K.Mem(Hp.V.cells(g, m, c), w), K.Mem(Hp.Rts.cells(rest, st), w)) == True{} : Bool},
          hl => K.bool.or_l(K.Mem(Hp.V.cells(g, m, c), w), K.Mem(Hp.Rts.cells(rest, st), w),
            dec.v_is_elim(Hp.V.at(x, st, c, d), t, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(g, m, c, d), hh),
              {K.Mem(Hp.V.cells(g, m, c), w) == True{} : Bool}, u => hu => _ => dec.v_cells_closed(g, x, m, c, d, u, p, w, hu, hl, hpw))),
          hnl => K.bool.or_r(K.Mem(Hp.V.cells(g, m, c), w), K.Mem(Hp.Rts.cells(rest, st), w),
            dec.rts_cells_closed(rest, x, st, p, w, hrest, dec.or_fr_t(K.Mem(Hp.V.cells(g, m, c), p), K.Mem(Hp.Rts.cells(rest, st), p), hnl, hm2), hpw))))

def dec.frs_cells_closed_1(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +d: Nat, +a: Bk.Term, +p: U32, +w: U32,
  +ep: {Hp.Ptrs(Lg.St.cells(st), c) == [Hp.Fd(2n, Lg.St.cells(st), c)] : List<&2, U32>},
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), d, a) == True{} : Bool},
  +hm: {Bool.or(U32.is_eq(c, p), K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), p)) == True{} : Bool},
  +hpw: {K.Mem(Hp.Ptrs(Lg.St.cells(st), p), w) == True{} : Bool}) ->
  {K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), w) == True{} : Bool}:
  +g = U32.to_nat(Lg.St.next(st))
  +m = Lg.St.cells(st)
  %Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [Hp.Fd(2n, m, c)], ep) :
    {K.Mem(Hp.V.cells.ptrs(_, st), w) == True{} : Bool}
  +c2 = Hp.Fd(2n, m, c)
  +hs2 = Hp.V.cells(g, m, c2)
  +hm2 = Equal.trans(Bool, Bool.or(U32.is_eq(c, p), K.Mem(List.append(&2, U32, hs2, []), p)),
    Bool.or(U32.is_eq(c, p), K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), p)), True{},
    Equal.cong(List<&2, U32>, Bool, z => Bool.or(U32.is_eq(c, p), K.Mem(Hp.V.cells.ptrs(z, st), p)),
      [c2], Hp.Ptrs(m, c), Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [c2], ep)), hm)
  +hw2 = K.bool.case(U32.is_eq(c, p), {K.Mem(hs2, w) == True{} : Bool},
    heq => (
      +ecp = dec.u32_eq_ok(c, p, heq)
      +hpw2 = Equal.trans(Bool, K.Mem([c2], w), K.Mem(Hp.Ptrs(m, p), w), True{},
        Equal.trans(Bool, K.Mem([c2], w), K.Mem(Hp.Ptrs(m, c), w), K.Mem(Hp.Ptrs(m, p), w),
          Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, w), [c2], Hp.Ptrs(m, c), Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [c2], ep)),
          Equal.cong(U32, Bool, z => K.Mem(Hp.Ptrs(m, z), w), c, p, ecp)), hpw)
      +ew2 = dec.or_fl_t(U32.is_eq(c2, w), False{}, {==}, hpw2)
      Equal.trans(Bool, K.Mem(hs2, w), K.Mem(hs2, c2), True{},
        Equal.cong(U32, Bool, z => K.Mem(hs2, z), w, c2, Equal.sym(U32, c2, w, dec.u32_eq_ok(c2, w, ew2))),
        dec.v_is_elim(Hp.V.at(x, st, c2, d), a,
          K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c2, d), a), Hp.V.rc(g, m, c2, d), ha),
          {K.Mem(hs2, c2) == True{} : Bool}, u => hu => _ => dec.v_cells_head(g, x, m, c2, d, u, hu)))),
    hne => (
      +hmp = Equal.trans(Bool, K.Mem(hs2, p), K.Mem(List.append(&2, U32, hs2, []), p), True{},
        Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, p), hs2, List.append(&2, U32, hs2, []),
          Equal.sym(List<&2, U32>, List.append(&2, U32, hs2, []), hs2, dec.app_nil(U32, hs2))),
        dec.or_fr_t(U32.is_eq(c, p), K.Mem(List.append(&2, U32, hs2, []), p), hne, hm2))
      dec.v_is_elim(Hp.V.at(x, st, c2, d), a,
        K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c2, d), a), Hp.V.rc(g, m, c2, d), ha),
        {K.Mem(hs2, w) == True{} : Bool}, u => hu => _ => dec.v_cells_closed(g, x, m, c2, d, u, p, w, hu, hmp, hpw))))
  Equal.trans(Bool, K.Mem(List.append(&2, U32, hs2, []), w), K.Mem(hs2, w), True{},
    Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, w), List.append(&2, U32, hs2, []), hs2, dec.app_nil(U32, hs2)), hw2)

def dec.frs_cells_closed_one(k: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +a: Bk.Term, +b: Bk.Term, +p: U32, +w: U32,
  +htg: {Hp.Tg(Lg.St.cells(st), c) == A.FK.tag(k) : U32},
  +hnb: {Hp.Fl(Lg.St.cells(st), c, Mc.F.build()) == False{} : Bool},
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), Hp.V.FK.depth(k), a) == True{} : Bool},
  +hb: {Hp.V.frame.b(k, x, st, Hp.Fd(3n, Lg.St.cells(st), c), b) == True{} : Bool},
  +hm: {Bool.or(U32.is_eq(c, p), K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), p)) == True{} : Bool},
  +hpw: {K.Mem(Hp.Ptrs(Lg.St.cells(st), p), w) == True{} : Bool}) ->
  {K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), w) == True{} : Bool}:
  match k:
    case A.FK.rwt{}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      +ep = dec.fk_mask_rwt(A.FK.rwt{}, m, c, htg, hnb)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)], ep) :
        {K.Mem(Hp.V.cells.ptrs(_, st), w) == True{} : Bool}
      +hm2 = Equal.trans(Bool, Bool.or(U32.is_eq(c, p), K.Mem(Hp.V.cells.ptrs([Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)], st), p)),
        Bool.or(U32.is_eq(c, p), K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), p)), True{},
        Equal.cong(List<&2, U32>, Bool, z => Bool.or(U32.is_eq(c, p), K.Mem(Hp.V.cells.ptrs(z, st), p)),
          [Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)], Hp.Ptrs(m, c), Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)], ep)), hm)
      +c2 = Hp.Fd(2n, m, c)
      +c3 = Hp.Fd(3n, m, c)
      +hs2 = Hp.V.cells(g, m, c2)
      +hs3 = Hp.V.cells(g, m, c3)
      +hgoal = K.bool.case(U32.is_eq(c, p), {Bool.or(K.Mem(hs2, w), K.Mem(hs3, w)) == True{} : Bool},
        heq => (
          +ecp = dec.u32_eq_ok(c, p, heq)
          +hpw2 = Equal.trans(Bool, K.Mem([c2, c3], w), K.Mem(Hp.Ptrs(m, p), w), True{},
            Equal.trans(Bool, K.Mem([c2, c3], w), K.Mem(Hp.Ptrs(m, c), w), K.Mem(Hp.Ptrs(m, p), w),
              Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, w), [c2, c3], Hp.Ptrs(m, c), Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [c2, c3], ep)),
              Equal.cong(U32, Bool, z => K.Mem(Hp.Ptrs(m, z), w), c, p, ecp)), hpw)
          K.bool.case(U32.is_eq(c2, w), {Bool.or(K.Mem(hs2, w), K.Mem(hs3, w)) == True{} : Bool},
            ew2 => K.bool.or_l(K.Mem(hs2, w), K.Mem(hs3, w),
              Equal.trans(Bool, K.Mem(hs2, w), K.Mem(hs2, c2), True{},
                Equal.cong(U32, Bool, z => K.Mem(hs2, z), w, c2, Equal.sym(U32, c2, w, dec.u32_eq_ok(c2, w, ew2))),
                dec.v_is_elim(Hp.V.at(x, st, c2, 2n), a, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c2, 2n), a), Hp.V.rc(g, m, c2, 2n), ha),
                  {K.Mem(hs2, c2) == True{} : Bool}, u => hu => _ => dec.v_cells_head(g, x, m, c2, 2n, u, hu)))),
            hnw2 => (
              +ew3 = dec.or_fl_t(U32.is_eq(c3, w), False{}, {==}, dec.or_fr_t(U32.is_eq(c2, w), K.Mem([c3], w), hnw2, hpw2))
              K.bool.or_r(K.Mem(hs2, w), K.Mem(hs3, w),
                Equal.trans(Bool, K.Mem(hs3, w), K.Mem(hs3, c3), True{},
                  Equal.cong(U32, Bool, z => K.Mem(hs3, z), w, c3, Equal.sym(U32, c3, w, dec.u32_eq_ok(c3, w, ew3))),
                  dec.v_is_elim(Hp.V.at(x, st, c3, 0n), b, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c3, 0n), b), Hp.V.rc(g, m, c3, 0n), hb),
                    {K.Mem(hs3, c3) == True{} : Bool}, u => hu => _ => dec.v_cells_head(g, x, m, c3, 0n, u, hu))))))),
        hne => (
          +hmp = dec.or_fr_t(U32.is_eq(c, p), K.Mem(Hp.V.cells.ptrs([c2, c3], st), p), hne, hm2)
          +hmp2 = Equal.trans(Bool, Bool.or(K.Mem(hs2, p), K.Mem(List.append(&2, U32, hs3, []), p)),
            K.Mem(List.append(&2, U32, hs2, List.append(&2, U32, hs3, [])), p), True{},
            Equal.sym(Bool, K.Mem(List.append(&2, U32, hs2, List.append(&2, U32, hs3, [])), p),
              Bool.or(K.Mem(hs2, p), K.Mem(List.append(&2, U32, hs3, []), p)),
              dec.mem_app(hs2, List.append(&2, U32, hs3, []), p)), hmp)
          K.bool.case(K.Mem(hs2, p), {Bool.or(K.Mem(hs2, w), K.Mem(hs3, w)) == True{} : Bool},
            hl => K.bool.or_l(K.Mem(hs2, w), K.Mem(hs3, w),
              dec.v_is_elim(Hp.V.at(x, st, c2, 2n), a, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c2, 2n), a), Hp.V.rc(g, m, c2, 2n), ha),
                {K.Mem(hs2, w) == True{} : Bool}, u => hu => _ => dec.v_cells_closed(g, x, m, c2, 2n, u, p, w, hu, hl, hpw))),
            hnl => (
              +hr = Equal.trans(Bool, K.Mem(hs3, p), K.Mem(List.append(&2, U32, hs3, []), p), True{},
                Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, p), hs3, List.append(&2, U32, hs3, []),
                  Equal.sym(List<&2, U32>, List.append(&2, U32, hs3, []), hs3, dec.app_nil(U32, hs3))),
                dec.or_fr_t(K.Mem(hs2, p), K.Mem(List.append(&2, U32, hs3, []), p), hnl, hmp2))
              K.bool.or_r(K.Mem(hs2, w), K.Mem(hs3, w),
                dec.v_is_elim(Hp.V.at(x, st, c3, 0n), b, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c3, 0n), b), Hp.V.rc(g, m, c3, 0n), hb),
                  {K.Mem(hs3, w) == True{} : Bool}, u => hu => _ => dec.v_cells_closed(g, x, m, c3, 0n, u, p, w, hu, hr, hpw)))))))
      Equal.trans(Bool, K.Mem(List.append(&2, U32, hs2, List.append(&2, U32, hs3, [])), w),
        Bool.or(K.Mem(hs2, w), K.Mem(List.append(&2, U32, hs3, []), w)), True{},
        dec.mem_app(hs2, List.append(&2, U32, hs3, []), w),
        Equal.trans(Bool, Bool.or(K.Mem(hs2, w), K.Mem(List.append(&2, U32, hs3, []), w)),
          Bool.or(K.Mem(hs2, w), K.Mem(hs3, w)), True{},
          Equal.cong(List<&2, U32>, Bool, z => Bool.or(K.Mem(hs2, w), K.Mem(z, w)), List.append(&2, U32, hs3, []), hs3, dec.app_nil(U32, hs3)), hgoal))
    case A.FK.arg{}:
      dec.frs_cells_closed_1(x, st, c, 0n, a, p, w, dec.fk_mask_rwt(A.FK.arg{}, Lg.St.cells(st), c, htg, hnb), ha, hm, hpw)
    case A.FK.val{}:
      dec.frs_cells_closed_1(x, st, c, 0n, a, p, w, dec.fk_mask_rwt(A.FK.val{}, Lg.St.cells(st), c, htg, hnb), ha, hm, hpw)
    case A.FK.fun{}:
      dec.frs_cells_closed_1(x, st, c, 0n, a, p, w, dec.fk_mask_rwt(A.FK.fun{}, Lg.St.cells(st), c, htg, hnb), ha, hm, hpw)
    case A.FK.let{}:
      dec.frs_cells_closed_1(x, st, c, 1n, a, p, w, dec.fk_mask_rwt(A.FK.let{}, Lg.St.cells(st), c, htg, hnb), ha, hm, hpw)
    case A.FK.tupb{}:
      dec.frs_cells_closed_1(x, st, c, 0n, a, p, w, dec.fk_mask_rwt(A.FK.tupb{}, Lg.St.cells(st), c, htg, hnb), ha, hm, hpw)
    case A.FK.tupa{}:
      dec.frs_cells_closed_1(x, st, c, 0n, a, p, w, dec.fk_mask_rwt(A.FK.tupa{}, Lg.St.cells(st), c, htg, hnb), ha, hm, hpw)
    case A.FK.minb{}:
      dec.frs_cells_closed_1(x, st, c, 0n, a, p, w, dec.fk_mask_rwt(A.FK.minb{}, Lg.St.cells(st), c, htg, hnb), ha, hm, hpw)
    case A.FK.mina{}:
      dec.frs_cells_closed_1(x, st, c, 0n, a, p, w, dec.fk_mask_rwt(A.FK.mina{}, Lg.St.cells(st), c, htg, hnb), ha, hm, hpw)

def dec.frs_cells_closed(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +p: U32, +w: U32,
  +hfg: {Hp.Frs.go(fs, x, st, c) == True{} : Bool},
  +hnb: {dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st), c), Lg.St.cells(st)) == True{} : Bool},
  +hm: {K.Mem(Hp.Frs.cells(fs, st, c), p) == True{} : Bool},
  +hpw: {K.Mem(Hp.Ptrs(Lg.St.cells(st), p), w) == True{} : Bool}) ->
  {K.Mem(Hp.Frs.cells(fs, st, c), w) == True{} : Bool}:
  match fs:
    case Nil{}:
      K.bool.tf({False{} == True{} : Bool}, Equal.sym(Bool, False{}, True{}, hm))
    case Con{A.AF{+kind, +q, +k, +a, +b}, +rest}:
      +m = Lg.St.cells(st)
      +hnbc = K.bool.not_t(Hp.Fl(m, c, Mc.F.build()),
        K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), dec.all_nobuild(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), m), hnb))
      +hnbr = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())), dec.all_nobuild(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), m), hnb)
      +hfr = dec.and4_3(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Hp.V.frame(x, st, c, A.AF{kind, q, k, a, b}), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfg)
      +hrest = dec.and4_4(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Hp.V.frame(x, st, c, A.AF{kind, q, k, a, b}), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfg)
      +htg = dec.u32_eq_ok(Hp.Tg(m, c), A.FK.tag(kind),
        dec.and6_2(Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)),
          U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
          Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b), hfr))
      +ha = dec.and6_5(Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b), hfr)
      +hb = dec.and6_6(Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b), hfr)
      +cp = Hp.V.cells.ptrs(Hp.Ptrs(m, c), st)
      +cr = Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))
      K.bool.or_r(U32.is_eq(c, w), K.Mem(List.append(&2, U32, cp, cr), w),
        Equal.trans(Bool, K.Mem(List.append(&2, U32, cp, cr), w), Bool.or(K.Mem(cp, w), K.Mem(cr, w)), True{},
          dec.mem_app(cp, cr, w),
          K.bool.case(U32.is_eq(c, p), {Bool.or(K.Mem(cp, w), K.Mem(cr, w)) == True{} : Bool},
            heq => K.bool.or_l(K.Mem(cp, w), K.Mem(cr, w),
              dec.frs_cells_closed_one(kind, x, st, c, a, b, p, w, htg, hnbc, ha, hb, K.bool.or_l(U32.is_eq(c, p), K.Mem(cp, p), heq), hpw)),
            hne => (
              +hmr = Equal.trans(Bool, Bool.or(K.Mem(cp, p), K.Mem(cr, p)), K.Mem(List.append(&2, U32, cp, cr), p), True{},
                Equal.sym(Bool, K.Mem(List.append(&2, U32, cp, cr), p), Bool.or(K.Mem(cp, p), K.Mem(cr, p)), dec.mem_app(cp, cr, p)),
                dec.or_fr_t(U32.is_eq(c, p), K.Mem(List.append(&2, U32, cp, cr), p), hne, hm))
              K.bool.case(K.Mem(cp, p), {Bool.or(K.Mem(cp, w), K.Mem(cr, w)) == True{} : Bool},
                hl => K.bool.or_l(K.Mem(cp, w), K.Mem(cr, w),
                  dec.frs_cells_closed_one(kind, x, st, c, a, b, p, w, htg, hnbc, ha, hb, K.bool.or_r(U32.is_eq(c, p), K.Mem(cp, p), hl), hpw)),
                hnl => K.bool.or_r(K.Mem(cp, w), K.Mem(cr, w),
                  dec.frs_cells_closed(rest, x, st, Hp.Fd(1n, m, c), p, w, hrest, hnbr, dec.or_fr_t(K.Mem(cp, p), K.Mem(cr, p), hnl, hmr), hpw)))))))

def dec.chs_cells_go_closed(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +p: U32, +w: U32,
  +hcg: {Hp.Chs.go(as, x, st, c) == True{} : Bool},
  +hnb: {dec.all_nobuild(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), Lg.St.cells(st)) == True{} : Bool},
  +hm: {K.Mem(Hp.Chs.cells.go(as, st, c), p) == True{} : Bool},
  +hpw: {K.Mem(Hp.Ptrs(Lg.St.cells(st), p), w) == True{} : Bool}) ->
  {K.Mem(Hp.Chs.cells.go(as, st, c), w) == True{} : Bool}:
  match as:
    case Nil{}:
      K.bool.tf({False{} == True{} : Bool}, Equal.sym(Bool, False{}, True{}, hm))
    case Con{+ag, +rest}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      +hnbc = K.bool.not_t(Hp.Fl(m, c, Mc.F.build()),
        K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), dec.all_nobuild(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), m), hnb))
      +hnbr = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())), dec.all_nobuild(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), m), hnb)
      +htg = dec.u32_eq_ok(Hp.Tg(m, c), Mc.K.arg(),
        dec.and8_4(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
          Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
          U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)),
          Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hcg))
      +ha = dec.and8_7(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hcg)
      +hrest = dec.and8_8(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hcg)
      +ep = dec.arg_ptrs(m, c, htg, hnbc)
      +c2 = Hp.Fd(2n, m, c)
      +hs2 = Hp.V.cells(g, m, c2)
      +cp = Hp.V.cells.ptrs(Hp.Ptrs(m, c), st)
      +cr = Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))
      +ecp = Equal.trans(List<&2, U32>, cp, List.append(&2, U32, hs2, []), hs2,
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st), Hp.Ptrs(m, c), [c2], ep), dec.app_nil(U32, hs2))
      K.bool.or_r(U32.is_eq(c, w), K.Mem(List.append(&2, U32, cp, cr), w),
        Equal.trans(Bool, K.Mem(List.append(&2, U32, cp, cr), w), Bool.or(K.Mem(cp, w), K.Mem(cr, w)), True{},
          dec.mem_app(cp, cr, w),
          K.bool.case(U32.is_eq(c, p), {Bool.or(K.Mem(cp, w), K.Mem(cr, w)) == True{} : Bool},
            heq => (
              +ecp2 = dec.u32_eq_ok(c, p, heq)
              +hpw2 = Equal.trans(Bool, K.Mem([c2], w), K.Mem(Hp.Ptrs(m, p), w), True{},
                Equal.trans(Bool, K.Mem([c2], w), K.Mem(Hp.Ptrs(m, c), w), K.Mem(Hp.Ptrs(m, p), w),
                  Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, w), [c2], Hp.Ptrs(m, c), Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [c2], ep)),
                  Equal.cong(U32, Bool, z => K.Mem(Hp.Ptrs(m, z), w), c, p, ecp2)), hpw)
              +ew2 = dec.or_fl_t(U32.is_eq(c2, w), False{}, {==}, hpw2)
              K.bool.or_l(K.Mem(cp, w), K.Mem(cr, w),
                Equal.trans(Bool, K.Mem(cp, w), K.Mem(hs2, w), True{}, Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, w), cp, hs2, ecp),
                  Equal.trans(Bool, K.Mem(hs2, w), K.Mem(hs2, c2), True{},
                    Equal.cong(U32, Bool, z => K.Mem(hs2, z), w, c2, Equal.sym(U32, c2, w, dec.u32_eq_ok(c2, w, ew2))),
                    dec.v_is_elim(Hp.V.at(x, st, c2, 0n), Hp.V.ag.t(ag),
                      K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c2, 0n), Hp.V.ag.t(ag)), Hp.V.rc(g, m, c2, 0n), ha),
                      {K.Mem(hs2, c2) == True{} : Bool}, u => hu => _ => dec.v_cells_head(g, x, m, c2, 0n, u, hu)))))),
            hne => (
              +hmr = Equal.trans(Bool, Bool.or(K.Mem(cp, p), K.Mem(cr, p)), K.Mem(List.append(&2, U32, cp, cr), p), True{},
                Equal.sym(Bool, K.Mem(List.append(&2, U32, cp, cr), p), Bool.or(K.Mem(cp, p), K.Mem(cr, p)), dec.mem_app(cp, cr, p)),
                dec.or_fr_t(U32.is_eq(c, p), K.Mem(List.append(&2, U32, cp, cr), p), hne, hm))
              K.bool.case(K.Mem(cp, p), {Bool.or(K.Mem(cp, w), K.Mem(cr, w)) == True{} : Bool},
                hl => (
                  +hl2 = Equal.trans(Bool, K.Mem(hs2, p), K.Mem(cp, p), True{},
                    Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, p), hs2, cp, Equal.sym(List<&2, U32>, cp, hs2, ecp)), hl)
                  K.bool.or_l(K.Mem(cp, w), K.Mem(cr, w),
                    Equal.trans(Bool, K.Mem(cp, w), K.Mem(hs2, w), True{}, Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, w), cp, hs2, ecp),
                      dec.v_is_elim(Hp.V.at(x, st, c2, 0n), Hp.V.ag.t(ag),
                        K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c2, 0n), Hp.V.ag.t(ag)), Hp.V.rc(g, m, c2, 0n), ha),
                        {K.Mem(hs2, w) == True{} : Bool}, u => hu => _ => dec.v_cells_closed(g, x, m, c2, 0n, u, p, w, hu, hl2, hpw))))),
                hnl => K.bool.or_r(K.Mem(cp, w), K.Mem(cr, w),
                  dec.chs_cells_go_closed(rest, x, st, Hp.Fd(1n, m, c), p, w, hrest, hnbr, dec.or_fr_t(K.Mem(cp, p), K.Mem(cr, p), hnl, hmr), hpw)))))))

def dec.chs_cells_closed(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +p: U32, +w: U32,
  +hca: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hnb: {dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st)), Lg.St.cells(st)) == True{} : Bool},
  +hm: {K.Mem(Hp.Chs.cells(chs, st), p) == True{} : Bool},
  +hpw: {K.Mem(Hp.Ptrs(Lg.St.cells(st), p), w) == True{} : Bool}) ->
  {K.Mem(Hp.Chs.cells(chs, st), w) == True{} : Bool}:
  match chs:
    case Nil{}:
      K.bool.tf({False{} == True{} : Bool}, Equal.sym(Bool, False{}, True{}, hm))
    case Con{Hp.Ch{+c, +as}, +rest}:
      +m = Lg.St.cells(st)
      +hnb2 = Equal.trans(Bool,
        Bool.and(dec.all_nobuild(Hp.Chs.nodes.go(as, m, c), m), dec.all_nobuild(Hp.Chs.nodes(rest, m), m)),
        dec.all_nobuild(List.append(&2, U32, Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m)), m), True{},
        Equal.sym(Bool,
          dec.all_nobuild(List.append(&2, U32, Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m)), m),
          Bool.and(dec.all_nobuild(Hp.Chs.nodes.go(as, m, c), m), dec.all_nobuild(Hp.Chs.nodes(rest, m), m)),
          dec.all_nobuild_app(Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m), m)), hnb)
      +hm2 = Equal.trans(Bool, Bool.or(K.Mem(Hp.Chs.cells.go(as, st, c), p), K.Mem(Hp.Chs.cells(rest, st), p)),
        K.Mem(List.append(&2, U32, Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st)), p), True{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st)), p),
          Bool.or(K.Mem(Hp.Chs.cells.go(as, st, c), p), K.Mem(Hp.Chs.cells(rest, st), p)),
          dec.mem_app(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), p)), hm)
      Equal.trans(Bool, K.Mem(List.append(&2, U32, Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st)), w),
        Bool.or(K.Mem(Hp.Chs.cells.go(as, st, c), w), K.Mem(Hp.Chs.cells(rest, st), w)), True{},
        dec.mem_app(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), w),
        K.bool.case(K.Mem(Hp.Chs.cells.go(as, st, c), p), {Bool.or(K.Mem(Hp.Chs.cells.go(as, st, c), w), K.Mem(Hp.Chs.cells(rest, st), w)) == True{} : Bool},
          hl => K.bool.or_l(K.Mem(Hp.Chs.cells.go(as, st, c), w), K.Mem(Hp.Chs.cells(rest, st), w),
            dec.chs_cells_go_closed(as, x, st, c, p, w,
              K.bool.and_l(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hca),
              K.bool.and_l(dec.all_nobuild(Hp.Chs.nodes.go(as, m, c), m), dec.all_nobuild(Hp.Chs.nodes(rest, m), m), hnb2), hl, hpw)),
          hnl => K.bool.or_r(K.Mem(Hp.Chs.cells.go(as, st, c), w), K.Mem(Hp.Chs.cells(rest, st), w),
            dec.chs_cells_closed(rest, x, st, p, w,
              K.bool.and_r(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hca),
              K.bool.and_r(dec.all_nobuild(Hp.Chs.nodes.go(as, m, c), m), dec.all_nobuild(Hp.Chs.nodes(rest, m), m), hnb2),
              dec.or_fr_t(K.Mem(Hp.Chs.cells.go(as, st, c), p), K.Mem(Hp.Chs.cells(rest, st), p), hnl, hm2), hpw))))

def dec.v_held_closed(+x: Hp.Cx, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +p: U32, +w: U32,
  +hr: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hf: {Hp.Frs(fs, x, st) == True{} : Bool},
  +hc: {Hp.Chs(chs, x, st) == True{} : Bool},
  +hnbf: {dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), Lg.St.cells(st)) == True{} : Bool},
  +hnbc: {dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st)), Lg.St.cells(st)) == True{} : Bool},
  +hm: {K.Mem(Hp.V.held(st, rs, fs, chs), p) == True{} : Bool},
  +hpw: {K.Mem(Hp.Ptrs(Lg.St.cells(st), p), w) == True{} : Bool}) ->
  {K.Mem(Hp.V.held(st, rs, fs, chs), w) == True{} : Bool}:
  +sp = Lg.St.reg(st, Mc.R.sp())
  +m = Lg.St.cells(st)
  +rc = Hp.Rts.cells(rs, st)
  +fc = Hp.Frs.cells(fs, st, sp)
  +cc = Hp.Chs.cells(chs, st)
  +hm1 = Equal.trans(Bool, Bool.or(K.Mem(rc, p), K.Mem(List.append(&2, U32, fc, cc), p)),
    K.Mem(Hp.V.held(st, rs, fs, chs), p), True{},
    Equal.sym(Bool, K.Mem(Hp.V.held(st, rs, fs, chs), p), Bool.or(K.Mem(rc, p), K.Mem(List.append(&2, U32, fc, cc), p)),
      dec.mem_app(rc, List.append(&2, U32, fc, cc), p)), hm)
  Equal.trans(Bool, K.Mem(Hp.V.held(st, rs, fs, chs), w), Bool.or(K.Mem(rc, w), K.Mem(List.append(&2, U32, fc, cc), w)), True{},
    dec.mem_app(rc, List.append(&2, U32, fc, cc), w),
    K.bool.case(K.Mem(rc, p), {Bool.or(K.Mem(rc, w), K.Mem(List.append(&2, U32, fc, cc), w)) == True{} : Bool},
      hl => K.bool.or_l(K.Mem(rc, w), K.Mem(List.append(&2, U32, fc, cc), w), dec.rts_cells_closed(rs, x, st, p, w, hr, hl, hpw)),
      hnl => (
        +hm2 = Equal.trans(Bool, Bool.or(K.Mem(fc, p), K.Mem(cc, p)), K.Mem(List.append(&2, U32, fc, cc), p), True{},
          Equal.sym(Bool, K.Mem(List.append(&2, U32, fc, cc), p), Bool.or(K.Mem(fc, p), K.Mem(cc, p)), dec.mem_app(fc, cc, p)),
          dec.or_fr_t(K.Mem(rc, p), K.Mem(List.append(&2, U32, fc, cc), p), hnl, hm1))
        K.bool.or_r(K.Mem(rc, w), K.Mem(List.append(&2, U32, fc, cc), w),
          Equal.trans(Bool, K.Mem(List.append(&2, U32, fc, cc), w), Bool.or(K.Mem(fc, w), K.Mem(cc, w)), True{},
            dec.mem_app(fc, cc, w),
            K.bool.case(K.Mem(fc, p), {Bool.or(K.Mem(fc, w), K.Mem(cc, w)) == True{} : Bool},
              hfl => K.bool.or_l(K.Mem(fc, w), K.Mem(cc, w),
                dec.frs_cells_closed(fs, x, st, sp, p, w, K.bool.and_l(Hp.Frs.go(fs, x, st, sp), Hp.V.nodup(Hp.Frs.nodes(fs, m, sp)), hf), hnbf, hfl, hpw)),
              hnfl => K.bool.or_r(K.Mem(fc, w), K.Mem(cc, w),
                dec.chs_cells_closed(chs, x, st, p, w, K.bool.and_l(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, m)), hc), hnbc,
                  dec.or_fr_t(K.Mem(fc, p), K.Mem(cc, p), hnfl, hm2), hpw))))))))

# V.occ, V.refs, Rt.count, and V.held positive ref count
# ------------------------------------------------------

def dec.v_occ_pos(cs: List<&2, U32>, +u: U32, +hm: {K.Mem(cs, u) == True{} : Bool}) -> N.Le(1n, Hp.V.occ(cs, u)):
  match cs:
    case Nil{}:
      K.bool.tf(N.Le(1n, 0n), Equal.sym(Bool, False{}, True{}, hm))
    case Con{+p, +rest}:
      K.bool.case(U32.is_eq(p, u), N.Le(1n, Nat.add(Bool.pick(Nat, U32.is_eq(p, u), 1n, 0n), Hp.V.occ(rest, u))),
        heq => (
          %Equal.sym(Bool, U32.is_eq(p, u), True{}, heq) : N.Le(1n, Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.V.occ(rest, u)))
          N.le_add_r(1n, Hp.V.occ(rest, u))),
        hne => (
          %Equal.sym(Bool, U32.is_eq(p, u), False{}, hne) : N.Le(1n, Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.V.occ(rest, u)))
          dec.v_occ_pos(rest, u, dec.or_fr_t(U32.is_eq(p, u), K.Mem(rest, u), hne, hm))))

def dec.v_refs_pos(L: List<&2, U32>, +m: Cr.Cir.Cells, +p: U32, +u: U32,
  +hmp: {K.Mem(L, p) == True{} : Bool}, +hpu: {K.Mem(Hp.Ptrs(m, p), u) == True{} : Bool}) -> N.Le(1n, Hp.V.refs(L, m, u)):
  match L:
    case Nil{}:
      K.bool.tf(N.Le(1n, 0n), Equal.sym(Bool, False{}, True{}, hmp))
    case Con{+l, +rest}:
      K.bool.case(U32.is_eq(l, p), N.Le(1n, Nat.add(Hp.V.occ(Hp.Ptrs(m, l), u), Hp.V.refs(rest, m, u))),
        heq => (
          +ep = dec.u32_eq_ok(l, p, heq)
          +hlu = Equal.trans(Bool, K.Mem(Hp.Ptrs(m, l), u), K.Mem(Hp.Ptrs(m, p), u), True{},
            Equal.cong(U32, Bool, z => K.Mem(Hp.Ptrs(m, z), u), l, p, ep), hpu)
          N.le_trans(1n, Hp.V.occ(Hp.Ptrs(m, l), u), Nat.add(Hp.V.occ(Hp.Ptrs(m, l), u), Hp.V.refs(rest, m, u)),
            dec.v_occ_pos(Hp.Ptrs(m, l), u, hlu), N.le_add_r(Hp.V.occ(Hp.Ptrs(m, l), u), Hp.V.refs(rest, m, u)))),
        hne => N.le_trans(1n, Hp.V.refs(rest, m, u), Nat.add(Hp.V.occ(Hp.Ptrs(m, l), u), Hp.V.refs(rest, m, u)),
          dec.v_refs_pos(rest, m, p, u, dec.or_fr_t(U32.is_eq(l, p), K.Mem(rest, p), hne, hmp), hpu),
          N.le_add_l(Hp.V.occ(Hp.Ptrs(m, l), u), Hp.V.refs(rest, m, u))))

def dec.v_occ_mem(cs: List<&2, U32>, +u: U32, hpos: N.Le(1n, Hp.V.occ(cs, u))) -> {K.Mem(cs, u) == True{} : Bool}:
  match cs:
    case Nil{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(0n, hpos))
    case Con{+p, +rest}:
      K.bool.case(U32.is_eq(p, u), {Bool.or(U32.is_eq(p, u), K.Mem(rest, u)) == True{} : Bool},
        heq => K.bool.or_l(U32.is_eq(p, u), K.Mem(rest, u), heq),
        hne => (
          +hpos2 = N.le_rw_r(1n, Nat.add(Bool.pick(Nat, U32.is_eq(p, u), 1n, 0n), Hp.V.occ(rest, u)), Hp.V.occ(rest, u),
            Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.V.occ(rest, u)), U32.is_eq(p, u), False{}, hne), hpos)
          K.bool.or_r(U32.is_eq(p, u), K.Mem(rest, u), dec.v_occ_mem(rest, u, hpos2))))

type dec.RefParentWit<-L: List<&2, U32>, -m: Cr.Cir.Cells, -u: U32> is Data:
  dec.RefParentWit{p: U32, hmp: {K.Mem(L, p) == True{} : Bool}, hpu: {K.Mem(Hp.Ptrs(m, p), u) == True{} : Bool}}

def dec.ref_parent_lift(+l: U32, +rest: List<&2, U32>, +m: Cr.Cir.Cells, +u: U32, w: dec.RefParentWit<rest, m, u>) ->
  dec.RefParentWit<Con{l, rest}, m, u>:
  match w:
    case dec.RefParentWit{+p, +hmp, +hpu}:
      dec.RefParentWit{p, K.bool.or_r(U32.is_eq(l, p), K.Mem(rest, p), hmp), hpu}

def dec.v_refs_has_parent.go(k: Nat, +l: U32, +rest: List<&2, U32>, +m: Cr.Cir.Cells, +u: U32,
  +ek: {Hp.V.occ(Hp.Ptrs(m, l), u) == k : Nat}, hpos: N.Le(1n, Nat.add(Hp.V.occ(Hp.Ptrs(m, l), u), Hp.V.refs(rest, m, u))),
  ih: N.Le(1n, Hp.V.refs(rest, m, u)) -> dec.RefParentWit<rest, m, u>) -> dec.RefParentWit<Con{l, rest}, m, u>:
  match k:
    case 0n:
      +hr = N.le_rw_r(1n, Nat.add(Hp.V.occ(Hp.Ptrs(m, l), u), Hp.V.refs(rest, m, u)), Hp.V.refs(rest, m, u),
        Equal.cong(Nat, Nat, z => Nat.add(z, Hp.V.refs(rest, m, u)), Hp.V.occ(Hp.Ptrs(m, l), u), 0n, ek), hpos)
      dec.ref_parent_lift(l, rest, m, u, ih(hr))
    case 1n+j:
      +ho = N.le_rw_r(1n, 1n+j, Hp.V.occ(Hp.Ptrs(m, l), u), Equal.sym(Nat, Hp.V.occ(Hp.Ptrs(m, l), u), 1n+j, ek), N.le_add_r(1n, j))
      dec.RefParentWit{l, K.bool.or_l(U32.is_eq(l, l), K.Mem(rest, l), dec.u32_eq_refl(l)), dec.v_occ_mem(Hp.Ptrs(m, l), u, ho)}

def dec.v_refs_has_parent(L: List<&2, U32>, +m: Cr.Cir.Cells, +u: U32, hpos: N.Le(1n, Hp.V.refs(L, m, u))) ->
  dec.RefParentWit<L, m, u>:
  match L:
    case Nil{}:
      Empty.absurd(dec.RefParentWit<[], m, u>, N.not_succ_le(0n, hpos))
    case Con{+l, +rest}:
      dec.v_refs_has_parent.go(Hp.V.occ(Hp.Ptrs(m, l), u), l, rest, m, u, {==}, hpos, hr => dec.v_refs_has_parent(rest, m, u, hr))

def dec.v_refs_zero_no_ptr(L: List<&2, U32>, +m: Cr.Cir.Cells, +p: U32, +u: U32,
  +hz: {Hp.V.refs(L, m, u) == 0n : Nat}, +hmp: {K.Mem(L, p) == True{} : Bool}) ->
  {K.Mem(Hp.Ptrs(m, p), u) == False{} : Bool}:
  K.bool.case(K.Mem(Hp.Ptrs(m, p), u), {K.Mem(Hp.Ptrs(m, p), u) == False{} : Bool},
    hpu => Empty.absurd({K.Mem(Hp.Ptrs(m, p), u) == False{} : Bool},
      N.not_succ_le(0n, N.le_rw_r(1n, Hp.V.refs(L, m, u), 0n, hz, dec.v_refs_pos(L, m, p, u, hmp, hpu)))),
    hn => hn)

def dec.rt_count_zero_of_not_held(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +u: U32,
  +hr: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hnm: {K.Mem(Hp.Rts.cells(rs, st), u) == False{} : Bool}) -> {Hp.Rt.count(rs, u) == 0n : Nat}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      +hnm2 = Equal.trans(Bool, Bool.or(K.Mem(Hp.V.cells(g, m, c), u), K.Mem(Hp.Rts.cells(rest, st), u)),
        K.Mem(List.append(&2, U32, Hp.V.cells(g, m, c), Hp.Rts.cells(rest, st)), u), False{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, Hp.V.cells(g, m, c), Hp.Rts.cells(rest, st)), u),
          Bool.or(K.Mem(Hp.V.cells(g, m, c), u), K.Mem(Hp.Rts.cells(rest, st), u)),
          dec.mem_app(Hp.V.cells(g, m, c), Hp.Rts.cells(rest, st), u)), hnm)
      +hnl = dec.or_fl(K.Mem(Hp.V.cells(g, m, c), u), K.Mem(Hp.Rts.cells(rest, st), u), hnm2)
      +hnr = dec.or_fr(K.Mem(Hp.V.cells(g, m, c), u), K.Mem(Hp.Rts.cells(rest, st), u), hnm2)
      +hh = dec.and4_3(Bool.or(Hp.V.own(x, st, c), Hp.V.img(x, m, c)),
        Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), Hp.V.held.at(x, st, c, d, t), Hp.Rts(rest, x, st), hr)
      +hrest = dec.and4_4(Bool.or(Hp.V.own(x, st, c), Hp.V.img(x, m, c)),
        Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), Hp.V.held.at(x, st, c, d, t), Hp.Rts(rest, x, st), hr)
      +hne = K.bool.case(U32.is_eq(c, u), {U32.is_eq(c, u) == False{} : Bool},
        heq => (
          +eu = dec.u32_eq_ok(c, u, heq)
          +hmc = dec.v_is_elim(Hp.V.at(x, st, c, d), t, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(g, m, c, d), hh),
            {K.Mem(Hp.V.cells(g, m, c), c) == True{} : Bool}, w => hw => _ => dec.v_cells_head(g, x, m, c, d, w, hw))
          +hmu = Equal.trans(Bool, K.Mem(Hp.V.cells(g, m, c), u), K.Mem(Hp.V.cells(g, m, c), c), True{},
            Equal.cong(U32, Bool, z => K.Mem(Hp.V.cells(g, m, c), z), u, c, Equal.sym(U32, c, u, eu)), hmc)
          K.bool.tf({U32.is_eq(c, u) == False{} : Bool}, Equal.trans(Bool, True{}, K.Mem(Hp.V.cells(g, m, c), u), False{},
            Equal.sym(Bool, K.Mem(Hp.V.cells(g, m, c), u), True{}, hmu), hnl))),
        hn => hn)
      %Equal.sym(Bool, U32.is_eq(c, u), False{}, hne) : {Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.Rt.count(rest, u)) == 0n : Nat}
      dec.rt_count_zero_of_not_held(rest, x, st, u, hrest, hnr)

def dec.tm_le_st_ok(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +p: U32, +sz: Nat, w: dec.TmLeWit<g, x, m, p, sz>) ->
  {Hp.V.st.ok(m, p) == True{} : Bool}:
  match w:
    case dec.TmLeWit{+dp, +tp, +hp, _}:
      dec.v_tm_some_st_ok(g, x, m, p, dp, tp, hp)

def dec.v_cells_nonroot_ref.go(+g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +d: Nat, +t: Bk.Term, +u: U32,
  +he: {Hp.V.tm(g, x, Lg.St.cells(st), c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hai: {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hns: {Hp.Fl(Lg.St.cells(st), u, Mc.F.static()) == False{} : Bool},
  w: dec.ParentWit<g, Lg.St.cells(st), c, u>) -> N.Le(1n, Hp.V.refs(L, Lg.St.cells(st), u)):
  match w:
    case dec.ParentWit{+p, +hmp, +hpu}:
      +m = Lg.St.cells(st)
      +hin = dec.v_all_in_mem(Hp.V.cells(g, m, c), x, st, L, p, hai, hmp)
      +hml = K.bool.case(K.Mem(L, p), {K.Mem(L, p) == True{} : Bool},
        hm => hm,
        hnm => (
          +himg = dec.or_fr_t(K.Mem(L, p), Hp.V.img(x, m, p), hnm, hin)
          +hsp = dec.and3_3(Bool.not(U32.is_zero(p)), U32.is_le(p, Hp.Cx.im(x)), Hp.Fl(m, p, Mc.F.static()), himg)
          +hst = dec.tm_le_st_ok(g, x, m, p, Pg.Term.size(t), dec.v_cells_in_tm(g, x, m, c, d, t, p, he, hmp))
          +hsu = dec.st_ok_ptr(m, p, u, hsp, hst, hpu)
          K.bool.tf({K.Mem(L, p) == True{} : Bool}, Equal.trans(Bool, True{}, Hp.Fl(m, u, Mc.F.static()), False{},
            Equal.sym(Bool, Hp.Fl(m, u, Mc.F.static()), True{}, hsu), hns))))
      dec.v_refs_pos(L, m, p, u, hml, hpu)

def dec.v_cells_nonroot_ref(+g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +d: Nat, +t: Bk.Term, +u: U32,
  +he: {Hp.V.tm(g, x, Lg.St.cells(st), c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hai: {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hmu: {K.Mem(Hp.V.cells(g, Lg.St.cells(st), c), u) == True{} : Bool},
  +hne: {U32.is_eq(c, u) == False{} : Bool},
  +hns: {Hp.Fl(Lg.St.cells(st), u, Mc.F.static()) == False{} : Bool}) ->
  N.Le(1n, Hp.V.refs(L, Lg.St.cells(st), u)):
  dec.v_cells_nonroot_ref.go(g, x, st, L, c, d, t, u, he, hai, hns, dec.v_cells_parent(g, x, Lg.St.cells(st), c, d, t, u, he, hmu, hne))

def dec.rts_cells_has_ref(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +u: U32,
  +hr: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hai: {Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L) == True{} : Bool},
  +hmu: {K.Mem(Hp.Rts.cells(rs, st), u) == True{} : Bool},
  +hns: {Hp.Fl(Lg.St.cells(st), u, Mc.F.static()) == False{} : Bool}) ->
  N.Le(1n, Nat.add(Hp.V.refs(L, Lg.St.cells(st), u), Hp.Rt.count(rs, u))):
  match rs:
    case Nil{}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      K.bool.tf(N.Le(1n, Nat.add(Hp.V.refs(L, m, u), 0n)), Equal.sym(Bool, False{}, True{}, hmu))
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      +hai2 = Equal.trans(Bool,
        Bool.and(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(Hp.Rts.cells(rest, st), x, st, L)),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells(g, m, c), Hp.Rts.cells(rest, st)), x, st, L), True{},
        Equal.sym(Bool,
          Hp.V.all.in(List.append(&2, U32, Hp.V.cells(g, m, c), Hp.Rts.cells(rest, st)), x, st, L),
          Bool.and(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(Hp.Rts.cells(rest, st), x, st, L)),
          dec.v_all_in_app(Hp.V.cells(g, m, c), Hp.Rts.cells(rest, st), x, st, L)), hai)
      +hmu2 = Equal.trans(Bool, Bool.or(K.Mem(Hp.V.cells(g, m, c), u), K.Mem(Hp.Rts.cells(rest, st), u)),
        K.Mem(List.append(&2, U32, Hp.V.cells(g, m, c), Hp.Rts.cells(rest, st)), u), True{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, Hp.V.cells(g, m, c), Hp.Rts.cells(rest, st)), u),
          Bool.or(K.Mem(Hp.V.cells(g, m, c), u), K.Mem(Hp.Rts.cells(rest, st), u)),
          dec.mem_app(Hp.V.cells(g, m, c), Hp.Rts.cells(rest, st), u)), hmu)
      +hh = dec.and4_3(Bool.or(Hp.V.own(x, st, c), Hp.V.img(x, m, c)),
        Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), Hp.V.held.at(x, st, c, d, t), Hp.Rts(rest, x, st), hr)
      +hrest = dec.and4_4(Bool.or(Hp.V.own(x, st, c), Hp.V.img(x, m, c)),
        Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), Hp.V.held.at(x, st, c, d, t), Hp.Rts(rest, x, st), hr)
      +hd = Bool.pick(Nat, U32.is_eq(c, u), 1n, 0n)
      K.bool.case(U32.is_eq(c, u), N.Le(1n, Nat.add(Hp.V.refs(L, m, u), Nat.add(hd, Hp.Rt.count(rest, u)))),
        heq => (
          %Equal.sym(Bool, U32.is_eq(c, u), True{}, heq) : N.Le(1n, Nat.add(Hp.V.refs(L, m, u), Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.Rt.count(rest, u))))
          N.le_trans(1n, 1n+Hp.Rt.count(rest, u), Nat.add(Hp.V.refs(L, m, u), 1n+Hp.Rt.count(rest, u)),
            N.le_add_r(1n, Hp.Rt.count(rest, u)), N.le_add_l(Hp.V.refs(L, m, u), 1n+Hp.Rt.count(rest, u)))),
        hne => K.bool.case(K.Mem(Hp.V.cells(g, m, c), u), N.Le(1n, Nat.add(Hp.V.refs(L, m, u), Nat.add(hd, Hp.Rt.count(rest, u)))),
          hl => (
            +hre = dec.v_is_elim(Hp.V.at(x, st, c, d), t, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(g, m, c, d), hh),
              N.Le(1n, Hp.V.refs(L, m, u)),
              w => hw => _ => dec.v_cells_nonroot_ref(g, x, st, L, c, d, w, u, hw,
                K.bool.and_l(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(Hp.Rts.cells(rest, st), x, st, L), hai2), hl, hne, hns))
            N.le_trans(1n, Hp.V.refs(L, m, u), Nat.add(Hp.V.refs(L, m, u), Nat.add(hd, Hp.Rt.count(rest, u))),
              hre, N.le_add_r(Hp.V.refs(L, m, u), Nat.add(hd, Hp.Rt.count(rest, u))))),
          hnl => (
            +ih = dec.rts_cells_has_ref(rest, x, st, L, u, hrest,
              K.bool.and_r(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(Hp.Rts.cells(rest, st), x, st, L), hai2),
              dec.or_fr_t(K.Mem(Hp.V.cells(g, m, c), u), K.Mem(Hp.Rts.cells(rest, st), u), hnl, hmu2), hns)
            %Equal.sym(Bool, U32.is_eq(c, u), False{}, hne) : N.Le(1n, Nat.add(Hp.V.refs(L, m, u), Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.Rt.count(rest, u))))
            ih)))

def dec.frs_cells_has_ref_1(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +d: Nat, +a: Bk.Term, +u: U32,
  +hmc: {K.Mem(L, c) == True{} : Bool},
  +ep: {Hp.Ptrs(Lg.St.cells(st), c) == [Hp.Fd(2n, Lg.St.cells(st), c)] : List<&2, U32>},
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), d, a) == True{} : Bool},
  +hai: {Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), x, st, L) == True{} : Bool},
  +hmu: {K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), u) == True{} : Bool},
  +hns: {Hp.Fl(Lg.St.cells(st), u, Mc.F.static()) == False{} : Bool}) ->
  N.Le(1n, Hp.V.refs(L, Lg.St.cells(st), u)):
  +g = U32.to_nat(Lg.St.next(st))
  +m = Lg.St.cells(st)
  +c2 = Hp.Fd(2n, m, c)
  +hs2 = Hp.V.cells(g, m, c2)
  +hai2 = Equal.trans(Bool, Hp.V.all.in(hs2, x, st, L), Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L), True{},
    Equal.trans(Bool, Hp.V.all.in(hs2, x, st, L), Hp.V.all.in(List.append(&2, U32, hs2, []), x, st, L),
      Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L),
      Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L), hs2, List.append(&2, U32, hs2, []),
        Equal.sym(List<&2, U32>, List.append(&2, U32, hs2, []), hs2, dec.app_nil(U32, hs2))),
      Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(Hp.V.cells.ptrs(z, st), x, st, L),
        [c2], Hp.Ptrs(m, c), Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [c2], ep))), hai)
  +hmu2 = Equal.trans(Bool, K.Mem(hs2, u), K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), u), True{},
    Equal.trans(Bool, K.Mem(hs2, u), K.Mem(List.append(&2, U32, hs2, []), u), K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), u),
      Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, u), hs2, List.append(&2, U32, hs2, []),
        Equal.sym(List<&2, U32>, List.append(&2, U32, hs2, []), hs2, dec.app_nil(U32, hs2))),
      Equal.cong(List<&2, U32>, Bool, z => K.Mem(Hp.V.cells.ptrs(z, st), u),
        [c2], Hp.Ptrs(m, c), Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [c2], ep))), hmu)
  K.bool.case(U32.is_eq(c2, u), N.Le(1n, Hp.V.refs(L, m, u)),
    heq => dec.v_refs_pos(L, m, c, u, hmc,
      Equal.trans(Bool, K.Mem(Hp.Ptrs(m, c), u), K.Mem([c2], u), True{},
        Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, u), Hp.Ptrs(m, c), [c2], ep),
        K.bool.or_l(U32.is_eq(c2, u), False{}, heq))),
    hne => dec.v_is_elim(Hp.V.at(x, st, c2, d), a,
      K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c2, d), a), Hp.V.rc(g, m, c2, d), ha),
      N.Le(1n, Hp.V.refs(L, m, u)),
      w => hw => _ => dec.v_cells_nonroot_ref(g, x, st, L, c2, d, w, u, hw, hai2, hmu2, hne, hns)))

def dec.frs_cells_has_ref_one(k: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +a: Bk.Term, +b: Bk.Term, +u: U32,
  +hmc: {K.Mem(L, c) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), c) == A.FK.tag(k) : U32},
  +hnb: {Hp.Fl(Lg.St.cells(st), c, Mc.F.build()) == False{} : Bool},
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), Hp.V.FK.depth(k), a) == True{} : Bool},
  +hb: {Hp.V.frame.b(k, x, st, Hp.Fd(3n, Lg.St.cells(st), c), b) == True{} : Bool},
  +hai: {Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), x, st, L) == True{} : Bool},
  +hmu: {K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), u) == True{} : Bool},
  +hns: {Hp.Fl(Lg.St.cells(st), u, Mc.F.static()) == False{} : Bool}) ->
  N.Le(1n, Hp.V.refs(L, Lg.St.cells(st), u)):
  match k:
    case A.FK.rwt{}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      +ep = dec.fk_mask_rwt(A.FK.rwt{}, m, c, htg, hnb)
      +c2 = Hp.Fd(2n, m, c)
      +c3 = Hp.Fd(3n, m, c)
      +hs2 = Hp.V.cells(g, m, c2)
      +hs3 = Hp.V.cells(g, m, c3)
      +hai2 = Equal.trans(Bool, Hp.V.all.in(List.append(&2, U32, hs2, List.append(&2, U32, hs3, [])), x, st, L),
        Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(Hp.V.cells.ptrs(z, st), x, st, L),
          [c2, c3], Hp.Ptrs(m, c), Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [c2, c3], ep)), hai)
      +hai3 = Equal.trans(Bool,
        Bool.and(Hp.V.all.in(hs2, x, st, L), Hp.V.all.in(List.append(&2, U32, hs3, []), x, st, L)),
        Hp.V.all.in(List.append(&2, U32, hs2, List.append(&2, U32, hs3, [])), x, st, L), True{},
        Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, hs2, List.append(&2, U32, hs3, [])), x, st, L),
          Bool.and(Hp.V.all.in(hs2, x, st, L), Hp.V.all.in(List.append(&2, U32, hs3, []), x, st, L)),
          dec.v_all_in_app(hs2, List.append(&2, U32, hs3, []), x, st, L)), hai2)
      +hmu2 = Equal.trans(Bool, K.Mem(List.append(&2, U32, hs2, List.append(&2, U32, hs3, [])), u),
        K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), u), True{},
        Equal.cong(List<&2, U32>, Bool, z => K.Mem(Hp.V.cells.ptrs(z, st), u),
          [c2, c3], Hp.Ptrs(m, c), Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [c2, c3], ep)), hmu)
      +hmu3 = Equal.trans(Bool, Bool.or(K.Mem(hs2, u), K.Mem(List.append(&2, U32, hs3, []), u)),
        K.Mem(List.append(&2, U32, hs2, List.append(&2, U32, hs3, [])), u), True{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, hs2, List.append(&2, U32, hs3, [])), u),
          Bool.or(K.Mem(hs2, u), K.Mem(List.append(&2, U32, hs3, []), u)),
          dec.mem_app(hs2, List.append(&2, U32, hs3, []), u)), hmu2)
      K.bool.case(K.Mem(hs2, u), N.Le(1n, Hp.V.refs(L, m, u)),
        hl => K.bool.case(U32.is_eq(c2, u), N.Le(1n, Hp.V.refs(L, m, u)),
          heq => dec.v_refs_pos(L, m, c, u, hmc,
            Equal.trans(Bool, K.Mem(Hp.Ptrs(m, c), u), K.Mem([c2, c3], u), True{},
              Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, u), Hp.Ptrs(m, c), [c2, c3], ep),
              K.bool.or_l(U32.is_eq(c2, u), K.Mem([c3], u), heq))),
          hne => dec.v_is_elim(Hp.V.at(x, st, c2, 2n), a, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c2, 2n), a), Hp.V.rc(g, m, c2, 2n), ha),
            N.Le(1n, Hp.V.refs(L, m, u)),
            w => hw => _ => dec.v_cells_nonroot_ref(g, x, st, L, c2, 2n, w, u, hw,
              K.bool.and_l(Hp.V.all.in(hs2, x, st, L), Hp.V.all.in(List.append(&2, U32, hs3, []), x, st, L), hai3), hl, hne, hns))),
        hnl => (
          +hr = Equal.trans(Bool, K.Mem(hs3, u), K.Mem(List.append(&2, U32, hs3, []), u), True{},
            Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, u), hs3, List.append(&2, U32, hs3, []),
              Equal.sym(List<&2, U32>, List.append(&2, U32, hs3, []), hs3, dec.app_nil(U32, hs3))),
            dec.or_fr_t(K.Mem(hs2, u), K.Mem(List.append(&2, U32, hs3, []), u), hnl, hmu3))
          +hai_r = Equal.trans(Bool, Hp.V.all.in(hs3, x, st, L), Hp.V.all.in(List.append(&2, U32, hs3, []), x, st, L), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L), hs3, List.append(&2, U32, hs3, []),
              Equal.sym(List<&2, U32>, List.append(&2, U32, hs3, []), hs3, dec.app_nil(U32, hs3))),
            K.bool.and_r(Hp.V.all.in(hs2, x, st, L), Hp.V.all.in(List.append(&2, U32, hs3, []), x, st, L), hai3))
          K.bool.case(U32.is_eq(c3, u), N.Le(1n, Hp.V.refs(L, m, u)),
            heq => dec.v_refs_pos(L, m, c, u, hmc,
              Equal.trans(Bool, K.Mem(Hp.Ptrs(m, c), u), K.Mem([c2, c3], u), True{},
                Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, u), Hp.Ptrs(m, c), [c2, c3], ep),
                K.bool.or_r(U32.is_eq(c2, u), K.Mem([c3], u), K.bool.or_l(U32.is_eq(c3, u), False{}, heq)))),
            hne => dec.v_is_elim(Hp.V.at(x, st, c3, 0n), b, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c3, 0n), b), Hp.V.rc(g, m, c3, 0n), hb),
              N.Le(1n, Hp.V.refs(L, m, u)),
              w => hw => _ => dec.v_cells_nonroot_ref(g, x, st, L, c3, 0n, w, u, hw, hai_r, hr, hne, hns)))))
    case A.FK.arg{}:
      dec.frs_cells_has_ref_1(x, st, L, c, 0n, a, u, hmc, dec.fk_mask_rwt(A.FK.arg{}, Lg.St.cells(st), c, htg, hnb), ha, hai, hmu, hns)
    case A.FK.val{}:
      dec.frs_cells_has_ref_1(x, st, L, c, 0n, a, u, hmc, dec.fk_mask_rwt(A.FK.val{}, Lg.St.cells(st), c, htg, hnb), ha, hai, hmu, hns)
    case A.FK.fun{}:
      dec.frs_cells_has_ref_1(x, st, L, c, 0n, a, u, hmc, dec.fk_mask_rwt(A.FK.fun{}, Lg.St.cells(st), c, htg, hnb), ha, hai, hmu, hns)
    case A.FK.let{}:
      dec.frs_cells_has_ref_1(x, st, L, c, 1n, a, u, hmc, dec.fk_mask_rwt(A.FK.let{}, Lg.St.cells(st), c, htg, hnb), ha, hai, hmu, hns)
    case A.FK.tupb{}:
      dec.frs_cells_has_ref_1(x, st, L, c, 0n, a, u, hmc, dec.fk_mask_rwt(A.FK.tupb{}, Lg.St.cells(st), c, htg, hnb), ha, hai, hmu, hns)
    case A.FK.tupa{}:
      dec.frs_cells_has_ref_1(x, st, L, c, 0n, a, u, hmc, dec.fk_mask_rwt(A.FK.tupa{}, Lg.St.cells(st), c, htg, hnb), ha, hai, hmu, hns)
    case A.FK.minb{}:
      dec.frs_cells_has_ref_1(x, st, L, c, 0n, a, u, hmc, dec.fk_mask_rwt(A.FK.minb{}, Lg.St.cells(st), c, htg, hnb), ha, hai, hmu, hns)
    case A.FK.mina{}:
      dec.frs_cells_has_ref_1(x, st, L, c, 0n, a, u, hmc, dec.fk_mask_rwt(A.FK.mina{}, Lg.St.cells(st), c, htg, hnb), ha, hai, hmu, hns)

def dec.frs_cells_has_ref(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +u: U32,
  +hfx: {Hp.Fix(x, st) == True{} : Bool},
  +hfg: {Hp.Frs.go(fs, x, st, c) == True{} : Bool},
  +hnb: {dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st), c), Lg.St.cells(st)) == True{} : Bool},
  +hai: {Hp.V.all.in(Hp.Frs.cells(fs, st, c), x, st, L) == True{} : Bool},
  +hmu: {K.Mem(Hp.Frs.cells(fs, st, c), u) == True{} : Bool},
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), u), 19) == True{} : Bool},
  +hns: {Hp.Fl(Lg.St.cells(st), u, Mc.F.static()) == False{} : Bool}) ->
  N.Le(1n, Hp.V.refs(L, Lg.St.cells(st), u)):
  match fs:
    case Nil{}:
      +m = Lg.St.cells(st)
      K.bool.tf(N.Le(1n, Hp.V.refs(L, m, u)), Equal.sym(Bool, False{}, True{}, hmu))
    case Con{A.AF{+kind, +q, +k, +a, +b}, +rest}:
      +m = Lg.St.cells(st)
      +hnbc = K.bool.not_t(Hp.Fl(m, c, Mc.F.build()),
        K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), dec.all_nobuild(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), m), hnb))
      +hnbr = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())), dec.all_nobuild(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), m), hnb)
      +hown = dec.and4_1(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Hp.V.frame(x, st, c, A.AF{kind, q, k, a, b}), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfg)
      +hfr = dec.and4_3(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Hp.V.frame(x, st, c, A.AF{kind, q, k, a, b}), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfg)
      +hrest = dec.and4_4(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Hp.V.frame(x, st, c, A.AF{kind, q, k, a, b}), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfg)
      +htg = dec.u32_eq_ok(Hp.Tg(m, c), A.FK.tag(kind),
        dec.and6_2(Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)),
          U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
          Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b), hfr))
      +ha = dec.and6_5(Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b), hfr)
      +hb = dec.and6_6(Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b), hfr)
      +cp = Hp.V.cells.ptrs(Hp.Ptrs(m, c), st)
      +cr = Hp.Frs.cells(rest, st, Hp.Fd(1n, m, c))
      +hinc = K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, cp, cr), x, st, L), hai)
      +hair = Equal.trans(Bool, Bool.and(Hp.V.all.in(cp, x, st, L), Hp.V.all.in(cr, x, st, L)),
        Hp.V.all.in(List.append(&2, U32, cp, cr), x, st, L), True{},
        Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, cp, cr), x, st, L), Bool.and(Hp.V.all.in(cp, x, st, L), Hp.V.all.in(cr, x, st, L)),
          dec.v_all_in_app(cp, cr, x, st, L)),
        K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, cp, cr), x, st, L), hai))
      +hmc = dec.v_in_own_mem(x, st, L, c, hfx, hown, hinc)
      K.bool.case(U32.is_eq(c, u), N.Le(1n, Hp.V.refs(L, m, u)),
        heq => dec.fk_tag_ne_lt19(N.Le(1n, Hp.V.refs(L, m, u)), kind, Hp.Tg(m, u), hlt,
          Equal.trans(Bool, U32.is_eq(Hp.Tg(m, u), A.FK.tag(kind)), U32.is_eq(A.FK.tag(kind), A.FK.tag(kind)), True{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, A.FK.tag(kind)), Hp.Tg(m, u), A.FK.tag(kind),
              Equal.trans(U32, Hp.Tg(m, u), Hp.Tg(m, c), A.FK.tag(kind),
                Equal.cong(U32, U32, z => Hp.Tg(m, z), u, c, Equal.sym(U32, c, u, dec.u32_eq_ok(c, u, heq))), htg)),
            dec.u32_eq_refl(A.FK.tag(kind)))),
        hne => (
          +hmr = Equal.trans(Bool, Bool.or(K.Mem(cp, u), K.Mem(cr, u)), K.Mem(List.append(&2, U32, cp, cr), u), True{},
            Equal.sym(Bool, K.Mem(List.append(&2, U32, cp, cr), u), Bool.or(K.Mem(cp, u), K.Mem(cr, u)), dec.mem_app(cp, cr, u)),
            dec.or_fr_t(U32.is_eq(c, u), K.Mem(List.append(&2, U32, cp, cr), u), hne, hmu))
          K.bool.case(K.Mem(cp, u), N.Le(1n, Hp.V.refs(L, m, u)),
            hl => dec.frs_cells_has_ref_one(kind, x, st, L, c, a, b, u, hmc, htg, hnbc, ha, hb,
              K.bool.and_l(Hp.V.all.in(cp, x, st, L), Hp.V.all.in(cr, x, st, L), hair), hl, hns),
            hnl => dec.frs_cells_has_ref(rest, x, st, L, Hp.Fd(1n, m, c), u, hfx, hrest, hnbr,
              K.bool.and_r(Hp.V.all.in(cp, x, st, L), Hp.V.all.in(cr, x, st, L), hair),
              dec.or_fr_t(K.Mem(cp, u), K.Mem(cr, u), hnl, hmr), hlt, hns))))

def dec.chs_cells_go_has_ref(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +u: U32,
  +hfx: {Hp.Fix(x, st) == True{} : Bool},
  +hcg: {Hp.Chs.go(as, x, st, c) == True{} : Bool},
  +hnb: {dec.all_nobuild(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), Lg.St.cells(st)) == True{} : Bool},
  +hai: {Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L) == True{} : Bool},
  +hmu: {K.Mem(Hp.Chs.cells.go(as, st, c), u) == True{} : Bool},
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), u), 19) == True{} : Bool},
  +hns: {Hp.Fl(Lg.St.cells(st), u, Mc.F.static()) == False{} : Bool}) ->
  N.Le(1n, Hp.V.refs(L, Lg.St.cells(st), u)):
  match as:
    case Nil{}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      K.bool.tf(N.Le(1n, Hp.V.refs(L, m, u)), Equal.sym(Bool, False{}, True{}, hmu))
    case Con{+ag, +rest}:
      +g = U32.to_nat(Lg.St.next(st))
      +m = Lg.St.cells(st)
      +hnbc = K.bool.not_t(Hp.Fl(m, c, Mc.F.build()),
        K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), dec.all_nobuild(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), m), hnb))
      +hnbr = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())), dec.all_nobuild(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), m), hnb)
      +hown = dec.and8_1(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hcg)
      +htg = dec.u32_eq_ok(Hp.Tg(m, c), Mc.K.arg(),
        dec.and8_4(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
          Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
          U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)),
          Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hcg))
      +ha = dec.and8_7(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hcg)
      +hrest = dec.and8_8(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), hcg)
      +ep = dec.arg_ptrs(m, c, htg, hnbc)
      +c2 = Hp.Fd(2n, m, c)
      +hs2 = Hp.V.cells(g, m, c2)
      +cp = Hp.V.cells.ptrs(Hp.Ptrs(m, c), st)
      +cr = Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))
      +ecp = Equal.trans(List<&2, U32>, cp, List.append(&2, U32, hs2, []), hs2,
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st), Hp.Ptrs(m, c), [c2], ep), dec.app_nil(U32, hs2))
      +hinc = K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, cp, cr), x, st, L), hai)
      +hair = Equal.trans(Bool, Bool.and(Hp.V.all.in(cp, x, st, L), Hp.V.all.in(cr, x, st, L)),
        Hp.V.all.in(List.append(&2, U32, cp, cr), x, st, L), True{},
        Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, cp, cr), x, st, L), Bool.and(Hp.V.all.in(cp, x, st, L), Hp.V.all.in(cr, x, st, L)),
          dec.v_all_in_app(cp, cr, x, st, L)),
        K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, cp, cr), x, st, L), hai))
      +hmc = dec.v_in_own_mem(x, st, L, c, hfx, hown, hinc)
      K.bool.case(U32.is_eq(c, u), N.Le(1n, Hp.V.refs(L, m, u)),
        heq => dec.arg_ne_lt19(N.Le(1n, Hp.V.refs(L, m, u)), Hp.Tg(m, u), hlt,
          Equal.trans(Bool, U32.is_eq(Hp.Tg(m, u), Mc.K.arg()), U32.is_eq(Mc.K.arg(), Mc.K.arg()), True{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.K.arg()), Hp.Tg(m, u), Mc.K.arg(),
              Equal.trans(U32, Hp.Tg(m, u), Hp.Tg(m, c), Mc.K.arg(),
                Equal.cong(U32, U32, z => Hp.Tg(m, z), u, c, Equal.sym(U32, c, u, dec.u32_eq_ok(c, u, heq))), htg)),
            dec.u32_eq_refl(Mc.K.arg()))),
        hne => (
          +hmr = Equal.trans(Bool, Bool.or(K.Mem(cp, u), K.Mem(cr, u)), K.Mem(List.append(&2, U32, cp, cr), u), True{},
            Equal.sym(Bool, K.Mem(List.append(&2, U32, cp, cr), u), Bool.or(K.Mem(cp, u), K.Mem(cr, u)), dec.mem_app(cp, cr, u)),
            dec.or_fr_t(U32.is_eq(c, u), K.Mem(List.append(&2, U32, cp, cr), u), hne, hmu))
          K.bool.case(K.Mem(cp, u), N.Le(1n, Hp.V.refs(L, m, u)),
            hl => (
              +hl2 = Equal.trans(Bool, K.Mem(hs2, u), K.Mem(cp, u), True{},
                Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, u), hs2, cp, Equal.sym(List<&2, U32>, cp, hs2, ecp)), hl)
              +hai_l = Equal.trans(Bool, Hp.V.all.in(hs2, x, st, L), Hp.V.all.in(cp, x, st, L), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L), hs2, cp, Equal.sym(List<&2, U32>, cp, hs2, ecp)),
                K.bool.and_l(Hp.V.all.in(cp, x, st, L), Hp.V.all.in(cr, x, st, L), hair))
              K.bool.case(U32.is_eq(c2, u), N.Le(1n, Hp.V.refs(L, m, u)),
                heq2 => dec.v_refs_pos(L, m, c, u, hmc,
                  Equal.trans(Bool, K.Mem(Hp.Ptrs(m, c), u), K.Mem([c2], u), True{},
                    Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, u), Hp.Ptrs(m, c), [c2], ep),
                    K.bool.or_l(U32.is_eq(c2, u), False{}, heq2))),
                hne2 => dec.v_is_elim(Hp.V.at(x, st, c2, 0n), Hp.V.ag.t(ag),
                  K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c2, 0n), Hp.V.ag.t(ag)), Hp.V.rc(g, m, c2, 0n), ha),
                  N.Le(1n, Hp.V.refs(L, m, u)),
                  w => hw => _ => dec.v_cells_nonroot_ref(g, x, st, L, c2, 0n, w, u, hw, hai_l, hl2, hne2, hns)))),
            hnl => dec.chs_cells_go_has_ref(rest, x, st, L, Hp.Fd(1n, m, c), u, hfx, hrest, hnbr,
              K.bool.and_r(Hp.V.all.in(cp, x, st, L), Hp.V.all.in(cr, x, st, L), hair),
              dec.or_fr_t(K.Mem(cp, u), K.Mem(cr, u), hnl, hmr), hlt, hns))))

def dec.chs_cells_has_ref(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +u: U32,
  +hfx: {Hp.Fix(x, st) == True{} : Bool},
  +hca: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hnb: {dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st)), Lg.St.cells(st)) == True{} : Bool},
  +hai: {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool},
  +hmu: {K.Mem(Hp.Chs.cells(chs, st), u) == True{} : Bool},
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), u), 19) == True{} : Bool},
  +hns: {Hp.Fl(Lg.St.cells(st), u, Mc.F.static()) == False{} : Bool}) ->
  N.Le(1n, Hp.V.refs(L, Lg.St.cells(st), u)):
  match chs:
    case Nil{}:
      +m = Lg.St.cells(st)
      K.bool.tf(N.Le(1n, Hp.V.refs(L, m, u)), Equal.sym(Bool, False{}, True{}, hmu))
    case Con{Hp.Ch{+c, +as}, +rest}:
      +m = Lg.St.cells(st)
      +hnb2 = Equal.trans(Bool,
        Bool.and(dec.all_nobuild(Hp.Chs.nodes.go(as, m, c), m), dec.all_nobuild(Hp.Chs.nodes(rest, m), m)),
        dec.all_nobuild(List.append(&2, U32, Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m)), m), True{},
        Equal.sym(Bool,
          dec.all_nobuild(List.append(&2, U32, Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m)), m),
          Bool.and(dec.all_nobuild(Hp.Chs.nodes.go(as, m, c), m), dec.all_nobuild(Hp.Chs.nodes(rest, m), m)),
          dec.all_nobuild_app(Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m), m)), hnb)
      +hai2 = Equal.trans(Bool,
        Bool.and(Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L), Hp.V.all.in(Hp.Chs.cells(rest, st), x, st, L)),
        Hp.V.all.in(List.append(&2, U32, Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st)), x, st, L), True{},
        Equal.sym(Bool,
          Hp.V.all.in(List.append(&2, U32, Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st)), x, st, L),
          Bool.and(Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L), Hp.V.all.in(Hp.Chs.cells(rest, st), x, st, L)),
          dec.v_all_in_app(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), x, st, L)), hai)
      +hmu2 = Equal.trans(Bool, Bool.or(K.Mem(Hp.Chs.cells.go(as, st, c), u), K.Mem(Hp.Chs.cells(rest, st), u)),
        K.Mem(List.append(&2, U32, Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st)), u), True{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st)), u),
          Bool.or(K.Mem(Hp.Chs.cells.go(as, st, c), u), K.Mem(Hp.Chs.cells(rest, st), u)),
          dec.mem_app(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), u)), hmu)
      K.bool.case(K.Mem(Hp.Chs.cells.go(as, st, c), u), N.Le(1n, Hp.V.refs(L, m, u)),
        hl => dec.chs_cells_go_has_ref(as, x, st, L, c, u, hfx,
          K.bool.and_l(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hca),
          K.bool.and_l(dec.all_nobuild(Hp.Chs.nodes.go(as, m, c), m), dec.all_nobuild(Hp.Chs.nodes(rest, m), m), hnb2),
          K.bool.and_l(Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L), Hp.V.all.in(Hp.Chs.cells(rest, st), x, st, L), hai2), hl, hlt, hns),
        hnl => dec.chs_cells_has_ref(rest, x, st, L, u, hfx,
          K.bool.and_r(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hca),
          K.bool.and_r(dec.all_nobuild(Hp.Chs.nodes.go(as, m, c), m), dec.all_nobuild(Hp.Chs.nodes(rest, m), m), hnb2),
          K.bool.and_r(Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L), Hp.V.all.in(Hp.Chs.cells(rest, st), x, st, L), hai2),
          dec.or_fr_t(K.Mem(Hp.Chs.cells.go(as, st, c), u), K.Mem(Hp.Chs.cells(rest, st), u), hnl, hmu2), hlt, hns))

def dec.v_held_has_ref(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +u: U32,
  +hfx: {Hp.Fix(x, st) == True{} : Bool},
  +hr: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hf: {Hp.Frs(fs, x, st) == True{} : Bool},
  +hc: {Hp.Chs(chs, x, st) == True{} : Bool},
  +hnbf: {dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), Lg.St.cells(st)) == True{} : Bool},
  +hnbc: {dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st)), Lg.St.cells(st)) == True{} : Bool},
  +hai: {Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L) == True{} : Bool},
  +hmu: {K.Mem(Hp.V.held(st, rs, fs, chs), u) == True{} : Bool},
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), u), 19) == True{} : Bool},
  +hns: {Hp.Fl(Lg.St.cells(st), u, Mc.F.static()) == False{} : Bool}) ->
  N.Le(1n, Nat.add(Hp.V.refs(L, Lg.St.cells(st), u), Hp.Rt.count(rs, u))):
  +sp = Lg.St.reg(st, Mc.R.sp())
  +m = Lg.St.cells(st)
  +rc = Hp.Rts.cells(rs, st)
  +fc = Hp.Frs.cells(fs, st, sp)
  +cc = Hp.Chs.cells(chs, st)
  +hai1 = Equal.trans(Bool, Bool.and(Hp.V.all.in(rc, x, st, L), Hp.V.all.in(List.append(&2, U32, fc, cc), x, st, L)),
    Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L), True{},
    Equal.sym(Bool, Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L),
      Bool.and(Hp.V.all.in(rc, x, st, L), Hp.V.all.in(List.append(&2, U32, fc, cc), x, st, L)),
      dec.v_all_in_app(rc, List.append(&2, U32, fc, cc), x, st, L)), hai)
  +hai_fc = Equal.trans(Bool, Bool.and(Hp.V.all.in(fc, x, st, L), Hp.V.all.in(cc, x, st, L)),
    Hp.V.all.in(List.append(&2, U32, fc, cc), x, st, L), True{},
    Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, fc, cc), x, st, L),
      Bool.and(Hp.V.all.in(fc, x, st, L), Hp.V.all.in(cc, x, st, L)),
      dec.v_all_in_app(fc, cc, x, st, L)),
    K.bool.and_r(Hp.V.all.in(rc, x, st, L), Hp.V.all.in(List.append(&2, U32, fc, cc), x, st, L), hai1))
  +hm1 = Equal.trans(Bool, Bool.or(K.Mem(rc, u), K.Mem(List.append(&2, U32, fc, cc), u)),
    K.Mem(Hp.V.held(st, rs, fs, chs), u), True{},
    Equal.sym(Bool, K.Mem(Hp.V.held(st, rs, fs, chs), u), Bool.or(K.Mem(rc, u), K.Mem(List.append(&2, U32, fc, cc), u)),
      dec.mem_app(rc, List.append(&2, U32, fc, cc), u)), hmu)
  K.bool.case(K.Mem(rc, u), N.Le(1n, Nat.add(Hp.V.refs(L, m, u), Hp.Rt.count(rs, u))),
    hl => dec.rts_cells_has_ref(rs, x, st, L, u, hr, K.bool.and_l(Hp.V.all.in(rc, x, st, L), Hp.V.all.in(List.append(&2, U32, fc, cc), x, st, L), hai1), hl, hns),
    hnl => (
      +hm2 = Equal.trans(Bool, Bool.or(K.Mem(fc, u), K.Mem(cc, u)), K.Mem(List.append(&2, U32, fc, cc), u), True{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, fc, cc), u), Bool.or(K.Mem(fc, u), K.Mem(cc, u)), dec.mem_app(fc, cc, u)),
        dec.or_fr_t(K.Mem(rc, u), K.Mem(List.append(&2, U32, fc, cc), u), hnl, hm1))
      +href = K.bool.case(K.Mem(fc, u), N.Le(1n, Hp.V.refs(L, m, u)),
        hfl => dec.frs_cells_has_ref(fs, x, st, L, sp, u, hfx,
          K.bool.and_l(Hp.Frs.go(fs, x, st, sp), Hp.V.nodup(Hp.Frs.nodes(fs, m, sp)), hf), hnbf,
          K.bool.and_l(Hp.V.all.in(fc, x, st, L), Hp.V.all.in(cc, x, st, L), hai_fc), hfl, hlt, hns),
        hnfl => dec.chs_cells_has_ref(chs, x, st, L, u, hfx,
          K.bool.and_l(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, m)), hc), hnbc,
          K.bool.and_r(Hp.V.all.in(fc, x, st, L), Hp.V.all.in(cc, x, st, L), hai_fc),
          dec.or_fr_t(K.Mem(fc, u), K.Mem(cc, u), hnfl, hm2), hlt, hns))
      N.le_trans(1n, Hp.V.refs(L, m, u), Nat.add(Hp.V.refs(L, m, u), Hp.Rt.count(rs, u)),
        href, N.le_add_r(Hp.V.refs(L, m, u), Hp.Rt.count(rs, u)))))

def dec.v_held_not_zero_ref(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +u: U32,
  +hfx: {Hp.Fix(x, st) == True{} : Bool},
  +hr: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hf: {Hp.Frs(fs, x, st) == True{} : Bool},
  +hc: {Hp.Chs(chs, x, st) == True{} : Bool},
  +hnbf: {dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), Lg.St.cells(st)) == True{} : Bool},
  +hnbc: {dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st)), Lg.St.cells(st)) == True{} : Bool},
  +hai: {Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L) == True{} : Bool},
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), u), 19) == True{} : Bool},
  +hns: {Hp.Fl(Lg.St.cells(st), u, Mc.F.static()) == False{} : Bool},
  +hz: {Nat.add(Hp.V.refs(L, Lg.St.cells(st), u), Hp.Rt.count(rs, u)) == 0n : Nat}) ->
  {K.Mem(Hp.V.held(st, rs, fs, chs), u) == False{} : Bool}:
  K.bool.case(K.Mem(Hp.V.held(st, rs, fs, chs), u), {K.Mem(Hp.V.held(st, rs, fs, chs), u) == False{} : Bool},
    hm => Empty.absurd({K.Mem(Hp.V.held(st, rs, fs, chs), u) == False{} : Bool},
      N.not_succ_le(0n, N.le_rw_r(1n, Nat.add(Hp.V.refs(L, Lg.St.cells(st), u), Hp.Rt.count(rs, u)), 0n, hz,
        dec.v_held_has_ref(x, st, L, rs, fs, chs, u, hfx, hr, hf, hc, hnbf, hnbc, hai, hm, hlt, hns)))),
    hnm => hnm)

# V.stat helpers
# --------------

def dec.v_stat_rm(L: List<&2, U32>, +m: Cr.Cir.Cells, +c: U32) -> N.Le(Hp.V.stat(dec.rm(L, c), m), Hp.V.stat(L, m)):
  match L:
    case Nil{}:
      N.le_refl(0n)
    case Con{+x, +rest}:
      K.bool.case(U32.is_eq(x, c), N.Le(Hp.V.stat(Bool.pick(List<&2, U32>, U32.is_eq(x, c), rest, Con{x, dec.rm(rest, c)}), m),
        Nat.add(Bool.pick(Nat, Hp.Fl(m, x, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m))),
        heq => (
          %Equal.sym(Bool, U32.is_eq(x, c), True{}, heq) :
            N.Le(Hp.V.stat(Bool.pick(List<&2, U32>, _, rest, Con{x, dec.rm(rest, c)}), m),
              Nat.add(Bool.pick(Nat, Hp.Fl(m, x, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)))
          N.le_add_l(Bool.pick(Nat, Hp.Fl(m, x, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m))),
        hne => (
          %Equal.sym(Bool, U32.is_eq(x, c), False{}, hne) :
            N.Le(Hp.V.stat(Bool.pick(List<&2, U32>, _, rest, Con{x, dec.rm(rest, c)}), m),
              Nat.add(Bool.pick(Nat, Hp.Fl(m, x, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)))
          dec.nat_add_le(Bool.pick(Nat, Hp.Fl(m, x, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, x, Mc.F.static()), 1n, 0n),
            Hp.V.stat(dec.rm(rest, c), m), Hp.V.stat(rest, m),
            N.le_refl(Bool.pick(Nat, Hp.Fl(m, x, Mc.F.static()), 1n, 0n)), dec.v_stat_rm(rest, m, c))))

def dec.v_stat_agree(L: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha: {Hp.Agree(L, m1, m2) == True{} : Bool}) -> {Hp.V.stat(L, m2) == Hp.V.stat(L, m1) : Nat}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +e0 = dec.v_same_fd0(m1, m2, c, K.bool.and_l(Hp.V.same(m1, m2, c), Hp.Agree(rest, m1, m2), ha))
      +eh = Equal.cong(U32, Nat, f0 => Bool.pick(Nat, U32.is_ne(U32.and(f0, Mc.F.static()), 0), 1n, 0n), Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), e0)
      +er = dec.v_stat_agree(rest, m1, m2, K.bool.and_r(Hp.V.same(m1, m2, c), Hp.Agree(rest, m1, m2), ha))
      Equal.trans(Nat,
        Nat.add(Bool.pick(Nat, Hp.Fl(m2, c, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m2)),
        Nat.add(Bool.pick(Nat, Hp.Fl(m1, c, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m2)),
        Nat.add(Bool.pick(Nat, Hp.Fl(m1, c, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m1)),
        Equal.cong(Nat, Nat, z => Nat.add(z, Hp.V.stat(rest, m2)),
          Bool.pick(Nat, Hp.Fl(m2, c, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m1, c, Mc.F.static()), 1n, 0n), eh),
        Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m1, c, Mc.F.static()), 1n, 0n), z),
          Hp.V.stat(rest, m2), Hp.V.stat(rest, m1), er))

# ==============================================================================
# Section 3A: dec.HD, im_agree, all_pos, Cnt/Clo helpers, no_orphan, Cov
# ==============================================================================

def dec.HD(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +D: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>) -> Bool:
  Hp.Room(x, st, List.append(&2, U32, L, D)) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st) && Hp.Cov(x, st, L, rs, fs, chs)

def dec.hd_to_h(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {dec.HD(x, st, L, [], rs, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}:
  Equal.trans(Bool, Hp.H(x, st, L, rs, fs, chs), dec.HD(x, st, L, [], rs, fs, chs), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.Room(x, st, z) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
      Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st) && Hp.Cov(x, st, L, rs, fs, chs),
      L, List.append(&2, U32, L, []), Equal.sym(List<&2, U32>, List.append(&2, U32, L, []), L, dec.app_nil(U32, L))), h)

def dec.h_to_hd(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {dec.HD(x, st, L, [], rs, fs, chs) == True{} : Bool}:
  Equal.trans(Bool, dec.HD(x, st, L, [], rs, fs, chs), Hp.H(x, st, L, rs, fs, chs), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.Room(x, st, z) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
      Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st) && Hp.Cov(x, st, L, rs, fs, chs),
      List.append(&2, U32, L, []), L, dec.app_nil(U32, L)), h)

# Image-range agreement (cells <= im)
# -----------------------------------

def dec.or_false_r(a: Bool) -> {Bool.or(a, False{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def dec.and_false_r(a: Bool) -> {Bool.and(a, False{}) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def dec.nat_add_zero_r(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+k:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(k, 0n), k, dec.nat_add_zero_r(k))

def dec.nat_add_succ_r(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+k:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(k, 1n+b), 1n+Nat.add(k, b), dec.nat_add_succ_r(k, b))

def dec.im_agree_go(n: Nat, +c: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+k:
      Hp.V.same(m1, m2, c) && dec.im_agree_go(k, U32.sub(c, 1), m1, m2)

def dec.ImAgree(+im: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells) -> Bool:
  dec.im_agree_go(U32.to_nat(im), im, m1, m2)

def dec.im_agree_go_refl(n: Nat, +c: U32, +m: Cr.Cir.Cells) -> {dec.im_agree_go(n, c, m, m) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      K.bool.and_i(Hp.V.same(m, m, c), dec.im_agree_go(k, U32.sub(c, 1), m, m),
        dec.v_same_refl(m, c), dec.im_agree_go_refl(k, U32.sub(c, 1), m))

def dec.im_agree_refl(+im: U32, +m: Cr.Cir.Cells) -> {dec.ImAgree(im, m, m) == True{} : Bool}:
  dec.im_agree_go_refl(U32.to_nat(im), im, m)

def dec.im_agree_go_trans(n: Nat, +c: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h12: {dec.im_agree_go(n, c, m1, m2) == True{} : Bool},
  +h23: {dec.im_agree_go(n, c, m2, m3) == True{} : Bool}) ->
  {dec.im_agree_go(n, c, m1, m3) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      K.bool.and_i(Hp.V.same(m1, m3, c), dec.im_agree_go(k, U32.sub(c, 1), m1, m3),
        dec.v_same_trans(m1, m2, m3, c,
          K.bool.and_l(Hp.V.same(m1, m2, c), dec.im_agree_go(k, U32.sub(c, 1), m1, m2), h12),
          K.bool.and_l(Hp.V.same(m2, m3, c), dec.im_agree_go(k, U32.sub(c, 1), m2, m3), h23)),
        dec.im_agree_go_trans(k, U32.sub(c, 1), m1, m2, m3,
          K.bool.and_r(Hp.V.same(m1, m2, c), dec.im_agree_go(k, U32.sub(c, 1), m1, m2), h12),
          K.bool.and_r(Hp.V.same(m2, m3, c), dec.im_agree_go(k, U32.sub(c, 1), m2, m3), h23)))

def dec.im_agree_trans(+im: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h12: {dec.ImAgree(im, m1, m2) == True{} : Bool},
  +h23: {dec.ImAgree(im, m2, m3) == True{} : Bool}) ->
  {dec.ImAgree(im, m1, m3) == True{} : Bool}:
  dec.im_agree_go_trans(U32.to_nat(im), im, m1, m2, m3, h12, h23)

def dec.im_agree_go_store1(n: Nat, +c: U32, +m: Cr.Cir.Cells, +o: U32, +v: U32) ->
  {dec.im_agree_go(n, c, m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      K.bool.and_i(Hp.V.same(m, m2, c), dec.im_agree_go(k, U32.sub(c, 1), m, m2),
        K.bool.and_l(Hp.V.same(m, m2, c), True{}, Hp.agree.store1([c], m, o, v)),
        dec.im_agree_go_store1(k, U32.sub(c, 1), m, o, v))

def dec.im_agree_store1(+im: U32, +m: Cr.Cir.Cells, +o: U32, +v: U32) ->
  {dec.ImAgree(im, m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))) == True{} : Bool}:
  dec.im_agree_go_store1(U32.to_nat(im), im, m, o, v)

def dec.im_agree_go_store_gt(n: Nat, +c: U32, +m: Cr.Cir.Cells, +o: U32, +k: Nat, +v: U32,
  +en: {U32.to_nat(c) == n : Nat}, +hlt: N.Le(1n+n, U32.to_nat(o))) ->
  {dec.im_agree_go(n, c, m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++j:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
      +hne = K.bool.case(U32.is_eq(c, o), {U32.is_eq(c, o) == False{} : Bool},
        heq => (
          +ec = dec.u32_eq_ok(c, o, heq)
          +eo = Equal.trans(Nat, U32.to_nat(o), U32.to_nat(c), 1n+j,
            Equal.cong(U32, Nat, z => U32.to_nat(z), o, c, Equal.sym(U32, c, o, ec)), en)
          Empty.absurd({U32.is_eq(c, o) == False{} : Bool},
            N.not_succ_le(1n+j, N.le_rw_r(1n+(1n+j), U32.to_nat(o), 1n+j, eo, hlt)))),
        hn => hn)
      +h1 = K.bool.and_l(Hp.V.same(m, m2, c), True{},
        Hp.agree.store([c], m, o, k, v, Equal.trans(Bool, Bool.or(U32.is_eq(c, o), False{}), U32.is_eq(c, o), False{},
          dec.or_false_r(U32.is_eq(c, o)), hne)))
      K.bool.and_i(Hp.V.same(m, m2, c), dec.im_agree_go(j, U32.sub(c, 1), m, m2),
        h1, dec.im_agree_go_store_gt(j, U32.sub(c, 1), m, o, k, v, dec.u32_to_nat_sub1(c, j, en),
          N.le_succ(2n+j, U32.to_nat(o), hlt)))

def dec.im_agree_store_own(+x: Hp.Cx, +st: Cr.Cir.State, +o: U32, +k: Nat, +v: U32,
  +hfx: {Hp.Fix(x, st) == True{} : Bool}, +hown: {Hp.V.own(x, st, o) == True{} : Bool}) ->
  {dec.ImAgree(Hp.Cx.im(x), Lg.St.cells(st),
    Cr.Cir.Cells.set(Lg.St.cells(st), o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Lg.St.cells(st), o), v))) == True{} : Bool}:
  dec.im_agree_go_store_gt(U32.to_nat(Hp.Cx.im(x)), Hp.Cx.im(x), Lg.St.cells(st), o, k, v, {==},
    dec.u32_lt_nat(Hp.Cx.im(x), o, dec.fix_own_gt_im(x, st, o, hfx, hown)))

def dec.nat_le_zero(a: Nat, h: N.Le(a, 0n)) -> {Nat.is_eq(a, 0n) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n++k:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(0n, N.le_trans(1n, 1n+k, 0n, N.le_add_r(1n, k), h)))

def dec.im_agree_go_mem(n: Nat, +c: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +w: U32,
  +en: {U32.to_nat(c) == n : Nat},
  +hgo: {dec.im_agree_go(n, c, m1, m2) == True{} : Bool},
  +hnz: {U32.is_zero(w) == False{} : Bool},
  hle: N.Le(U32.to_nat(w), n)) -> {Hp.V.same(m1, m2, w) == True{} : Bool}:
  match n:
    case 0n:
      +ez = dec.u32_zero_of_nat(w, K.nat.is_eq_ok(U32.to_nat(w), 0n,
        dec.nat_le_zero(U32.to_nat(w), hle)))
      K.bool.tf({Hp.V.same(m1, m2, w) == True{} : Bool},
        Equal.trans(Bool, True{}, U32.is_zero(w), False{},
          Equal.cong(U32, Bool, z => U32.is_zero(z), 0, w, Equal.sym(U32, w, 0, ez)), hnz))
    case 1n++j:
      +hc = K.bool.and_l(Hp.V.same(m1, m2, c), dec.im_agree_go(j, U32.sub(c, 1), m1, m2), hgo)
      +hr = K.bool.and_r(Hp.V.same(m1, m2, c), dec.im_agree_go(j, U32.sub(c, 1), m1, m2), hgo)
      K.bool.case(U32.is_eq(c, w), {Hp.V.same(m1, m2, w) == True{} : Bool},
        heq => (
          +ew = dec.u32_eq_ok(c, w, heq)
          %ew : {Hp.V.same(m1, m2, _) == True{} : Bool}
          hc),
        hne => (
          +hne_n = K.bool.case(Nat.is_eq(U32.to_nat(w), 1n+j), {Nat.is_eq(U32.to_nat(w), 1n+j) == False{} : Bool},
            heq_n => (
              +ecw = dec.u32_eq_of_nat(c, w, Equal.trans(Nat, U32.to_nat(c), 1n+j, U32.to_nat(w), en,
                Equal.sym(Nat, U32.to_nat(w), 1n+j, K.nat.is_eq_ok(U32.to_nat(w), 1n+j, heq_n))))
              K.bool.tf({Nat.is_eq(U32.to_nat(w), 1n+j) == False{} : Bool},
                Equal.trans(Bool, True{}, U32.is_eq(c, w), False{},
                  Equal.trans(Bool, True{}, U32.is_eq(w, w), U32.is_eq(c, w),
                    Equal.sym(Bool, U32.is_eq(w, w), True{}, dec.u32_eq_refl(w)),
                    Equal.cong(U32, Bool, z => U32.is_eq(z, w), w, c, Equal.sym(U32, c, w, ecw))), hne))),
            hn => hn)
          dec.im_agree_go_mem(j, U32.sub(c, 1), m1, m2, w, dec.u32_to_nat_sub1(c, j, en), hr, hnz,
            dec.nat_le_of_le_succ_ne(U32.to_nat(w), j, hle, hne_n))))

def dec.im_agree_mem(+im: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +w: U32,
  +him: {dec.ImAgree(im, m1, m2) == True{} : Bool},
  +hnz: {U32.is_zero(w) == False{} : Bool},
  +hle: {U32.is_le(w, im) == True{} : Bool}) -> {Hp.V.same(m1, m2, w) == True{} : Bool}:
  dec.im_agree_go_mem(U32.to_nat(im), im, m1, m2, w, {==}, him, hnz, dec.u32_le_nat(w, im, hle))

def dec.im_agree_v_img(+x: Hp.Cx, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +w: U32,
  +him: {dec.ImAgree(Hp.Cx.im(x), m1, m2) == True{} : Bool}) ->
  {Hp.V.img(x, m2, w) == Hp.V.img(x, m1, w) : Bool}:
  K.bool.case(U32.is_zero(w), {Hp.V.img(x, m2, w) == Hp.V.img(x, m1, w) : Bool},
    hz => (
      %Equal.sym(Bool, U32.is_zero(w), True{}, hz) :
        {Bool.and(Bool.and(Bool.not(_), U32.is_le(w, Hp.Cx.im(x))), Hp.Fl(m2, w, Mc.F.static())) ==
          Bool.and(Bool.and(Bool.not(_), U32.is_le(w, Hp.Cx.im(x))), Hp.Fl(m1, w, Mc.F.static())) : Bool}
      {==}),
    hnz => K.bool.case(U32.is_le(w, Hp.Cx.im(x)), {Hp.V.img(x, m2, w) == Hp.V.img(x, m1, w) : Bool},
      hle => (
        +e0 = dec.v_same_fd0(m1, m2, w, dec.im_agree_mem(Hp.Cx.im(x), m1, m2, w, him, hnz, hle))
        Equal.cong(U32, Bool, f0 => Bool.and(Bool.and(Bool.not(U32.is_zero(w)), U32.is_le(w, Hp.Cx.im(x))),
          U32.is_ne(U32.and(f0, Mc.F.static()), 0)), Hp.Fd(0n, m2, w), Hp.Fd(0n, m1, w), e0)),
      hnle => (
        +e1 = Equal.trans(Bool, Bool.and(Bool.not(U32.is_zero(w)), U32.is_le(w, Hp.Cx.im(x))),
          Bool.and(Bool.not(U32.is_zero(w)), False{}), False{},
          Equal.cong(Bool, Bool, z => Bool.and(Bool.not(U32.is_zero(w)), z), U32.is_le(w, Hp.Cx.im(x)), False{}, hnle),
          dec.and_false_r(Bool.not(U32.is_zero(w))))
        Equal.trans(Bool,
          Bool.and(Bool.and(Bool.not(U32.is_zero(w)), U32.is_le(w, Hp.Cx.im(x))), Hp.Fl(m2, w, Mc.F.static())),
          False{},
          Bool.and(Bool.and(Bool.not(U32.is_zero(w)), U32.is_le(w, Hp.Cx.im(x))), Hp.Fl(m1, w, Mc.F.static())),
          Equal.cong(Bool, Bool, z => Bool.and(z, Hp.Fl(m2, w, Mc.F.static())),
            Bool.and(Bool.not(U32.is_zero(w)), U32.is_le(w, Hp.Cx.im(x))), False{}, e1),
          Equal.sym(Bool,
            Bool.and(Bool.and(Bool.not(U32.is_zero(w)), U32.is_le(w, Hp.Cx.im(x))), Hp.Fl(m1, w, Mc.F.static())),
            False{},
            Equal.cong(Bool, Bool, z => Bool.and(z, Hp.Fl(m1, w, Mc.F.static())),
              Bool.and(Bool.not(U32.is_zero(w)), U32.is_le(w, Hp.Cx.im(x))), False{}, e1))))))

def dec.im_agree_v_in(+x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +w: U32,
  +him: {dec.ImAgree(Hp.Cx.im(x), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool}) ->
  {Hp.V.in(x, st2, L, w) == Hp.V.in(x, st1, L, w) : Bool}:
  Equal.cong(Bool, Bool, z => Bool.or(K.Mem(L, w), z),
    Hp.V.img(x, Lg.St.cells(st2), w), Hp.V.img(x, Lg.St.cells(st1), w),
    dec.im_agree_v_img(x, Lg.St.cells(st1), Lg.St.cells(st2), w, him))

def dec.im_agree_v_all_in(ps: List<&2, U32>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>,
  +him: {dec.ImAgree(Hp.Cx.im(x), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool}) ->
  {Hp.V.all.in(ps, x, st2, L) == Hp.V.all.in(ps, x, st1, L) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      Equal.trans(Bool,
        Bool.and(Hp.V.in(x, st2, L, p), Hp.V.all.in(rest, x, st2, L)),
        Bool.and(Hp.V.in(x, st1, L, p), Hp.V.all.in(rest, x, st2, L)),
        Bool.and(Hp.V.in(x, st1, L, p), Hp.V.all.in(rest, x, st1, L)),
        Equal.cong(Bool, Bool, z => Bool.and(z, Hp.V.all.in(rest, x, st2, L)),
          Hp.V.in(x, st2, L, p), Hp.V.in(x, st1, L, p), dec.im_agree_v_in(x, st1, st2, L, p, him)),
        Equal.cong(Bool, Bool, z => Bool.and(Hp.V.in(x, st1, L, p), z),
          Hp.V.all.in(rest, x, st2, L), Hp.V.all.in(rest, x, st1, L), dec.im_agree_v_all_in(rest, x, st1, st2, L, him)))

def dec.all_static_agree(ps: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +em: {Lg.St.cells(st) == m2 : Cr.Cir.Cells},
  +haL: {Hp.Agree(L, m1, m2) == True{} : Bool},
  +him: {dec.ImAgree(Hp.Cx.im(x), m1, m2) == True{} : Bool},
  +hin: {Hp.V.all.in(ps, x, st, L) == True{} : Bool},
  +hs: {Hp.V.all.static(ps, m1) == True{} : Bool}) ->
  {Hp.V.all.static(ps, m2) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +hp1 = K.bool.and_l(Hp.Fl(m1, p, Mc.F.static()), Hp.V.all.static(rest, m1), hs)
      +hpr = K.bool.and_r(Hp.Fl(m1, p, Mc.F.static()), Hp.V.all.static(rest, m1), hs)
      +hinp = K.bool.and_l(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), hin)
      +hinr = K.bool.and_r(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L), hin)
      +hsame = K.bool.case(K.Mem(L, p), {Hp.V.same(m1, m2, p) == True{} : Bool},
        hm => dec.agree_mem(L, m1, m2, p, haL, hm),
        hnm => (
          +himg2 = dec.or_fr_t(K.Mem(L, p), Hp.V.img(x, Lg.St.cells(st), p), hnm, hinp)
          +himg2b = Equal.trans(Bool, Hp.V.img(x, m2, p), Hp.V.img(x, Lg.St.cells(st), p), True{},
            Equal.cong(Cr.Cir.Cells, Bool, z => Hp.V.img(x, z, p), m2, Lg.St.cells(st), Equal.sym(Cr.Cir.Cells, Lg.St.cells(st), m2, em)), himg2)
          +hnz = K.bool.not_t(U32.is_zero(p), dec.and3_1(Bool.not(U32.is_zero(p)), U32.is_le(p, Hp.Cx.im(x)), Hp.Fl(m2, p, Mc.F.static()), himg2b))
          +hle = dec.and3_2(Bool.not(U32.is_zero(p)), U32.is_le(p, Hp.Cx.im(x)), Hp.Fl(m2, p, Mc.F.static()), himg2b)
          dec.im_agree_mem(Hp.Cx.im(x), m1, m2, p, him, hnz, hle)))
      +e0 = dec.v_same_fd0(m1, m2, p, hsame)
      +hp2 = Equal.trans(Bool, Hp.Fl(m2, p, Mc.F.static()), Hp.Fl(m1, p, Mc.F.static()), True{},
        Equal.cong(U32, Bool, f0 => U32.is_ne(U32.and(f0, Mc.F.static()), 0), Hp.Fd(0n, m2, p), Hp.Fd(0n, m1, p), e0), hp1)
      K.bool.and_i(Hp.Fl(m2, p, Mc.F.static()), Hp.V.all.static(rest, m2), hp2,
        dec.all_static_agree(rest, x, st, L, m1, m2, em, haL, him, hinr, hpr))

def dec.st_ok_agree(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +m1: Cr.Cir.Cells, +u: U32,
  +haL: {Hp.Agree(L, m1, Lg.St.cells(st)) == True{} : Bool},
  +him: {dec.ImAgree(Hp.Cx.im(x), m1, Lg.St.cells(st)) == True{} : Bool},
  +hsu: {Hp.V.same(m1, Lg.St.cells(st), u) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), u), x, st, L) == True{} : Bool},
  +hok1: {Hp.V.st.ok(m1, u) == True{} : Bool}) ->
  {Hp.V.st.ok(Lg.St.cells(st), u) == True{} : Bool}:
  +m2 = Lg.St.cells(st)
  +e0 = dec.v_same_fd0(m1, m2, u, hsu)
  +ep = dec.v_same_ptrs(m1, m2, u, hsu)
  K.bool.case(Hp.Fl(m2, u, Mc.F.static()), {Hp.V.st.ok(m2, u) == True{} : Bool},
    hst2 => (
      +hst1 = Equal.trans(Bool, Hp.Fl(m1, u, Mc.F.static()), Hp.Fl(m2, u, Mc.F.static()), True{},
        Equal.cong(U32, Bool, f0 => U32.is_ne(U32.and(f0, Mc.F.static()), 0), Hp.Fd(0n, m1, u), Hp.Fd(0n, m2, u), Equal.sym(U32, Hp.Fd(0n, m2, u), Hp.Fd(0n, m1, u), e0)), hst2)
      +hbody1 = dec.or_fr_t(Bool.not(Hp.Fl(m1, u, Mc.F.static())),
        Hp.V.all.static(Hp.Ptrs(m1, u), m1) && (Bool.not(U32.is_zero(Hp.Tg(m1, u))) || Bool.not(U32.is_zero(Hp.Fv(m1, u)))),
        Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m1, u, Mc.F.static()), True{}, hst1), hok1)
      +has1 = K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m1, u), m1), Bool.not(U32.is_zero(Hp.Tg(m1, u))) || Bool.not(U32.is_zero(Hp.Fv(m1, u))), hbody1)
      +hnp1 = K.bool.and_r(Hp.V.all.static(Hp.Ptrs(m1, u), m1), Bool.not(U32.is_zero(Hp.Tg(m1, u))) || Bool.not(U32.is_zero(Hp.Fv(m1, u))), hbody1)
      +has1b = Equal.trans(Bool, Hp.V.all.static(Hp.Ptrs(m2, u), m1), Hp.V.all.static(Hp.Ptrs(m1, u), m1), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.static(z, m1), Hp.Ptrs(m2, u), Hp.Ptrs(m1, u), ep), has1)
      +has2 = dec.all_static_agree(Hp.Ptrs(m2, u), x, st, L, m1, m2, {==}, haL, him, hin, has1b)
      +hnp2 = Equal.trans(Bool,
        Bool.not(U32.is_zero(Hp.Tg(m2, u))) || Bool.not(U32.is_zero(Hp.Fv(m2, u))),
        Bool.not(U32.is_zero(Hp.Tg(m1, u))) || Bool.not(U32.is_zero(Hp.Fv(m1, u))), True{},
        Equal.cong(U32, Bool, f0 => Bool.not(U32.is_zero(U32.and(f0, 63))) || Bool.not(U32.is_zero(U32.shrn(f0, 13n))),
          Hp.Fd(0n, m2, u), Hp.Fd(0n, m1, u), e0), hnp1)
      K.bool.or_r(Bool.not(Hp.Fl(m2, u, Mc.F.static())),
        Hp.V.all.static(Hp.Ptrs(m2, u), m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, u))) || Bool.not(U32.is_zero(Hp.Fv(m2, u)))),
        K.bool.and_i(Hp.V.all.static(Hp.Ptrs(m2, u), m2), Bool.not(U32.is_zero(Hp.Tg(m2, u))) || Bool.not(U32.is_zero(Hp.Fv(m2, u))), has2, hnp2))),
    hnst2 => K.bool.or_l(Bool.not(Hp.Fl(m2, u, Mc.F.static())),
      Hp.V.all.static(Hp.Ptrs(m2, u), m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, u))) || Bool.not(U32.is_zero(Hp.Fv(m2, u)))),
      Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, u, Mc.F.static()), False{}, hnst2)))

# Cnt, Clo, and all_pos helpers
# -----------------------------

def dec.cnt_go_mem(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +u: U32,
  +hcnt: {Hp.Cnt.go(cs, m, L, rs) == True{} : Bool},
  +hm: {K.Mem(cs, u) == True{} : Bool},
  +hct: {Hp.V.counted(m, u) == True{} : Bool}) ->
  {U32.to_nat(Hp.Fd(1n, m, u)) == Nat.add(Hp.V.refs(L, m, u), Hp.Rt.count(rs, u)) : Nat}:
  match cs:
    case Nil{}:
      K.bool.tf({U32.to_nat(Hp.Fd(1n, m, u)) == Nat.add(Hp.V.refs(L, m, u), Hp.Rt.count(rs, u)) : Nat},
        Equal.sym(Bool, False{}, True{}, hm))
    case Con{+c, +rest}:
      +hc = K.bool.and_l(Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      K.bool.case(U32.is_eq(c, u), {U32.to_nat(Hp.Fd(1n, m, u)) == Nat.add(Hp.V.refs(L, m, u), Hp.Rt.count(rs, u)) : Nat},
        heq => (
          +eu = dec.u32_eq_ok(c, u, heq)
          +hct_c = Equal.trans(Bool, Hp.V.counted(m, c), Hp.V.counted(m, u), True{},
            Equal.cong(U32, Bool, z => Hp.V.counted(m, z), c, u, eu), hct)
          +heq_n = dec.or_fr_t(Bool.not(Hp.V.counted(m, c)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))),
            Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.counted(m, c), True{}, hct_c), hc)
          %eu : {U32.to_nat(Hp.Fd(1n, m, _)) == Nat.add(Hp.V.refs(L, m, _), Hp.Rt.count(rs, _)) : Nat}
          K.nat.is_eq_ok(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), heq_n)),
        hne => dec.cnt_go_mem(rest, m, L, rs, u, hr, dec.or_fr_t(U32.is_eq(c, u), K.Mem(rest, u), hne, hm), hct))

def dec.clo_go_mem(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +u: U32,
  +hclo: {Hp.Clo.go(cs, x, st, L) == True{} : Bool},
  +hm: {K.Mem(cs, u) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), u), x, st, L) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.tf({Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), u), x, st, L) == True{} : Bool},
        Equal.sym(Bool, False{}, True{}, hm))
    case Con{+c, +rest}:
      +hc = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +hr = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      K.bool.case(U32.is_eq(c, u), {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), u), x, st, L) == True{} : Bool},
        heq => (
          +eu = dec.u32_eq_ok(c, u, heq)
          %eu : {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), _), x, st, L) == True{} : Bool}
          hc),
        hne => dec.clo_go_mem(rest, x, st, L, u, hr, dec.or_fr_t(U32.is_eq(c, u), K.Mem(rest, u), hne, hm)))

def dec.clo_go_agree(cs: List<&2, U32>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>,
  +ha: {Hp.Agree(cs, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +him: {dec.ImAgree(Hp.Cx.im(x), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hclo: {Hp.Clo.go(cs, x, st1, L) == True{} : Bool}) ->
  {Hp.Clo.go(cs, x, st2, L) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m1 = Lg.St.cells(st1)
      +m2 = Lg.St.cells(st2)
      +ep = dec.v_same_ptrs(m1, m2, c, K.bool.and_l(Hp.V.same(m1, m2, c), Hp.Agree(rest, m1, m2), ha))
      +hc1 = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(m1, c), x, st1, L), Hp.Clo.go(rest, x, st1, L), hclo)
      +hc2 = Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m2, c), x, st2, L), Hp.V.all.in(Hp.Ptrs(m1, c), x, st2, L), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st2, L), Hp.Ptrs(m2, c), Hp.Ptrs(m1, c), ep),
        Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m1, c), x, st2, L), Hp.V.all.in(Hp.Ptrs(m1, c), x, st1, L), True{},
          dec.im_agree_v_all_in(Hp.Ptrs(m1, c), x, st1, st2, L, him), hc1))
      K.bool.and_i(Hp.V.all.in(Hp.Ptrs(m2, c), x, st2, L), Hp.Clo.go(rest, x, st2, L), hc2,
        dec.clo_go_agree(rest, x, st1, st2, L,
          K.bool.and_r(Hp.V.same(m1, m2, c), Hp.Agree(rest, m1, m2), ha), him,
          K.bool.and_r(Hp.V.all.in(Hp.Ptrs(m1, c), x, st1, L), Hp.Clo.go(rest, x, st1, L), hclo)))

def dec.clo_go_rm_target(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +o: U32,
  +hz: {Hp.V.refs(cs, Lg.St.cells(st), o) == 0n : Nat},
  +hclo: {Hp.Clo.go(cs, x, st, L) == True{} : Bool}) ->
  {Hp.Clo.go(cs, x, st, dec.rm(L, o)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m = Lg.St.cells(st)
      +hz_c = dec.nat_zero_add_l(Hp.V.occ(Hp.Ptrs(m, c), o), Hp.V.refs(rest, m, o), hz)
      +hz_r = dec.nat_zero_add_r(Hp.V.occ(Hp.Ptrs(m, c), o), Hp.V.refs(rest, m, o), hz)
      +hnm = K.bool.case(K.Mem(Hp.Ptrs(m, c), o), {K.Mem(Hp.Ptrs(m, c), o) == False{} : Bool},
        hm => Empty.absurd({K.Mem(Hp.Ptrs(m, c), o) == False{} : Bool},
          N.not_succ_le(0n, N.le_rw_r(1n, Hp.V.occ(Hp.Ptrs(m, c), o), 0n, hz_c, dec.v_occ_pos(Hp.Ptrs(m, c), o, hm)))),
        hn => hn)
      K.bool.and_i(Hp.V.all.in(Hp.Ptrs(m, c), x, st, dec.rm(L, o)), Hp.Clo.go(rest, x, st, dec.rm(L, o)),
        dec.v_all_in_rm(Hp.Ptrs(m, c), x, st, L, o, hnm,
          K.bool.and_l(Hp.V.all.in(Hp.Ptrs(m, c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)),
        dec.clo_go_rm_target(rest, x, st, L, o, hz_r,
          K.bool.and_r(Hp.V.all.in(Hp.Ptrs(m, c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)))

def dec.clo_go_rm_list(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +o: U32,
  +hclo: {Hp.Clo.go(cs, x, st, L) == True{} : Bool}) ->
  {Hp.Clo.go(dec.rm(cs, o), x, st, L) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +hc = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +hr = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      K.bool.case(U32.is_eq(c, o), {Hp.Clo.go(Bool.pick(List<&2, U32>, U32.is_eq(c, o), rest, Con{c, dec.rm(rest, o)}), x, st, L) == True{} : Bool},
        heq => (
          %Equal.sym(Bool, U32.is_eq(c, o), True{}, heq) : {Hp.Clo.go(Bool.pick(List<&2, U32>, _, rest, Con{c, dec.rm(rest, o)}), x, st, L) == True{} : Bool}
          hr),
        hne => (
          %Equal.sym(Bool, U32.is_eq(c, o), False{}, hne) : {Hp.Clo.go(Bool.pick(List<&2, U32>, _, rest, Con{c, dec.rm(rest, o)}), x, st, L) == True{} : Bool}
          K.bool.and_i(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), Hp.Clo.go(dec.rm(rest, o), x, st, L),
            hc, dec.clo_go_rm_list(rest, x, st, L, o, hr))))

def dec.clo_rm(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +o: U32,
  +hz: {Hp.V.refs(L, Lg.St.cells(st), o) == 0n : Nat},
  +hclo: {Hp.Clo(x, st, L) == True{} : Bool}) ->
  {Hp.Clo(x, st, dec.rm(L, o)) == True{} : Bool}:
  dec.clo_go_rm_list(L, x, st, dec.rm(L, o), o, dec.clo_go_rm_target(L, x, st, L, o, hz, hclo))

def dec.all_pos(cs: List<&2, U32>, +m: Cr.Cir.Cells) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+c, +rest}:
      (Bool.not(Hp.V.counted(m, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m, c)))) && dec.all_pos(rest, m)

def dec.all_pos_mem(cs: List<&2, U32>, +m: Cr.Cir.Cells, +u: U32,
  +hap: {dec.all_pos(cs, m) == True{} : Bool},
  +hm: {K.Mem(cs, u) == True{} : Bool},
  +hct: {Hp.V.counted(m, u) == True{} : Bool}) ->
  {U32.is_zero(Hp.Fd(1n, m, u)) == False{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.tf({U32.is_zero(Hp.Fd(1n, m, u)) == False{} : Bool}, Equal.sym(Bool, False{}, True{}, hm))
    case Con{+c, +rest}:
      +hc = K.bool.and_l(Bool.not(Hp.V.counted(m, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m, c))), dec.all_pos(rest, m), hap)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m, c))), dec.all_pos(rest, m), hap)
      K.bool.case(U32.is_eq(c, u), {U32.is_zero(Hp.Fd(1n, m, u)) == False{} : Bool},
        heq => (
          +eu = dec.u32_eq_ok(c, u, heq)
          +hct_c = Equal.trans(Bool, Hp.V.counted(m, c), Hp.V.counted(m, u), True{},
            Equal.cong(U32, Bool, z => Hp.V.counted(m, z), c, u, eu), hct)
          +hnz_c = K.bool.not_t(U32.is_zero(Hp.Fd(1n, m, c)),
            dec.or_fr_t(Bool.not(Hp.V.counted(m, c)), Bool.not(U32.is_zero(Hp.Fd(1n, m, c))),
              Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.counted(m, c), True{}, hct_c), hc))
          %eu : {U32.is_zero(Hp.Fd(1n, m, _)) == False{} : Bool}
          hnz_c),
        hne => dec.all_pos_mem(rest, m, u, hr, dec.or_fr_t(U32.is_eq(c, u), K.Mem(rest, u), hne, hm), hct))

def dec.all_pos_rm(cs: List<&2, U32>, +m: Cr.Cir.Cells, +o: U32,
  +hap: {dec.all_pos(cs, m) == True{} : Bool}) ->
  {dec.all_pos(dec.rm(cs, o), m) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +hc = K.bool.and_l(Bool.not(Hp.V.counted(m, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m, c))), dec.all_pos(rest, m), hap)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m, c))), dec.all_pos(rest, m), hap)
      K.bool.case(U32.is_eq(c, o), {dec.all_pos(Bool.pick(List<&2, U32>, U32.is_eq(c, o), rest, Con{c, dec.rm(rest, o)}), m) == True{} : Bool},
        heq => (
          %Equal.sym(Bool, U32.is_eq(c, o), True{}, heq) : {dec.all_pos(Bool.pick(List<&2, U32>, _, rest, Con{c, dec.rm(rest, o)}), m) == True{} : Bool}
          hr),
        hne => (
          %Equal.sym(Bool, U32.is_eq(c, o), False{}, hne) : {dec.all_pos(Bool.pick(List<&2, U32>, _, rest, Con{c, dec.rm(rest, o)}), m) == True{} : Bool}
          K.bool.and_i(Bool.not(Hp.V.counted(m, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m, c))), dec.all_pos(dec.rm(rest, o), m),
            hc, dec.all_pos_rm(rest, m, o, hr))))

def dec.all_pos_store1(cs: List<&2, U32>, +m: Cr.Cir.Cells, +o: U32, +v: U32,
  +hv: {U32.is_zero(v) == False{} : Bool},
  +hap: {dec.all_pos(cs, m) == True{} : Bool}) ->
  {dec.all_pos(cs, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +hc = K.bool.and_l(Bool.not(Hp.V.counted(m, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m, c))), dec.all_pos(rest, m), hap)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m, c))), dec.all_pos(rest, m), hap)
      +e0 = dec.v_same_fd0(m, m2, c, K.bool.and_l(Hp.V.same(m, m2, c), True{}, Hp.agree.store1([c], m, o, v)))
      +hc2 = K.bool.case(U32.is_eq(o, c), {Bool.not(Hp.V.counted(m2, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m2, c))) == True{} : Bool},
        heq => (
          +ec = dec.u32_eq_ok(o, c, heq)
          +e1 = Equal.trans(U32, Hp.Fd(1n, m2, c), Hp.Fd(1n, m2, o), v,
            Equal.cong(U32, U32, z => Hp.Fd(1n, m2, z), c, o, Equal.sym(U32, o, c, ec)),
            dec.fd_store_same(m, o, 1n, v, 1n, {==}, {==}))
          K.bool.or_r(Bool.not(Hp.V.counted(m2, c)), Bool.not(U32.is_zero(Hp.Fd(1n, m2, c))),
            Equal.trans(Bool, Bool.not(U32.is_zero(Hp.Fd(1n, m2, c))), Bool.not(U32.is_zero(v)), True{},
              Equal.cong(U32, Bool, z => Bool.not(U32.is_zero(z)), Hp.Fd(1n, m2, c), v, e1),
              Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_zero(v), False{}, hv)))),
        hne => (
          +e1 = dec.fd_store_ne(m, o, 1n, v, 1n, c, hne)
          Equal.trans(Bool,
            Bool.not(Hp.V.counted(m2, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m2, c))),
            Bool.not(Hp.V.counted(m, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m, c))), True{},
            Equal.trans(Bool,
              Bool.not(Hp.V.counted(m2, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m2, c))),
              Bool.not(Hp.V.counted(m, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m2, c))),
              Bool.not(Hp.V.counted(m, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m, c))),
              Equal.cong(U32, Bool, f0 => Bool.not(U32.is_lt(U32.and(f0, 63), 19) && Bool.not(U32.is_ne(U32.and(f0, Mc.F.static()), 0)) && Bool.not(U32.is_ne(U32.and(f0, Mc.F.build()), 0))) || Bool.not(U32.is_zero(Hp.Fd(1n, m2, c))),
                Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0),
              Equal.cong(U32, Bool, f1 => Bool.not(Hp.V.counted(m, c)) || Bool.not(U32.is_zero(f1)),
                Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), e1)), hc)))
      K.bool.and_i(Bool.not(Hp.V.counted(m2, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m2, c))), dec.all_pos(rest, m2),
        hc2, dec.all_pos_store1(rest, m, o, v, hv, hr))

def dec.all_pos_store_out(cs: List<&2, U32>, +m: Cr.Cir.Cells, +o: U32, +k: Nat, +v: U32,
  +hnm: {K.Mem(cs, o) == False{} : Bool},
  +hap: {dec.all_pos(cs, m) == True{} : Bool}) ->
  {dec.all_pos(cs, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
      +hne = dec.u32_ne_sym(c, o, dec.or_fl(U32.is_eq(c, o), K.Mem(rest, o), hnm))
      +e0 = dec.fd_store_ne(m, o, k, v, 0n, c, hne)
      +e1 = dec.fd_store_ne(m, o, k, v, 1n, c, hne)
      +hc = K.bool.and_l(Bool.not(Hp.V.counted(m, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m, c))), dec.all_pos(rest, m), hap)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m, c))), dec.all_pos(rest, m), hap)
      +hc2 = Equal.trans(Bool,
        Bool.not(Hp.V.counted(m2, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m2, c))),
        Bool.not(Hp.V.counted(m, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m, c))), True{},
        Equal.trans(Bool,
          Bool.not(Hp.V.counted(m2, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m2, c))),
          Bool.not(Hp.V.counted(m, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m2, c))),
          Bool.not(Hp.V.counted(m, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m, c))),
          Equal.cong(U32, Bool, f0 => Bool.not(U32.is_lt(U32.and(f0, 63), 19) && Bool.not(U32.is_ne(U32.and(f0, Mc.F.static()), 0)) && Bool.not(U32.is_ne(U32.and(f0, Mc.F.build()), 0))) || Bool.not(U32.is_zero(Hp.Fd(1n, m2, c))),
            Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0),
          Equal.cong(U32, Bool, f1 => Bool.not(Hp.V.counted(m, c)) || Bool.not(U32.is_zero(f1)),
            Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), e1)), hc)
      K.bool.and_i(Bool.not(Hp.V.counted(m2, c)) || Bool.not(U32.is_zero(Hp.Fd(1n, m2, c))), dec.all_pos(rest, m2),
        hc2, dec.all_pos_store_out(rest, m, o, k, v, dec.or_fr(U32.is_eq(c, o), K.Mem(rest, o), hnm), hr))

def dec.all_pos_of_hd.go(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hfx: {Hp.Fix(x, st) == True{} : Bool},
  +hcnt: {Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool},
  +hr: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hf: {Hp.Frs(fs, x, st) == True{} : Bool},
  +hc: {Hp.Chs(chs, x, st) == True{} : Bool},
  +hcov: {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool},
  +hnbf: {dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), Lg.St.cells(st)) == True{} : Bool},
  +hnbc: {dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st)), Lg.St.cells(st)) == True{} : Bool},
  +hsub: {R.Live.sub(cs, L) == True{} : Bool}) ->
  {dec.all_pos(cs, Lg.St.cells(st)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +m = Lg.St.cells(st)
      +hmu = K.bool.and_l(K.Mem(L, u), R.Live.sub(rest, L), hsub)
      +hsub_r = K.bool.and_r(K.Mem(L, u), R.Live.sub(rest, L), hsub)
      +hs = Hp.V.held(st, rs, fs, chs)
      +hcg = dec.and3_1(Hp.Cov.go(L, m, hs), Hp.V.all.in(hs, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hai = dec.and3_2(Hp.Cov.go(L, m, hs), Hp.V.all.in(hs, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hu = K.bool.case(Hp.V.counted(m, u), {Bool.not(Hp.V.counted(m, u)) || Bool.not(U32.is_zero(Hp.Fd(1n, m, u))) == True{} : Bool},
        hct => (
          +hlt = dec.and3_1(U32.is_lt(Hp.Tg(m, u), 19), Bool.not(Hp.Fl(m, u, Mc.F.static())), Bool.not(Hp.Fl(m, u, Mc.F.build())), hct)
          +hns = K.bool.not_t(Hp.Fl(m, u, Mc.F.static()),
            dec.and3_2(U32.is_lt(Hp.Tg(m, u), 19), Bool.not(Hp.Fl(m, u, Mc.F.static())), Bool.not(Hp.Fl(m, u, Mc.F.build())), hct))
          +hheld = dec.or_fr_t(Hp.Fl(m, u, Mc.F.static()), K.Mem(hs, u), hns, dec.cov_go_held(L, m, hs, u, hcg, hmu))
          +href = dec.v_held_has_ref(x, st, L, rs, fs, chs, u, hfx, hr, hf, hc, hnbf, hnbc, hai, hheld, hlt, hns)
          +ecnt = dec.cnt_go_mem(L, m, L, rs, u, hcnt, hmu, hct)
          +hle1 = N.le_rw_r(1n, Nat.add(Hp.V.refs(L, m, u), Hp.Rt.count(rs, u)), U32.to_nat(Hp.Fd(1n, m, u)),
            Equal.sym(Nat, U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Hp.V.refs(L, m, u), Hp.Rt.count(rs, u)), ecnt), href)
          +hnz = K.bool.case(U32.is_zero(Hp.Fd(1n, m, u)), {U32.is_zero(Hp.Fd(1n, m, u)) == False{} : Bool},
            hz => (
              +ez = dec.u32_eq_ok(Hp.Fd(1n, m, u), 0, hz)
              +en = Equal.cong(U32, Nat, z => U32.to_nat(z), Hp.Fd(1n, m, u), 0, ez)
              Empty.absurd({U32.is_zero(Hp.Fd(1n, m, u)) == False{} : Bool},
                N.not_succ_le(0n, N.le_rw_r(1n, U32.to_nat(Hp.Fd(1n, m, u)), 0n, en, hle1)))),
            hn => hn)
          K.bool.or_r(Bool.not(Hp.V.counted(m, u)), Bool.not(U32.is_zero(Hp.Fd(1n, m, u))),
            Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_zero(Hp.Fd(1n, m, u)), False{}, hnz))),
        hnct => K.bool.or_l(Bool.not(Hp.V.counted(m, u)), Bool.not(U32.is_zero(Hp.Fd(1n, m, u))),
          Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.counted(m, u), False{}, hnct)))
      K.bool.and_i(Bool.not(Hp.V.counted(m, u)) || Bool.not(U32.is_zero(Hp.Fd(1n, m, u))), dec.all_pos(rest, m),
        hu, dec.all_pos_of_hd.go(rest, x, st, L, rs, fs, chs, hfx, hcnt, hr, hf, hc, hcov, hnbf, hnbc, hsub_r))

# No-orphan induction and Cov reconstruction
# ------------------------------------------

def dec.ref_parent_elim(+L: List<&2, U32>, +m: Cr.Cir.Cells, +u: U32,
  w: dec.RefParentWit<L, m, u>, -G: Type,
  f: @+p:U32 -> @+hmp:{K.Mem(L, p) == True{} : Bool} -> @+hpu:{K.Mem(Hp.Ptrs(m, p), u) == True{} : Bool} -> G) -> G:
  match w:
    case dec.RefParentWit{+p, +hmp, +hpu}:
      f(p, hmp, hpu)

def dec.tm_le_elim(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +u: U32, +sz: Nat,
  w: dec.TmLeWit<g, x, m, u, sz>, -G: Type,
  f: @+du:Nat -> @+tu:Bk.Term -> @+he:{Hp.V.tm(g, x, m, u, du) == Some{tu} : Maybe<&2, Bk.Term>} -> N.Le(Pg.Term.size(tu), sz) -> G) -> G:
  match w:
    case dec.TmLeWit{+du, +tu, +he, hle}:
      f(du, tu, he, hle)

def dec.tm_lt_elim(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +u: U32, +sz: Nat,
  w: dec.TmLtWit<g, x, m, u, sz>, -G: Type,
  f: @+du:Nat -> @+tu:Bk.Term -> @+he:{Hp.V.tm(g, x, m, u, du) == Some{tu} : Maybe<&2, Bk.Term>} -> N.Le(1n+Pg.Term.size(tu), sz) -> G) -> G:
  match w:
    case dec.TmLtWit{+du, +tu, +he, hlt}:
      f(du, tu, he, hlt)

type dec.OrphanWit<-x: Hp.Cx, -st0: Cr.Cir.State, -st2: Cr.Cir.State, -L2: List<&2, U32>, -rs: List<&2, Hp.Rt>,
  -fs: List<&2, A.AF>, -chs: List<&2, Hp.Ch>, -sz_u: Nat, -sz_c: Nat> is Data:
  dec.OrphanWit{p: U32, dp: Nat, tp: Bk.Term,
    hmp2: {K.Mem(L2, p) == True{} : Bool},
    hnsp2: {Hp.Fl(Lg.St.cells(st2), p, Mc.F.static()) == False{} : Bool},
    hnhp2: {K.Mem(Hp.V.held(st2, rs, fs, chs), p) == False{} : Bool},
    hep: {Hp.V.tm(U32.to_nat(Lg.St.next(st0)), x, Lg.St.cells(st0), p, dp) == Some{tp} : Maybe<&2, Bk.Term>},
    hlt: N.Le(1n+sz_u, Pg.Term.size(tp)),
    hle_c: N.Le(Pg.Term.size(tp), sz_c)}

def dec.orphan_wit_elim(+x: Hp.Cx, +st0: Cr.Cir.State, +st2: Cr.Cir.State, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +sz_u: Nat, +sz_c: Nat,
  w: dec.OrphanWit<x, st0, st2, L2, rs, fs, chs, sz_u, sz_c>, -G: Type,
  f: @+p:U32 -> @+dp:Nat -> @+tp:Bk.Term ->
     @+hmp2:{K.Mem(L2, p) == True{} : Bool} ->
     @+hnsp2:{Hp.Fl(Lg.St.cells(st2), p, Mc.F.static()) == False{} : Bool} ->
     @+hnhp2:{K.Mem(Hp.V.held(st2, rs, fs, chs), p) == False{} : Bool} ->
     @+hep:{Hp.V.tm(U32.to_nat(Lg.St.next(st0)), x, Lg.St.cells(st0), p, dp) == Some{tp} : Maybe<&2, Bk.Term>} ->
     N.Le(1n+sz_u, Pg.Term.size(tp)) -> N.Le(Pg.Term.size(tp), sz_c) -> G) -> G:
  match w:
    case dec.OrphanWit{+p, +dp, +tp, +hmp2, +hnsp2, +hnhp2, +hep, hlt, hle_c}:
      f(p, dp, tp, hmp2, hnsp2, hnhp2, hep, hlt, hle_c)

def dec.orphan_step(+x: Hp.Cx, +st0: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>,
  +c: U32, +d: Nat, +t_c: Bk.Term,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +u: U32, +du: Nat, +tu: Bk.Term,
  +enx: {Lg.St.next(st2) == Lg.St.next(st0) : U32},
  +hfx0: {Hp.Fix(x, st0) == True{} : Bool},
  +he_c: {Hp.V.tm(U32.to_nat(Lg.St.next(st0)), x, Lg.St.cells(st0), c, d) == Some{t_c} : Maybe<&2, Bk.Term>},
  +hcg0: {Hp.Cov.go(L, Lg.St.cells(st0), Hp.V.held(st0, Con{Hp.Rt{c, d, t_c}, rs}, fs, chs)) == True{} : Bool},
  +hsub: {R.Live.sub(L2, L) == True{} : Bool},
  +ha2: {Hp.Agree(L2, Lg.St.cells(st0), Lg.St.cells(st2)) == True{} : Bool},
  +hcnt2: {Hp.Cnt(Lg.St.cells(st2), L2, rs) == True{} : Bool},
  +hap2: {dec.all_pos(L2, Lg.St.cells(st2)) == True{} : Bool},
  +hr2: {Hp.Rts(rs, x, st2) == True{} : Bool},
  +hf2: {Hp.Frs(fs, x, st2) == True{} : Bool},
  +hc2: {Hp.Chs(chs, x, st2) == True{} : Bool},
  +hnbf2: {dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp())), Lg.St.cells(st2)) == True{} : Bool},
  +hnbc2: {dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st2)), Lg.St.cells(st2)) == True{} : Bool},
  +eh: {Hp.V.held(st2, rs, fs, chs) == Hp.V.held(st0, rs, fs, chs) : List<&2, U32>},
  +hmu: {K.Mem(L2, u) == True{} : Bool},
  +hnsu: {Hp.Fl(Lg.St.cells(st2), u, Mc.F.static()) == False{} : Bool},
  +hnhu: {K.Mem(Hp.V.held(st2, rs, fs, chs), u) == False{} : Bool},
  +heu: {Hp.V.tm(U32.to_nat(Lg.St.next(st0)), x, Lg.St.cells(st0), u, du) == Some{tu} : Maybe<&2, Bk.Term>}) ->
  dec.OrphanWit<x, st0, st2, L2, rs, fs, chs, Pg.Term.size(tu), Pg.Term.size(t_c)>:
  +g = U32.to_nat(Lg.St.next(st0))
  +m0 = Lg.St.cells(st0)
  +m2 = Lg.St.cells(st2)
  +hsu = dec.agree_mem(L2, m0, m2, u, ha2, hmu)
  +e0u = dec.v_same_fd0(m0, m2, u, hsu)
  +hlt0 = dec.v_tm_some_tg_lt19(g, x, m0, u, du, tu, heu)
  +hnb0 = dec.v_tm_some_nobuild(g, x, m0, u, du, tu, heu)
  +hlt2 = Equal.trans(Bool, U32.is_lt(Hp.Tg(m2, u), 19), U32.is_lt(Hp.Tg(m0, u), 19), True{},
    Equal.cong(U32, Bool, f0 => U32.is_lt(U32.and(f0, 63), 19), Hp.Fd(0n, m2, u), Hp.Fd(0n, m0, u), e0u), hlt0)
  +hnb2 = Equal.trans(Bool, Hp.Fl(m2, u, Mc.F.build()), Hp.Fl(m0, u, Mc.F.build()), False{},
    Equal.cong(U32, Bool, f0 => U32.is_ne(U32.and(f0, Mc.F.build()), 0), Hp.Fd(0n, m2, u), Hp.Fd(0n, m0, u), e0u), hnb0)
  +hct2 = dec.and3_i(U32.is_lt(Hp.Tg(m2, u), 19), Bool.not(Hp.Fl(m2, u, Mc.F.static())), Bool.not(Hp.Fl(m2, u, Mc.F.build())),
    hlt2, Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, u, Mc.F.static()), False{}, hnsu),
    Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, u, Mc.F.build()), False{}, hnb2))
  +hnz = dec.all_pos_mem(L2, m2, u, hap2, hmu, hct2)
  +ecnt = dec.cnt_go_mem(L2, m2, L2, rs, u, hcnt2, hmu, hct2)
  +hnh_rc = dec.or_fl(K.Mem(Hp.Rts.cells(rs, st2), u),
    K.Mem(List.append(&2, U32, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Chs.cells(chs, st2)), u),
    Equal.trans(Bool,
      Bool.or(K.Mem(Hp.Rts.cells(rs, st2), u), K.Mem(List.append(&2, U32, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Chs.cells(chs, st2)), u)),
      K.Mem(Hp.V.held(st2, rs, fs, chs), u), False{},
      Equal.sym(Bool, K.Mem(Hp.V.held(st2, rs, fs, chs), u),
        Bool.or(K.Mem(Hp.Rts.cells(rs, st2), u), K.Mem(List.append(&2, U32, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Chs.cells(chs, st2)), u)),
        dec.mem_app(Hp.Rts.cells(rs, st2), List.append(&2, U32, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Chs.cells(chs, st2)), u)), hnhu))
  +hrt0 = dec.rt_count_zero_of_not_held(rs, x, st2, u, hr2, hnh_rc)
  +erefs = Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m2, u)), Nat.add(Hp.V.refs(L2, m2, u), 0n), Hp.V.refs(L2, m2, u),
    Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m2, u)), Nat.add(Hp.V.refs(L2, m2, u), Hp.Rt.count(rs, u)), Nat.add(Hp.V.refs(L2, m2, u), 0n),
      ecnt, Equal.cong(Nat, Nat, z => Nat.add(Hp.V.refs(L2, m2, u), z), Hp.Rt.count(rs, u), 0n, hrt0)),
    dec.nat_add_zero_r(Hp.V.refs(L2, m2, u)))
  dec.fix_next_pos.go(U32.to_nat(Hp.Fd(1n, m2, u)), Hp.Fd(1n, m2, u), {==}, hnz, dec.OrphanWit<x, st0, st2, L2, rs, fs, chs, Pg.Term.size(tu), Pg.Term.size(t_c)>, k => ek => (
    +hpos_refs = N.le_rw_r(1n, 1n+k, Hp.V.refs(L2, m2, u),
      Equal.trans(Nat, 1n+k, U32.to_nat(Hp.Fd(1n, m2, u)), Hp.V.refs(L2, m2, u),
        Equal.sym(Nat, U32.to_nat(Hp.Fd(1n, m2, u)), 1n+k, ek), erefs),
      N.le_add_r(1n, k))
    dec.ref_parent_elim(L2, m2, u, dec.v_refs_has_parent(L2, m2, u, hpos_refs), dec.OrphanWit<x, st0, st2, L2, rs, fs, chs, Pg.Term.size(tu), Pg.Term.size(t_c)>, p => hmp2 => hpu2 => (
      +hsp = dec.agree_mem(L2, m0, m2, p, ha2, hmp2)
      +e0p = dec.v_same_fd0(m0, m2, p, hsp)
      +epp = dec.v_same_ptrs(m0, m2, p, hsp)
      +hpu0 = Equal.trans(Bool, K.Mem(Hp.Ptrs(m0, p), u), K.Mem(Hp.Ptrs(m2, p), u), True{},
        Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, u), Hp.Ptrs(m0, p), Hp.Ptrs(m2, p), Equal.sym(List<&2, U32>, Hp.Ptrs(m2, p), Hp.Ptrs(m0, p), epp)), hpu2)
      +hmp0 = dec.live_sub_mem(L2, L, p, hsub, hmp2)
      +hnsu0 = Equal.trans(Bool, Hp.Fl(m0, u, Mc.F.static()), Hp.Fl(m2, u, Mc.F.static()), False{},
        Equal.cong(U32, Bool, f0 => U32.is_ne(U32.and(f0, Mc.F.static()), 0), Hp.Fd(0n, m0, u), Hp.Fd(0n, m2, u), Equal.sym(U32, Hp.Fd(0n, m2, u), Hp.Fd(0n, m0, u), e0u)), hnsu)
      +hnsp0 = K.bool.case(Hp.Fl(m0, p, Mc.F.static()), {Hp.Fl(m0, p, Mc.F.static()) == False{} : Bool},
        hsp_t => (
          +hsu0 = dec.st_ok_ptr(m0, p, u, hsp_t, dec.cov_go_st_ok(L, m0, Hp.V.held(st0, Con{Hp.Rt{c, d, t_c}, rs}, fs, chs), p, hcg0, hmp0), hpu0)
          K.bool.tf({Hp.Fl(m0, p, Mc.F.static()) == False{} : Bool},
            Equal.trans(Bool, True{}, Hp.Fl(m0, u, Mc.F.static()), False{}, Equal.sym(Bool, Hp.Fl(m0, u, Mc.F.static()), True{}, hsu0), hnsu0))),
        hn => hn)
      +hnsp2 = Equal.trans(Bool, Hp.Fl(m2, p, Mc.F.static()), Hp.Fl(m0, p, Mc.F.static()), False{},
        Equal.cong(U32, Bool, f0 => U32.is_ne(U32.and(f0, Mc.F.static()), 0), Hp.Fd(0n, m2, p), Hp.Fd(0n, m0, p), e0p), hnsp0)
      +hnhp2 = K.bool.case(K.Mem(Hp.V.held(st2, rs, fs, chs), p), {K.Mem(Hp.V.held(st2, rs, fs, chs), p) == False{} : Bool},
        hmp_h => (
          +hmu_h = dec.v_held_closed(x, st2, rs, fs, chs, p, u, hr2, hf2, hc2, hnbf2, hnbc2, hmp_h, hpu2)
          K.bool.tf({K.Mem(Hp.V.held(st2, rs, fs, chs), p) == False{} : Bool},
            Equal.trans(Bool, True{}, K.Mem(Hp.V.held(st2, rs, fs, chs), u), False{},
              Equal.sym(Bool, K.Mem(Hp.V.held(st2, rs, fs, chs), u), True{}, hmu_h), hnhu))),
        hn => hn)
      +hnhp0 = Equal.trans(Bool, K.Mem(Hp.V.held(st0, rs, fs, chs), p), K.Mem(Hp.V.held(st2, rs, fs, chs), p), False{},
        Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, p), Hp.V.held(st0, rs, fs, chs), Hp.V.held(st2, rs, fs, chs),
          Equal.sym(List<&2, U32>, Hp.V.held(st2, rs, fs, chs), Hp.V.held(st0, rs, fs, chs), eh)), hnhp2)
      +hheld_p0 = dec.or_fr_t(Hp.Fl(m0, p, Mc.F.static()), K.Mem(Hp.V.held(st0, Con{Hp.Rt{c, d, t_c}, rs}, fs, chs), p), hnsp0,
        dec.cov_go_held(L, m0, Hp.V.held(st0, Con{Hp.Rt{c, d, t_c}, rs}, fs, chs), p, hcg0, hmp0))
      +hm_pc = dec.or_fl_t(K.Mem(Hp.V.cells(g, m0, c), p), K.Mem(Hp.V.held(st0, rs, fs, chs), p), hnhp0,
        Equal.trans(Bool,
          Bool.or(K.Mem(Hp.V.cells(g, m0, c), p), K.Mem(Hp.V.held(st0, rs, fs, chs), p)),
          K.Mem(Hp.V.held(st0, Con{Hp.Rt{c, d, t_c}, rs}, fs, chs), p), True{},
          Equal.sym(Bool, K.Mem(Hp.V.held(st0, Con{Hp.Rt{c, d, t_c}, rs}, fs, chs), p),
            Bool.or(K.Mem(Hp.V.cells(g, m0, c), p), K.Mem(Hp.V.held(st0, rs, fs, chs), p)),
            Equal.trans(Bool,
              K.Mem(List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m0, c), Hp.Rts.cells(rs, st0)),
                List.append(&2, U32, Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.Chs.cells(chs, st0))), p),
              K.Mem(List.append(&2, U32, Hp.V.cells(g, m0, c), Hp.V.held(st0, rs, fs, chs)), p),
              Bool.or(K.Mem(Hp.V.cells(g, m0, c), p), K.Mem(Hp.V.held(st0, rs, fs, chs), p)),
              Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, p),
                List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m0, c), Hp.Rts.cells(rs, st0)),
                  List.append(&2, U32, Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.Chs.cells(chs, st0))),
                List.append(&2, U32, Hp.V.cells(g, m0, c), Hp.V.held(st0, rs, fs, chs)),
                dec.app_assoc(U32, Hp.V.cells(g, m0, c), Hp.Rts.cells(rs, st0),
                  List.append(&2, U32, Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.Chs.cells(chs, st0)))),
              dec.mem_app(Hp.V.cells(g, m0, c), Hp.V.held(st0, rs, fs, chs), p))), hheld_p0))
      dec.tm_le_elim(g, x, m0, p, Pg.Term.size(t_c), dec.v_cells_in_tm(g, x, m0, c, d, t_c, p, he_c, hm_pc), dec.OrphanWit<x, st0, st2, L2, rs, fs, chs, Pg.Term.size(tu), Pg.Term.size(t_c)>,
        dp => tp => hep => hle_p =>
          dec.fix_next_pos(x, st0, hfx0, dec.OrphanWit<x, st0, st2, L2, rs, fs, chs, Pg.Term.size(tu), Pg.Term.size(t_c)>, f => ef => (
            +hep_f = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f, x, m0, p, dp), Hp.V.tm(g, x, m0, p, dp), Some{tp},
              Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m0, p, dp), 1n+f, g, Equal.sym(Nat, g, 1n+f, ef)), hep)
            dec.tm_lt_elim(f, x, m0, u, Pg.Term.size(tp), dec.v_tm_kid_ptr(f, x, m0, p, dp, tp, u, hep_f, hpu0), dec.OrphanWit<x, st0, st2, L2, rs, fs, chs, Pg.Term.size(tu), Pg.Term.size(t_c)>,
              du2 => tu2 => heu2 => hlt_sz => (
                +heu2_g = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m0, u, du2), Hp.V.tm(1n+f, x, m0, u, du2), Some{tu2},
                  Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m0, u, du2), g, 1n+f, ef),
                  dec.v_tm_more1(f, x, m0, u, du2, tu2, heu2))
                +esz = dec.v_tm_size_indep(g, x, m0, u, du2, du, tu2, tu, heu2_g, heu)
                +hsu_lt = N.le_rw_l(1n+Pg.Term.size(tu2), 1n+Pg.Term.size(tu), Pg.Term.size(tp),
                  Equal.cong(Nat, Nat, z => 1n+z, Pg.Term.size(tu2), Pg.Term.size(tu), esz), hlt_sz)
                dec.OrphanWit{p, dp, tp, hmp2, hnsp2, hnhp2, hep, hsu_lt, hle_p})))))))))

def dec.no_orphan(fuel: Nat, +x: Hp.Cx, +st0: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>,
  +c: U32, +d: Nat, +t_c: Bk.Term,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +u: U32, +du: Nat, +tu: Bk.Term,
  +enx: {Lg.St.next(st2) == Lg.St.next(st0) : U32},
  +hfx0: {Hp.Fix(x, st0) == True{} : Bool},
  +he_c: {Hp.V.tm(U32.to_nat(Lg.St.next(st0)), x, Lg.St.cells(st0), c, d) == Some{t_c} : Maybe<&2, Bk.Term>},
  +hcg0: {Hp.Cov.go(L, Lg.St.cells(st0), Hp.V.held(st0, Con{Hp.Rt{c, d, t_c}, rs}, fs, chs)) == True{} : Bool},
  +hsub: {R.Live.sub(L2, L) == True{} : Bool},
  +ha2: {Hp.Agree(L2, Lg.St.cells(st0), Lg.St.cells(st2)) == True{} : Bool},
  +hcnt2: {Hp.Cnt(Lg.St.cells(st2), L2, rs) == True{} : Bool},
  +hap2: {dec.all_pos(L2, Lg.St.cells(st2)) == True{} : Bool},
  +hr2: {Hp.Rts(rs, x, st2) == True{} : Bool},
  +hf2: {Hp.Frs(fs, x, st2) == True{} : Bool},
  +hc2: {Hp.Chs(chs, x, st2) == True{} : Bool},
  +hnbf2: {dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp())), Lg.St.cells(st2)) == True{} : Bool},
  +hnbc2: {dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st2)), Lg.St.cells(st2)) == True{} : Bool},
  +eh: {Hp.V.held(st2, rs, fs, chs) == Hp.V.held(st0, rs, fs, chs) : List<&2, U32>},
  +hmu: {K.Mem(L2, u) == True{} : Bool},
  +hnsu: {Hp.Fl(Lg.St.cells(st2), u, Mc.F.static()) == False{} : Bool},
  +hnhu: {K.Mem(Hp.V.held(st2, rs, fs, chs), u) == False{} : Bool},
  +heu: {Hp.V.tm(U32.to_nat(Lg.St.next(st0)), x, Lg.St.cells(st0), u, du) == Some{tu} : Maybe<&2, Bk.Term>},
  hle_f: N.Le(Pg.Term.size(t_c), Nat.add(Pg.Term.size(tu), fuel))) -> Empty:
  match fuel:
    case 0n:
      dec.orphan_wit_elim(x, st0, st2, L2, rs, fs, chs, Pg.Term.size(tu), Pg.Term.size(t_c),
        dec.orphan_step(x, st0, st2, L, L2, c, d, t_c, rs, fs, chs, u, du, tu,
          enx, hfx0, he_c, hcg0, hsub, ha2, hcnt2, hap2, hr2, hf2, hc2, hnbf2, hnbc2, eh, hmu, hnsu, hnhu, heu), Empty,
        p => dp => tp => hmp2 => hnsp2 => hnhp2 => hep => hsu_lt => hle_p => (
          +hle_tc_u = N.le_rw_r(Pg.Term.size(t_c), Nat.add(Pg.Term.size(tu), 0n), Pg.Term.size(tu),
            dec.nat_add_zero_r(Pg.Term.size(tu)), hle_f)
          +hle_su_tc = N.le_trans(1n+Pg.Term.size(tu), Pg.Term.size(tp), Pg.Term.size(t_c), hsu_lt, hle_p)
          N.not_succ_le(Pg.Term.size(tu), N.le_trans(1n+Pg.Term.size(tu), Pg.Term.size(t_c), Pg.Term.size(tu), hle_su_tc, hle_tc_u))))
    case 1n++fl:
      dec.orphan_wit_elim(x, st0, st2, L2, rs, fs, chs, Pg.Term.size(tu), Pg.Term.size(t_c),
        dec.orphan_step(x, st0, st2, L, L2, c, d, t_c, rs, fs, chs, u, du, tu,
          enx, hfx0, he_c, hcg0, hsub, ha2, hcnt2, hap2, hr2, hf2, hc2, hnbf2, hnbc2, eh, hmu, hnsu, hnhu, heu), Empty,
        p => dp => tp => hmp2 => hnsp2 => hnhp2 => hep => hsu_lt => hle_p => (
          +hle_f2 = N.le_trans(Pg.Term.size(t_c), Nat.add(1n+Pg.Term.size(tu), fl), Nat.add(Pg.Term.size(tp), fl),
            N.le_rw_r(Pg.Term.size(t_c), Nat.add(Pg.Term.size(tu), 1n+fl), Nat.add(1n+Pg.Term.size(tu), fl),
              dec.nat_add_succ_r(Pg.Term.size(tu), fl), hle_f),
            dec.nat_add_le(1n+Pg.Term.size(tu), Pg.Term.size(tp), fl, fl, hsu_lt, N.le_refl(fl)))
          dec.no_orphan(fl, x, st0, st2, L, L2, c, d, t_c, rs, fs, chs, p, dp, tp,
            enx, hfx0, he_c, hcg0, hsub, ha2, hcnt2, hap2, hr2, hf2, hc2, hnbf2, hnbc2, eh,
            hmp2, hnsp2, hnhp2, hep, hle_f2)))

def dec.cov_go_of_no_orphan(cs: List<&2, U32>, +x: Hp.Cx, +st0: Cr.Cir.State, +st2: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>,
  +c: U32, +d: Nat, +t_c: Bk.Term,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +enx: {Lg.St.next(st2) == Lg.St.next(st0) : U32},
  +hfx0: {Hp.Fix(x, st0) == True{} : Bool},
  +he_c: {Hp.V.tm(U32.to_nat(Lg.St.next(st0)), x, Lg.St.cells(st0), c, d) == Some{t_c} : Maybe<&2, Bk.Term>},
  +hcg0: {Hp.Cov.go(L, Lg.St.cells(st0), Hp.V.held(st0, Con{Hp.Rt{c, d, t_c}, rs}, fs, chs)) == True{} : Bool},
  +hsub: {R.Live.sub(L2, L) == True{} : Bool},
  +hsub_cs: {R.Live.sub(cs, L2) == True{} : Bool},
  +ha2: {Hp.Agree(L2, Lg.St.cells(st0), Lg.St.cells(st2)) == True{} : Bool},
  +him: {dec.ImAgree(Hp.Cx.im(x), Lg.St.cells(st0), Lg.St.cells(st2)) == True{} : Bool},
  +hclo2: {Hp.Clo(x, st2, L2) == True{} : Bool},
  +hcnt2: {Hp.Cnt(Lg.St.cells(st2), L2, rs) == True{} : Bool},
  +hap2: {dec.all_pos(L2, Lg.St.cells(st2)) == True{} : Bool},
  +hr2: {Hp.Rts(rs, x, st2) == True{} : Bool},
  +hf2: {Hp.Frs(fs, x, st2) == True{} : Bool},
  +hc2: {Hp.Chs(chs, x, st2) == True{} : Bool},
  +hnbf2: {dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp())), Lg.St.cells(st2)) == True{} : Bool},
  +hnbc2: {dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st2)), Lg.St.cells(st2)) == True{} : Bool},
  +eh: {Hp.V.held(st2, rs, fs, chs) == Hp.V.held(st0, rs, fs, chs) : List<&2, U32>}) ->
  {Hp.Cov.go(cs, Lg.St.cells(st2), Hp.V.held(st2, rs, fs, chs)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +g = U32.to_nat(Lg.St.next(st0))
      +m0 = Lg.St.cells(st0)
      +m2 = Lg.St.cells(st2)
      +hs2 = Hp.V.held(st2, rs, fs, chs)
      +hs0_full = Hp.V.held(st0, Con{Hp.Rt{c, d, t_c}, rs}, fs, chs)
      +hmu2 = K.bool.and_l(K.Mem(L2, u), R.Live.sub(rest, L2), hsub_cs)
      +hsub_r = K.bool.and_r(K.Mem(L2, u), R.Live.sub(rest, L2), hsub_cs)
      +hmu0 = dec.live_sub_mem(L2, L, u, hsub, hmu2)
      +hsu = dec.agree_mem(L2, m0, m2, u, ha2, hmu2)
      +e0u = dec.v_same_fd0(m0, m2, u, hsu)
      +hnb0 = dec.cov_go_nobuild(L, m0, hs0_full, u, hcg0, hmu0)
      +hnb2 = Equal.trans(Bool, Hp.Fl(m2, u, Mc.F.build()), Hp.Fl(m0, u, Mc.F.build()), False{},
        Equal.cong(U32, Bool, f0 => U32.is_ne(U32.and(f0, Mc.F.build()), 0), Hp.Fd(0n, m2, u), Hp.Fd(0n, m0, u), e0u), hnb0)
      +hst2 = dec.st_ok_agree(x, st2, L2, m0, u, ha2, him, hsu,
        dec.clo_go_mem(L2, x, st2, L2, u, hclo2, hmu2),
        dec.cov_go_st_ok(L, m0, hs0_full, u, hcg0, hmu0))
      +hcov_u = K.bool.case(Hp.Fl(m2, u, Mc.F.static()), {Bool.or(Hp.Fl(m2, u, Mc.F.static()), K.Mem(hs2, u)) == True{} : Bool},
        hs_t => K.bool.or_l(Hp.Fl(m2, u, Mc.F.static()), K.Mem(hs2, u), hs_t),
        hs_f => K.bool.case(K.Mem(hs2, u), {Bool.or(Hp.Fl(m2, u, Mc.F.static()), K.Mem(hs2, u)) == True{} : Bool},
          hm_h => K.bool.or_r(Hp.Fl(m2, u, Mc.F.static()), K.Mem(hs2, u), hm_h),
          hnh_u => (
            +hnsu0 = Equal.trans(Bool, Hp.Fl(m0, u, Mc.F.static()), Hp.Fl(m2, u, Mc.F.static()), False{},
              Equal.cong(U32, Bool, f0 => U32.is_ne(U32.and(f0, Mc.F.static()), 0), Hp.Fd(0n, m0, u), Hp.Fd(0n, m2, u), Equal.sym(U32, Hp.Fd(0n, m2, u), Hp.Fd(0n, m0, u), e0u)), hs_f)
            +hnh_u0 = Equal.trans(Bool, K.Mem(Hp.V.held(st0, rs, fs, chs), u), K.Mem(hs2, u), False{},
              Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, u), Hp.V.held(st0, rs, fs, chs), hs2,
                Equal.sym(List<&2, U32>, hs2, Hp.V.held(st0, rs, fs, chs), eh)), hnh_u)
            +hheld_u0 = dec.or_fr_t(Hp.Fl(m0, u, Mc.F.static()), K.Mem(hs0_full, u), hnsu0, dec.cov_go_held(L, m0, hs0_full, u, hcg0, hmu0))
            +hm_uc = dec.or_fl_t(K.Mem(Hp.V.cells(g, m0, c), u), K.Mem(Hp.V.held(st0, rs, fs, chs), u), hnh_u0,
              Equal.trans(Bool,
                Bool.or(K.Mem(Hp.V.cells(g, m0, c), u), K.Mem(Hp.V.held(st0, rs, fs, chs), u)),
                K.Mem(hs0_full, u), True{},
                Equal.sym(Bool, K.Mem(hs0_full, u),
                  Bool.or(K.Mem(Hp.V.cells(g, m0, c), u), K.Mem(Hp.V.held(st0, rs, fs, chs), u)),
                  Equal.trans(Bool,
                    K.Mem(List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m0, c), Hp.Rts.cells(rs, st0)),
                      List.append(&2, U32, Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.Chs.cells(chs, st0))), u),
                    K.Mem(List.append(&2, U32, Hp.V.cells(g, m0, c), Hp.V.held(st0, rs, fs, chs)), u),
                    Bool.or(K.Mem(Hp.V.cells(g, m0, c), u), K.Mem(Hp.V.held(st0, rs, fs, chs), u)),
                    Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, u),
                      List.append(&2, U32, List.append(&2, U32, Hp.V.cells(g, m0, c), Hp.Rts.cells(rs, st0)),
                        List.append(&2, U32, Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.Chs.cells(chs, st0))),
                      List.append(&2, U32, Hp.V.cells(g, m0, c), Hp.V.held(st0, rs, fs, chs)),
                      dec.app_assoc(U32, Hp.V.cells(g, m0, c), Hp.Rts.cells(rs, st0),
                        List.append(&2, U32, Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.Chs.cells(chs, st0)))),
                    dec.mem_app(Hp.V.cells(g, m0, c), Hp.V.held(st0, rs, fs, chs), u))), hheld_u0))
            dec.tm_le_elim(g, x, m0, u, Pg.Term.size(t_c), dec.v_cells_in_tm(g, x, m0, c, d, t_c, u, he_c, hm_uc),
              {Bool.or(Hp.Fl(m2, u, Mc.F.static()), K.Mem(hs2, u)) == True{} : Bool},
              du => tu => heu => _ =>
                Empty.absurd({Bool.or(Hp.Fl(m2, u, Mc.F.static()), K.Mem(hs2, u)) == True{} : Bool},
                  dec.no_orphan(Pg.Term.size(t_c), x, st0, st2, L, L2, c, d, t_c, rs, fs, chs, u, du, tu,
                    enx, hfx0, he_c, hcg0, hsub, ha2, hcnt2, hap2, hr2, hf2, hc2, hnbf2, hnbc2, eh,
                    hmu2, hs_f, hnh_u, heu, N.le_add_l(Pg.Term.size(tu), Pg.Term.size(t_c))))))))
      dec.and4_i(Bool.not(Hp.Fl(m2, u, Mc.F.build())), Bool.or(Hp.Fl(m2, u, Mc.F.static()), K.Mem(hs2, u)),
        Hp.V.st.ok(m2, u), Hp.Cov.go(rest, m2, hs2),
        Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m2, u, Mc.F.build()), False{}, hnb2),
        hcov_u, hst2,
        dec.cov_go_of_no_orphan(rest, x, st0, st2, L, L2, c, d, t_c, rs, fs, chs,
          enx, hfx0, he_c, hcg0, hsub, hsub_r, ha2, him, hclo2, hcnt2, hap2, hr2, hf2, hc2, hnbf2, hnbc2, eh))

# ==============================================================================
# Section 3B: Tot, Fix, Part, FlList, CntRem, NoRefRem, and Inv helpers
# ==============================================================================

# Tot combinators
# ---------------

def dec.tot_nop(+st: Cr.Cir.State, -Q: Cr.Cir.State -> Type, q: Q(st)) ->
  Lg.Tot(Cr.Cir.Stmt.nop{}, st, 0n, Q, Lg.No):
  Lg.tot.of_wp(Cr.Cir.Stmt.nop{}, st, 0n, h => x => Q(x), Lg.No, q)

def dec.tot_set(+r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, -Q: Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  q: Q(Lg.St.set(st, r, v))) -> Lg.Tot(Cr.Cir.Stmt.set{r, e}, st, 0n, Q, Lg.No):
  Lg.tot.of_wp(Cr.Cir.Stmt.set{r, e}, st, 0n, h => x => Q(x), Lg.No,
    Lg.wp.set(r, e, st, 0n, h => x => Q(x), Lg.No, v, he, hr, q))

def dec.tot_store(+k: Nat, +c: Cr.Cir.Expr, +e: Cr.Cir.Expr, +st: Cr.Cir.State, -Q: Cr.Cir.State -> Type,
  +i: U32, +v: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool},
  q: Q(Lg.St.store(st, k, i, v))) -> Lg.Tot(Cr.Cir.Stmt.store{k, c, e}, st, 0n, Q, Lg.No):
  Lg.tot.of_wp(Cr.Cir.Stmt.store{k, c, e}, st, 0n, h => x => Q(x), Lg.No,
    Lg.wp.store(k, c, e, st, 0n, h => x => Q(x), Lg.No, i, v, hc, he, hi, q))

def dec.tot_when_t(+c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +st: Cr.Cir.State, -Q: Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(c, st) == Some{v} : Maybe<&2, U32>},
  +hnz: {U32.is_zero(v) == False{} : Bool},
  ht: Lg.Tot(t, st, 0n, Q, Lg.No)) -> Lg.Tot(Mc.M.when(c, t), st, 0n, Q, Lg.No):
  Lg.tot.if(c, t, Cr.Cir.Stmt.nop{}, st, 0n, Q, Lg.No, v, he,
    (%Equal.sym(Bool, U32.is_zero(v), False{}, hnz) : Lg.Tot(Bool.pick(Cr.Cir.Stmt, _, Cr.Cir.Stmt.nop{}, t), st, 0n, Q, Lg.No); ht))

def dec.tot_when_f(+c: Cr.Cir.Expr, +t: Cr.Cir.Stmt, +st: Cr.Cir.State, -Q: Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(c, st) == Some{v} : Maybe<&2, U32>},
  +hz: {U32.is_zero(v) == True{} : Bool},
  hq: Q(st)) -> Lg.Tot(Mc.M.when(c, t), st, 0n, Q, Lg.No):
  Lg.tot.if(c, t, Cr.Cir.Stmt.nop{}, st, 0n, Q, Lg.No, v, he,
    (%Equal.sym(Bool, U32.is_zero(v), True{}, hz) : Lg.Tot(Bool.pick(Cr.Cir.Stmt, _, Cr.Cir.Stmt.nop{}, t), st, 0n, Q, Lg.No);
     dec.tot_nop(st, Q, hq)))

def dec.u32_zero_to_u32(b: Bool) -> {U32.is_zero(Bool.to_u32(b)) == Bool.not(b) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def dec.u32_ne_zero(+a: U32) -> {U32.is_ne(a, 0) == Bool.not(U32.is_zero(a)) : Bool}:
  {==}

def dec.reg_set_same(+st: Cr.Cir.State, +r: Nat, +v: U32,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), r) == Some{v} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, v), r),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, r), Some{v}, Lg.Reg(st, r)), Some{v},
    Lg.reg.set(st, r, v, r, hr),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{v}, Lg.Reg(st, r)),
      Nat.is_eq(r, r), True{}, K.nat.is_eq_refl(r)))

def dec.reg_set_ne(+st: Cr.Cir.State, +r: Nat, +v: U32, +q: Nat,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hne: {Nat.is_eq(r, q) == False{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), q) == Lg.Reg(st, q) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, v), q),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{v}, Lg.Reg(st, q)), Lg.Reg(st, q),
    Lg.reg.set(st, r, v, q, hr),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{v}, Lg.Reg(st, q)),
      Nat.is_eq(r, q), False{}, hne))

def dec.st_reg_set_same(+st: Cr.Cir.State, +r: Nat, +v: U32,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.St.reg(Lg.St.set(st, r, v), r) == v : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0),
    Lg.Reg(Lg.St.set(st, r, v), r), Some{v}, dec.reg_set_same(st, r, v, hr))

def dec.st_reg_set_ne(+st: Cr.Cir.State, +r: Nat, +v: U32, +q: Nat,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hne: {Nat.is_eq(r, q) == False{} : Bool}) ->
  {Lg.St.reg(Lg.St.set(st, r, v), q) == Lg.St.reg(st, q) : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0),
    Lg.Reg(Lg.St.set(st, r, v), q), Lg.Reg(st, q), dec.reg_set_ne(st, r, v, q, hr, hne))

def dec.st_reg_store(+st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32, +q: Nat) ->
  {Lg.St.reg(Lg.St.store(st, k, c, v), q) == Lg.St.reg(st, q) : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0),
    Lg.Reg(Lg.St.store(st, k, c, v), q), Lg.Reg(st, q), Lg.reg.store(st, k, c, v, q))

def dec.st_reg_of_some(+st: Cr.Cir.State, +r: Nat, +v: U32,
  +hr: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) -> {Lg.St.reg(st, r) == v : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(st, r), Some{v}, hr)

def dec.st_image_set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.image(Lg.St.set(st, r, v)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def dec.st_first_set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.first(Lg.St.set(st, r, v)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def dec.st_out_set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.out(Lg.St.set(st, r, v)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def dec.st_image_store(st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32) ->
  {Lg.St.image(Lg.St.store(st, k, c, v)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def dec.st_first_store(st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32) ->
  {Lg.St.first(Lg.St.store(st, k, c, v)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def dec.st_out_store(st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32) ->
  {Lg.St.out(Lg.St.store(st, k, c, v)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

# Fix and Part preservation
# -------------------------

def dec.fix_set(+x: Hp.Cx, +st: Cr.Cir.State, +r: Nat, +v: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool},
  +hnf: {Nat.is_eq(r, Mc.R.free()) == False{} : Bool}) ->
  {Hp.Fix(x, Lg.St.set(st, r, v)) == True{} : Bool}:
  dec.fix_parts(x, st, hf, {Hp.Fix(x, Lg.St.set(st, r, v)) == True{} : Bool},
    himg => eim => efi => himfi => hfinx => hnxmax => hnr => hon => hout => hfr => (
      +st2 = Lg.St.set(st, r, v)
      +hr_s = Equal.trans(Bool, Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(r, Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), Lg.St.nregs(st), Mc.Mach.regs(), hnr), hr)
      +efr = dec.st_reg_set_ne(st, r, v, Mc.R.free(), hr_s, hnf)
      +ec = Lg.cells.set(st, r, v)
      +enx = Lg.next.set(st, r, v)
      +eim2 = Equal.trans(U32, Hp.Cx.im(x), Lg.St.image(st), Lg.St.image(st2), eim,
        Equal.sym(U32, Lg.St.image(st2), Lg.St.image(st), dec.st_image_set(st, r, v)))
      +efi2 = Equal.trans(U32, Hp.Cx.fi(x), Lg.St.first(st), Lg.St.first(st2), efi,
        Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), dec.st_first_set(st, r, v)))
      +himg2 = Equal.trans(Bool, Hp.ImgOK(x, Lg.St.cells(st2)), Hp.ImgOK(x, Lg.St.cells(st)), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => Hp.ImgOK(x, z), Lg.St.cells(st2), Lg.St.cells(st), ec), himg)
      +hfinx2 = Equal.trans(Bool, U32.is_le(Hp.Cx.fi(x), Lg.St.next(st2)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), True{},
        Equal.cong(U32, Bool, z => U32.is_le(Hp.Cx.fi(x), z), Lg.St.next(st2), Lg.St.next(st), enx), hfinx)
      +hnxmax2 = Equal.trans(Bool, U32.is_le(Lg.St.next(st2), 214748364), U32.is_le(Lg.St.next(st), 214748364), True{},
        Equal.cong(U32, Bool, z => U32.is_le(z, 214748364), Lg.St.next(st2), Lg.St.next(st), enx), hnxmax)
      +hnr2 = Equal.trans(Nat, Lg.St.nregs(st2), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, r, v), hnr)
      +hon2 = Equal.trans(Bool, U32.is_zero(Lg.St.outn(st2)), U32.is_zero(Lg.St.outn(st)), True{},
        Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.outn(st2), Lg.St.outn(st), Lg.outn.set(st, r, v)), hon)
      +hout2 = Equal.trans(Bool, Hp.V.no_out(Lg.St.out(st2)), Hp.V.no_out(Lg.St.out(st)), True{},
        Equal.cong(List<&2, Word(8n)>, Bool, z => Hp.V.no_out(z), Lg.St.out(st2), Lg.St.out(st), dec.st_out_set(st, r, v)), hout)
      +hfr2 = {(
        %Equal.sym(U32, Lg.St.reg(st2, Mc.R.free()), Lg.St.reg(st, Mc.R.free()), efr) :
          {U32.is_zero(_) || Cr.Cir.is_cell(_, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.image(st2), Lg.St.image(st), dec.st_image_set(st, r, v)) :
          {U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), _, Lg.St.first(st2), Lg.St.next(st2)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), dec.st_first_set(st, r, v)) :
          {U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), _, Lg.St.next(st2)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), enx) :
          {U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), _) == True{} : Bool}
        hfr
      ) : {U32.is_zero(Lg.St.reg(st2, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st2, Mc.R.free()), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) == True{} : Bool}}
      dec.fix_mk(x, st2, himg2, eim2, efi2, himfi, hfinx2, hnxmax2, hnr2, hon2, hout2, hfr2)))

def dec.fix_store(+x: Hp.Cx, +st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hout_img: {I.ImgOK.out(x, o, k) == True{} : Bool}) ->
  {Hp.Fix(x, Lg.St.store(st, k, o, v)) == True{} : Bool}:
  dec.fix_parts(x, st, hf, {Hp.Fix(x, Lg.St.store(st, k, o, v)) == True{} : Bool},
    himg => eim => efi => himfi => hfinx => hnxmax => hnr => hon => hout => hfr => (
      +st2 = Lg.St.store(st, k, o, v)
      +enx = Lg.next.store(st, k, o, v)
      +himg2 = Equal.trans(Bool, Hp.ImgOK(x, Lg.St.cells(st2)),
        Hp.ImgOK(x, Cr.Cir.Cells.set(Lg.St.cells(st), o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Lg.St.cells(st), o), v))), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => Hp.ImgOK(x, z), Lg.St.cells(st2),
          Cr.Cir.Cells.set(Lg.St.cells(st), o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Lg.St.cells(st), o), v)), Lg.cells.store(st, k, o, v)),
        I.img.frame(x, Lg.St.cells(st), Cr.Cir.Cells.set(Lg.St.cells(st), o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Lg.St.cells(st), o), v)),
          himg, I.img.store(x, Lg.St.cells(st), o, k, v, hout_img)))
      +eim2 = Equal.trans(U32, Hp.Cx.im(x), Lg.St.image(st), Lg.St.image(st2), eim,
        Equal.sym(U32, Lg.St.image(st2), Lg.St.image(st), dec.st_image_store(st, k, o, v)))
      +efi2 = Equal.trans(U32, Hp.Cx.fi(x), Lg.St.first(st), Lg.St.first(st2), efi,
        Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), dec.st_first_store(st, k, o, v)))
      +hfinx2 = Equal.trans(Bool, U32.is_le(Hp.Cx.fi(x), Lg.St.next(st2)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), True{},
        Equal.cong(U32, Bool, z => U32.is_le(Hp.Cx.fi(x), z), Lg.St.next(st2), Lg.St.next(st), enx), hfinx)
      +hnxmax2 = Equal.trans(Bool, U32.is_le(Lg.St.next(st2), 214748364), U32.is_le(Lg.St.next(st), 214748364), True{},
        Equal.cong(U32, Bool, z => U32.is_le(z, 214748364), Lg.St.next(st2), Lg.St.next(st), enx), hnxmax)
      +hnr2 = Equal.trans(Nat, Lg.St.nregs(st2), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.store(st, k, o, v), hnr)
      +hon2 = Equal.trans(Bool, U32.is_zero(Lg.St.outn(st2)), U32.is_zero(Lg.St.outn(st)), True{},
        Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.outn(st2), Lg.St.outn(st), Lg.outn.store(st, k, o, v)), hon)
      +hout2 = Equal.trans(Bool, Hp.V.no_out(Lg.St.out(st2)), Hp.V.no_out(Lg.St.out(st)), True{},
        Equal.cong(List<&2, Word(8n)>, Bool, z => Hp.V.no_out(z), Lg.St.out(st2), Lg.St.out(st), dec.st_out_store(st, k, o, v)), hout)
      +efr = dec.st_reg_store(st, k, o, v, Mc.R.free())
      +hfr2 = {(
        %Equal.sym(U32, Lg.St.reg(st2, Mc.R.free()), Lg.St.reg(st, Mc.R.free()), efr) :
          {U32.is_zero(_) || Cr.Cir.is_cell(_, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.image(st2), Lg.St.image(st), dec.st_image_store(st, k, o, v)) :
          {U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), _, Lg.St.first(st2), Lg.St.next(st2)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), dec.st_first_store(st, k, o, v)) :
          {U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), _, Lg.St.next(st2)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), enx) :
          {U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), _) == True{} : Bool}
        hfr
      ) : {U32.is_zero(Lg.St.reg(st2, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st2, Mc.R.free()), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) == True{} : Bool}}
      dec.fix_mk(x, st2, himg2, eim2, efi2, himfi, hfinx2, hnxmax2, hnr2, hon2, hout2, hfr2)))

def dec.fix_release(+x: Hp.Cx, +st: Cr.Cir.State, +o: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +ho: {Hp.V.own(x, st, o) == True{} : Bool}) ->
  {Hp.Fix(x, R.Release.st(st, o)) == True{} : Bool}:
  +hgt = dec.fix_own_gt_im(x, st, o, hf, ho)
  +hout0 = K.bool.or_l(Nat.is_eq(0n, 1n) || U32.is_lt(Hp.Cx.im(x), o), U32.is_le(Mc.I.cache(), o) && U32.is_lt(o, Mc.I.table()),
    K.bool.or_r(Nat.is_eq(0n, 1n), U32.is_lt(Hp.Cx.im(x), o), hgt))
  +hout1 = K.bool.or_l(Nat.is_eq(1n, 1n) || U32.is_lt(Hp.Cx.im(x), o), U32.is_le(Mc.I.cache(), o) && U32.is_lt(o, Mc.I.table()),
    K.bool.or_l(Nat.is_eq(1n, 1n), U32.is_lt(Hp.Cx.im(x), o), {==}))
  +s1 = Lg.St.store(st, 0n, o, Mc.K.free())
  +s2 = Lg.St.store(s1, 1n, o, Lg.St.reg(st, Mc.R.free()))
  +hf1 = dec.fix_store(x, st, 0n, o, Mc.K.free(), hf, hout0)
  +hf2 = dec.fix_store(x, s1, 1n, o, Lg.St.reg(st, Mc.R.free()), hf1, hout1)
  dec.fix_parts(x, s2, hf2, {Hp.Fix(x, Lg.St.set(s2, Mc.R.free(), o)) == True{} : Bool},
    himg => eim => efi => himfi => hfinx => hnxmax => hnr => hon => hout => hfr => (
      +st3 = Lg.St.set(s2, Mc.R.free(), o)
      +hflt = Equal.trans(Bool, Nat.is_lt(Mc.R.free(), Lg.St.nregs(s2)), Nat.is_lt(Mc.R.free(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.free(), z), Lg.St.nregs(s2), Mc.Mach.regs(), hnr), {==})
      +efr = dec.st_reg_set_same(s2, Mc.R.free(), o, hflt)
      +enx = Lg.next.set(s2, Mc.R.free(), o)
      +enx2 = Equal.trans(U32, Lg.St.next(st3), Lg.St.next(s2), Lg.St.next(st), enx,
        Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), Lg.St.next(st),
          Lg.next.store(s1, 1n, o, Lg.St.reg(st, Mc.R.free())), Lg.next.store(st, 0n, o, Mc.K.free())))
      +ho3 = Equal.trans(Bool, Hp.V.own(x, st3, o), Hp.V.own(x, st, o), True{},
        Equal.cong(U32, Bool, z => U32.is_le(Hp.Cx.fi(x), o) && U32.is_lt(o, z), Lg.St.next(st3), Lg.St.next(st), enx2), ho)
      +eim3 = Equal.trans(U32, Hp.Cx.im(x), Lg.St.image(s2), Lg.St.image(st3), eim,
        Equal.sym(U32, Lg.St.image(st3), Lg.St.image(s2), dec.st_image_set(s2, Mc.R.free(), o)))
      +efi3 = Equal.trans(U32, Hp.Cx.fi(x), Lg.St.first(s2), Lg.St.first(st3), efi,
        Equal.sym(U32, Lg.St.first(st3), Lg.St.first(s2), dec.st_first_set(s2, Mc.R.free(), o)))
      +h1_o = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), o), U32.is_lt(o, Lg.St.next(st3)), ho3)
      +h2_o = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), o), U32.is_lt(o, Lg.St.next(st3)), ho3)
      +h1s_o = Equal.trans(Bool, U32.is_le(Lg.St.first(st3), o), U32.is_le(Hp.Cx.fi(x), o), True{},
        Equal.cong(U32, Bool, z => U32.is_le(z, o), Lg.St.first(st3), Hp.Cx.fi(x), Equal.sym(U32, Hp.Cx.fi(x), Lg.St.first(st3), efi3)), h1_o)
      +hcell_o = K.bool.or_r(Bool.not(U32.is_zero(o)) && U32.is_le(o, Lg.St.image(st3)),
        U32.is_le(Lg.St.first(st3), o) && U32.is_lt(o, Lg.St.next(st3)),
        K.bool.and_i(U32.is_le(Lg.St.first(st3), o), U32.is_lt(o, Lg.St.next(st3)), h1s_o, h2_o))
      +hfr3 = {(
        %Equal.sym(U32, Lg.St.reg(st3, Mc.R.free()), o, efr) :
          {U32.is_zero(_) || Cr.Cir.is_cell(_, Lg.St.image(st3), Lg.St.first(st3), Lg.St.next(st3)) == True{} : Bool}
        K.bool.or_r(U32.is_zero(o), Lg.St.is_cell(st3, o), hcell_o)
      ) : {U32.is_zero(Lg.St.reg(st3, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st3, Mc.R.free()), Lg.St.image(st3), Lg.St.first(st3), Lg.St.next(st3)) == True{} : Bool}}
      +himg3 = Equal.trans(Bool, Hp.ImgOK(x, Lg.St.cells(st3)), Hp.ImgOK(x, Lg.St.cells(s2)), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => Hp.ImgOK(x, z), Lg.St.cells(st3), Lg.St.cells(s2), Lg.cells.set(s2, Mc.R.free(), o)), himg)
      +hfinx3 = Equal.trans(Bool, U32.is_le(Hp.Cx.fi(x), Lg.St.next(st3)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(s2)), True{},
        Equal.cong(U32, Bool, z => U32.is_le(Hp.Cx.fi(x), z), Lg.St.next(st3), Lg.St.next(s2), enx), hfinx)
      +hnxmax3 = Equal.trans(Bool, U32.is_le(Lg.St.next(st3), 214748364), U32.is_le(Lg.St.next(s2), 214748364), True{},
        Equal.cong(U32, Bool, z => U32.is_le(z, 214748364), Lg.St.next(st3), Lg.St.next(s2), enx), hnxmax)
      +hnr3 = Equal.trans(Nat, Lg.St.nregs(st3), Lg.St.nregs(s2), Mc.Mach.regs(), Lg.nregs.set(s2, Mc.R.free(), o), hnr)
      +hon3 = Equal.trans(Bool, U32.is_zero(Lg.St.outn(st3)), U32.is_zero(Lg.St.outn(s2)), True{},
        Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.outn(st3), Lg.St.outn(s2), Lg.outn.set(s2, Mc.R.free(), o)), hon)
      +hout3 = Equal.trans(Bool, Hp.V.no_out(Lg.St.out(st3)), Hp.V.no_out(Lg.St.out(s2)), True{},
        Equal.cong(List<&2, Word(8n)>, Bool, z => Hp.V.no_out(z), Lg.St.out(st3), Lg.St.out(s2), dec.st_out_set(s2, Mc.R.free(), o)), hout)
      dec.fix_mk(x, st3, himg3, eim3, efi3, himfi, hfinx3, hnxmax3, hnr3, hon3, hout3, hfr3)))

def dec.all_own_next(cs: List<&2, U32>, +x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +enx: {Lg.St.next(st2) == Lg.St.next(st1) : U32}) ->
  {Hp.V.all.own(cs, x, st2) == Hp.V.all.own(cs, x, st1) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st1), enx) :
        {Bool.and(U32.is_le(Hp.Cx.fi(x), h) && U32.is_lt(h, _), Hp.V.all.own(t, x, st2)) ==
          Bool.and(Hp.V.own(x, st1, h), Hp.V.all.own(t, x, st1)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.V.own(x, st1, h), z),
        Hp.V.all.own(t, x, st2), Hp.V.all.own(t, x, st1), dec.all_own_next(t, x, st1, st2, enx))

def dec.part_set(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: U32,
  +hp: {Hp.Part(x, st, L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hnf: {Nat.is_eq(r, Mc.R.free()) == False{} : Bool}) ->
  {Hp.Part(x, Lg.St.set(st, r, v), L) == True{} : Bool}:
  dec.part_elim(Hp.V.free(st), x, st, L, hp, {Hp.Part(x, Lg.St.set(st, r, v), L) == True{} : Bool},
    F => ef => hnd => ho => hl => (
      +st2 = Lg.St.set(st, r, v)
      +enx = Lg.next.set(st, r, v)
      +ec = Lg.cells.set(st, r, v)
      +efr = dec.st_reg_set_ne(st, r, v, Mc.R.free(), hr, hnf)
      +ef2 = {(
        %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), enx) :
          {Hp.Free.list(U32.to_nat(_), Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.free())) == Some{F} : Maybe<&2, List<&2, U32>>}
        %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st), ec) :
          {Hp.Free.list(U32.to_nat(Lg.St.next(st)), _, Lg.St.reg(st2, Mc.R.free())) == Some{F} : Maybe<&2, List<&2, U32>>}
        %Equal.sym(U32, Lg.St.reg(st2, Mc.R.free()), Lg.St.reg(st, Mc.R.free()), efr) :
          {Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), _) == Some{F} : Maybe<&2, List<&2, U32>>}
        ef
      ) : {Hp.V.free(st2) == Some{F} : Maybe<&2, List<&2, U32>>}}
      +ho2 = Equal.trans(Bool, Hp.V.all.own(List.append(&2, U32, L, F), x, st2), Hp.V.all.own(List.append(&2, U32, L, F), x, st), True{},
        dec.all_own_next(List.append(&2, U32, L, F), x, st, st2, enx), ho)
      +hl2 = Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, L, F)),
        Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))), hl,
        Equal.cong(U32, Nat, z => Nat.sub(U32.to_nat(z), U32.to_nat(Hp.Cx.fi(x))), Lg.St.next(st), Lg.St.next(st2),
          Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), enx)))
      dec.part_mk(x, st2, L, F, ef2, hnd, ho2, hl2)))

def dec.part_store_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +k: Nat, +o: U32, +v: U32,
  +hp: {Hp.Part(x, st, L) == True{} : Bool},
  +hm: {K.Mem(L, o) == True{} : Bool}) ->
  {Hp.Part(x, Lg.St.store(st, k, o, v), L) == True{} : Bool}:
  dec.part_elim(Hp.V.free(st), x, st, L, hp, {Hp.Part(x, Lg.St.store(st, k, o, v), L) == True{} : Bool},
    F => ef => hnd => ho => hl => (
      +st2 = Lg.St.store(st, k, o, v)
      +enx = Lg.next.store(st, k, o, v)
      +hno_f = dec.disj_mem(L, F, o, dec.nodup_app_disj(L, F, hnd), hm)
      +hfd01 = dec.fd01_store_out(F, Lg.St.cells(st), o, k, v, hno_f)
      +ef_raw = dec.free_list_frame(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st),
        Cr.Cir.Cells.set(Lg.St.cells(st), o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Lg.St.cells(st), o), v)),
        Lg.St.reg(st, Mc.R.free()), F, ef, hfd01)
      +ef2 = {(
        %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), enx) :
          {Hp.Free.list(U32.to_nat(_), Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.free())) == Some{F} : Maybe<&2, List<&2, U32>>}
        %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Cr.Cir.Cells.set(Lg.St.cells(st), o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Lg.St.cells(st), o), v)), Lg.cells.store(st, k, o, v)) :
          {Hp.Free.list(U32.to_nat(Lg.St.next(st)), _, Lg.St.reg(st2, Mc.R.free())) == Some{F} : Maybe<&2, List<&2, U32>>}
        %Equal.sym(U32, Lg.St.reg(st2, Mc.R.free()), Lg.St.reg(st, Mc.R.free()), dec.st_reg_store(st, k, o, v, Mc.R.free())) :
          {Hp.Free.list(U32.to_nat(Lg.St.next(st)), Cr.Cir.Cells.set(Lg.St.cells(st), o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Lg.St.cells(st), o), v)), _) == Some{F} : Maybe<&2, List<&2, U32>>}
        ef_raw
      ) : {Hp.V.free(st2) == Some{F} : Maybe<&2, List<&2, U32>>}}
      +ho2 = Equal.trans(Bool, Hp.V.all.own(List.append(&2, U32, L, F), x, st2), Hp.V.all.own(List.append(&2, U32, L, F), x, st), True{},
        dec.all_own_next(List.append(&2, U32, L, F), x, st, st2, enx), ho)
      +hl2 = Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, L, F)),
        Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))), hl,
        Equal.cong(U32, Nat, z => Nat.sub(U32.to_nat(z), U32.to_nat(Hp.Cx.fi(x))), Lg.St.next(st), Lg.St.next(st2),
          Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), enx)))
      dec.part_mk(x, st2, L, F, ef2, hnd, ho2, hl2)))

def dec.room_set(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: U32,
  +hrm: {Hp.Room(x, st, L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool},
  +hnf: {Nat.is_eq(r, Mc.R.free()) == False{} : Bool}) ->
  {Hp.Room(x, Lg.St.set(st, r, v), L) == True{} : Bool}:
  +hp = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  +hf = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  dec.fix_parts(x, st, hf, {Hp.Room(x, Lg.St.set(st, r, v), L) == True{} : Bool},
    _ => _ => _ => _ => _ => _ => hnr => _ => _ => _ => (
      +hr_s = Equal.trans(Bool, Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(r, Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), Lg.St.nregs(st), Mc.Mach.regs(), hnr), hr)
      K.bool.and_i(Hp.Part(x, Lg.St.set(st, r, v), L), Hp.Fix(x, Lg.St.set(st, r, v)),
        dec.part_set(x, st, L, r, v, hp, hr_s, hnf),
        dec.fix_set(x, st, r, v, hf, hr, hnf))))

def dec.room_store1_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +o: U32, +v: U32,
  +hrm: {Hp.Room(x, st, L) == True{} : Bool},
  +hm: {K.Mem(L, o) == True{} : Bool}) ->
  {Hp.Room(x, Lg.St.store(st, 1n, o, v), L) == True{} : Bool}:
  +hp = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  +hf = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  +hout1 = K.bool.or_l(Nat.is_eq(1n, 1n) || U32.is_lt(Hp.Cx.im(x), o), U32.is_le(Mc.I.cache(), o) && U32.is_lt(o, Mc.I.table()),
    K.bool.or_l(Nat.is_eq(1n, 1n), U32.is_lt(Hp.Cx.im(x), o), {==}))
  K.bool.and_i(Hp.Part(x, Lg.St.store(st, 1n, o, v), L), Hp.Fix(x, Lg.St.store(st, 1n, o, v)),
    dec.part_store_in(x, st, L, 1n, o, v, hp, hm),
    dec.fix_store(x, st, 1n, o, v, hf, hout1))

def dec.room_own_mem(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +o: U32,
  +hrm: {Hp.Room(x, st, L) == True{} : Bool},
  +hm: {K.Mem(L, o) == True{} : Bool}) -> {Hp.V.own(x, st, o) == True{} : Bool}:
  +hp = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  dec.part_elim(Hp.V.free(st), x, st, L, hp, {Hp.V.own(x, st, o) == True{} : Bool},
    F => _ => _ => ho => _ => (
      +hm_all = Equal.trans(Bool, K.Mem(List.append(&2, U32, L, F), o), Bool.or(K.Mem(L, o), K.Mem(F, o)), True{},
        dec.mem_app(L, F, o), K.bool.or_l(K.Mem(L, o), K.Mem(F, o), hm))
      dec.all_own_mem(List.append(&2, U32, L, F), x, st, o, ho, hm_all)))

def dec.room_nodup(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hrm: {Hp.Room(x, st, L) == True{} : Bool}) -> {Hp.V.nodup(L) == True{} : Bool}:
  +hp = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  dec.part_elim(Hp.V.free(st), x, st, L, hp, {Hp.V.nodup(L) == True{} : Bool},
    F => _ => hnd => _ => _ => dec.nodup_app_l(L, F, hnd))

# Moving elements in Part
# -----------------------

def dec.disj_sub_r(xs: List<&2, U32>, +a: U32, +ys: List<&2, U32>,
  +hd: {dec.disj_u(xs, Con{a, ys}) == True{} : Bool}) -> {dec.disj_u(xs, ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +hn = K.bool.not_t(K.Mem(Con{a, ys}, h), K.bool.and_l(Bool.not(K.Mem(Con{a, ys}, h)), dec.disj_u(t, Con{a, ys}), hd))
      +hr = K.bool.and_r(Bool.not(K.Mem(Con{a, ys}, h)), dec.disj_u(t, Con{a, ys}), hd)
      K.bool.and_i(Bool.not(K.Mem(ys, h)), dec.disj_u(t, ys),
        K.bool.not_f(K.Mem(ys, h), dec.or_fr(U32.is_eq(a, h), K.Mem(ys, h), hn)),
        dec.disj_sub_r(t, a, ys, hr))

def dec.nodup_pull_mid(+xs: List<&2, U32>, +a: U32, +ys: List<&2, U32>,
  +hnd: {Hp.V.nodup(List.append(&2, U32, xs, Con{a, ys})) == True{} : Bool}) ->
  {Hp.V.nodup(Con{a, List.append(&2, U32, xs, ys)}) == True{} : Bool}:
  +hxl = dec.nodup_app_l(xs, Con{a, ys}, hnd)
  +hcr = dec.nodup_app_r(xs, Con{a, ys}, hnd)
  +hd = dec.nodup_app_disj(xs, Con{a, ys}, hnd)
  +hna_y = K.bool.not_t(K.Mem(ys, a), K.bool.and_l(Bool.not(K.Mem(ys, a)), Hp.V.nodup(ys), hcr))
  +hy = K.bool.and_r(Bool.not(K.Mem(ys, a)), Hp.V.nodup(ys), hcr)
  +hna_x = K.bool.case(K.Mem(xs, a), {K.Mem(xs, a) == False{} : Bool},
    hm => (
      +hbad = dec.disj_mem(xs, Con{a, ys}, a, hd, hm)
      +ht = K.bool.or_l(U32.is_eq(a, a), K.Mem(ys, a), dec.u32_eq_refl(a))
      K.bool.tf({K.Mem(xs, a) == False{} : Bool}, Equal.trans(Bool, True{}, K.Mem(Con{a, ys}, a), False{},
        Equal.sym(Bool, K.Mem(Con{a, ys}, a), True{}, ht), hbad))),
    hn => hn)
  +hd_xy = dec.disj_sub_r(xs, a, ys, hd)
  +hnd_xy = dec.nodup_app_i(xs, ys, hxl, hy, hd_xy)
  +hna_xy = Equal.trans(Bool, K.Mem(List.append(&2, U32, xs, ys), a), Bool.or(K.Mem(xs, a), K.Mem(ys, a)), False{},
    dec.mem_app(xs, ys, a), K.bool.or_f(K.Mem(xs, a), K.Mem(ys, a), hna_x, hna_y))
  K.bool.and_i(Bool.not(K.Mem(List.append(&2, U32, xs, ys), a)), Hp.V.nodup(List.append(&2, U32, xs, ys)),
    K.bool.not_f(K.Mem(List.append(&2, U32, xs, ys), a), hna_xy), hnd_xy)

def dec.all_own_pull_mid(+xs: List<&2, U32>, +a: U32, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +ho: {Hp.V.all.own(List.append(&2, U32, xs, Con{a, ys}), x, st) == True{} : Bool}) ->
  {Hp.V.all.own(Con{a, List.append(&2, U32, xs, ys)}, x, st) == True{} : Bool}:
  +h2 = Equal.trans(Bool, Bool.and(Hp.V.all.own(xs, x, st), Hp.V.all.own(Con{a, ys}, x, st)),
    Hp.V.all.own(List.append(&2, U32, xs, Con{a, ys}), x, st), True{},
    Equal.sym(Bool, Hp.V.all.own(List.append(&2, U32, xs, Con{a, ys}), x, st),
      Bool.and(Hp.V.all.own(xs, x, st), Hp.V.all.own(Con{a, ys}, x, st)),
      dec.all_own_app(xs, Con{a, ys}, x, st)), ho)
  +hx = K.bool.and_l(Hp.V.all.own(xs, x, st), Hp.V.all.own(Con{a, ys}, x, st), h2)
  +hc = K.bool.and_r(Hp.V.all.own(xs, x, st), Hp.V.all.own(Con{a, ys}, x, st), h2)
  +ha = K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(ys, x, st), hc)
  +hy = K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(ys, x, st), hc)
  K.bool.and_i(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, xs, ys), x, st), ha,
    Equal.trans(Bool, Hp.V.all.own(List.append(&2, U32, xs, ys), x, st),
      Bool.and(Hp.V.all.own(xs, x, st), Hp.V.all.own(ys, x, st)), True{},
      dec.all_own_app(xs, ys, x, st), K.bool.and_i(Hp.V.all.own(xs, x, st), Hp.V.all.own(ys, x, st), hx, hy)))

def dec.len_pull_mid(+xs: List<&2, U32>, +a: U32, +ys: List<&2, U32>) ->
  {List.length(&2, U32, Con{a, List.append(&2, U32, xs, ys)}) == List.length(&2, U32, List.append(&2, U32, xs, Con{a, ys})) : Nat}:
  Equal.trans(Nat, 1n+List.length(&2, U32, List.append(&2, U32, xs, ys)),
    1n+Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys)),
    List.length(&2, U32, List.append(&2, U32, xs, Con{a, ys})),
    Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.append(&2, U32, xs, ys)),
      Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys)), dec.len_app(U32, xs, ys)),
    Equal.trans(Nat, 1n+Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys)),
      Nat.add(List.length(&2, U32, xs), 1n+List.length(&2, U32, ys)),
      List.length(&2, U32, List.append(&2, U32, xs, Con{a, ys})),
      Equal.sym(Nat, Nat.add(List.length(&2, U32, xs), 1n+List.length(&2, U32, ys)),
        1n+Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys)),
        dec.nat_add_succ_r(List.length(&2, U32, xs), List.length(&2, U32, ys))),
      Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, xs, Con{a, ys})),
        Nat.add(List.length(&2, U32, xs), 1n+List.length(&2, U32, ys)), dec.len_app(U32, xs, Con{a, ys}))))

def dec.part_pull_mid(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +a: U32, +D: List<&2, U32>, +D_ext: List<&2, U32>,
  +hp: {Hp.Part(x, st, List.append(&2, U32, List.append(&2, U32, L, Con{a, D}), D_ext)) == True{} : Bool}) ->
  {Hp.Part(x, st, Con{a, List.append(&2, U32, List.append(&2, U32, L, D), D_ext)}) == True{} : Bool}:
  dec.part_elim(Hp.V.free(st), x, st, List.append(&2, U32, List.append(&2, U32, L, Con{a, D}), D_ext), hp,
    {Hp.Part(x, st, Con{a, List.append(&2, U32, List.append(&2, U32, L, D), D_ext)}) == True{} : Bool},
    F => ef => hnd => ho => hl => (
      +ys = List.append(&2, U32, D, List.append(&2, U32, D_ext, F))
      +e1 = Equal.trans(List<&2, U32>,
        List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, L, Con{a, D}), D_ext), F),
        List.append(&2, U32, List.append(&2, U32, L, Con{a, D}), List.append(&2, U32, D_ext, F)),
        List.append(&2, U32, L, Con{a, ys}),
        dec.app_assoc(U32, List.append(&2, U32, L, Con{a, D}), D_ext, F),
        dec.app_assoc(U32, L, Con{a, D}, List.append(&2, U32, D_ext, F)))
      +e2 = Equal.trans(List<&2, U32>,
        List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, L, D), D_ext), F),
        List.append(&2, U32, List.append(&2, U32, L, D), List.append(&2, U32, D_ext, F)),
        List.append(&2, U32, L, ys),
        dec.app_assoc(U32, List.append(&2, U32, L, D), D_ext, F),
        dec.app_assoc(U32, L, D, List.append(&2, U32, D_ext, F)))
      +hnd1 = Equal.trans(Bool, Hp.V.nodup(List.append(&2, U32, L, Con{a, ys})),
        Hp.V.nodup(List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, L, Con{a, D}), D_ext), F)), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), List.append(&2, U32, L, Con{a, ys}),
          List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, L, Con{a, D}), D_ext), F),
          Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, L, Con{a, D}), D_ext), F),
            List.append(&2, U32, L, Con{a, ys}), e1)), hnd)
      +ho1 = Equal.trans(Bool, Hp.V.all.own(List.append(&2, U32, L, Con{a, ys}), x, st),
        Hp.V.all.own(List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, L, Con{a, D}), D_ext), F), x, st), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.own(z, x, st), List.append(&2, U32, L, Con{a, ys}),
          List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, L, Con{a, D}), D_ext), F),
          Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, L, Con{a, D}), D_ext), F),
            List.append(&2, U32, L, Con{a, ys}), e1)), ho)
      +hnd2 = Equal.trans(Bool, Hp.V.nodup(Con{a, List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, L, D), D_ext), F)}),
        Hp.V.nodup(Con{a, List.append(&2, U32, L, ys)}), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(Con{a, z}),
          List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, L, D), D_ext), F), List.append(&2, U32, L, ys), e2),
        dec.nodup_pull_mid(L, a, ys, hnd1))
      +ho2 = Equal.trans(Bool, Hp.V.all.own(Con{a, List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, L, D), D_ext), F)}, x, st),
        Hp.V.all.own(Con{a, List.append(&2, U32, L, ys)}, x, st), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.own(Con{a, z}, x, st),
          List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, L, D), D_ext), F), List.append(&2, U32, L, ys), e2),
        dec.all_own_pull_mid(L, a, ys, x, st, ho1))
      +hl2 = Equal.trans(Nat,
        List.length(&2, U32, Con{a, List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, L, D), D_ext), F)}),
        List.length(&2, U32, Con{a, List.append(&2, U32, L, ys)}),
        Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, Con{a, z}),
          List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, L, D), D_ext), F), List.append(&2, U32, L, ys), e2),
        Equal.trans(Nat, List.length(&2, U32, Con{a, List.append(&2, U32, L, ys)}),
          List.length(&2, U32, List.append(&2, U32, L, Con{a, ys})),
          Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
          dec.len_pull_mid(L, a, ys),
          Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, L, Con{a, ys})),
            List.length(&2, U32, List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, L, Con{a, D}), D_ext), F)),
            Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
            Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), List.append(&2, U32, L, Con{a, ys}),
              List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, L, Con{a, D}), D_ext), F),
              Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, List.append(&2, U32, L, Con{a, D}), D_ext), F),
                List.append(&2, U32, L, Con{a, ys}), e1)), hl)))
      dec.part_mk(x, st, Con{a, List.append(&2, U32, List.append(&2, U32, L, D), D_ext)}, F, ef, hnd2, ho2, hl2)))

def dec.len_move(+xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32, +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {List.length(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys})) == List.length(&2, U32, List.append(&2, U32, xs, ys)) : Nat}:
  Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys})),
    Nat.add(List.length(&2, U32, dec.rm(xs, c)), 1n+List.length(&2, U32, ys)),
    List.length(&2, U32, List.append(&2, U32, xs, ys)),
    dec.len_app(U32, dec.rm(xs, c), Con{c, ys}),
    Equal.trans(Nat, Nat.add(List.length(&2, U32, dec.rm(xs, c)), 1n+List.length(&2, U32, ys)),
      1n+Nat.add(List.length(&2, U32, dec.rm(xs, c)), List.length(&2, U32, ys)),
      List.length(&2, U32, List.append(&2, U32, xs, ys)),
      dec.nat_add_succ_r(List.length(&2, U32, dec.rm(xs, c)), List.length(&2, U32, ys)),
      Equal.trans(Nat, 1n+Nat.add(List.length(&2, U32, dec.rm(xs, c)), List.length(&2, U32, ys)),
        Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys)),
        List.length(&2, U32, List.append(&2, U32, xs, ys)),
        Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, U32, ys)), 1n+List.length(&2, U32, dec.rm(xs, c)),
          List.length(&2, U32, xs), Equal.sym(Nat, List.length(&2, U32, xs), 1n+List.length(&2, U32, dec.rm(xs, c)), dec.rm_len(xs, c, hm))),
        Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, xs, ys)),
          Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys)), dec.len_app(U32, xs, ys)))))

def dec.part_move_elem(+x: Hp.Cx, +st: Cr.Cir.State, +xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +hp: {Hp.Part(x, st, List.append(&2, U32, xs, ys)) == True{} : Bool},
  +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {Hp.Part(x, st, List.append(&2, U32, dec.rm(xs, c), Con{c, ys})) == True{} : Bool}:
  dec.part_elim(Hp.V.free(st), x, st, List.append(&2, U32, xs, ys), hp,
    {Hp.Part(x, st, List.append(&2, U32, dec.rm(xs, c), Con{c, ys})) == True{} : Bool},
    F => ef => hnd => ho => hl => (
      +ysF = List.append(&2, U32, ys, F)
      +e1 = dec.app_assoc(U32, xs, ys, F)
      +e2 = dec.app_assoc(U32, dec.rm(xs, c), Con{c, ys}, F)
      +hnd1 = Equal.trans(Bool, Hp.V.nodup(List.append(&2, U32, xs, ysF)),
        Hp.V.nodup(List.append(&2, U32, List.append(&2, U32, xs, ys), F)), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), List.append(&2, U32, xs, ysF),
          List.append(&2, U32, List.append(&2, U32, xs, ys), F),
          Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, xs, ys), F), List.append(&2, U32, xs, ysF), e1)), hnd)
      +ho1 = Equal.trans(Bool, Hp.V.all.own(List.append(&2, U32, xs, ysF), x, st),
        Hp.V.all.own(List.append(&2, U32, List.append(&2, U32, xs, ys), F), x, st), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.own(z, x, st), List.append(&2, U32, xs, ysF),
          List.append(&2, U32, List.append(&2, U32, xs, ys), F),
          Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, xs, ys), F), List.append(&2, U32, xs, ysF), e1)), ho)
      +hnd2 = Equal.trans(Bool, Hp.V.nodup(List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F)),
        Hp.V.nodup(List.append(&2, U32, dec.rm(xs, c), Con{c, ysF})), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z),
          List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F),
          List.append(&2, U32, dec.rm(xs, c), Con{c, ysF}), e2),
        dec.nodup_move(xs, ysF, c, hnd1, hm))
      +ho2 = Equal.trans(Bool, Hp.V.all.own(List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F), x, st),
        Hp.V.all.own(List.append(&2, U32, dec.rm(xs, c), Con{c, ysF}), x, st), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.own(z, x, st),
          List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F),
          List.append(&2, U32, dec.rm(xs, c), Con{c, ysF}), e2),
        dec.all_own_move(xs, ysF, x, st, c, ho1, hm))
      +hl2 = Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F)),
        List.length(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ysF})),
        Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z),
          List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F),
          List.append(&2, U32, dec.rm(xs, c), Con{c, ysF}), e2),
        Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ysF})),
          List.length(&2, U32, List.append(&2, U32, xs, ysF)),
          Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
          dec.len_move(xs, ysF, c, hm),
          Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, xs, ysF)),
            List.length(&2, U32, List.append(&2, U32, List.append(&2, U32, xs, ys), F)),
            Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
            Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), List.append(&2, U32, xs, ysF),
              List.append(&2, U32, List.append(&2, U32, xs, ys), F),
              Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, xs, ys), F), List.append(&2, U32, xs, ysF), e1)), hl)))
      dec.part_mk(x, st, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F, ef, hnd2, ho2, hl2)))

def dec.part_move_con(+x: Hp.Cx, +st: Cr.Cir.State, +a: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +hp: {Hp.Part(x, st, Con{a, List.append(&2, U32, xs, ys)}) == True{} : Bool},
  +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {Hp.Part(x, st, Con{a, List.append(&2, U32, dec.rm(xs, c), Con{c, ys})}) == True{} : Bool}:
  dec.part_elim(Hp.V.free(st), x, st, Con{a, List.append(&2, U32, xs, ys)}, hp,
    {Hp.Part(x, st, Con{a, List.append(&2, U32, dec.rm(xs, c), Con{c, ys})}) == True{} : Bool},
    F => ef => hnd => ho => hl => (
      +ysF = List.append(&2, U32, ys, F)
      +e1 = dec.app_assoc(U32, xs, ys, F)
      +e2 = dec.app_assoc(U32, dec.rm(xs, c), Con{c, ys}, F)
      +hna = K.bool.not_t(K.Mem(List.append(&2, U32, List.append(&2, U32, xs, ys), F), a),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, List.append(&2, U32, xs, ys), F), a)),
          Hp.V.nodup(List.append(&2, U32, List.append(&2, U32, xs, ys), F)), hnd))
      +hnd_rest = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, List.append(&2, U32, xs, ys), F), a)),
        Hp.V.nodup(List.append(&2, U32, List.append(&2, U32, xs, ys), F)), hnd)
      +hoa = K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, List.append(&2, U32, xs, ys), F), x, st), ho)
      +ho_rest = K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, List.append(&2, U32, xs, ys), F), x, st), ho)
      +hna1 = Equal.trans(Bool, K.Mem(List.append(&2, U32, xs, ysF), a),
        K.Mem(List.append(&2, U32, List.append(&2, U32, xs, ys), F), a), False{},
        Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, a), List.append(&2, U32, xs, ysF),
          List.append(&2, U32, List.append(&2, U32, xs, ys), F),
          Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, xs, ys), F), List.append(&2, U32, xs, ysF), e1)), hna)
      +hna_or = Equal.trans(Bool, Bool.or(K.Mem(xs, a), K.Mem(ysF, a)), K.Mem(List.append(&2, U32, xs, ysF), a), False{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, xs, ysF), a), Bool.or(K.Mem(xs, a), K.Mem(ysF, a)), dec.mem_app(xs, ysF, a)), hna1)
      +hna_x = dec.or_fl(K.Mem(xs, a), K.Mem(ysF, a), hna_or)
      +hna_y = dec.or_fr(K.Mem(xs, a), K.Mem(ysF, a), hna_or)
      +hne_ca = K.bool.case(U32.is_eq(c, a), {U32.is_eq(c, a) == False{} : Bool},
        heq => (
          +hma = Equal.trans(Bool, K.Mem(xs, a), K.Mem(xs, c), True{},
            Equal.cong(U32, Bool, z => K.Mem(xs, z), a, c, Equal.sym(U32, c, a, dec.u32_eq_ok(c, a, heq))), hm)
          K.bool.tf({U32.is_eq(c, a) == False{} : Bool}, Equal.trans(Bool, True{}, K.Mem(xs, a), False{},
            Equal.sym(Bool, K.Mem(xs, a), True{}, hma), hna_x))),
        hf => hf)
      +hna_rm = K.bool.case(K.Mem(dec.rm(xs, c), a), {K.Mem(dec.rm(xs, c), a) == False{} : Bool},
        hmr => K.bool.tf({K.Mem(dec.rm(xs, c), a) == False{} : Bool}, Equal.trans(Bool, True{}, K.Mem(xs, a), False{},
          Equal.sym(Bool, K.Mem(xs, a), True{}, dec.rm_mem_sub(xs, c, a, hmr)), hna_x)),
        hf => hf)
      +hna2 = Equal.trans(Bool, K.Mem(List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F), a),
        K.Mem(List.append(&2, U32, dec.rm(xs, c), Con{c, ysF}), a), False{},
        Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, a),
          List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F),
          List.append(&2, U32, dec.rm(xs, c), Con{c, ysF}), e2),
        Equal.trans(Bool, K.Mem(List.append(&2, U32, dec.rm(xs, c), Con{c, ysF}), a),
          Bool.or(K.Mem(dec.rm(xs, c), a), K.Mem(Con{c, ysF}, a)), False{},
          dec.mem_app(dec.rm(xs, c), Con{c, ysF}, a),
          K.bool.or_f(K.Mem(dec.rm(xs, c), a), K.Mem(Con{c, ysF}, a), hna_rm,
            K.bool.or_f(U32.is_eq(c, a), K.Mem(ysF, a), hne_ca, hna_y))))
      +hnd1 = Equal.trans(Bool, Hp.V.nodup(List.append(&2, U32, xs, ysF)),
        Hp.V.nodup(List.append(&2, U32, List.append(&2, U32, xs, ys), F)), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), List.append(&2, U32, xs, ysF),
          List.append(&2, U32, List.append(&2, U32, xs, ys), F),
          Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, xs, ys), F), List.append(&2, U32, xs, ysF), e1)), hnd_rest)
      +ho1 = Equal.trans(Bool, Hp.V.all.own(List.append(&2, U32, xs, ysF), x, st),
        Hp.V.all.own(List.append(&2, U32, List.append(&2, U32, xs, ys), F), x, st), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.own(z, x, st), List.append(&2, U32, xs, ysF),
          List.append(&2, U32, List.append(&2, U32, xs, ys), F),
          Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, xs, ys), F), List.append(&2, U32, xs, ysF), e1)), ho_rest)
      +hnd2 = K.bool.and_i(Bool.not(K.Mem(List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F), a)),
        Hp.V.nodup(List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F)),
        K.bool.not_f(K.Mem(List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F), a), hna2),
        Equal.trans(Bool, Hp.V.nodup(List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F)),
          Hp.V.nodup(List.append(&2, U32, dec.rm(xs, c), Con{c, ysF})), True{},
          Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z),
            List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F),
            List.append(&2, U32, dec.rm(xs, c), Con{c, ysF}), e2),
          dec.nodup_move(xs, ysF, c, hnd1, hm)))
      +ho2 = K.bool.and_i(Hp.V.own(x, st, a),
        Hp.V.all.own(List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F), x, st), hoa,
        Equal.trans(Bool, Hp.V.all.own(List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F), x, st),
          Hp.V.all.own(List.append(&2, U32, dec.rm(xs, c), Con{c, ysF}), x, st), True{},
          Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.own(z, x, st),
            List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F),
            List.append(&2, U32, dec.rm(xs, c), Con{c, ysF}), e2),
          dec.all_own_move(xs, ysF, x, st, c, ho1, hm)))
      +elen = Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F)),
        List.length(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ysF})),
        List.length(&2, U32, List.append(&2, U32, List.append(&2, U32, xs, ys), F)),
        Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z),
          List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F),
          List.append(&2, U32, dec.rm(xs, c), Con{c, ysF}), e2),
        Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ysF})),
          List.length(&2, U32, List.append(&2, U32, xs, ysF)),
          List.length(&2, U32, List.append(&2, U32, List.append(&2, U32, xs, ys), F)),
          dec.len_move(xs, ysF, c, hm),
          Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), List.append(&2, U32, xs, ysF),
            List.append(&2, U32, List.append(&2, U32, xs, ys), F),
            Equal.sym(List<&2, U32>, List.append(&2, U32, List.append(&2, U32, xs, ys), F), List.append(&2, U32, xs, ysF), e1))))
      +hl2 = Equal.trans(Nat, 1n+List.length(&2, U32, List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F)),
        1n+List.length(&2, U32, List.append(&2, U32, List.append(&2, U32, xs, ys), F)),
        Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        Equal.cong(Nat, Nat, z => 1n+z,
          List.length(&2, U32, List.append(&2, U32, List.append(&2, U32, dec.rm(xs, c), Con{c, ys}), F)),
          List.length(&2, U32, List.append(&2, U32, List.append(&2, U32, xs, ys), F)), elen), hl)
      dec.part_mk(x, st, Con{a, List.append(&2, U32, dec.rm(xs, c), Con{c, ys})}, F, ef, hnd2, ho2, hl2)))

# Release of head cell from Part(x, st, Con{a, A}) -> Part(x, R.Release.st(st, a), A)
# ----------------------------------------------------------------------------------

def dec.nodup_push_mid(+a: U32, +xs: List<&2, U32>, +ys: List<&2, U32>,
  +hnd: {Hp.V.nodup(Con{a, List.append(&2, U32, xs, ys)}) == True{} : Bool}) ->
  {Hp.V.nodup(List.append(&2, U32, xs, Con{a, ys})) == True{} : Bool}:
  +hna = K.bool.not_t(K.Mem(List.append(&2, U32, xs, ys), a),
    K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, xs, ys), a)), Hp.V.nodup(List.append(&2, U32, xs, ys)), hnd))
  +hnd_xy = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, xs, ys), a)), Hp.V.nodup(List.append(&2, U32, xs, ys)), hnd)
  +hna_or = Equal.trans(Bool, Bool.or(K.Mem(xs, a), K.Mem(ys, a)), K.Mem(List.append(&2, U32, xs, ys), a), False{},
    Equal.sym(Bool, K.Mem(List.append(&2, U32, xs, ys), a), Bool.or(K.Mem(xs, a), K.Mem(ys, a)), dec.mem_app(xs, ys, a)), hna)
  +hna_x = dec.or_fl(K.Mem(xs, a), K.Mem(ys, a), hna_or)
  +hna_y = dec.or_fr(K.Mem(xs, a), K.Mem(ys, a), hna_or)
  +hnd_x = dec.nodup_app_l(xs, ys, hnd_xy)
  +hnd_y = dec.nodup_app_r(xs, ys, hnd_xy)
  +hd_xy = dec.nodup_app_disj(xs, ys, hnd_xy)
  dec.nodup_app_i(xs, Con{a, ys}, hnd_x,
    K.bool.and_i(Bool.not(K.Mem(ys, a)), Hp.V.nodup(ys), K.bool.not_f(K.Mem(ys, a), hna_y), hnd_y),
    dec.disj_con_r(xs, a, ys, hna_x, hd_xy))

def dec.all_own_push_mid(+a: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +ho: {Hp.V.all.own(Con{a, List.append(&2, U32, xs, ys)}, x, st) == True{} : Bool}) ->
  {Hp.V.all.own(List.append(&2, U32, xs, Con{a, ys}), x, st) == True{} : Bool}:
  +ha = K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, xs, ys), x, st), ho)
  +hxy = K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, xs, ys), x, st), ho)
  +h2 = Equal.trans(Bool, Bool.and(Hp.V.all.own(xs, x, st), Hp.V.all.own(ys, x, st)),
    Hp.V.all.own(List.append(&2, U32, xs, ys), x, st), True{},
    Equal.sym(Bool, Hp.V.all.own(List.append(&2, U32, xs, ys), x, st),
      Bool.and(Hp.V.all.own(xs, x, st), Hp.V.all.own(ys, x, st)), dec.all_own_app(xs, ys, x, st)), hxy)
  Equal.trans(Bool, Hp.V.all.own(List.append(&2, U32, xs, Con{a, ys}), x, st),
    Bool.and(Hp.V.all.own(xs, x, st), Hp.V.all.own(Con{a, ys}, x, st)), True{},
    dec.all_own_app(xs, Con{a, ys}, x, st),
    K.bool.and_i(Hp.V.all.own(xs, x, st), Hp.V.all.own(Con{a, ys}, x, st),
      K.bool.and_l(Hp.V.all.own(xs, x, st), Hp.V.all.own(ys, x, st), h2),
      K.bool.and_i(Hp.V.own(x, st, a), Hp.V.all.own(ys, x, st), ha,
        K.bool.and_r(Hp.V.all.own(xs, x, st), Hp.V.all.own(ys, x, st), h2))))

def dec.fd01_agree_trans(cs: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h1: {dec.fd01_agree(cs, m1, m2) == True{} : Bool},
  +h2: {dec.fd01_agree(cs, m2, m3) == True{} : Bool}) ->
  {dec.fd01_agree(cs, m1, m3) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +a1 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), dec.fd01_agree(rest, m1, m2), h1)
      +r1 = K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), dec.fd01_agree(rest, m1, m2), h1)
      +a2 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)) && U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)), dec.fd01_agree(rest, m2, m3), h2)
      +r2 = K.bool.and_r(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)) && U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)), dec.fd01_agree(rest, m2, m3), h2)
      +e0 = Equal.trans(U32, Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c),
        dec.u32_eq_ok(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c), K.bool.and_l(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)), U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)), a2)),
        dec.u32_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), a1)))
      +e1 = Equal.trans(U32, Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c),
        dec.u32_eq_ok(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c), K.bool.and_r(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)), U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)), a2)),
        dec.u32_eq_ok(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c), K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), a1)))
      +q0 = Equal.trans(Bool, U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(0n, m1, c), Hp.Fd(0n, m1, c)), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(0n, m1, c)), Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c), e0), dec.u32_eq_refl(Hp.Fd(0n, m1, c)))
      +q1 = Equal.trans(Bool, U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)), U32.is_eq(Hp.Fd(1n, m1, c), Hp.Fd(1n, m1, c)), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(1n, m1, c)), Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c), e1), dec.u32_eq_refl(Hp.Fd(1n, m1, c)))
      K.bool.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)),
        dec.fd01_agree(rest, m1, m3),
        K.bool.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)), q0, q1),
        dec.fd01_agree_trans(rest, m1, m2, m3, r1, r2))

def dec.part_release(+x: Hp.Cx, +st: Cr.Cir.State, +a: U32, +A: List<&2, U32>,
  +hrm: {Hp.Room(x, st, Con{a, A}) == True{} : Bool}) ->
  {Hp.Room(x, R.Release.st(st, a), A) == True{} : Bool}:
  +hp = K.bool.and_l(Hp.Part(x, st, Con{a, A}), Hp.Fix(x, st), hrm)
  +hf = K.bool.and_r(Hp.Part(x, st, Con{a, A}), Hp.Fix(x, st), hrm)
  +hoa = dec.room_own_mem(x, st, Con{a, A}, a, hrm, K.bool.or_l(U32.is_eq(a, a), K.Mem(A, a), dec.u32_eq_refl(a)))
  +hf_end = dec.fix_release(x, st, a, hf, hoa)
  dec.part_elim(Hp.V.free(st), x, st, Con{a, A}, hp, {Hp.Room(x, R.Release.st(st, a), A) == True{} : Bool},
    F => ef => hnd => ho => hl => (
      +st3 = R.Release.st(st, a)
      +s1 = Lg.St.store(st, 0n, a, Mc.K.free())
      +s2 = Lg.St.store(s1, 1n, a, Lg.St.reg(st, Mc.R.free()))
      +m0 = Lg.St.cells(st)
      +m1 = Cr.Cir.Cells.set(m0, a, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m0, a), Mc.K.free()))
      +m2 = Cr.Cir.Cells.set(m1, a, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, a), Lg.St.reg(st, Mc.R.free())))
      +em2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st3), Lg.St.cells(s2), m2, Lg.cells.set(s2, Mc.R.free(), a),
        Equal.trans(Cr.Cir.Cells, Lg.St.cells(s2),
          Cr.Cir.Cells.set(Lg.St.cells(s1), a, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(s1), a), Lg.St.reg(st, Mc.R.free()))), m2,
          Lg.cells.store(s1, 1n, a, Lg.St.reg(st, Mc.R.free())),
          Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, a, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(z, a), Lg.St.reg(st, Mc.R.free()))),
            Lg.St.cells(s1), m1, Lg.cells.store(st, 0n, a, Mc.K.free()))))
      +enx = Equal.trans(U32, Lg.St.next(st3), Lg.St.next(s2), Lg.St.next(st), Lg.next.set(s2, Mc.R.free(), a),
        Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), Lg.St.next(st),
          Lg.next.store(s1, 1n, a, Lg.St.reg(st, Mc.R.free())), Lg.next.store(st, 0n, a, Mc.K.free())))
      +hnz_a = dec.fix_own_nz(x, st, a, hf, hoa)
      +hna = K.bool.not_t(K.Mem(List.append(&2, U32, A, F), a),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, A, F), a)), Hp.V.nodup(List.append(&2, U32, A, F)), hnd))
      +hna_f = dec.or_fr(K.Mem(A, a), K.Mem(F, a), Equal.trans(Bool, Bool.or(K.Mem(A, a), K.Mem(F, a)), K.Mem(List.append(&2, U32, A, F), a), False{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, A, F), a), Bool.or(K.Mem(A, a), K.Mem(F, a)), dec.mem_app(A, F, a)), hna))
      +hfd01 = dec.fd01_agree_trans(F, m0, m1, m2, dec.fd01_store_out(F, m0, a, 0n, Mc.K.free(), hna_f),
        dec.fd01_store_out(F, m1, a, 1n, Lg.St.reg(st, Mc.R.free()), hna_f))
      +hflt = dec.fix_parts(x, st, hf, {Nat.is_lt(Mc.R.free(), Lg.St.nregs(s2)) == True{} : Bool},
        _ => _ => _ => _ => _ => _ => hnr => _ => _ => _ => (
          +hnr2 = Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), Mc.Mach.regs(),
            Lg.nregs.store(s1, 1n, a, Lg.St.reg(st, Mc.R.free())),
            Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.store(st, 0n, a, Mc.K.free()), hnr))
          Equal.trans(Bool, Nat.is_lt(Mc.R.free(), Lg.St.nregs(s2)), Nat.is_lt(Mc.R.free(), Mc.Mach.regs()), True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.free(), z), Lg.St.nregs(s2), Mc.Mach.regs(), hnr2), {==})))
      +efr3 = dec.st_reg_set_same(s2, Mc.R.free(), a, hflt)
      +etg_a = Equal.trans(U32, Hp.Fd(0n, m2, a), Hp.Fd(0n, m1, a), Mc.K.free(),
        dec.fd_store_same(m1, a, 1n, Lg.St.reg(st, Mc.R.free()), 0n, {==}, {==}),
        dec.fd_store_same(m0, a, 0n, Mc.K.free(), 0n, {==}, {==}))
      +efd1_a = dec.fd_store_same(m1, a, 1n, Lg.St.reg(st, Mc.R.free()), 1n, {==}, {==})
      +hp3 = dec.fix_next_pos(x, st, hf, {Hp.Part(x, st3, A) == True{} : Bool}, f => efnx => (
        +hle_f = N.le_trans(1n+List.length(&2, U32, F), 1n+List.length(&2, U32, List.append(&2, U32, A, F)), 1n+f,
          N.le_rw_r(List.length(&2, U32, F), Nat.add(List.length(&2, U32, A), List.length(&2, U32, F)),
            List.length(&2, U32, List.append(&2, U32, A, F)),
            Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, A, F)), Nat.add(List.length(&2, U32, A), List.length(&2, U32, F)), dec.len_app(U32, A, F)),
            N.le_add_l(List.length(&2, U32, A), List.length(&2, U32, F))),
          N.le_rw_l(Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), 1n+List.length(&2, U32, List.append(&2, U32, A, F)), 1n+f,
            Equal.sym(Nat, 1n+List.length(&2, U32, List.append(&2, U32, A, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), hl),
            N.le_rw_r(Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), U32.to_nat(Lg.St.next(st)), 1n+f, efnx,
              dec.nat_sub_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))))))
        +ef_f0 = dec.free_list_le(f, List.length(&2, U32, F), m0, Lg.St.reg(st, Mc.R.free()), F, hle_f,
          dec.free_list_len(U32.to_nat(Lg.St.next(st)), m0, Lg.St.reg(st, Mc.R.free()), F, ef))
        +ef_f2 = dec.free_list_frame(f, m0, m2, Lg.St.reg(st, Mc.R.free()), F, ef_f0, hfd01)
        +enx3 = Equal.trans(Nat, U32.to_nat(Lg.St.next(st3)), U32.to_nat(Lg.St.next(st)), 1n+f,
          Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(st3), Lg.St.next(st), enx), efnx)
        +ef_con = {(
          %Equal.sym(Nat, U32.to_nat(Lg.St.next(st3)), 1n+f, enx3) :
            {Hp.Free.list(_, Lg.St.cells(st3), Lg.St.reg(st3, Mc.R.free())) == Some{Con{a, F}} : Maybe<&2, List<&2, U32>>}
          %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st3), m2, em2) :
            {Hp.Free.list(1n+f, _, Lg.St.reg(st3, Mc.R.free())) == Some{Con{a, F}} : Maybe<&2, List<&2, U32>>}
          %Equal.sym(U32, Lg.St.reg(st3, Mc.R.free()), a, efr3) :
            {Hp.Free.list(1n+f, m2, _) == Some{Con{a, F}} : Maybe<&2, List<&2, U32>>}
          %Equal.sym(Bool, U32.is_zero(a), False{}, hnz_a) :
            {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m2, a), Mc.K.free()), a, Hp.Free.list(f, m2, Hp.Fd(1n, m2, a))) == Some{Con{a, F}} : Maybe<&2, List<&2, U32>>}
          %Equal.sym(U32, Hp.Fd(0n, m2, a), Mc.K.free(), etg_a) :
            {Hp.V.free.step(False{}, U32.is_eq(U32.and(_, 63), Mc.K.free()), a, Hp.Free.list(f, m2, Hp.Fd(1n, m2, a))) == Some{Con{a, F}} : Maybe<&2, List<&2, U32>>}
          %Equal.sym(U32, Hp.Fd(1n, m2, a), Lg.St.reg(st, Mc.R.free()), efd1_a) :
            {Hp.V.cons(a, Hp.Free.list(f, m2, _)) == Some{Con{a, F}} : Maybe<&2, List<&2, U32>>}
          %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(f, m2, Lg.St.reg(st, Mc.R.free())), Some{F}, ef_f2) :
            {Hp.V.cons(a, _) == Some{Con{a, F}} : Maybe<&2, List<&2, U32>>}
          {==}
        ) : {Hp.V.free(st3) == Some{Con{a, F}} : Maybe<&2, List<&2, U32>>}}
        +hnd3 = dec.nodup_push_mid(a, A, F, hnd)
        +ho3 = Equal.trans(Bool, Hp.V.all.own(List.append(&2, U32, A, Con{a, F}), x, st3),
          Hp.V.all.own(List.append(&2, U32, A, Con{a, F}), x, st), True{},
          dec.all_own_next(List.append(&2, U32, A, Con{a, F}), x, st, st3, enx),
          dec.all_own_push_mid(a, A, F, x, st, ho))
        +hl3 = Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, A, Con{a, F})),
          List.length(&2, U32, Con{a, List.append(&2, U32, A, F)}),
          Nat.sub(U32.to_nat(Lg.St.next(st3)), U32.to_nat(Hp.Cx.fi(x))),
          Equal.sym(Nat, List.length(&2, U32, Con{a, List.append(&2, U32, A, F)}),
            List.length(&2, U32, List.append(&2, U32, A, Con{a, F})), dec.len_pull_mid(A, a, F)),
          Equal.trans(Nat, List.length(&2, U32, Con{a, List.append(&2, U32, A, F)}),
            Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
            Nat.sub(U32.to_nat(Lg.St.next(st3)), U32.to_nat(Hp.Cx.fi(x))), hl,
            Equal.cong(U32, Nat, z => Nat.sub(U32.to_nat(z), U32.to_nat(Hp.Cx.fi(x))), Lg.St.next(st), Lg.St.next(st3),
              Equal.sym(U32, Lg.St.next(st3), Lg.St.next(st), enx))))
        dec.part_mk(x, st3, A, Con{a, F}, ef_con, hnd3, ho3, hl3)))
      K.bool.and_i(Hp.Part(x, st3, A), Hp.Fix(x, st3), hp3, hf_end)))

# Loop / part predicates
# ----------------------

def dec.FlList(D: List<&2, U32>, +m: Cr.Cir.Cells, +h: U32) -> Bool:
  match D:
    case Nil{}:
      U32.is_zero(h)
    case Con{+a, +rest}:
      Bool.not(U32.is_zero(h)) && U32.is_eq(h, a) && dec.FlList(rest, m, Hp.Fd(1n, m, a))

def dec.AllCounted(cs: List<&2, U32>, +m: Cr.Cir.Cells) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+a, +rest}:
      Hp.V.counted(m, a) && dec.AllCounted(rest, m)

def dec.NoRefRem(cs: List<&2, U32>, +LD: List<&2, U32>, +rem: List<&2, U32>, +m: Cr.Cir.Cells, +rs: List<&2, Hp.Rt>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+a, +rest}:
      Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(LD, m, a), Hp.V.occ(rem, a)), Hp.Rt.count(rs, a)), 0n) &&
        dec.NoRefRem(rest, LD, rem, m, rs)

def dec.CntRem(cs: List<&2, U32>, +LD: List<&2, U32>, +rem: List<&2, U32>, +m: Cr.Cir.Cells, +rs: List<&2, Hp.Rt>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+u, +rest}:
      (Bool.not(Hp.V.counted(m, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)))) &&
        dec.CntRem(rest, LD, rem, m, rs)

def dec.fl_list_agree(D: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +h: U32,
  +hf1: {dec.fd1_agree(D, m1, m2) == True{} : Bool},
  +hfl: {dec.FlList(D, m1, h) == True{} : Bool}) -> {dec.FlList(D, m2, h) == True{} : Bool}:
  match D:
    case Nil{}:
      hfl
    case Con{+a, +rest}:
      +ha1 = K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, a), Hp.Fd(1n, m1, a)), dec.fd1_agree(rest, m1, m2), hf1)
      +hr1 = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, a), Hp.Fd(1n, m1, a)), dec.fd1_agree(rest, m1, m2), hf1)
      +h1 = dec.and3_1(Bool.not(U32.is_zero(h)), U32.is_eq(h, a), dec.FlList(rest, m1, Hp.Fd(1n, m1, a)), hfl)
      +h2 = dec.and3_2(Bool.not(U32.is_zero(h)), U32.is_eq(h, a), dec.FlList(rest, m1, Hp.Fd(1n, m1, a)), hfl)
      +h3 = dec.and3_3(Bool.not(U32.is_zero(h)), U32.is_eq(h, a), dec.FlList(rest, m1, Hp.Fd(1n, m1, a)), hfl)
      +e1 = dec.u32_eq_ok(Hp.Fd(1n, m2, a), Hp.Fd(1n, m1, a), ha1)
      +h3b = Equal.trans(Bool, dec.FlList(rest, m2, Hp.Fd(1n, m2, a)), dec.FlList(rest, m2, Hp.Fd(1n, m1, a)), True{},
        Equal.cong(U32, Bool, z => dec.FlList(rest, m2, z), Hp.Fd(1n, m2, a), Hp.Fd(1n, m1, a), e1),
        dec.fl_list_agree(rest, m1, m2, Hp.Fd(1n, m1, a), hr1, h3))
      dec.and3_i(Bool.not(U32.is_zero(h)), U32.is_eq(h, a), dec.FlList(rest, m2, Hp.Fd(1n, m2, a)), h1, h2, h3b)

def dec.all_counted_agree(cs: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha: {Hp.Agree(cs, m1, m2) == True{} : Bool},
  +hc: {dec.AllCounted(cs, m1) == True{} : Bool}) -> {dec.AllCounted(cs, m2) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +e0 = dec.v_same_fd0(m1, m2, a, K.bool.and_l(Hp.V.same(m1, m2, a), Hp.Agree(rest, m1, m2), ha))
      +ha_r = K.bool.and_r(Hp.V.same(m1, m2, a), Hp.Agree(rest, m1, m2), ha)
      +hc1 = K.bool.and_l(Hp.V.counted(m1, a), dec.AllCounted(rest, m1), hc)
      +hcr = K.bool.and_r(Hp.V.counted(m1, a), dec.AllCounted(rest, m1), hc)
      +hc2 = Equal.trans(Bool, Hp.V.counted(m2, a), Hp.V.counted(m1, a), True{},
        Equal.cong(U32, Bool, f0 => U32.is_lt(U32.and(f0, 63), 19) && Bool.not(U32.is_ne(U32.and(f0, Mc.F.static()), 0)) &&
          Bool.not(U32.is_ne(U32.and(f0, Mc.F.build()), 0)), Hp.Fd(0n, m2, a), Hp.Fd(0n, m1, a), e0), hc1)
      K.bool.and_i(Hp.V.counted(m2, a), dec.AllCounted(rest, m2), hc2, dec.all_counted_agree(rest, m1, m2, ha_r, hcr))

def dec.all_nobuild_agree(cs: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha: {Hp.Agree(cs, m1, m2) == True{} : Bool},
  +hnb: {dec.all_nobuild(cs, m1) == True{} : Bool}) -> {dec.all_nobuild(cs, m2) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +e0 = dec.v_same_fd0(m1, m2, a, K.bool.and_l(Hp.V.same(m1, m2, a), Hp.Agree(rest, m1, m2), ha))
      +ha_r = K.bool.and_r(Hp.V.same(m1, m2, a), Hp.Agree(rest, m1, m2), ha)
      +h1 = K.bool.and_l(Bool.not(Hp.Fl(m1, a, Mc.F.build())), dec.all_nobuild(rest, m1), hnb)
      +hr = K.bool.and_r(Bool.not(Hp.Fl(m1, a, Mc.F.build())), dec.all_nobuild(rest, m1), hnb)
      +h2 = Equal.trans(Bool, Bool.not(Hp.Fl(m2, a, Mc.F.build())), Bool.not(Hp.Fl(m1, a, Mc.F.build())), True{},
        Equal.cong(U32, Bool, f0 => Bool.not(U32.is_ne(U32.and(f0, Mc.F.build()), 0)), Hp.Fd(0n, m2, a), Hp.Fd(0n, m1, a), e0), h1)
      K.bool.and_i(Bool.not(Hp.Fl(m2, a, Mc.F.build())), dec.all_nobuild(rest, m2), h2, dec.all_nobuild_agree(rest, m1, m2, ha_r, hr))

def dec.v_in_not_mem(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +o: U32,
  +hai: {Hp.V.all.in(cs, x, st, L) == True{} : Bool},
  +hnm: {K.Mem(L, o) == False{} : Bool},
  +hni: {Hp.V.img(x, Lg.St.cells(st), o) == False{} : Bool}) -> {K.Mem(cs, o) == False{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +h1 = K.bool.and_l(Hp.V.in(x, st, L, h), Hp.V.all.in(t, x, st, L), hai)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, h), Hp.V.all.in(t, x, st, L), hai)
      +hne = K.bool.case(U32.is_eq(h, o), {U32.is_eq(h, o) == False{} : Bool},
        heq => (
          +eo = dec.u32_eq_ok(h, o, heq)
          +hino = Equal.trans(Bool, Hp.V.in(x, st, L, o), Hp.V.in(x, st, L, h), True{},
            Equal.cong(U32, Bool, z => Hp.V.in(x, st, L, z), o, h, Equal.sym(U32, h, o, eo)), h1)
          K.bool.tf({U32.is_eq(h, o) == False{} : Bool}, Equal.trans(Bool, True{}, Hp.V.in(x, st, L, o), False{},
            Equal.sym(Bool, Hp.V.in(x, st, L, o), True{}, hino),
            K.bool.or_f(K.Mem(L, o), Hp.V.img(x, Lg.St.cells(st), o), hnm, hni)))),
        hf => hf)
      K.bool.or_f(U32.is_eq(h, o), K.Mem(t, o), hne, dec.v_in_not_mem(t, x, st, L, o, hr, hnm, hni))

def dec.own_not_img(+x: Hp.Cx, +st: Cr.Cir.State, +o: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +ho: {Hp.V.own(x, st, o) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(st), o) == False{} : Bool}:
  +hgt = dec.fix_own_gt_im(x, st, o, hf, ho)
  +hnle = K.bool.case(U32.is_le(o, Hp.Cx.im(x)), {U32.is_le(o, Hp.Cx.im(x)) == False{} : Bool},
    hle => Empty.absurd({U32.is_le(o, Hp.Cx.im(x)) == False{} : Bool},
      N.not_succ_le(U32.to_nat(Hp.Cx.im(x)), N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(o), U32.to_nat(Hp.Cx.im(x)),
        dec.u32_lt_nat(Hp.Cx.im(x), o, hgt), dec.u32_le_nat(o, Hp.Cx.im(x), hle)))),
    hn => hn)
  +h1 = Equal.trans(Bool, Bool.and(Bool.not(U32.is_zero(o)), U32.is_le(o, Hp.Cx.im(x))),
    Bool.and(Bool.not(U32.is_zero(o)), False{}), False{},
    Equal.cong(Bool, Bool, z => Bool.and(Bool.not(U32.is_zero(o)), z), U32.is_le(o, Hp.Cx.im(x)), False{}, hnle),
    dec.and_false_r(Bool.not(U32.is_zero(o))))
  Equal.cong(Bool, Bool, z => Bool.and(z, Hp.Fl(Lg.St.cells(st), o, Mc.F.static())),
    Bool.not(U32.is_zero(o)) && U32.is_le(o, Hp.Cx.im(x)), False{}, h1)

def dec.frs_nodes_sub_cells(fs: List<&2, A.AF>, +st: Cr.Cir.State, +c: U32, +u: U32,
  +hm: {K.Mem(Hp.Frs.nodes(fs, Lg.St.cells(st), c), u) == True{} : Bool}) ->
  {K.Mem(Hp.Frs.cells(fs, st, c), u) == True{} : Bool}:
  match fs:
    case Nil{}:
      hm
    case Con{_, +rest}:
      dec.or_elim(U32.is_eq(c, u), K.Mem(Hp.Frs.nodes(rest, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), c)), u),
        {K.Mem(Hp.Frs.cells(Con{A.AF{A.FK.let{}, Bk.Quan.Q0{}, False{}, Bk.Term.Efq{}, Bk.Term.Efq{}}, rest}, st, c), u) == True{} : Bool}, hm,
        heq => K.bool.or_l(U32.is_eq(c, u),
          K.Mem(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), c))), u), heq),
        hr => K.bool.or_r(U32.is_eq(c, u),
          K.Mem(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), c))), u),
          Equal.trans(Bool,
            K.Mem(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), c))), u),
            Bool.or(K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), u), K.Mem(Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), u)), True{},
            dec.mem_app(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), u),
            K.bool.or_r(K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), u),
              K.Mem(Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), u),
              dec.frs_nodes_sub_cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), c), u, hr)))))

def dec.chs_nodes_go_sub_cells(as: List<&2, A.Ag>, +st: Cr.Cir.State, +c: U32, +u: U32,
  +hm: {K.Mem(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), u) == True{} : Bool}) ->
  {K.Mem(Hp.Chs.cells.go(as, st, c), u) == True{} : Bool}:
  match as:
    case Nil{}:
      hm
    case Con{_, +rest}:
      dec.or_elim(U32.is_eq(c, u), K.Mem(Hp.Chs.nodes.go(rest, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), c)), u),
        {K.Mem(Hp.Chs.cells.go(Con{A.Ag{Bk.Quan.Q0{}, False{}, Bk.Term.Efq{}}, rest}, st, c), u) == True{} : Bool}, hm,
        heq => K.bool.or_l(U32.is_eq(c, u),
          K.Mem(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c))), u), heq),
        hr => K.bool.or_r(U32.is_eq(c, u),
          K.Mem(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c))), u),
          Equal.trans(Bool,
            K.Mem(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c))), u),
            Bool.or(K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), u), K.Mem(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), u)), True{},
            dec.mem_app(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), u),
            K.bool.or_r(K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), u),
              K.Mem(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), u),
              dec.chs_nodes_go_sub_cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), c), u, hr)))))

def dec.chs_nodes_sub_cells(chs: List<&2, Hp.Ch>, +st: Cr.Cir.State, +u: U32,
  +hm: {K.Mem(Hp.Chs.nodes(chs, Lg.St.cells(st)), u) == True{} : Bool}) ->
  {K.Mem(Hp.Chs.cells(chs, st), u) == True{} : Bool}:
  match chs:
    case Nil{}:
      hm
    case Con{Hp.Ch{+c, +as}, +rest}:
      +hm2 = Equal.trans(Bool, Bool.or(K.Mem(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), u), K.Mem(Hp.Chs.nodes(rest, Lg.St.cells(st)), u)),
        K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(as, Lg.St.cells(st), c), Hp.Chs.nodes(rest, Lg.St.cells(st))), u), True{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(as, Lg.St.cells(st), c), Hp.Chs.nodes(rest, Lg.St.cells(st))), u),
          Bool.or(K.Mem(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), u), K.Mem(Hp.Chs.nodes(rest, Lg.St.cells(st)), u)),
          dec.mem_app(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), Hp.Chs.nodes(rest, Lg.St.cells(st)), u)), hm)
      Equal.trans(Bool, K.Mem(List.append(&2, U32, Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st)), u),
        Bool.or(K.Mem(Hp.Chs.cells.go(as, st, c), u), K.Mem(Hp.Chs.cells(rest, st), u)), True{},
        dec.mem_app(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), u),
        dec.or_elim(K.Mem(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), u), K.Mem(Hp.Chs.nodes(rest, Lg.St.cells(st)), u),
          {Bool.or(K.Mem(Hp.Chs.cells.go(as, st, c), u), K.Mem(Hp.Chs.cells(rest, st), u)) == True{} : Bool}, hm2,
          hl => K.bool.or_l(K.Mem(Hp.Chs.cells.go(as, st, c), u), K.Mem(Hp.Chs.cells(rest, st), u), dec.chs_nodes_go_sub_cells(as, st, c, u, hl)),
          hr => K.bool.or_r(K.Mem(Hp.Chs.cells.go(as, st, c), u), K.Mem(Hp.Chs.cells(rest, st), u), dec.chs_nodes_sub_cells(rest, st, u, hr))))

def dec.held_not_mem_parts(+st: Cr.Cir.State, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +o: U32,
  +hnm: {K.Mem(Hp.V.held(st, rs, fs, chs), o) == False{} : Bool}, -G: Type,
  k: @+hnr:{K.Mem(Hp.Rts.cells(rs, st), o) == False{} : Bool} ->
     @+hnf:{K.Mem(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), o) == False{} : Bool} ->
     @+hnc:{K.Mem(Hp.Chs.cells(chs, st), o) == False{} : Bool} ->
     @+hnfn:{K.Mem(Hp.Frs.nodes(fs, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), o) == False{} : Bool} ->
     @+hncn:{K.Mem(Hp.Chs.nodes(chs, Lg.St.cells(st)), o) == False{} : Bool} -> G) -> G:
  +sp = Lg.St.reg(st, Mc.R.sp())
  +rc = Hp.Rts.cells(rs, st)
  +fc = Hp.Frs.cells(fs, st, sp)
  +cc = Hp.Chs.cells(chs, st)
  +h1 = Equal.trans(Bool, Bool.or(K.Mem(rc, o), K.Mem(List.append(&2, U32, fc, cc), o)), K.Mem(Hp.V.held(st, rs, fs, chs), o), False{},
    Equal.sym(Bool, K.Mem(Hp.V.held(st, rs, fs, chs), o), Bool.or(K.Mem(rc, o), K.Mem(List.append(&2, U32, fc, cc), o)),
      dec.mem_app(rc, List.append(&2, U32, fc, cc), o)), hnm)
  +hnr = dec.or_fl(K.Mem(rc, o), K.Mem(List.append(&2, U32, fc, cc), o), h1)
  +h2 = Equal.trans(Bool, Bool.or(K.Mem(fc, o), K.Mem(cc, o)), K.Mem(List.append(&2, U32, fc, cc), o), False{},
    Equal.sym(Bool, K.Mem(List.append(&2, U32, fc, cc), o), Bool.or(K.Mem(fc, o), K.Mem(cc, o)), dec.mem_app(fc, cc, o)),
    dec.or_fr(K.Mem(rc, o), K.Mem(List.append(&2, U32, fc, cc), o), h1))
  +hnf = dec.or_fl(K.Mem(fc, o), K.Mem(cc, o), h2)
  +hnc = dec.or_fr(K.Mem(fc, o), K.Mem(cc, o), h2)
  +hnfn = K.bool.case(K.Mem(Hp.Frs.nodes(fs, Lg.St.cells(st), sp), o), {K.Mem(Hp.Frs.nodes(fs, Lg.St.cells(st), sp), o) == False{} : Bool},
    hm => K.bool.tf({K.Mem(Hp.Frs.nodes(fs, Lg.St.cells(st), sp), o) == False{} : Bool},
      Equal.trans(Bool, True{}, K.Mem(fc, o), False{}, Equal.sym(Bool, K.Mem(fc, o), True{}, dec.frs_nodes_sub_cells(fs, st, sp, o, hm)), hnf)),
    hn => hn)
  +hncn = K.bool.case(K.Mem(Hp.Chs.nodes(chs, Lg.St.cells(st)), o), {K.Mem(Hp.Chs.nodes(chs, Lg.St.cells(st)), o) == False{} : Bool},
    hm => K.bool.tf({K.Mem(Hp.Chs.nodes(chs, Lg.St.cells(st)), o) == False{} : Bool},
      Equal.trans(Bool, True{}, K.Mem(cc, o), False{}, Equal.sym(Bool, K.Mem(cc, o), True{}, dec.chs_nodes_sub_cells(chs, st, o, hm)), hnc)),
    hn => hn)
  k(hnr, hnf, hnc, hnfn, hncn)

# Loop and Part Invariants
# ------------------------

type dec.LoopInv<-x: Hp.Cx, -st0: Cr.Cir.State, -L0: List<&2, U32>, -D_ext: List<&2, U32>,
  -c: U32, -rs: List<&2, Hp.Rt>, -fs: List<&2, A.AF>, -chs: List<&2, Hp.Ch>,
  -st: Cr.Cir.State, -L: List<&2, U32>, -D: List<&2, U32>> is Data:
  dec.LoopInv{
    hrm: {Hp.Room(x, st, List.append(&2, U32, List.append(&2, U32, L, D), D_ext)) == True{} : Bool},
    hfl: {dec.FlList(D, Lg.St.cells(st), Lg.St.reg(st, Mc.R.fl())) == True{} : Bool},
    hact: {dec.AllCounted(D, Lg.St.cells(st)) == True{} : Bool},
    hd_cells: {R.Live.sub(D, Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c)) == True{} : Bool},
    hnoref: {dec.NoRefRem(D, List.append(&2, U32, L, D), [], Lg.St.cells(st), rs) == True{} : Bool},
    hcnt: {dec.CntRem(L, List.append(&2, U32, L, D), [], Lg.St.cells(st), rs) == True{} : Bool},
    hap: {dec.all_pos(L, Lg.St.cells(st)) == True{} : Bool},
    hclo: {Hp.Clo.go(List.append(&2, U32, L, D), x, st, L) == True{} : Bool},
    hrts: {Hp.Rts(rs, x, st) == True{} : Bool},
    hfrs: {Hp.Frs(fs, x, st) == True{} : Bool},
    hchs: {Hp.Chs(chs, x, st) == True{} : Bool},
    hai: {Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L) == True{} : Bool},
    hnbf: {dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), Lg.St.cells(st)) == True{} : Bool},
    hnbc: {dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st)), Lg.St.cells(st)) == True{} : Bool},
    eheld: {Hp.V.held(st, rs, fs, chs) == Hp.V.held(st0, rs, fs, chs) : List<&2, U32>},
    hsub: {R.Live.sub(List.append(&2, U32, L, D), L0) == True{} : Bool},
    hlen: {Nat.is_le(List.length(&2, U32, List.append(&2, U32, L, D)), List.length(&2, U32, L0)) == True{} : Bool},
    hagr: {Hp.Agree(List.append(&2, U32, L, D), Lg.St.cells(st0), Lg.St.cells(st)) == True{} : Bool},
    him: {dec.ImAgree(Hp.Cx.im(x), Lg.St.cells(st0), Lg.St.cells(st)) == True{} : Bool},
    himga: {I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)) == True{} : Bool},
    hsame: {R.Same(st0, st, Mc.M.dec.scr()) == True{} : Bool},
    enx: {Lg.St.next(st) == Lg.St.next(st0) : U32},
    hstat: {Nat.is_le(R.Stat(st), R.Stat(st0)) == True{} : Bool},
    hvstat: {Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n) == True{} : Bool}}

type dec.PartInv<-x: Hp.Cx, -st0: Cr.Cir.State, -L0: List<&2, U32>, -D_ext: List<&2, U32>,
  -c: U32, -rs: List<&2, Hp.Rt>, -fs: List<&2, A.AF>, -chs: List<&2, Hp.Ch>,
  -aq: U32, -mk: U32, -rem: List<&2, U32>, -n: Nat,
  -st: Cr.Cir.State, -L: List<&2, U32>, -D: List<&2, U32>> is Data:
  dec.PartInv{
    hrm: {Hp.Room(x, st, Con{aq, List.append(&2, U32, List.append(&2, U32, L, D), D_ext)}) == True{} : Bool},
    hraq: {Lg.Reg(st, Mc.R.aq()) == Some{aq} : Maybe<&2, U32>},
    hram: {Lg.Reg(st, Mc.R.am()) == Some{mk} : Maybe<&2, U32>},
    hfl: {dec.FlList(D, Lg.St.cells(st), Lg.St.reg(st, Mc.R.fl())) == True{} : Bool},
    hact: {dec.AllCounted(D, Lg.St.cells(st)) == True{} : Bool},
    hd_cells: {R.Live.sub(D, Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c)) == True{} : Bool},
    hnoref: {dec.NoRefRem(D, List.append(&2, U32, L, D), rem, Lg.St.cells(st), rs) == True{} : Bool},
    hcnt: {dec.CntRem(L, List.append(&2, U32, L, D), rem, Lg.St.cells(st), rs) == True{} : Bool},
    hap: {dec.all_pos(L, Lg.St.cells(st)) == True{} : Bool},
    hclo: {Hp.Clo.go(List.append(&2, U32, L, D), x, st, L) == True{} : Bool},
    hrem_in: {Hp.V.all.in(rem, x, st, L) == True{} : Bool},
    hrts: {Hp.Rts(rs, x, st) == True{} : Bool},
    hfrs: {Hp.Frs(fs, x, st) == True{} : Bool},
    hchs: {Hp.Chs(chs, x, st) == True{} : Bool},
    hai: {Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L) == True{} : Bool},
    hnbf: {dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), Lg.St.cells(st)) == True{} : Bool},
    hnbc: {dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st)), Lg.St.cells(st)) == True{} : Bool},
    eheld: {Hp.V.held(st, rs, fs, chs) == Hp.V.held(st0, rs, fs, chs) : List<&2, U32>},
    hsub: {R.Live.sub(Con{aq, List.append(&2, U32, L, D)}, L0) == True{} : Bool},
    hlen: {Nat.is_le(1n+List.length(&2, U32, List.append(&2, U32, L, D)), List.length(&2, U32, L0)) == True{} : Bool},
    hagr: {Hp.Agree(Con{aq, List.append(&2, U32, L, D)}, Lg.St.cells(st0), Lg.St.cells(st)) == True{} : Bool},
    him: {dec.ImAgree(Hp.Cx.im(x), Lg.St.cells(st0), Lg.St.cells(st)) == True{} : Bool},
    himga: {I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)) == True{} : Bool},
    hsame: {R.Same(st0, st, Mc.M.dec.scr()) == True{} : Bool},
    enx: {Lg.St.next(st) == Lg.St.next(st0) : U32},
    hstat: {Nat.is_le(R.Stat(st), R.Stat(st0)) == True{} : Bool},
    hvstat: {Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n) == True{} : Bool},
    haq_cells: {K.Mem(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c), aq) == True{} : Bool},
    haq_ct: {Hp.V.counted(Lg.St.cells(st), aq) == True{} : Bool},
    emk: {Hp.V.mask(Lg.St.cells(st0), aq) == mk : U32},
    emeas: {List.length(&2, U32, List.append(&2, U32, L, D)) == n : Nat}}

# ==============================================================================
# Section 3C: CntRem, NoRefRem, Clo, Live.sub, and RFC frame helpers
# ==============================================================================

def dec.cnt_rem_mem(cs: List<&2, U32>, +LD: List<&2, U32>, +rem: List<&2, U32>, +m: Cr.Cir.Cells, +rs: List<&2, Hp.Rt>, +u: U32,
  +hcnt: {dec.CntRem(cs, LD, rem, m, rs) == True{} : Bool},
  +hm: {K.Mem(cs, u) == True{} : Bool},
  +hct: {Hp.V.counted(m, u) == True{} : Bool}) ->
  {U32.to_nat(Hp.Fd(1n, m, u)) == Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)) : Nat}:
  match cs:
    case Nil{}:
      K.bool.ff({U32.to_nat(Hp.Fd(1n, m, u)) == Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)) : Nat}, hm)
    case Con{+c, +rest}:
      +hc = K.bool.and_l(Bool.not(Hp.V.counted(m, c)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Nat.add(Hp.V.refs(LD, m, c), Hp.V.occ(rem, c)), Hp.Rt.count(rs, c))),
        dec.CntRem(rest, LD, rem, m, rs), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, c)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Nat.add(Hp.V.refs(LD, m, c), Hp.V.occ(rem, c)), Hp.Rt.count(rs, c))),
        dec.CntRem(rest, LD, rem, m, rs), hcnt)
      K.bool.case(U32.is_eq(c, u),
        {U32.to_nat(Hp.Fd(1n, m, u)) == Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)) : Nat},
        heq => (
          +eu = dec.u32_eq_ok(c, u, heq)
          +hct_c = Equal.trans(Bool, Hp.V.counted(m, c), Hp.V.counted(m, u), True{},
            Equal.cong(U32, Bool, z => Hp.V.counted(m, z), c, u, eu), hct)
          +heq_n = dec.or_fr_t(Bool.not(Hp.V.counted(m, c)),
            Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Nat.add(Hp.V.refs(LD, m, c), Hp.V.occ(rem, c)), Hp.Rt.count(rs, c))),
            Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.counted(m, c), True{}, hct_c), hc)
          %eu : {U32.to_nat(Hp.Fd(1n, m, _)) == Nat.add(Nat.add(Hp.V.refs(LD, m, _), Hp.V.occ(rem, _)), Hp.Rt.count(rs, _)) : Nat}
          K.nat.is_eq_ok(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Nat.add(Hp.V.refs(LD, m, c), Hp.V.occ(rem, c)), Hp.Rt.count(rs, c)), heq_n)),
        hne => dec.cnt_rem_mem(rest, LD, rem, m, rs, u, hr, dec.or_fr_t(U32.is_eq(c, u), K.Mem(rest, u), hne, hm), hct))

def dec.cnt_rem_to_cnt_go(cs: List<&2, U32>, +LD: List<&2, U32>, +m: Cr.Cir.Cells, +rs: List<&2, Hp.Rt>,
  +hcnt: {dec.CntRem(cs, LD, [], m, rs) == True{} : Bool}) -> {Hp.Cnt.go(cs, m, LD, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +h1 = K.bool.and_l(Bool.not(Hp.V.counted(m, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), 0n), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, LD, [], m, rs), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), 0n), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, LD, [], m, rs), hcnt)
      +h1b = Equal.trans(Bool,
        Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Hp.V.refs(LD, m, u), Hp.Rt.count(rs, u))),
        Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), 0n), Hp.Rt.count(rs, u))), True{},
        Equal.cong(Nat, Bool, z => Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(z, Hp.Rt.count(rs, u))),
          Hp.V.refs(LD, m, u), Nat.add(Hp.V.refs(LD, m, u), 0n), Equal.sym(Nat, Nat.add(Hp.V.refs(LD, m, u), 0n), Hp.V.refs(LD, m, u), dec.nat_add_zero_r(Hp.V.refs(LD, m, u)))), h1)
      K.bool.and_i(Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Hp.V.refs(LD, m, u), Hp.Rt.count(rs, u))),
        Hp.Cnt.go(rest, m, LD, rs), h1b, dec.cnt_rem_to_cnt_go(rest, LD, m, rs, hr))

def dec.cnt_go_to_cnt_rem(cs: List<&2, U32>, +LD: List<&2, U32>, +m: Cr.Cir.Cells, +rs: List<&2, Hp.Rt>,
  +hcnt: {Hp.Cnt.go(cs, m, LD, rs) == True{} : Bool}) -> {dec.CntRem(cs, LD, [], m, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +h1 = K.bool.and_l(Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Hp.V.refs(LD, m, u), Hp.Rt.count(rs, u))),
        Hp.Cnt.go(rest, m, LD, rs), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Hp.V.refs(LD, m, u), Hp.Rt.count(rs, u))),
        Hp.Cnt.go(rest, m, LD, rs), hcnt)
      +h1b = Equal.trans(Bool,
        Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), 0n), Hp.Rt.count(rs, u))),
        Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Hp.V.refs(LD, m, u), Hp.Rt.count(rs, u))), True{},
        Equal.cong(Nat, Bool, z => Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(z, Hp.Rt.count(rs, u))),
          Nat.add(Hp.V.refs(LD, m, u), 0n), Hp.V.refs(LD, m, u), dec.nat_add_zero_r(Hp.V.refs(LD, m, u))), h1)
      K.bool.and_i(Bool.not(Hp.V.counted(m, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), 0n), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, LD, [], m, rs), h1b, dec.cnt_go_to_cnt_rem(rest, LD, m, rs, hr))

def dec.refs_pull_mid(+L: List<&2, U32>, +a: U32, +D: List<&2, U32>, +m: Cr.Cir.Cells, +u: U32) ->
  {Hp.V.refs(List.append(&2, U32, L, Con{a, D}), m, u) == Nat.add(Hp.V.refs(List.append(&2, U32, L, D), m, u), Hp.V.occ(Hp.Ptrs(m, a), u)) : Nat}:
  +rl = Hp.V.refs(L, m, u)
  +oa = Hp.V.occ(Hp.Ptrs(m, a), u)
  +rd = Hp.V.refs(D, m, u)
  Equal.trans(Nat, Hp.V.refs(List.append(&2, U32, L, Con{a, D}), m, u), Nat.add(rl, Nat.add(oa, rd)),
    Nat.add(Hp.V.refs(List.append(&2, U32, L, D), m, u), oa),
    dec.refs_app(L, Con{a, D}, m, u),
    Equal.trans(Nat, Nat.add(rl, Nat.add(oa, rd)), Nat.add(rl, Nat.add(rd, oa)),
      Nat.add(Hp.V.refs(List.append(&2, U32, L, D), m, u), oa),
      Equal.cong(Nat, Nat, z => Nat.add(rl, z), Nat.add(oa, rd), Nat.add(rd, oa), dec.nat_add_comm(oa, rd)),
      Equal.trans(Nat, Nat.add(rl, Nat.add(rd, oa)), Nat.add(Nat.add(rl, rd), oa),
        Nat.add(Hp.V.refs(List.append(&2, U32, L, D), m, u), oa),
        Equal.sym(Nat, Nat.add(Nat.add(rl, rd), oa), Nat.add(rl, Nat.add(rd, oa)), dec.nat_add_assoc(rl, rd, oa)),
        Equal.cong(Nat, Nat, z => Nat.add(z, oa), Nat.add(rl, rd), Hp.V.refs(List.append(&2, U32, L, D), m, u),
          Equal.sym(Nat, Hp.V.refs(List.append(&2, U32, L, D), m, u), Nat.add(rl, rd), dec.refs_app(L, D, m, u))))))

def dec.refs_move_ld(+L: List<&2, U32>, +D: List<&2, U32>, +m: Cr.Cir.Cells, +dk: U32, +u: U32,
  +hm: {K.Mem(L, dk) == True{} : Bool}) ->
  {Hp.V.refs(List.append(&2, U32, dec.rm(L, dk), Con{dk, D}), m, u) == Hp.V.refs(List.append(&2, U32, L, D), m, u) : Nat}:
  +oa = Hp.V.occ(Hp.Ptrs(m, dk), u)
  +rr = Hp.V.refs(dec.rm(L, dk), m, u)
  +rd = Hp.V.refs(D, m, u)
  Equal.trans(Nat, Hp.V.refs(List.append(&2, U32, dec.rm(L, dk), Con{dk, D}), m, u), Nat.add(rr, Nat.add(oa, rd)),
    Hp.V.refs(List.append(&2, U32, L, D), m, u),
    dec.refs_app(dec.rm(L, dk), Con{dk, D}, m, u),
    Equal.trans(Nat, Nat.add(rr, Nat.add(oa, rd)), Nat.add(Nat.add(oa, rr), rd),
      Hp.V.refs(List.append(&2, U32, L, D), m, u),
      Equal.trans(Nat, Nat.add(rr, Nat.add(oa, rd)), Nat.add(Nat.add(rr, oa), rd), Nat.add(Nat.add(oa, rr), rd),
        Equal.sym(Nat, Nat.add(Nat.add(rr, oa), rd), Nat.add(rr, Nat.add(oa, rd)), dec.nat_add_assoc(rr, oa, rd)),
        Equal.cong(Nat, Nat, z => Nat.add(z, rd), Nat.add(rr, oa), Nat.add(oa, rr), dec.nat_add_comm(rr, oa))),
      Equal.trans(Nat, Nat.add(Nat.add(oa, rr), rd), Nat.add(Hp.V.refs(L, m, u), rd),
        Hp.V.refs(List.append(&2, U32, L, D), m, u),
        Equal.cong(Nat, Nat, z => Nat.add(z, rd), Nat.add(oa, rr), Hp.V.refs(L, m, u),
          Equal.sym(Nat, Hp.V.refs(L, m, u), Nat.add(oa, rr), dec.rm_refs(L, m, dk, u, hm))),
        Equal.sym(Nat, Hp.V.refs(List.append(&2, U32, L, D), m, u), Nat.add(Hp.V.refs(L, m, u), rd), dec.refs_app(L, D, m, u)))))

def dec.cnt_rem_pull(cs: List<&2, U32>, +L: List<&2, U32>, +a: U32, +D: List<&2, U32>, +m: Cr.Cir.Cells, +rs: List<&2, Hp.Rt>,
  +hcnt: {dec.CntRem(cs, List.append(&2, U32, L, Con{a, D}), [], m, rs) == True{} : Bool}) ->
  {dec.CntRem(cs, List.append(&2, U32, L, D), Hp.Ptrs(m, a), m, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +ld1 = List.append(&2, U32, L, Con{a, D})
      +ld2 = List.append(&2, U32, L, D)
      +h1 = K.bool.and_l(Bool.not(Hp.V.counted(m, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(ld1, m, u), 0n), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, ld1, [], m, rs), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(ld1, m, u), 0n), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, ld1, [], m, rs), hcnt)
      +eq = Equal.trans(Nat, Nat.add(Hp.V.refs(ld2, m, u), Hp.V.occ(Hp.Ptrs(m, a), u)), Hp.V.refs(ld1, m, u), Nat.add(Hp.V.refs(ld1, m, u), 0n),
        Equal.sym(Nat, Hp.V.refs(ld1, m, u), Nat.add(Hp.V.refs(ld2, m, u), Hp.V.occ(Hp.Ptrs(m, a), u)), dec.refs_pull_mid(L, a, D, m, u)),
        Equal.sym(Nat, Nat.add(Hp.V.refs(ld1, m, u), 0n), Hp.V.refs(ld1, m, u), dec.nat_add_zero_r(Hp.V.refs(ld1, m, u))))
      +h1b = Equal.trans(Bool,
        Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(ld2, m, u), Hp.V.occ(Hp.Ptrs(m, a), u)), Hp.Rt.count(rs, u))),
        Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(ld1, m, u), 0n), Hp.Rt.count(rs, u))), True{},
        Equal.cong(Nat, Bool, z => Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(z, Hp.Rt.count(rs, u))),
          Nat.add(Hp.V.refs(ld2, m, u), Hp.V.occ(Hp.Ptrs(m, a), u)), Nat.add(Hp.V.refs(ld1, m, u), 0n), eq), h1)
      K.bool.and_i(Bool.not(Hp.V.counted(m, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(ld2, m, u), Hp.V.occ(Hp.Ptrs(m, a), u)), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, ld2, Hp.Ptrs(m, a), m, rs), h1b, dec.cnt_rem_pull(rest, L, a, D, m, rs, hr))

def dec.noref_rem_pull(cs: List<&2, U32>, +L: List<&2, U32>, +a: U32, +D: List<&2, U32>, +m: Cr.Cir.Cells, +rs: List<&2, Hp.Rt>,
  +hnr: {dec.NoRefRem(cs, List.append(&2, U32, L, Con{a, D}), [], m, rs) == True{} : Bool}) ->
  {dec.NoRefRem(cs, List.append(&2, U32, L, D), Hp.Ptrs(m, a), m, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +ld1 = List.append(&2, U32, L, Con{a, D})
      +ld2 = List.append(&2, U32, L, D)
      +h1 = K.bool.and_l(Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(ld1, m, u), 0n), Hp.Rt.count(rs, u)), 0n),
        dec.NoRefRem(rest, ld1, [], m, rs), hnr)
      +hr = K.bool.and_r(Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(ld1, m, u), 0n), Hp.Rt.count(rs, u)), 0n),
        dec.NoRefRem(rest, ld1, [], m, rs), hnr)
      +eq = Equal.trans(Nat, Nat.add(Hp.V.refs(ld2, m, u), Hp.V.occ(Hp.Ptrs(m, a), u)), Hp.V.refs(ld1, m, u), Nat.add(Hp.V.refs(ld1, m, u), 0n),
        Equal.sym(Nat, Hp.V.refs(ld1, m, u), Nat.add(Hp.V.refs(ld2, m, u), Hp.V.occ(Hp.Ptrs(m, a), u)), dec.refs_pull_mid(L, a, D, m, u)),
        Equal.sym(Nat, Nat.add(Hp.V.refs(ld1, m, u), 0n), Hp.V.refs(ld1, m, u), dec.nat_add_zero_r(Hp.V.refs(ld1, m, u))))
      +h1b = Equal.trans(Bool,
        Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(ld2, m, u), Hp.V.occ(Hp.Ptrs(m, a), u)), Hp.Rt.count(rs, u)), 0n),
        Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(ld1, m, u), 0n), Hp.Rt.count(rs, u)), 0n), True{},
        Equal.cong(Nat, Bool, z => Nat.is_eq(Nat.add(z, Hp.Rt.count(rs, u)), 0n),
          Nat.add(Hp.V.refs(ld2, m, u), Hp.V.occ(Hp.Ptrs(m, a), u)), Nat.add(Hp.V.refs(ld1, m, u), 0n), eq), h1)
      K.bool.and_i(Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(ld2, m, u), Hp.V.occ(Hp.Ptrs(m, a), u)), Hp.Rt.count(rs, u)), 0n),
        dec.NoRefRem(rest, ld2, Hp.Ptrs(m, a), m, rs), h1b, dec.noref_rem_pull(rest, L, a, D, m, rs, hr))

def dec.noref_rem_tail(cs: List<&2, U32>, +LD: List<&2, U32>, +dk: U32, +rem: List<&2, U32>, +m: Cr.Cir.Cells, +rs: List<&2, Hp.Rt>,
  +hnr: {dec.NoRefRem(cs, LD, Con{dk, rem}, m, rs) == True{} : Bool}) ->
  {dec.NoRefRem(cs, LD, rem, m, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +h1 = K.bool.and_l(Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(LD, m, a), Hp.V.occ(Con{dk, rem}, a)), Hp.Rt.count(rs, a)), 0n),
        dec.NoRefRem(rest, LD, Con{dk, rem}, m, rs), hnr)
      +hr = K.bool.and_r(Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(LD, m, a), Hp.V.occ(Con{dk, rem}, a)), Hp.Rt.count(rs, a)), 0n),
        dec.NoRefRem(rest, LD, Con{dk, rem}, m, rs), hnr)
      +ez = K.nat.is_eq_ok(Nat.add(Nat.add(Hp.V.refs(LD, m, a), Hp.V.occ(Con{dk, rem}, a)), Hp.Rt.count(rs, a)), 0n, h1)
      +ez1 = dec.nat_zero_add_l(Nat.add(Hp.V.refs(LD, m, a), Hp.V.occ(Con{dk, rem}, a)), Hp.Rt.count(rs, a), ez)
      +ez_rt = dec.nat_zero_add_r(Nat.add(Hp.V.refs(LD, m, a), Hp.V.occ(Con{dk, rem}, a)), Hp.Rt.count(rs, a), ez)
      +ez_rf = dec.nat_zero_add_l(Hp.V.refs(LD, m, a), Hp.V.occ(Con{dk, rem}, a), ez1)
      +ez_oc = dec.nat_zero_add_r(Hp.V.refs(LD, m, a), Hp.V.occ(Con{dk, rem}, a), ez1)
      +ez_oc2 = dec.nat_zero_add_r(Bool.pick(Nat, U32.is_eq(dk, a), 1n, 0n), Hp.V.occ(rem, a), ez_oc)
      +h1b = {(
        %Equal.sym(Nat, Hp.V.refs(LD, m, a), 0n, ez_rf) : {Nat.is_eq(Nat.add(Nat.add(_, Hp.V.occ(rem, a)), Hp.Rt.count(rs, a)), 0n) == True{} : Bool}
        %Equal.sym(Nat, Hp.V.occ(rem, a), 0n, ez_oc2) : {Nat.is_eq(Nat.add(Nat.add(0n, _), Hp.Rt.count(rs, a)), 0n) == True{} : Bool}
        %Equal.sym(Nat, Hp.Rt.count(rs, a), 0n, ez_rt) : {Nat.is_eq(Nat.add(0n, _), 0n) == True{} : Bool}
        {==}
      ) : {Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(LD, m, a), Hp.V.occ(rem, a)), Hp.Rt.count(rs, a)), 0n) == True{} : Bool}}
      K.bool.and_i(Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(LD, m, a), Hp.V.occ(rem, a)), Hp.Rt.count(rs, a)), 0n),
        dec.NoRefRem(rest, LD, rem, m, rs), h1b, dec.noref_rem_tail(rest, LD, dk, rem, m, rs, hr))

def dec.noref_rem_agree(cs: List<&2, U32>, +LD: List<&2, U32>, +rem: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +rs: List<&2, Hp.Rt>,
  +ha: {Hp.Agree(LD, m1, m2) == True{} : Bool},
  +hnr: {dec.NoRefRem(cs, LD, rem, m1, rs) == True{} : Bool}) ->
  {dec.NoRefRem(cs, LD, rem, m2, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +h1 = K.bool.and_l(Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(LD, m1, a), Hp.V.occ(rem, a)), Hp.Rt.count(rs, a)), 0n),
        dec.NoRefRem(rest, LD, rem, m1, rs), hnr)
      +hr = K.bool.and_r(Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(LD, m1, a), Hp.V.occ(rem, a)), Hp.Rt.count(rs, a)), 0n),
        dec.NoRefRem(rest, LD, rem, m1, rs), hnr)
      +erf = dec.refs_agree(LD, m1, m2, a, ha)
      +h1b = Equal.trans(Bool,
        Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(LD, m2, a), Hp.V.occ(rem, a)), Hp.Rt.count(rs, a)), 0n),
        Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(LD, m1, a), Hp.V.occ(rem, a)), Hp.Rt.count(rs, a)), 0n), True{},
        Equal.cong(Nat, Bool, z => Nat.is_eq(Nat.add(Nat.add(z, Hp.V.occ(rem, a)), Hp.Rt.count(rs, a)), 0n),
          Hp.V.refs(LD, m2, a), Hp.V.refs(LD, m1, a), erf), h1)
      K.bool.and_i(Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(LD, m2, a), Hp.V.occ(rem, a)), Hp.Rt.count(rs, a)), 0n),
        dec.NoRefRem(rest, LD, rem, m2, rs), h1b, dec.noref_rem_agree(rest, LD, rem, m1, m2, rs, ha, hr))

def dec.noref_rem_move(cs: List<&2, U32>, +L: List<&2, U32>, +D: List<&2, U32>, +dk: U32, +rem: List<&2, U32>, +m: Cr.Cir.Cells, +rs: List<&2, Hp.Rt>,
  +hm: {K.Mem(L, dk) == True{} : Bool},
  +hnr: {dec.NoRefRem(cs, List.append(&2, U32, L, D), rem, m, rs) == True{} : Bool}) ->
  {dec.NoRefRem(cs, List.append(&2, U32, dec.rm(L, dk), Con{dk, D}), rem, m, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +ld1 = List.append(&2, U32, L, D)
      +ld2 = List.append(&2, U32, dec.rm(L, dk), Con{dk, D})
      +h1 = K.bool.and_l(Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(ld1, m, a), Hp.V.occ(rem, a)), Hp.Rt.count(rs, a)), 0n),
        dec.NoRefRem(rest, ld1, rem, m, rs), hnr)
      +hr = K.bool.and_r(Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(ld1, m, a), Hp.V.occ(rem, a)), Hp.Rt.count(rs, a)), 0n),
        dec.NoRefRem(rest, ld1, rem, m, rs), hnr)
      +erf = dec.refs_move_ld(L, D, m, dk, a, hm)
      +h1b = Equal.trans(Bool,
        Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(ld2, m, a), Hp.V.occ(rem, a)), Hp.Rt.count(rs, a)), 0n),
        Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(ld1, m, a), Hp.V.occ(rem, a)), Hp.Rt.count(rs, a)), 0n), True{},
        Equal.cong(Nat, Bool, z => Nat.is_eq(Nat.add(Nat.add(z, Hp.V.occ(rem, a)), Hp.Rt.count(rs, a)), 0n),
          Hp.V.refs(ld2, m, a), Hp.V.refs(ld1, m, a), erf), h1)
      K.bool.and_i(Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(ld2, m, a), Hp.V.occ(rem, a)), Hp.Rt.count(rs, a)), 0n),
        dec.NoRefRem(rest, ld2, rem, m, rs), h1b, dec.noref_rem_move(rest, L, D, dk, rem, m, rs, hm, hr))

def dec.cnt_rem_static_tail(cs: List<&2, U32>, +LD: List<&2, U32>, +dk: U32, +rem: List<&2, U32>, +m: Cr.Cir.Cells, +rs: List<&2, Hp.Rt>,
  +hst: {Hp.Fl(m, dk, Mc.F.static()) == True{} : Bool},
  +hcnt: {dec.CntRem(cs, LD, Con{dk, rem}, m, rs) == True{} : Bool}) ->
  {dec.CntRem(cs, LD, rem, m, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +h1 = K.bool.and_l(Bool.not(Hp.V.counted(m, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(Con{dk, rem}, u)), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, LD, Con{dk, rem}, m, rs), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(Con{dk, rem}, u)), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, LD, Con{dk, rem}, m, rs), hcnt)
      +h1b = K.bool.case(Hp.V.counted(m, u),
        {Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))) == True{} : Bool},
        hct => (
          +hns_u = K.bool.not_t(Hp.Fl(m, u, Mc.F.static()),
            dec.and3_2(U32.is_lt(Hp.Tg(m, u), 19), Bool.not(Hp.Fl(m, u, Mc.F.static())), Bool.not(Hp.Fl(m, u, Mc.F.build())), hct))
          +hne = K.bool.case(U32.is_eq(dk, u), {U32.is_eq(dk, u) == False{} : Bool},
            heq => K.bool.tf({U32.is_eq(dk, u) == False{} : Bool},
              Equal.trans(Bool, True{}, Hp.Fl(m, u, Mc.F.static()), False{},
                Equal.trans(Bool, True{}, Hp.Fl(m, dk, Mc.F.static()), Hp.Fl(m, u, Mc.F.static()),
                  Equal.sym(Bool, Hp.Fl(m, dk, Mc.F.static()), True{}, hst),
                  Equal.cong(U32, Bool, z => Hp.Fl(m, z, Mc.F.static()), dk, u, dec.u32_eq_ok(dk, u, heq))), hns_u)),
            hf => hf)
          +heq_n = dec.or_fr_t(Bool.not(Hp.V.counted(m, u)),
            Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(Con{dk, rem}, u)), Hp.Rt.count(rs, u))),
            Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.counted(m, u), True{}, hct), h1)
          +eoc = Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.V.occ(rem, u)), U32.is_eq(dk, u), False{}, hne)
          K.bool.or_r(Bool.not(Hp.V.counted(m, u)),
            Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
            Equal.trans(Bool,
              Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
              Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(Con{dk, rem}, u)), Hp.Rt.count(rs, u))), True{},
              Equal.cong(Nat, Bool, z => Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), z), Hp.Rt.count(rs, u))),
                Hp.V.occ(rem, u), Hp.V.occ(Con{dk, rem}, u), Equal.sym(Nat, Hp.V.occ(Con{dk, rem}, u), Hp.V.occ(rem, u), eoc)), heq_n))),
        hnct => K.bool.or_l(Bool.not(Hp.V.counted(m, u)),
          Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
          Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.counted(m, u), False{}, hnct)))
      K.bool.and_i(Bool.not(Hp.V.counted(m, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, LD, rem, m, rs), h1b, dec.cnt_rem_static_tail(rest, LD, dk, rem, m, rs, hst, hr))

def dec.cnt_rem_store1_dec(cs: List<&2, U32>, +LD: List<&2, U32>, +dk: U32, +rem: List<&2, U32>, +m: Cr.Cir.Cells, +rc: U32, +rs: List<&2, Hp.Rt>,
  +erc: {U32.to_nat(rc) == Nat.add(Nat.add(Hp.V.refs(LD, m, dk), Hp.V.occ(rem, dk)), Hp.Rt.count(rs, dk)) : Nat},
  +hcnt: {dec.CntRem(cs, LD, Con{dk, rem}, m, rs) == True{} : Bool}) ->
  {dec.CntRem(cs, LD, rem, Cr.Cir.Cells.set(m, dk, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, dk), rc)), rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +m2 = Cr.Cir.Cells.set(m, dk, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, dk), rc))
      +h1 = K.bool.and_l(Bool.not(Hp.V.counted(m, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(Con{dk, rem}, u)), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, LD, Con{dk, rem}, m, rs), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(Con{dk, rem}, u)), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, LD, Con{dk, rem}, m, rs), hcnt)
      +e0 = dec.v_same_fd0(m, m2, u, K.bool.and_l(Hp.V.same(m, m2, u), True{}, Hp.agree.store1([u], m, dk, rc)))
      +erf = dec.refs_agree(LD, m, m2, u, Hp.agree.store1(LD, m, dk, rc))
      +h1b = K.bool.case(U32.is_eq(dk, u),
        {Bool.not(Hp.V.counted(m2, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, u)), Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))) == True{} : Bool},
        heq => (
          +eu = dec.u32_eq_ok(dk, u, heq)
          +efd1 = Equal.trans(U32, Hp.Fd(1n, m2, u), Hp.Fd(1n, m2, dk), rc,
            Equal.cong(U32, U32, z => Hp.Fd(1n, m2, z), u, dk, Equal.sym(U32, dk, u, eu)),
            dec.fd_store_same(m, dk, 1n, rc, 1n, {==}, {==}))
          +el = Equal.cong(U32, Nat, z => U32.to_nat(z), Hp.Fd(1n, m2, u), rc, efd1)
          +er = Equal.trans(Nat, Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)),
            Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)),
            Nat.add(Nat.add(Hp.V.refs(LD, m, dk), Hp.V.occ(rem, dk)), Hp.Rt.count(rs, dk)),
            Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)), Hp.V.refs(LD, m2, u), Hp.V.refs(LD, m, u), erf),
            Equal.cong(U32, Nat, z => Nat.add(Nat.add(Hp.V.refs(LD, m, z), Hp.V.occ(rem, z)), Hp.Rt.count(rs, z)), u, dk, Equal.sym(U32, dk, u, eu)))
          +efull = Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m2, u)), U32.to_nat(rc),
            Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)), el,
            Equal.trans(Nat, U32.to_nat(rc), Nat.add(Nat.add(Hp.V.refs(LD, m, dk), Hp.V.occ(rem, dk)), Hp.Rt.count(rs, dk)),
              Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)), erc,
              Equal.sym(Nat, Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)),
                Nat.add(Nat.add(Hp.V.refs(LD, m, dk), Hp.V.occ(rem, dk)), Hp.Rt.count(rs, dk)), er)))
          K.bool.or_r(Bool.not(Hp.V.counted(m2, u)),
            Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, u)), Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
            Equal.trans(Bool,
              Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, u)), Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
              Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)), Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))), True{},
              Equal.cong(Nat, Bool, z => Nat.is_eq(z, Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
                U32.to_nat(Hp.Fd(1n, m2, u)), Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)), efull),
              K.nat.is_eq_refl(Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)))))),
        hne => (
          +efd1 = dec.fd_store_ne(m, dk, 1n, rc, 1n, u, hne)
          +eoc = Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.V.occ(rem, u)), U32.is_eq(dk, u), False{}, hne)
          +ect = Equal.cong(U32, Bool, f0 => Bool.not(U32.is_lt(U32.and(f0, 63), 19) && Bool.not(U32.is_ne(U32.and(f0, Mc.F.static()), 0)) &&
            Bool.not(U32.is_ne(U32.and(f0, Mc.F.build()), 0))), Hp.Fd(0n, m2, u), Hp.Fd(0n, m, u), e0)
          {(
            %Equal.sym(Bool, Bool.not(Hp.V.counted(m2, u)), Bool.not(Hp.V.counted(m, u)), ect) :
              {Bool.or(_, Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, u)), Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)))) == True{} : Bool}
            %Equal.sym(U32, Hp.Fd(1n, m2, u), Hp.Fd(1n, m, u), efd1) :
              {Bool.or(Bool.not(Hp.V.counted(m, u)), Nat.is_eq(U32.to_nat(_), Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)))) == True{} : Bool}
            %Equal.sym(Nat, Hp.V.refs(LD, m2, u), Hp.V.refs(LD, m, u), erf) :
              {Bool.or(Bool.not(Hp.V.counted(m, u)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(_, Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)))) == True{} : Bool}
            %eoc :
              {Bool.or(Bool.not(Hp.V.counted(m, u)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), _), Hp.Rt.count(rs, u)))) == True{} : Bool}
            h1
          ) : {Bool.not(Hp.V.counted(m2, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, u)), Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))) == True{} : Bool}}))
      K.bool.and_i(Bool.not(Hp.V.counted(m2, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, u)), Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, LD, rem, m2, rs), h1b, dec.cnt_rem_store1_dec(rest, LD, dk, rem, m, rc, rs, erc, hr))

def dec.cnt_rem_rm_cs(cs: List<&2, U32>, +LD: List<&2, U32>, +rem: List<&2, U32>, +m: Cr.Cir.Cells, +rs: List<&2, Hp.Rt>, +o: U32,
  +hcnt: {dec.CntRem(cs, LD, rem, m, rs) == True{} : Bool}) ->
  {dec.CntRem(dec.rm(cs, o), LD, rem, m, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +h1 = K.bool.and_l(Bool.not(Hp.V.counted(m, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, LD, rem, m, rs), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, LD, rem, m, rs), hcnt)
      K.bool.case(U32.is_eq(u, o),
        {dec.CntRem(Bool.pick(List<&2, U32>, U32.is_eq(u, o), rest, Con{u, dec.rm(rest, o)}), LD, rem, m, rs) == True{} : Bool},
        heq => (
          %Equal.sym(Bool, U32.is_eq(u, o), True{}, heq) :
            {dec.CntRem(Bool.pick(List<&2, U32>, _, rest, Con{u, dec.rm(rest, o)}), LD, rem, m, rs) == True{} : Bool}
          hr),
        hne => (
          %Equal.sym(Bool, U32.is_eq(u, o), False{}, hne) :
            {dec.CntRem(Bool.pick(List<&2, U32>, _, rest, Con{u, dec.rm(rest, o)}), LD, rem, m, rs) == True{} : Bool}
          K.bool.and_i(Bool.not(Hp.V.counted(m, u)) ||
            Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(LD, m, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
            dec.CntRem(dec.rm(rest, o), LD, rem, m, rs), h1, dec.cnt_rem_rm_cs(rest, LD, rem, m, rs, o, hr))))

def dec.cnt_rem_move_ld(cs: List<&2, U32>, +L: List<&2, U32>, +D: List<&2, U32>, +dk: U32, +rem: List<&2, U32>, +m: Cr.Cir.Cells, +rs: List<&2, Hp.Rt>,
  +hm: {K.Mem(L, dk) == True{} : Bool},
  +hcnt: {dec.CntRem(cs, List.append(&2, U32, L, D), rem, m, rs) == True{} : Bool}) ->
  {dec.CntRem(cs, List.append(&2, U32, dec.rm(L, dk), Con{dk, D}), rem, m, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +ld1 = List.append(&2, U32, L, D)
      +ld2 = List.append(&2, U32, dec.rm(L, dk), Con{dk, D})
      +h1 = K.bool.and_l(Bool.not(Hp.V.counted(m, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(ld1, m, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, ld1, rem, m, rs), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(ld1, m, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, ld1, rem, m, rs), hcnt)
      +erf = dec.refs_move_ld(L, D, m, dk, u, hm)
      +h1b = Equal.trans(Bool,
        Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(ld2, m, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
        Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(ld1, m, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))), True{},
        Equal.cong(Nat, Bool, z => Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(z, Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
          Hp.V.refs(ld2, m, u), Hp.V.refs(ld1, m, u), erf), h1)
      K.bool.and_i(Bool.not(Hp.V.counted(m, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(ld2, m, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, ld2, rem, m, rs), h1b, dec.cnt_rem_move_ld(rest, L, D, dk, rem, m, rs, hm, hr))

def dec.cnt_rem_agree(cs: List<&2, U32>, +LD: List<&2, U32>, +rem: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +rs: List<&2, Hp.Rt>,
  +ha_cs: {Hp.Agree(cs, m1, m2) == True{} : Bool},
  +hf1_cs: {dec.fd1_agree(cs, m1, m2) == True{} : Bool},
  +ha_ld: {Hp.Agree(LD, m1, m2) == True{} : Bool},
  +hcnt: {dec.CntRem(cs, LD, rem, m1, rs) == True{} : Bool}) ->
  {dec.CntRem(cs, LD, rem, m2, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +h1 = K.bool.and_l(Bool.not(Hp.V.counted(m1, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m1, u)), Nat.add(Nat.add(Hp.V.refs(LD, m1, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, LD, rem, m1, rs), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m1, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m1, u)), Nat.add(Nat.add(Hp.V.refs(LD, m1, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, LD, rem, m1, rs), hcnt)
      +e0 = dec.v_same_fd0(m1, m2, u, K.bool.and_l(Hp.V.same(m1, m2, u), Hp.Agree(rest, m1, m2), ha_cs))
      +ha_r = K.bool.and_r(Hp.V.same(m1, m2, u), Hp.Agree(rest, m1, m2), ha_cs)
      +e1 = dec.u32_eq_ok(Hp.Fd(1n, m2, u), Hp.Fd(1n, m1, u), K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, u), Hp.Fd(1n, m1, u)), dec.fd1_agree(rest, m1, m2), hf1_cs))
      +hf1_r = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, u), Hp.Fd(1n, m1, u)), dec.fd1_agree(rest, m1, m2), hf1_cs)
      +erf = dec.refs_agree(LD, m1, m2, u, ha_ld)
      +ect = Equal.cong(U32, Bool, f0 => Bool.not(U32.is_lt(U32.and(f0, 63), 19) && Bool.not(U32.is_ne(U32.and(f0, Mc.F.static()), 0)) &&
        Bool.not(U32.is_ne(U32.and(f0, Mc.F.build()), 0))), Hp.Fd(0n, m2, u), Hp.Fd(0n, m1, u), e0)
      +h1b = {(
        %Equal.sym(Bool, Bool.not(Hp.V.counted(m2, u)), Bool.not(Hp.V.counted(m1, u)), ect) :
          {Bool.or(_, Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, u)), Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)))) == True{} : Bool}
        %Equal.sym(U32, Hp.Fd(1n, m2, u), Hp.Fd(1n, m1, u), e1) :
          {Bool.or(Bool.not(Hp.V.counted(m1, u)), Nat.is_eq(U32.to_nat(_), Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)))) == True{} : Bool}
        %Equal.sym(Nat, Hp.V.refs(LD, m2, u), Hp.V.refs(LD, m1, u), erf) :
          {Bool.or(Bool.not(Hp.V.counted(m1, u)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m1, u)), Nat.add(Nat.add(_, Hp.V.occ(rem, u)), Hp.Rt.count(rs, u)))) == True{} : Bool}
        h1
      ) : {Bool.not(Hp.V.counted(m2, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, u)), Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))) == True{} : Bool}}
      K.bool.and_i(Bool.not(Hp.V.counted(m2, u)) ||
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, u)), Nat.add(Nat.add(Hp.V.refs(LD, m2, u), Hp.V.occ(rem, u)), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, LD, rem, m2, rs), h1b, dec.cnt_rem_agree(rest, LD, rem, m1, m2, rs, ha_r, hf1_r, ha_ld, hr))

# Clo.go and Live.sub helpers
# ---------------------------

def dec.clo_go_app(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>) ->
  {Hp.Clo.go(List.append(&2, U32, xs, ys), x, st, L) == Bool.and(Hp.Clo.go(xs, x, st, L), Hp.Clo.go(ys, x, st, L)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +ih = dec.clo_go_app(rest, ys, x, st, L)
      K.bool.case(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L),
        {Bool.and(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), Hp.Clo.go(List.append(&2, U32, rest, ys), x, st, L)) ==
          Bool.and(Bool.and(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), Hp.Clo.go(rest, x, st, L)), Hp.Clo.go(ys, x, st, L)) : Bool},
        ht => (
          %Equal.sym(Bool, Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), True{}, ht) :
            {Bool.and(_, Hp.Clo.go(List.append(&2, U32, rest, ys), x, st, L)) ==
              Bool.and(Bool.and(_, Hp.Clo.go(rest, x, st, L)), Hp.Clo.go(ys, x, st, L)) : Bool}
          ih),
        hf => (
          %Equal.sym(Bool, Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), False{}, hf) :
            {Bool.and(_, Hp.Clo.go(List.append(&2, U32, rest, ys), x, st, L)) ==
              Bool.and(Bool.and(_, Hp.Clo.go(rest, x, st, L)), Hp.Clo.go(ys, x, st, L)) : Bool}
          {==}))

def dec.clo_go_move(+L: List<&2, U32>, +D: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +T: List<&2, U32>, +dk: U32,
  +hm: {K.Mem(L, dk) == True{} : Bool},
  +hclo: {Hp.Clo.go(List.append(&2, U32, L, D), x, st, T) == True{} : Bool}) ->
  {Hp.Clo.go(List.append(&2, U32, dec.rm(L, dk), Con{dk, D}), x, st, T) == True{} : Bool}:
  +h2 = Equal.trans(Bool, Bool.and(Hp.Clo.go(L, x, st, T), Hp.Clo.go(D, x, st, T)),
    Hp.Clo.go(List.append(&2, U32, L, D), x, st, T), True{},
    Equal.sym(Bool, Hp.Clo.go(List.append(&2, U32, L, D), x, st, T), Bool.and(Hp.Clo.go(L, x, st, T), Hp.Clo.go(D, x, st, T)),
      dec.clo_go_app(L, D, x, st, T)), hclo)
  +hL = K.bool.and_l(Hp.Clo.go(L, x, st, T), Hp.Clo.go(D, x, st, T), h2)
  +hD = K.bool.and_r(Hp.Clo.go(L, x, st, T), Hp.Clo.go(D, x, st, T), h2)
  +hdk = dec.clo_go_mem(L, x, st, T, dk, hL, hm)
  Equal.trans(Bool, Hp.Clo.go(List.append(&2, U32, dec.rm(L, dk), Con{dk, D}), x, st, T),
    Bool.and(Hp.Clo.go(dec.rm(L, dk), x, st, T), Hp.Clo.go(Con{dk, D}, x, st, T)), True{},
    dec.clo_go_app(dec.rm(L, dk), Con{dk, D}, x, st, T),
    K.bool.and_i(Hp.Clo.go(dec.rm(L, dk), x, st, T), Hp.Clo.go(Con{dk, D}, x, st, T),
      dec.clo_go_rm_list(L, x, st, T, dk, hL),
      K.bool.and_i(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), dk), x, st, T), Hp.Clo.go(D, x, st, T), hdk, hD)))

def dec.live_sub_app(xs: List<&2, U32>, +ys: List<&2, U32>, +zs: List<&2, U32>) ->
  {R.Live.sub(List.append(&2, U32, xs, ys), zs) == Bool.and(R.Live.sub(xs, zs), R.Live.sub(ys, zs)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +ih = dec.live_sub_app(rest, ys, zs)
      K.bool.case(K.Mem(zs, c),
        {Bool.and(K.Mem(zs, c), R.Live.sub(List.append(&2, U32, rest, ys), zs)) ==
          Bool.and(Bool.and(K.Mem(zs, c), R.Live.sub(rest, zs)), R.Live.sub(ys, zs)) : Bool},
        ht => (
          %Equal.sym(Bool, K.Mem(zs, c), True{}, ht) :
            {Bool.and(_, R.Live.sub(List.append(&2, U32, rest, ys), zs)) ==
              Bool.and(Bool.and(_, R.Live.sub(rest, zs)), R.Live.sub(ys, zs)) : Bool}
          ih),
        hf => (
          %Equal.sym(Bool, K.Mem(zs, c), False{}, hf) :
            {Bool.and(_, R.Live.sub(List.append(&2, U32, rest, ys), zs)) ==
              Bool.and(Bool.and(_, R.Live.sub(rest, zs)), R.Live.sub(ys, zs)) : Bool}
          {==}))

def dec.live_sub_pull_mid(+L: List<&2, U32>, +a: U32, +D: List<&2, U32>, +Z: List<&2, U32>,
  +hsub: {R.Live.sub(List.append(&2, U32, L, Con{a, D}), Z) == True{} : Bool}) ->
  {R.Live.sub(Con{a, List.append(&2, U32, L, D)}, Z) == True{} : Bool}:
  +h2 = Equal.trans(Bool, Bool.and(R.Live.sub(L, Z), R.Live.sub(Con{a, D}, Z)),
    R.Live.sub(List.append(&2, U32, L, Con{a, D}), Z), True{},
    Equal.sym(Bool, R.Live.sub(List.append(&2, U32, L, Con{a, D}), Z), Bool.and(R.Live.sub(L, Z), R.Live.sub(Con{a, D}, Z)),
      dec.live_sub_app(L, Con{a, D}, Z)), hsub)
  +hL = K.bool.and_l(R.Live.sub(L, Z), R.Live.sub(Con{a, D}, Z), h2)
  +hCD = K.bool.and_r(R.Live.sub(L, Z), R.Live.sub(Con{a, D}, Z), h2)
  K.bool.and_i(K.Mem(Z, a), R.Live.sub(List.append(&2, U32, L, D), Z),
    K.bool.and_l(K.Mem(Z, a), R.Live.sub(D, Z), hCD),
    Equal.trans(Bool, R.Live.sub(List.append(&2, U32, L, D), Z), Bool.and(R.Live.sub(L, Z), R.Live.sub(D, Z)), True{},
      dec.live_sub_app(L, D, Z), K.bool.and_i(R.Live.sub(L, Z), R.Live.sub(D, Z), hL, K.bool.and_r(K.Mem(Z, a), R.Live.sub(D, Z), hCD))))

def dec.live_sub_move(+L: List<&2, U32>, +D: List<&2, U32>, +dk: U32, +Z: List<&2, U32>,
  +hm: {K.Mem(L, dk) == True{} : Bool},
  +hsub: {R.Live.sub(List.append(&2, U32, L, D), Z) == True{} : Bool}) ->
  {R.Live.sub(List.append(&2, U32, dec.rm(L, dk), Con{dk, D}), Z) == True{} : Bool}:
  +h2 = Equal.trans(Bool, Bool.and(R.Live.sub(L, Z), R.Live.sub(D, Z)),
    R.Live.sub(List.append(&2, U32, L, D), Z), True{},
    Equal.sym(Bool, R.Live.sub(List.append(&2, U32, L, D), Z), Bool.and(R.Live.sub(L, Z), R.Live.sub(D, Z)),
      dec.live_sub_app(L, D, Z)), hsub)
  +hL = K.bool.and_l(R.Live.sub(L, Z), R.Live.sub(D, Z), h2)
  +hD = K.bool.and_r(R.Live.sub(L, Z), R.Live.sub(D, Z), h2)
  Equal.trans(Bool, R.Live.sub(List.append(&2, U32, dec.rm(L, dk), Con{dk, D}), Z),
    Bool.and(R.Live.sub(dec.rm(L, dk), Z), R.Live.sub(Con{dk, D}, Z)), True{},
    dec.live_sub_app(dec.rm(L, dk), Con{dk, D}, Z),
    K.bool.and_i(R.Live.sub(dec.rm(L, dk), Z), R.Live.sub(Con{dk, D}, Z),
      dec.live_sub_trans(dec.rm(L, dk), L, Z, dec.rm_live_sub(L, dk), hL),
      K.bool.and_i(K.Mem(Z, dk), R.Live.sub(D, Z), dec.live_sub_mem(L, Z, dk, hL, hm), hD)))

def dec.agree_pull_mid(+L: List<&2, U32>, +a: U32, +D: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha: {Hp.Agree(List.append(&2, U32, L, Con{a, D}), m1, m2) == True{} : Bool}) ->
  {Hp.Agree(Con{a, List.append(&2, U32, L, D)}, m1, m2) == True{} : Bool}:
  +h2 = Equal.trans(Bool, Bool.and(Hp.Agree(L, m1, m2), Hp.Agree(Con{a, D}, m1, m2)),
    Hp.Agree(List.append(&2, U32, L, Con{a, D}), m1, m2), True{},
    Equal.sym(Bool, Hp.Agree(List.append(&2, U32, L, Con{a, D}), m1, m2),
      Bool.and(Hp.Agree(L, m1, m2), Hp.Agree(Con{a, D}, m1, m2)), dec.agree_app(L, Con{a, D}, m1, m2)), ha)
  +hL = K.bool.and_l(Hp.Agree(L, m1, m2), Hp.Agree(Con{a, D}, m1, m2), h2)
  +hCD = K.bool.and_r(Hp.Agree(L, m1, m2), Hp.Agree(Con{a, D}, m1, m2), h2)
  K.bool.and_i(Hp.V.same(m1, m2, a), Hp.Agree(List.append(&2, U32, L, D), m1, m2),
    K.bool.and_l(Hp.V.same(m1, m2, a), Hp.Agree(D, m1, m2), hCD),
    Equal.trans(Bool, Hp.Agree(List.append(&2, U32, L, D), m1, m2), Bool.and(Hp.Agree(L, m1, m2), Hp.Agree(D, m1, m2)), True{},
      dec.agree_app(L, D, m1, m2), K.bool.and_i(Hp.Agree(L, m1, m2), Hp.Agree(D, m1, m2), hL,
        K.bool.and_r(Hp.V.same(m1, m2, a), Hp.Agree(D, m1, m2), hCD))))

def dec.agree_move(+L: List<&2, U32>, +D: List<&2, U32>, +dk: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hm: {K.Mem(L, dk) == True{} : Bool},
  +ha: {Hp.Agree(List.append(&2, U32, L, D), m1, m2) == True{} : Bool}) ->
  {Hp.Agree(List.append(&2, U32, dec.rm(L, dk), Con{dk, D}), m1, m2) == True{} : Bool}:
  +h2 = Equal.trans(Bool, Bool.and(Hp.Agree(L, m1, m2), Hp.Agree(D, m1, m2)),
    Hp.Agree(List.append(&2, U32, L, D), m1, m2), True{},
    Equal.sym(Bool, Hp.Agree(List.append(&2, U32, L, D), m1, m2),
      Bool.and(Hp.Agree(L, m1, m2), Hp.Agree(D, m1, m2)), dec.agree_app(L, D, m1, m2)), ha)
  +hL = K.bool.and_l(Hp.Agree(L, m1, m2), Hp.Agree(D, m1, m2), h2)
  +hD = K.bool.and_r(Hp.Agree(L, m1, m2), Hp.Agree(D, m1, m2), h2)
  Equal.trans(Bool, Hp.Agree(List.append(&2, U32, dec.rm(L, dk), Con{dk, D}), m1, m2),
    Bool.and(Hp.Agree(dec.rm(L, dk), m1, m2), Hp.Agree(Con{dk, D}, m1, m2)), True{},
    dec.agree_app(dec.rm(L, dk), Con{dk, D}, m1, m2),
    K.bool.and_i(Hp.Agree(dec.rm(L, dk), m1, m2), Hp.Agree(Con{dk, D}, m1, m2),
      dec.agree_sub(dec.rm(L, dk), L, m1, m2, dec.rm_live_sub(L, dk), hL),
      K.bool.and_i(Hp.V.same(m1, m2, dk), Hp.Agree(D, m1, m2), dec.agree_mem(L, m1, m2, dk, hL, hm), hD)))

# RFC frame bundler (preserves Rts, Frs, Chs, V.held, all_nobuild, V.all.in)
# --------------------------------------------------------------------------

def dec.rfc_frame(+x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +enx: {Lg.St.next(st2) == Lg.St.next(st1) : U32},
  +efi: {Lg.St.first(st2) == Lg.St.first(st1) : U32},
  +eim: {Lg.St.image(st2) == Lg.St.image(st1) : U32},
  +esp: {Lg.St.reg(st2, Mc.R.sp()) == Lg.St.reg(st1, Mc.R.sp()) : U32},
  +ha_h: {Hp.Agree(Hp.V.held(st1, rs, fs, chs), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +ha_fn: {Hp.Agree(Hp.Frs.nodes(fs, Lg.St.cells(st1), Lg.St.reg(st1, Mc.R.sp())), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +ha_cn: {Hp.Agree(Hp.Chs.nodes(chs, Lg.St.cells(st1)), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hf1: {dec.fd1_agree(Hp.Frs.nodes(fs, Lg.St.cells(st1), Lg.St.reg(st1, Mc.R.sp())), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hc1: {dec.fd1_agree(Hp.Chs.nodes(chs, Lg.St.cells(st1)), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +him: {dec.ImAgree(Hp.Cx.im(x), Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hr1: {Hp.Rts(rs, x, st1) == True{} : Bool},
  +hf_1: {Hp.Frs(fs, x, st1) == True{} : Bool},
  +hc_1: {Hp.Chs(chs, x, st1) == True{} : Bool},
  +hnbf1: {dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st1), Lg.St.reg(st1, Mc.R.sp())), Lg.St.cells(st1)) == True{} : Bool},
  +hnbc1: {dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st1)), Lg.St.cells(st1)) == True{} : Bool},
  +hai1: {Hp.V.all.in(Hp.V.held(st1, rs, fs, chs), x, st1, L) == True{} : Bool},
  -G: Type,
  k: @+hr2:{Hp.Rts(rs, x, st2) == True{} : Bool} ->
     @+hf2:{Hp.Frs(fs, x, st2) == True{} : Bool} ->
     @+hc2:{Hp.Chs(chs, x, st2) == True{} : Bool} ->
     @+eh:{Hp.V.held(st2, rs, fs, chs) == Hp.V.held(st1, rs, fs, chs) : List<&2, U32>} ->
     @+hnbf2:{dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp())), Lg.St.cells(st2)) == True{} : Bool} ->
     @+hnbc2:{dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st2)), Lg.St.cells(st2)) == True{} : Bool} ->
     @+hai2:{Hp.V.all.in(Hp.V.held(st2, rs, fs, chs), x, st2, L) == True{} : Bool} -> G) -> G:
  +m1 = Lg.St.cells(st1)
  +m2 = Lg.St.cells(st2)
  +sp1 = Lg.St.reg(st1, Mc.R.sp())
  +ha1 = Equal.trans(Bool,
    Bool.and(Hp.Agree(Hp.Rts.cells(rs, st1), m1, m2), Hp.Agree(List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1)), m1, m2)),
    Hp.Agree(Hp.V.held(st1, rs, fs, chs), m1, m2), True{},
    Equal.sym(Bool, Hp.Agree(Hp.V.held(st1, rs, fs, chs), m1, m2),
      Bool.and(Hp.Agree(Hp.Rts.cells(rs, st1), m1, m2), Hp.Agree(List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1)), m1, m2)),
      dec.agree_app(Hp.Rts.cells(rs, st1), List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1)), m1, m2)), ha_h)
  +ha_fc = Equal.trans(Bool,
    Bool.and(Hp.Agree(Hp.Frs.cells(fs, st1, sp1), m1, m2), Hp.Agree(Hp.Chs.cells(chs, st1), m1, m2)),
    Hp.Agree(List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1)), m1, m2), True{},
    Equal.sym(Bool, Hp.Agree(List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1)), m1, m2),
      Bool.and(Hp.Agree(Hp.Frs.cells(fs, st1, sp1), m1, m2), Hp.Agree(Hp.Chs.cells(chs, st1), m1, m2)),
      dec.agree_app(Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1), m1, m2)),
    K.bool.and_r(Hp.Agree(Hp.Rts.cells(rs, st1), m1, m2), Hp.Agree(List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1)), m1, m2), ha1))
  +hr2 = dec.rts_frame(rs, x, st1, st2, enx, efi, eim,
    K.bool.and_l(Hp.Agree(Hp.Rts.cells(rs, st1), m1, m2), Hp.Agree(List.append(&2, U32, Hp.Frs.cells(fs, st1, sp1), Hp.Chs.cells(chs, st1)), m1, m2), ha1), hr1)
  +hf2 = dec.frs_frame(fs, x, st1, st2, enx, efi, eim, esp,
    K.bool.and_l(Hp.Agree(Hp.Frs.cells(fs, st1, sp1), m1, m2), Hp.Agree(Hp.Chs.cells(chs, st1), m1, m2), ha_fc), hf1, hnbf1, hf_1)
  +hc2 = dec.chs_frame(chs, x, st1, st2, enx, efi, eim,
    K.bool.and_r(Hp.Agree(Hp.Frs.cells(fs, st1, sp1), m1, m2), Hp.Agree(Hp.Chs.cells(chs, st1), m1, m2), ha_fc), hc1, hnbc1, hc_1)
  +eh = dec.v_held_agree(st1, st2, rs, fs, chs, enx, esp, ha_h, hf1, hc1)
  +efn = Equal.trans(List<&2, U32>, Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.nodes(fs, m2, sp1), Hp.Frs.nodes(fs, m1, sp1),
    Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(fs, m2, z), Lg.St.reg(st2, Mc.R.sp()), sp1, esp),
    dec.frs_nodes_agree(fs, m1, m2, sp1, hf1))
  +ecn = dec.chs_nodes_agree(chs, m1, m2, hc1)
  +hnbf2 = Equal.trans(Bool, dec.all_nobuild(Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp())), m2), dec.all_nobuild(Hp.Frs.nodes(fs, m1, sp1), m2), True{},
    Equal.cong(List<&2, U32>, Bool, z => dec.all_nobuild(z, m2), Hp.Frs.nodes(fs, m2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.nodes(fs, m1, sp1), efn),
    dec.all_nobuild_agree(Hp.Frs.nodes(fs, m1, sp1), m1, m2, ha_fn, hnbf1))
  +hnbc2 = Equal.trans(Bool, dec.all_nobuild(Hp.Chs.nodes(chs, m2), m2), dec.all_nobuild(Hp.Chs.nodes(chs, m1), m2), True{},
    Equal.cong(List<&2, U32>, Bool, z => dec.all_nobuild(z, m2), Hp.Chs.nodes(chs, m2), Hp.Chs.nodes(chs, m1), ecn),
    dec.all_nobuild_agree(Hp.Chs.nodes(chs, m1), m1, m2, ha_cn, hnbc1))
  +hai2 = Equal.trans(Bool, Hp.V.all.in(Hp.V.held(st2, rs, fs, chs), x, st2, L), Hp.V.all.in(Hp.V.held(st1, rs, fs, chs), x, st2, L), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st2, L), Hp.V.held(st2, rs, fs, chs), Hp.V.held(st1, rs, fs, chs), eh),
    Equal.trans(Bool, Hp.V.all.in(Hp.V.held(st1, rs, fs, chs), x, st2, L), Hp.V.all.in(Hp.V.held(st1, rs, fs, chs), x, st1, L), True{},
      dec.im_agree_v_all_in(Hp.V.held(st1, rs, fs, chs), x, st1, st2, L, him), hai1))
  k(hr2, hf2, hc2, eh, hnbf2, hnbc2, hai2)

def dec.rfc_set(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +v: U32,
  +hr_lt: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hnsp: {Nat.is_eq(r, Mc.R.sp()) == False{} : Bool},
  +hr1: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hf1: {Hp.Frs(fs, x, st) == True{} : Bool},
  +hc1: {Hp.Chs(chs, x, st) == True{} : Bool},
  +hnbf1: {dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), Lg.St.cells(st)) == True{} : Bool},
  +hnbc1: {dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st)), Lg.St.cells(st)) == True{} : Bool},
  +hai1: {Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L) == True{} : Bool},
  -G: Type,
  k: @+hr2:{Hp.Rts(rs, x, Lg.St.set(st, r, v)) == True{} : Bool} ->
     @+hf2:{Hp.Frs(fs, x, Lg.St.set(st, r, v)) == True{} : Bool} ->
     @+hc2:{Hp.Chs(chs, x, Lg.St.set(st, r, v)) == True{} : Bool} ->
     @+eh:{Hp.V.held(Lg.St.set(st, r, v), rs, fs, chs) == Hp.V.held(st, rs, fs, chs) : List<&2, U32>} ->
     @+hnbf2:{dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(Lg.St.set(st, r, v)), Lg.St.reg(Lg.St.set(st, r, v), Mc.R.sp())), Lg.St.cells(Lg.St.set(st, r, v))) == True{} : Bool} ->
     @+hnbc2:{dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(Lg.St.set(st, r, v))), Lg.St.cells(Lg.St.set(st, r, v))) == True{} : Bool} ->
     @+hai2:{Hp.V.all.in(Hp.V.held(Lg.St.set(st, r, v), rs, fs, chs), x, Lg.St.set(st, r, v), L) == True{} : Bool} -> G) -> G:
  +st2 = Lg.St.set(st, r, v)
  +ec = Lg.cells.set(st, r, v)
  +m = Lg.St.cells(st)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +ha_h = Equal.trans(Bool, Hp.Agree(Hp.V.held(st, rs, fs, chs), m, Lg.St.cells(st2)), Hp.Agree(Hp.V.held(st, rs, fs, chs), m, m), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Hp.V.held(st, rs, fs, chs), m, z), Lg.St.cells(st2), m, ec), Hp.agree.refl(Hp.V.held(st, rs, fs, chs), m))
  +ha_fn = Equal.trans(Bool, Hp.Agree(Hp.Frs.nodes(fs, m, sp), m, Lg.St.cells(st2)), Hp.Agree(Hp.Frs.nodes(fs, m, sp), m, m), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Hp.Frs.nodes(fs, m, sp), m, z), Lg.St.cells(st2), m, ec), Hp.agree.refl(Hp.Frs.nodes(fs, m, sp), m))
  +ha_cn = Equal.trans(Bool, Hp.Agree(Hp.Chs.nodes(chs, m), m, Lg.St.cells(st2)), Hp.Agree(Hp.Chs.nodes(chs, m), m, m), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Hp.Chs.nodes(chs, m), m, z), Lg.St.cells(st2), m, ec), Hp.agree.refl(Hp.Chs.nodes(chs, m), m))
  +hf1_a = Equal.trans(Bool, dec.fd1_agree(Hp.Frs.nodes(fs, m, sp), m, Lg.St.cells(st2)), dec.fd1_agree(Hp.Frs.nodes(fs, m, sp), m, m), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => dec.fd1_agree(Hp.Frs.nodes(fs, m, sp), m, z), Lg.St.cells(st2), m, ec), dec.fd1_agree_refl(Hp.Frs.nodes(fs, m, sp), m))
  +hc1_a = Equal.trans(Bool, dec.fd1_agree(Hp.Chs.nodes(chs, m), m, Lg.St.cells(st2)), dec.fd1_agree(Hp.Chs.nodes(chs, m), m, m), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => dec.fd1_agree(Hp.Chs.nodes(chs, m), m, z), Lg.St.cells(st2), m, ec), dec.fd1_agree_refl(Hp.Chs.nodes(chs, m), m))
  +him = Equal.trans(Bool, dec.ImAgree(Hp.Cx.im(x), m, Lg.St.cells(st2)), dec.ImAgree(Hp.Cx.im(x), m, m), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => dec.ImAgree(Hp.Cx.im(x), m, z), Lg.St.cells(st2), m, ec), dec.im_agree_refl(Hp.Cx.im(x), m))
  dec.rfc_frame(x, st, st2, L, rs, fs, chs, Lg.next.set(st, r, v), dec.st_first_set(st, r, v), dec.st_image_set(st, r, v),
    dec.st_reg_set_ne(st, r, v, Mc.R.sp(), hr_lt, hnsp), ha_h, ha_fn, ha_cn, hf1_a, hc1_a, him, hr1, hf1, hc1, hnbf1, hnbc1, hai1, G, k)

def dec.rfc_store1_lt19(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +o: U32, +v: U32,
  +hlt: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19) == True{} : Bool},
  +hr1: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hf1: {Hp.Frs(fs, x, st) == True{} : Bool},
  +hc1: {Hp.Chs(chs, x, st) == True{} : Bool},
  +hnbf1: {dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), Lg.St.cells(st)) == True{} : Bool},
  +hnbc1: {dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st)), Lg.St.cells(st)) == True{} : Bool},
  +hai1: {Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L) == True{} : Bool},
  -G: Type,
  k: @+hr2:{Hp.Rts(rs, x, Lg.St.store(st, 1n, o, v)) == True{} : Bool} ->
     @+hf2:{Hp.Frs(fs, x, Lg.St.store(st, 1n, o, v)) == True{} : Bool} ->
     @+hc2:{Hp.Chs(chs, x, Lg.St.store(st, 1n, o, v)) == True{} : Bool} ->
     @+eh:{Hp.V.held(Lg.St.store(st, 1n, o, v), rs, fs, chs) == Hp.V.held(st, rs, fs, chs) : List<&2, U32>} ->
     @+hnbf2:{dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(Lg.St.store(st, 1n, o, v)), Lg.St.reg(Lg.St.store(st, 1n, o, v), Mc.R.sp())), Lg.St.cells(Lg.St.store(st, 1n, o, v))) == True{} : Bool} ->
     @+hnbc2:{dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(Lg.St.store(st, 1n, o, v))), Lg.St.cells(Lg.St.store(st, 1n, o, v))) == True{} : Bool} ->
     @+hai2:{Hp.V.all.in(Hp.V.held(Lg.St.store(st, 1n, o, v), rs, fs, chs), x, Lg.St.store(st, 1n, o, v), L) == True{} : Bool} -> G) -> G:
  +st2 = Lg.St.store(st, 1n, o, v)
  +m = Lg.St.cells(st)
  +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
  +ec = Lg.cells.store(st, 1n, o, v)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +hnf = dec.frs_nodes_not_lt19(fs, x, st, sp, o, K.bool.and_l(Hp.Frs.go(fs, x, st, sp), Hp.V.nodup(Hp.Frs.nodes(fs, m, sp)), hf1), hlt)
  +hnc = dec.chs_nodes_not_lt19(chs, x, st, o, K.bool.and_l(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, m)), hc1), hlt)
  +ha_h = Equal.trans(Bool, Hp.Agree(Hp.V.held(st, rs, fs, chs), m, Lg.St.cells(st2)), Hp.Agree(Hp.V.held(st, rs, fs, chs), m, m2), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Hp.V.held(st, rs, fs, chs), m, z), Lg.St.cells(st2), m2, ec), Hp.agree.store1(Hp.V.held(st, rs, fs, chs), m, o, v))
  +ha_fn = Equal.trans(Bool, Hp.Agree(Hp.Frs.nodes(fs, m, sp), m, Lg.St.cells(st2)), Hp.Agree(Hp.Frs.nodes(fs, m, sp), m, m2), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Hp.Frs.nodes(fs, m, sp), m, z), Lg.St.cells(st2), m2, ec), Hp.agree.store1(Hp.Frs.nodes(fs, m, sp), m, o, v))
  +ha_cn = Equal.trans(Bool, Hp.Agree(Hp.Chs.nodes(chs, m), m, Lg.St.cells(st2)), Hp.Agree(Hp.Chs.nodes(chs, m), m, m2), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Hp.Chs.nodes(chs, m), m, z), Lg.St.cells(st2), m2, ec), Hp.agree.store1(Hp.Chs.nodes(chs, m), m, o, v))
  +hf1_a = Equal.trans(Bool, dec.fd1_agree(Hp.Frs.nodes(fs, m, sp), m, Lg.St.cells(st2)), dec.fd1_agree(Hp.Frs.nodes(fs, m, sp), m, m2), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => dec.fd1_agree(Hp.Frs.nodes(fs, m, sp), m, z), Lg.St.cells(st2), m2, ec),
    dec.fd1_agree_store_out(Hp.Frs.nodes(fs, m, sp), m, o, 1n, v, hnf))
  +hc1_a = Equal.trans(Bool, dec.fd1_agree(Hp.Chs.nodes(chs, m), m, Lg.St.cells(st2)), dec.fd1_agree(Hp.Chs.nodes(chs, m), m, m2), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => dec.fd1_agree(Hp.Chs.nodes(chs, m), m, z), Lg.St.cells(st2), m2, ec),
    dec.fd1_agree_store_out(Hp.Chs.nodes(chs, m), m, o, 1n, v, hnc))
  +him = Equal.trans(Bool, dec.ImAgree(Hp.Cx.im(x), m, Lg.St.cells(st2)), dec.ImAgree(Hp.Cx.im(x), m, m2), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => dec.ImAgree(Hp.Cx.im(x), m, z), Lg.St.cells(st2), m2, ec), dec.im_agree_store1(Hp.Cx.im(x), m, o, v))
  dec.rfc_frame(x, st, st2, L, rs, fs, chs, Lg.next.store(st, 1n, o, v), dec.st_first_store(st, 1n, o, v), dec.st_image_store(st, 1n, o, v),
    dec.st_reg_store(st, 1n, o, v, Mc.R.sp()), ha_h, ha_fn, ha_cn, hf1_a, hc1_a, him, hr1, hf1, hc1, hnbf1, hnbc1, hai1, G, k)

def dec.rfc_release(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +o: U32,
  +hfx: {Hp.Fix(x, st) == True{} : Bool},
  +ho: {Hp.V.own(x, st, o) == True{} : Bool},
  +hnm_l: {K.Mem(L, o) == False{} : Bool},
  +hr1: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hf1: {Hp.Frs(fs, x, st) == True{} : Bool},
  +hc1: {Hp.Chs(chs, x, st) == True{} : Bool},
  +hnbf1: {dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())), Lg.St.cells(st)) == True{} : Bool},
  +hnbc1: {dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(st)), Lg.St.cells(st)) == True{} : Bool},
  +hai1: {Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L) == True{} : Bool},
  -G: Type,
  k: @+hr2:{Hp.Rts(rs, x, R.Release.st(st, o)) == True{} : Bool} ->
     @+hf2:{Hp.Frs(fs, x, R.Release.st(st, o)) == True{} : Bool} ->
     @+hc2:{Hp.Chs(chs, x, R.Release.st(st, o)) == True{} : Bool} ->
     @+eh:{Hp.V.held(R.Release.st(st, o), rs, fs, chs) == Hp.V.held(st, rs, fs, chs) : List<&2, U32>} ->
     @+hnbf2:{dec.all_nobuild(Hp.Frs.nodes(fs, Lg.St.cells(R.Release.st(st, o)), Lg.St.reg(R.Release.st(st, o), Mc.R.sp())), Lg.St.cells(R.Release.st(st, o))) == True{} : Bool} ->
     @+hnbc2:{dec.all_nobuild(Hp.Chs.nodes(chs, Lg.St.cells(R.Release.st(st, o))), Lg.St.cells(R.Release.st(st, o))) == True{} : Bool} ->
     @+hai2:{Hp.V.all.in(Hp.V.held(R.Release.st(st, o), rs, fs, chs), x, R.Release.st(st, o), L) == True{} : Bool} -> G) -> G:
  +s1 = Lg.St.store(st, 0n, o, Mc.K.free())
  +s2 = Lg.St.store(s1, 1n, o, Lg.St.reg(st, Mc.R.free()))
  +st3 = R.Release.st(st, o)
  +m0 = Lg.St.cells(st)
  +m1 = Cr.Cir.Cells.set(m0, o, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m0, o), Mc.K.free()))
  +m2 = Cr.Cir.Cells.set(m1, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, o), Lg.St.reg(st, Mc.R.free())))
  +sp = Lg.St.reg(st, Mc.R.sp())
  +em2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st3), Lg.St.cells(s2), m2, Lg.cells.set(s2, Mc.R.free(), o),
    Equal.trans(Cr.Cir.Cells, Lg.St.cells(s2),
      Cr.Cir.Cells.set(Lg.St.cells(s1), o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(s1), o), Lg.St.reg(st, Mc.R.free()))), m2,
      Lg.cells.store(s1, 1n, o, Lg.St.reg(st, Mc.R.free())),
      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(z, o), Lg.St.reg(st, Mc.R.free()))),
        Lg.St.cells(s1), m1, Lg.cells.store(st, 0n, o, Mc.K.free()))))
  +enx = Equal.trans(U32, Lg.St.next(st3), Lg.St.next(s2), Lg.St.next(st), Lg.next.set(s2, Mc.R.free(), o),
    Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), Lg.St.next(st),
      Lg.next.store(s1, 1n, o, Lg.St.reg(st, Mc.R.free())), Lg.next.store(st, 0n, o, Mc.K.free())))
  +efi = Equal.trans(U32, Lg.St.first(st3), Lg.St.first(s2), Lg.St.first(st), dec.st_first_set(s2, Mc.R.free(), o),
    Equal.trans(U32, Lg.St.first(s2), Lg.St.first(s1), Lg.St.first(st),
      dec.st_first_store(s1, 1n, o, Lg.St.reg(st, Mc.R.free())), dec.st_first_store(st, 0n, o, Mc.K.free())))
  +eim = Equal.trans(U32, Lg.St.image(st3), Lg.St.image(s2), Lg.St.image(st), dec.st_image_set(s2, Mc.R.free(), o),
    Equal.trans(U32, Lg.St.image(s2), Lg.St.image(s1), Lg.St.image(st),
      dec.st_image_store(s1, 1n, o, Lg.St.reg(st, Mc.R.free())), dec.st_image_store(st, 0n, o, Mc.K.free())))
  +hflt = dec.fix_parts(x, st, hfx, {Nat.is_lt(Mc.R.free(), Lg.St.nregs(s2)) == True{} : Bool},
    _ => _ => _ => _ => _ => _ => hnr => _ => _ => _ => (
      +hnr2 = Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), Mc.Mach.regs(),
        Lg.nregs.store(s1, 1n, o, Lg.St.reg(st, Mc.R.free())),
        Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.store(st, 0n, o, Mc.K.free()), hnr))
      Equal.trans(Bool, Nat.is_lt(Mc.R.free(), Lg.St.nregs(s2)), Nat.is_lt(Mc.R.free(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.free(), z), Lg.St.nregs(s2), Mc.Mach.regs(), hnr2), {==})))
  +esp = Equal.trans(U32, Lg.St.reg(st3, Mc.R.sp()), Lg.St.reg(s2, Mc.R.sp()), sp,
    dec.st_reg_set_ne(s2, Mc.R.free(), o, Mc.R.sp(), hflt, {==}),
    Equal.trans(U32, Lg.St.reg(s2, Mc.R.sp()), Lg.St.reg(s1, Mc.R.sp()), sp,
      dec.st_reg_store(s1, 1n, o, Lg.St.reg(st, Mc.R.free()), Mc.R.sp()), dec.st_reg_store(st, 0n, o, Mc.K.free(), Mc.R.sp())))
  +hnm_h = dec.v_in_not_mem(Hp.V.held(st, rs, fs, chs), x, st, L, o, hai1, hnm_l, dec.own_not_img(x, st, o, hfx, ho))
  dec.held_not_mem_parts(st, rs, fs, chs, o, hnm_h, G, _ => _ => _ => hnfn => hncn => (
    +ha_h = Equal.trans(Bool, Hp.Agree(Hp.V.held(st, rs, fs, chs), m0, Lg.St.cells(st3)), Hp.Agree(Hp.V.held(st, rs, fs, chs), m0, m2), True{},
      Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Hp.V.held(st, rs, fs, chs), m0, z), Lg.St.cells(st3), m2, em2),
      Hp.agree.trans(Hp.V.held(st, rs, fs, chs), m0, m1, m2,
        Hp.agree.store(Hp.V.held(st, rs, fs, chs), m0, o, 0n, Mc.K.free(), hnm_h),
        Hp.agree.store1(Hp.V.held(st, rs, fs, chs), m1, o, Lg.St.reg(st, Mc.R.free()))))
    +ha_fn = Equal.trans(Bool, Hp.Agree(Hp.Frs.nodes(fs, m0, sp), m0, Lg.St.cells(st3)), Hp.Agree(Hp.Frs.nodes(fs, m0, sp), m0, m2), True{},
      Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Hp.Frs.nodes(fs, m0, sp), m0, z), Lg.St.cells(st3), m2, em2),
      Hp.agree.trans(Hp.Frs.nodes(fs, m0, sp), m0, m1, m2,
        Hp.agree.store(Hp.Frs.nodes(fs, m0, sp), m0, o, 0n, Mc.K.free(), hnfn),
        Hp.agree.store1(Hp.Frs.nodes(fs, m0, sp), m1, o, Lg.St.reg(st, Mc.R.free()))))
    +ha_cn = Equal.trans(Bool, Hp.Agree(Hp.Chs.nodes(chs, m0), m0, Lg.St.cells(st3)), Hp.Agree(Hp.Chs.nodes(chs, m0), m0, m2), True{},
      Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Hp.Chs.nodes(chs, m0), m0, z), Lg.St.cells(st3), m2, em2),
      Hp.agree.trans(Hp.Chs.nodes(chs, m0), m0, m1, m2,
        Hp.agree.store(Hp.Chs.nodes(chs, m0), m0, o, 0n, Mc.K.free(), hncn),
        Hp.agree.store1(Hp.Chs.nodes(chs, m0), m1, o, Lg.St.reg(st, Mc.R.free()))))
    +hf1_a = Equal.trans(Bool, dec.fd1_agree(Hp.Frs.nodes(fs, m0, sp), m0, Lg.St.cells(st3)), dec.fd1_agree(Hp.Frs.nodes(fs, m0, sp), m0, m2), True{},
      Equal.cong(Cr.Cir.Cells, Bool, z => dec.fd1_agree(Hp.Frs.nodes(fs, m0, sp), m0, z), Lg.St.cells(st3), m2, em2),
      dec.fd1_agree_trans(Hp.Frs.nodes(fs, m0, sp), m0, m1, m2,
        dec.fd1_agree_store0(Hp.Frs.nodes(fs, m0, sp), m0, o, Mc.K.free()),
        dec.fd1_agree_store_out(Hp.Frs.nodes(fs, m0, sp), m1, o, 1n, Lg.St.reg(st, Mc.R.free()), hnfn)))
    +hc1_a = Equal.trans(Bool, dec.fd1_agree(Hp.Chs.nodes(chs, m0), m0, Lg.St.cells(st3)), dec.fd1_agree(Hp.Chs.nodes(chs, m0), m0, m2), True{},
      Equal.cong(Cr.Cir.Cells, Bool, z => dec.fd1_agree(Hp.Chs.nodes(chs, m0), m0, z), Lg.St.cells(st3), m2, em2),
      dec.fd1_agree_trans(Hp.Chs.nodes(chs, m0), m0, m1, m2,
        dec.fd1_agree_store0(Hp.Chs.nodes(chs, m0), m0, o, Mc.K.free()),
        dec.fd1_agree_store_out(Hp.Chs.nodes(chs, m0), m1, o, 1n, Lg.St.reg(st, Mc.R.free()), hncn)))
    +him = Equal.trans(Bool, dec.ImAgree(Hp.Cx.im(x), m0, Lg.St.cells(st3)), dec.ImAgree(Hp.Cx.im(x), m0, m2), True{},
      Equal.cong(Cr.Cir.Cells, Bool, z => dec.ImAgree(Hp.Cx.im(x), m0, z), Lg.St.cells(st3), m2, em2),
      dec.im_agree_trans(Hp.Cx.im(x), m0, m1, m2,
        dec.im_agree_store_own(x, st, o, 0n, Mc.K.free(), hfx, ho),
        dec.im_agree_store1(Hp.Cx.im(x), m1, o, Lg.St.reg(st, Mc.R.free()))))
    dec.rfc_frame(x, st, st3, L, rs, fs, chs, enx, efi, eim, esp, ha_h, ha_fn, ha_cn, hf1_a, hc1_a, him, hr1, hf1, hc1, hnbf1, hnbc1, hai1, G, k)))

def dec.tot_release(+st: Cr.Cir.State, +r: Nat, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hflt: {Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)) == True{} : Bool},
  -Q: Cr.Cir.State -> Type,
  hq: Q(R.Release.st(st, c))) -> Lg.Tot(Mc.M.release(r), st, 0n, Q, Lg.No):
  +s1 = Lg.St.store(st, 0n, c, Mc.K.free())
  +hr1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, r), Lg.Reg(st, r), Some{c}, Lg.reg.store(st, 0n, c, Mc.K.free(), r), hr)
  +hc1 = {(
    %Equal.sym(U32, Lg.St.image(s1), Lg.St.image(st), dec.st_image_store(st, 0n, c, Mc.K.free())) :
      {Cr.Cir.is_cell(c, _, Lg.St.first(s1), Lg.St.next(s1)) == True{} : Bool}
    %Equal.sym(U32, Lg.St.first(s1), Lg.St.first(st), dec.st_first_store(st, 0n, c, Mc.K.free())) :
      {Cr.Cir.is_cell(c, Lg.St.image(st), _, Lg.St.next(s1)) == True{} : Bool}
    %Equal.sym(U32, Lg.St.next(s1), Lg.St.next(st), Lg.next.store(st, 0n, c, Mc.K.free())) :
      {Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), _) == True{} : Bool}
    hc
  ) : {Lg.St.is_cell(s1, c) == True{} : Bool}}
  +hfr1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.free()), Lg.Reg(st, Mc.R.free()), Some{Lg.St.reg(st, Mc.R.free())},
    Lg.reg.store(st, 0n, c, Mc.K.free(), Mc.R.free()), Lg.reg.some(st, Mc.R.free(), hflt))
  +s2 = Lg.St.store(s1, 1n, c, Lg.St.reg(st, Mc.R.free()))
  +hr2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, r), Lg.Reg(s1, r), Some{c}, Lg.reg.store(s1, 1n, c, Lg.St.reg(st, Mc.R.free()), r), hr1)
  +hflt2 = Equal.trans(Bool, Nat.is_lt(Mc.R.free(), Lg.St.nregs(s2)), Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.free(), z), Lg.St.nregs(s2), Lg.St.nregs(st),
      Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), Lg.St.nregs(st),
        Lg.nregs.store(s1, 1n, c, Lg.St.reg(st, Mc.R.free())), Lg.nregs.store(st, 0n, c, Mc.K.free()))), hflt)
  Lg.tot.seq(Mc.M.st(0n, Mc.M.g(r), Mc.M.c(Mc.K.free())),
    Cr.Cir.Stmt.seq{Mc.M.st(1n, Mc.M.g(r), Mc.M.g(Mc.R.free())), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.free(), Mc.M.g(r)), Cr.Cir.Stmt.nop{}}},
    st, 0n, Q, Lg.No,
    dec.tot_store(0n, Mc.M.g(r), Mc.M.c(Mc.K.free()), st,
      t => Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.st(1n, Mc.M.g(r), Mc.M.g(Mc.R.free())), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.free(), Mc.M.g(r)), Cr.Cir.Stmt.nop{}}}, t, 0n, Q, Lg.No),
      c, Mc.K.free(), hr, {==}, hc,
      Lg.tot.seq(Mc.M.st(1n, Mc.M.g(r), Mc.M.g(Mc.R.free())), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.free(), Mc.M.g(r)), Cr.Cir.Stmt.nop{}}, s1, 0n, Q, Lg.No,
        dec.tot_store(1n, Mc.M.g(r), Mc.M.g(Mc.R.free()), s1,
          t => Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.free(), Mc.M.g(r)), Cr.Cir.Stmt.nop{}}, t, 0n, Q, Lg.No),
          c, Lg.St.reg(st, Mc.R.free()), hr1, hfr1, hc1,
          Lg.tot.seq(Mc.M.set(Mc.R.free(), Mc.M.g(r)), Cr.Cir.Stmt.nop{}, s2, 0n, Q, Lg.No,
            dec.tot_set(Mc.R.free(), Mc.M.g(r), s2, t => Lg.Tot(Cr.Cir.Stmt.nop{}, t, 0n, Q, Lg.No),
              c, hr2, hflt2, dec.tot_nop(R.Release.st(st, c), Q, hq)))))))

# ==============================================================================
# Section 3D: PartInv transitions, free_part_spec, while_loop, dec_hd, dec.spec
# ==============================================================================

def dec.live_sub_app_l(xs: List<&2, U32>, +ys: List<&2, U32>) ->
  {R.Live.sub(xs, List.append(&2, U32, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case Con{+h, +t}:
      K.bool.and_i(K.Mem(Con{h, List.append(&2, U32, t, ys)}, h), R.Live.sub(t, Con{h, List.append(&2, U32, t, ys)}),
        K.bool.or_l(U32.is_eq(h, h), K.Mem(List.append(&2, U32, t, ys), h), dec.u32_eq_refl(h)),
        dec.live_sub_con_r(t, h, List.append(&2, U32, t, ys), dec.live_sub_app_l(t, ys)))

def dec.v_in_is_cell(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +A: List<&2, U32>, +u: U32,
  +hrm: {Hp.Room(x, st, A) == True{} : Bool},
  +hsub: {R.Live.sub(L, A) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, u) == True{} : Bool}) -> {Lg.St.is_cell(st, u) == True{} : Bool}:
  +hfx = K.bool.and_r(Hp.Part(x, st, A), Hp.Fix(x, st), hrm)
  dec.or_elim(K.Mem(L, u), Hp.V.img(x, Lg.St.cells(st), u), {Lg.St.is_cell(st, u) == True{} : Bool}, hin,
    hm => dec.fix_own_is_cell(x, st, u, hfx, dec.room_own_mem(x, st, A, u, hrm, dec.live_sub_mem(L, A, u, hsub, hm))),
    hi => dec.fix_img_is_cell(x, st, u, hfx, hi))

def dec.part_inv_set_dk(+x: Hp.Cx, +st0: Cr.Cir.State, +L0: List<&2, U32>, +D_ext: List<&2, U32>,
  +c: U32, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +aq: U32, +mk: U32, +dk: U32, +rem2: List<&2, U32>, +n: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +D: List<&2, U32>,
  inv: dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, Con{dk, rem2}, n, st, L, D>,
  +hst: {Hp.Fl(Lg.St.cells(st), dk, Mc.F.static()) == True{} : Bool}) ->
  dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, Lg.St.set(st, Mc.R.dk(), dk), L, D>:
  match inv:
    case dec.PartInv{+hrm, +hraq, +hram, +hfl, +hact, +hd_cells, +hnoref, +hcnt, +hap, +hclo, +hrem_in,
      +hrts, +hfrs, +hchs, +hai, +hnbf, +hnbc, +eheld, +hsub, +hlen, +hagr, +him, +himga, +hsame,
      +enx, +hstat, +hvstat, +haq_cells, +haq_ct, +emk, +emeas}:
      +st1 = Lg.St.set(st, Mc.R.dk(), dk)
      +LD = List.append(&2, U32, L, D)
      +hfx = K.bool.and_r(Hp.Part(x, st, Con{aq, List.append(&2, U32, LD, D_ext)}), Hp.Fix(x, st), hrm)
      +hdk_lt = dec.fix_parts(x, st, hfx, {Nat.is_lt(Mc.R.dk(), Lg.St.nregs(st)) == True{} : Bool},
        _ => _ => _ => _ => _ => _ => hnr => _ => _ => _ =>
          Equal.trans(Bool, Nat.is_lt(Mc.R.dk(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.dk(), Mc.Mach.regs()), True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dk(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnr), {==}))
      +ec = Lg.cells.set(st, Mc.R.dk(), dk)
      +enx1 = Lg.next.set(st, Mc.R.dk(), dk)
      +hrm1 = dec.room_set(x, st, Con{aq, List.append(&2, U32, LD, D_ext)}, Mc.R.dk(), dk, hrm, {==}, {==})
      +hraq1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.aq()), Lg.Reg(st, Mc.R.aq()), Some{aq},
        dec.reg_set_ne(st, Mc.R.dk(), dk, Mc.R.aq(), hdk_lt, {==}), hraq)
      +hram1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.am()), Lg.Reg(st, Mc.R.am()), Some{mk},
        dec.reg_set_ne(st, Mc.R.dk(), dk, Mc.R.am(), hdk_lt, {==}), hram)
      +hfl1 = {(
        %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st1), Lg.St.cells(st), ec) :
          {dec.FlList(D, _, Lg.St.reg(st1, Mc.R.fl())) == True{} : Bool}
        %Equal.sym(U32, Lg.St.reg(st1, Mc.R.fl()), Lg.St.reg(st, Mc.R.fl()), dec.st_reg_set_ne(st, Mc.R.dk(), dk, Mc.R.fl(), hdk_lt, {==})) :
          {dec.FlList(D, Lg.St.cells(st), _) == True{} : Bool}
        hfl
      ) : {dec.FlList(D, Lg.St.cells(st1), Lg.St.reg(st1, Mc.R.fl())) == True{} : Bool}}
      +hact1 = Equal.trans(Bool, dec.AllCounted(D, Lg.St.cells(st1)), dec.AllCounted(D, Lg.St.cells(st)), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.AllCounted(D, z), Lg.St.cells(st1), Lg.St.cells(st), ec), hact)
      +hnoref1 = Equal.trans(Bool, dec.NoRefRem(D, LD, rem2, Lg.St.cells(st1), rs), dec.NoRefRem(D, LD, rem2, Lg.St.cells(st), rs), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.NoRefRem(D, LD, rem2, z, rs), Lg.St.cells(st1), Lg.St.cells(st), ec),
        dec.noref_rem_tail(D, LD, dk, rem2, Lg.St.cells(st), rs, hnoref))
      +hcnt1 = Equal.trans(Bool, dec.CntRem(L, LD, rem2, Lg.St.cells(st1), rs), dec.CntRem(L, LD, rem2, Lg.St.cells(st), rs), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.CntRem(L, LD, rem2, z, rs), Lg.St.cells(st1), Lg.St.cells(st), ec),
        dec.cnt_rem_static_tail(L, LD, dk, rem2, Lg.St.cells(st), rs, hst, hcnt))
      +hap1 = Equal.trans(Bool, dec.all_pos(L, Lg.St.cells(st1)), dec.all_pos(L, Lg.St.cells(st)), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.all_pos(L, z), Lg.St.cells(st1), Lg.St.cells(st), ec), hap)
      +him_st = Equal.trans(Bool, dec.ImAgree(Hp.Cx.im(x), Lg.St.cells(st), Lg.St.cells(st1)),
        dec.ImAgree(Hp.Cx.im(x), Lg.St.cells(st), Lg.St.cells(st)), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.ImAgree(Hp.Cx.im(x), Lg.St.cells(st), z), Lg.St.cells(st1), Lg.St.cells(st), ec),
        dec.im_agree_refl(Hp.Cx.im(x), Lg.St.cells(st)))
      +hclo1 = dec.clo_go_agree(LD, x, st, st1, L,
        Equal.trans(Bool, Hp.Agree(LD, Lg.St.cells(st), Lg.St.cells(st1)), Hp.Agree(LD, Lg.St.cells(st), Lg.St.cells(st)), True{},
          Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(LD, Lg.St.cells(st), z), Lg.St.cells(st1), Lg.St.cells(st), ec), Hp.agree.refl(LD, Lg.St.cells(st))),
        him_st, hclo)
      +hrem_in1 = Equal.trans(Bool, Hp.V.all.in(rem2, x, st1, L), Hp.V.all.in(rem2, x, st, L), True{},
        dec.im_agree_v_all_in(rem2, x, st, st1, L, him_st),
        K.bool.and_r(Hp.V.in(x, st, L, dk), Hp.V.all.in(rem2, x, st, L), hrem_in))
      +hagr1 = Equal.trans(Bool, Hp.Agree(Con{aq, LD}, Lg.St.cells(st0), Lg.St.cells(st1)), Hp.Agree(Con{aq, LD}, Lg.St.cells(st0), Lg.St.cells(st)), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Con{aq, LD}, Lg.St.cells(st0), z), Lg.St.cells(st1), Lg.St.cells(st), ec), hagr)
      +him1 = Equal.trans(Bool, dec.ImAgree(Hp.Cx.im(x), Lg.St.cells(st0), Lg.St.cells(st1)), dec.ImAgree(Hp.Cx.im(x), Lg.St.cells(st0), Lg.St.cells(st)), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.ImAgree(Hp.Cx.im(x), Lg.St.cells(st0), z), Lg.St.cells(st1), Lg.St.cells(st), ec), him)
      +himga1 = Equal.trans(Bool, I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st1)), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => I.ImgOK.agree(x, Lg.St.cells(st0), z), Lg.St.cells(st1), Lg.St.cells(st), ec), himga)
      +hsame1 = dec.same_trans(st0, st, st1, Mc.M.dec.scr(), hsame, dec.same_set(st, Mc.R.dk(), dk, Mc.M.dec.scr(), {==}))
      +enx_tot = Equal.trans(U32, Lg.St.next(st1), Lg.St.next(st), Lg.St.next(st0), enx1, enx)
      +hstat1 = Equal.trans(Bool, Nat.is_le(R.Stat(st1), R.Stat(st0)), Nat.is_le(R.Stat(st), R.Stat(st0)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, R.Stat(st0)), R.Stat(st1), R.Stat(st), dec.stat_set(st, Mc.R.dk(), dk)), hstat)
      +hvstat1 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(L, Lg.St.cells(st1)), 6144n), Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => Nat.is_le(Hp.V.stat(L, z), 6144n), Lg.St.cells(st1), Lg.St.cells(st), ec), hvstat)
      +haq_ct1 = Equal.trans(Bool, Hp.V.counted(Lg.St.cells(st1), aq), Hp.V.counted(Lg.St.cells(st), aq), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => Hp.V.counted(z, aq), Lg.St.cells(st1), Lg.St.cells(st), ec), haq_ct)
      dec.rfc_set(x, st, L, rs, fs, chs, Mc.R.dk(), dk, hdk_lt, {==}, hrts, hfrs, hchs, hnbf, hnbc, hai,
        dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st1, L, D>,
        hr2 => hf2 => hc2 => eh1 => hnbf2 => hnbc2 => hai2 =>
          dec.PartInv{hrm1, hraq1, hram1, hfl1, hact1, hd_cells, hnoref1, hcnt1, hap1, hclo1, hrem_in1,
            hr2, hf2, hc2, hai2, hnbf2, hnbc2,
            Equal.trans(List<&2, U32>, Hp.V.held(st1, rs, fs, chs), Hp.V.held(st, rs, fs, chs), Hp.V.held(st0, rs, fs, chs), eh1, eheld),
            hsub, hlen, hagr1, him1, himga1, hsame1, enx_tot, hstat1, hvstat1, haq_cells, haq_ct1, emk, emeas})

def dec.part_inv_dec_pos(+x: Hp.Cx, +st0: Cr.Cir.State, +L0: List<&2, U32>, +D_ext: List<&2, U32>,
  +c: U32, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +aq: U32, +mk: U32, +dk: U32, +rem2: List<&2, U32>, +n: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +D: List<&2, U32>, +rc: U32,
  inv: dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, Con{dk, rem2}, n, st, L, D>,
  +hmem_dk: {K.Mem(L, dk) == True{} : Bool},
  +hlt_dk: {U32.is_lt(Hp.Tg(Lg.St.cells(st), dk), 19) == True{} : Bool},
  +erc: {U32.to_nat(rc) == Nat.add(Nat.add(Hp.V.refs(List.append(&2, U32, L, D), Lg.St.cells(st), dk), Hp.V.occ(rem2, dk)), Hp.Rt.count(rs, dk)) : Nat},
  +hnz_rc: {U32.is_zero(rc) == False{} : Bool}) ->
  dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n,
    Lg.St.store(Lg.St.set(Lg.St.set(st, Mc.R.dk(), dk), Mc.R.dr(), rc), 1n, dk, rc), L, D>:
  match inv:
    case dec.PartInv{+hrm, +hraq, +hram, +hfl, +hact, +hd_cells, +hnoref, +hcnt, +hap, +hclo, +hrem_in,
      +hrts, +hfrs, +hchs, +hai, +hnbf, +hnbc, +eheld, +hsub, +hlen, +hagr, +him, +himga, +hsame,
      +enx, +hstat, +hvstat, +haq_cells, +haq_ct, +emk, +emeas}:
      +LD = List.append(&2, U32, L, D)
      +A = {Con{aq, List.append(&2, U32, LD, D_ext)} : List<&2, U32>}
      +st_a = Lg.St.set(st, Mc.R.dk(), dk)
      +st_b = Lg.St.set(st_a, Mc.R.dr(), rc)
      +st_c = Lg.St.store(st_b, 1n, dk, rc)
      +m = Lg.St.cells(st)
      +m_c = Cr.Cir.Cells.set(m, dk, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, dk), rc))
      +ec_a = Lg.cells.set(st, Mc.R.dk(), dk)
      +ec_b = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st_b), Lg.St.cells(st_a), m, Lg.cells.set(st_a, Mc.R.dr(), rc), ec_a)
      +ec_c = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st_c),
        Cr.Cir.Cells.set(Lg.St.cells(st_b), dk, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(st_b), dk), rc)), m_c,
        Lg.cells.store(st_b, 1n, dk, rc),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, dk, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(z, dk), rc)), Lg.St.cells(st_b), m, ec_b))
      +enx_a = Lg.next.set(st, Mc.R.dk(), dk)
      +enx_b = Equal.trans(U32, Lg.St.next(st_b), Lg.St.next(st_a), Lg.St.next(st), Lg.next.set(st_a, Mc.R.dr(), rc), enx_a)
      +enx_c = Equal.trans(U32, Lg.St.next(st_c), Lg.St.next(st_b), Lg.St.next(st), Lg.next.store(st_b, 1n, dk, rc), enx_b)
      +hfx = K.bool.and_r(Hp.Part(x, st, A), Hp.Fix(x, st), hrm)
      +hnr = dec.fix_parts(x, st, hfx, {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}, _ => _ => _ => _ => _ => _ => h => _ => _ => _ => h)
      +hdk_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.dk(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.dk(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dk(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnr), {==})
      +hdr_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.dr(), Lg.St.nregs(st_a)), Nat.is_lt(Mc.R.dr(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dr(), z), Lg.St.nregs(st_a), Mc.Mach.regs(),
          Equal.trans(Nat, Lg.St.nregs(st_a), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.dk(), dk), hnr)), {==})
      +hm_ld = Equal.trans(Bool, K.Mem(LD, dk), Bool.or(K.Mem(L, dk), K.Mem(D, dk)), True{}, dec.mem_app(L, D, dk), K.bool.or_l(K.Mem(L, dk), K.Mem(D, dk), hmem_dk))
      +hm_A = K.bool.or_r(U32.is_eq(aq, dk), K.Mem(List.append(&2, U32, LD, D_ext), dk),
        Equal.trans(Bool, K.Mem(List.append(&2, U32, LD, D_ext), dk), Bool.or(K.Mem(LD, dk), K.Mem(D_ext, dk)), True{},
          dec.mem_app(LD, D_ext, dk), K.bool.or_l(K.Mem(LD, dk), K.Mem(D_ext, dk), hm_ld)))
      +hrm_c = dec.room_store1_in(x, st_b, A, dk, rc,
        dec.room_set(x, st_a, A, Mc.R.dr(), rc, dec.room_set(x, st, A, Mc.R.dk(), dk, hrm, {==}, {==}), {==}, {==}), hm_A)
      +hraq_c = Equal.trans(Maybe<&2, U32>, Lg.Reg(st_c, Mc.R.aq()), Lg.Reg(st_b, Mc.R.aq()), Some{aq}, Lg.reg.store(st_b, 1n, dk, rc, Mc.R.aq()),
        Equal.trans(Maybe<&2, U32>, Lg.Reg(st_b, Mc.R.aq()), Lg.Reg(st_a, Mc.R.aq()), Some{aq}, dec.reg_set_ne(st_a, Mc.R.dr(), rc, Mc.R.aq(), hdr_lt, {==}),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(st_a, Mc.R.aq()), Lg.Reg(st, Mc.R.aq()), Some{aq}, dec.reg_set_ne(st, Mc.R.dk(), dk, Mc.R.aq(), hdk_lt, {==}), hraq)))
      +hram_c = Equal.trans(Maybe<&2, U32>, Lg.Reg(st_c, Mc.R.am()), Lg.Reg(st_b, Mc.R.am()), Some{mk}, Lg.reg.store(st_b, 1n, dk, rc, Mc.R.am()),
        Equal.trans(Maybe<&2, U32>, Lg.Reg(st_b, Mc.R.am()), Lg.Reg(st_a, Mc.R.am()), Some{mk}, dec.reg_set_ne(st_a, Mc.R.dr(), rc, Mc.R.am(), hdr_lt, {==}),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(st_a, Mc.R.am()), Lg.Reg(st, Mc.R.am()), Some{mk}, dec.reg_set_ne(st, Mc.R.dk(), dk, Mc.R.am(), hdk_lt, {==}), hram)))
      +efl_c = Equal.trans(U32, Lg.St.reg(st_c, Mc.R.fl()), Lg.St.reg(st_b, Mc.R.fl()), Lg.St.reg(st, Mc.R.fl()), dec.st_reg_store(st_b, 1n, dk, rc, Mc.R.fl()),
        Equal.trans(U32, Lg.St.reg(st_b, Mc.R.fl()), Lg.St.reg(st_a, Mc.R.fl()), Lg.St.reg(st, Mc.R.fl()), dec.st_reg_set_ne(st_a, Mc.R.dr(), rc, Mc.R.fl(), hdr_lt, {==}),
          dec.st_reg_set_ne(st, Mc.R.dk(), dk, Mc.R.fl(), hdk_lt, {==})))
      +hnd_ld = dec.nodup_app_l(LD, D_ext, K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, LD, D_ext), aq)), Hp.V.nodup(List.append(&2, U32, LD, D_ext)), dec.room_nodup(x, st, A, hrm)))
      +hnm_d = dec.disj_mem(L, D, dk, dec.nodup_app_disj(L, D, hnd_ld), hmem_dk)
      +hfl_c = {(
        %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st_c), m_c, ec_c) : {dec.FlList(D, _, Lg.St.reg(st_c, Mc.R.fl())) == True{} : Bool}
        %Equal.sym(U32, Lg.St.reg(st_c, Mc.R.fl()), Lg.St.reg(st, Mc.R.fl()), efl_c) : {dec.FlList(D, m_c, _) == True{} : Bool}
        dec.fl_list_agree(D, m, m_c, Lg.St.reg(st, Mc.R.fl()), dec.fd1_agree_store_out(D, m, dk, 1n, rc, hnm_d), hfl)
      ) : {dec.FlList(D, Lg.St.cells(st_c), Lg.St.reg(st_c, Mc.R.fl())) == True{} : Bool}}
      +hact_c = Equal.trans(Bool, dec.AllCounted(D, Lg.St.cells(st_c)), dec.AllCounted(D, m_c), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.AllCounted(D, z), Lg.St.cells(st_c), m_c, ec_c),
        dec.all_counted_agree(D, m, m_c, Hp.agree.store1(D, m, dk, rc), hact))
      +hnoref_c = Equal.trans(Bool, dec.NoRefRem(D, LD, rem2, Lg.St.cells(st_c), rs), dec.NoRefRem(D, LD, rem2, m_c, rs), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.NoRefRem(D, LD, rem2, z, rs), Lg.St.cells(st_c), m_c, ec_c),
        dec.noref_rem_agree(D, LD, rem2, m, m_c, rs, Hp.agree.store1(LD, m, dk, rc), dec.noref_rem_tail(D, LD, dk, rem2, m, rs, hnoref)))
      +hcnt_c = Equal.trans(Bool, dec.CntRem(L, LD, rem2, Lg.St.cells(st_c), rs), dec.CntRem(L, LD, rem2, m_c, rs), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.CntRem(L, LD, rem2, z, rs), Lg.St.cells(st_c), m_c, ec_c),
        dec.cnt_rem_store1_dec(L, LD, dk, rem2, m, rc, rs, erc, hcnt))
      +hap_c = Equal.trans(Bool, dec.all_pos(L, Lg.St.cells(st_c)), dec.all_pos(L, m_c), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.all_pos(L, z), Lg.St.cells(st_c), m_c, ec_c),
        dec.all_pos_store1(L, m, dk, rc, hnz_rc, hap))
      +him_st = Equal.trans(Bool, dec.ImAgree(Hp.Cx.im(x), m, Lg.St.cells(st_c)), dec.ImAgree(Hp.Cx.im(x), m, m_c), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.ImAgree(Hp.Cx.im(x), m, z), Lg.St.cells(st_c), m_c, ec_c), dec.im_agree_store1(Hp.Cx.im(x), m, dk, rc))
      +hclo_c = dec.clo_go_agree(LD, x, st, st_c, L,
        Equal.trans(Bool, Hp.Agree(LD, m, Lg.St.cells(st_c)), Hp.Agree(LD, m, m_c), True{},
          Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(LD, m, z), Lg.St.cells(st_c), m_c, ec_c), Hp.agree.store1(LD, m, dk, rc)),
        him_st, hclo)
      +hrem_in_c = Equal.trans(Bool, Hp.V.all.in(rem2, x, st_c, L), Hp.V.all.in(rem2, x, st, L), True{},
        dec.im_agree_v_all_in(rem2, x, st, st_c, L, him_st),
        K.bool.and_r(Hp.V.in(x, st, L, dk), Hp.V.all.in(rem2, x, st, L), hrem_in))
      +hagr_c = Hp.agree.trans(Con{aq, LD}, Lg.St.cells(st0), m, Lg.St.cells(st_c), hagr,
        Equal.trans(Bool, Hp.Agree(Con{aq, LD}, m, Lg.St.cells(st_c)), Hp.Agree(Con{aq, LD}, m, m_c), True{},
          Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Con{aq, LD}, m, z), Lg.St.cells(st_c), m_c, ec_c), Hp.agree.store1(Con{aq, LD}, m, dk, rc)))
      +him_c = dec.im_agree_trans(Hp.Cx.im(x), Lg.St.cells(st0), m, Lg.St.cells(st_c), him, him_st)
      +hout1 = K.bool.or_l(Nat.is_eq(1n, 1n) || U32.is_lt(Hp.Cx.im(x), dk), U32.is_le(Mc.I.cache(), dk) && U32.is_lt(dk, Mc.I.table()),
        K.bool.or_l(Nat.is_eq(1n, 1n), U32.is_lt(Hp.Cx.im(x), dk), {==}))
      +himga_c = dec.img_agree_trans(x, Lg.St.cells(st0), m, Lg.St.cells(st_c), himga,
        Equal.trans(Bool, I.ImgOK.agree(x, m, Lg.St.cells(st_c)), I.ImgOK.agree(x, m, m_c), True{},
          Equal.cong(Cr.Cir.Cells, Bool, z => I.ImgOK.agree(x, m, z), Lg.St.cells(st_c), m_c, ec_c), I.img.store(x, m, dk, 1n, rc, hout1)))
      +hsame_c = dec.same_trans(st0, st, st_c, Mc.M.dec.scr(), hsame,
        dec.same_trans(st, st_a, st_c, Mc.M.dec.scr(), dec.same_set(st, Mc.R.dk(), dk, Mc.M.dec.scr(), {==}),
          dec.same_trans(st_a, st_b, st_c, Mc.M.dec.scr(), dec.same_set(st_a, Mc.R.dr(), rc, Mc.M.dec.scr(), {==}),
            dec.same_store(st_b, 1n, dk, rc, Mc.M.dec.scr()))))
      +estat_c = Equal.trans(Nat, R.Stat(st_c), R.Stat(st_b), R.Stat(st), dec.stat_store1(st_b, dk, rc),
        Equal.trans(Nat, R.Stat(st_b), R.Stat(st_a), R.Stat(st), dec.stat_set(st_a, Mc.R.dr(), rc), dec.stat_set(st, Mc.R.dk(), dk)))
      +hstat_c = Equal.trans(Bool, Nat.is_le(R.Stat(st_c), R.Stat(st0)), Nat.is_le(R.Stat(st), R.Stat(st0)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, R.Stat(st0)), R.Stat(st_c), R.Stat(st), estat_c), hstat)
      +hvstat_c = Equal.trans(Bool, Nat.is_le(Hp.V.stat(L, Lg.St.cells(st_c)), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(L, Lg.St.cells(st_c)), Hp.V.stat(L, m),
          dec.v_stat_agree(L, m, Lg.St.cells(st_c),
            Equal.trans(Bool, Hp.Agree(L, m, Lg.St.cells(st_c)), Hp.Agree(L, m, m_c), True{},
              Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(L, m, z), Lg.St.cells(st_c), m_c, ec_c), Hp.agree.store1(L, m, dk, rc)))), hvstat)
      +haq_ct_c = K.bool.and_l(Hp.V.counted(Lg.St.cells(st_c), aq), True{},
        dec.all_counted_agree([aq], m, Lg.St.cells(st_c),
          Equal.trans(Bool, Hp.Agree([aq], m, Lg.St.cells(st_c)), Hp.Agree([aq], m, m_c), True{},
            Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree([aq], m, z), Lg.St.cells(st_c), m_c, ec_c), Hp.agree.store1([aq], m, dk, rc)),
          K.bool.and_i(Hp.V.counted(m, aq), True{}, haq_ct, {==})))
      +hlt_b = Equal.trans(Bool, U32.is_lt(Hp.Tg(Lg.St.cells(st_b), dk), 19), U32.is_lt(Hp.Tg(m, dk), 19), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => U32.is_lt(Hp.Tg(z, dk), 19), Lg.St.cells(st_b), m, ec_b), hlt_dk)
      dec.rfc_set(x, st, L, rs, fs, chs, Mc.R.dk(), dk, hdk_lt, {==}, hrts, hfrs, hchs, hnbf, hnbc, hai,
        dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st_c, L, D>,
        hr_a => hf_a => hc_a => eh_a => hnbf_a => hnbc_a => hai_a =>
          dec.rfc_set(x, st_a, L, rs, fs, chs, Mc.R.dr(), rc, hdr_lt, {==}, hr_a, hf_a, hc_a, hnbf_a, hnbc_a, hai_a,
            dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st_c, L, D>,
            hr_b => hf_b => hc_b => eh_b => hnbf_b => hnbc_b => hai_b =>
              dec.rfc_store1_lt19(x, st_b, L, rs, fs, chs, dk, rc, hlt_b, hr_b, hf_b, hc_b, hnbf_b, hnbc_b, hai_b,
                dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st_c, L, D>,
                hr_c => hf_c => hc_c => eh_c => hnbf_c => hnbc_c => hai_c =>
                  dec.PartInv{hrm_c, hraq_c, hram_c, hfl_c, hact_c, hd_cells, hnoref_c, hcnt_c, hap_c, hclo_c, hrem_in_c,
                    hr_c, hf_c, hc_c, hai_c, hnbf_c, hnbc_c,
                    Equal.trans(List<&2, U32>, Hp.V.held(st_c, rs, fs, chs), Hp.V.held(st_b, rs, fs, chs), Hp.V.held(st0, rs, fs, chs), eh_c,
                      Equal.trans(List<&2, U32>, Hp.V.held(st_b, rs, fs, chs), Hp.V.held(st_a, rs, fs, chs), Hp.V.held(st0, rs, fs, chs), eh_b,
                        Equal.trans(List<&2, U32>, Hp.V.held(st_a, rs, fs, chs), Hp.V.held(st, rs, fs, chs), Hp.V.held(st0, rs, fs, chs), eh_a, eheld))),
                    hsub, hlen, hagr_c, him_c, himga_c, hsame_c,
                    Equal.trans(U32, Lg.St.next(st_c), Lg.St.next(st), Lg.St.next(st0), enx_c, enx),
                    hstat_c, hvstat_c, haq_cells, haq_ct_c, emk, emeas})))

def dec.part_inv_dec_zero.step(+x: Hp.Cx, +st0: Cr.Cir.State, +L0: List<&2, U32>, +D_ext: List<&2, U32>,
  +c: U32, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +aq: U32, +mk: U32, +dk: U32, +rem2: List<&2, U32>, +n: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +D: List<&2, U32>,
  inv: dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, Con{dk, rem2}, n, st, L, D>,
  +hmem_dk: {K.Mem(L, dk) == True{} : Bool},
  +hct_dk: {Hp.V.counted(Lg.St.cells(st), dk) == True{} : Bool},
  +hdk_cells: {K.Mem(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c), dk) == True{} : Bool},
  +ez_tot: {Nat.add(Nat.add(Hp.V.refs(List.append(&2, U32, L, D), Lg.St.cells(st), dk), Hp.V.occ(rem2, dk)), Hp.Rt.count(rs, dk)) == 0n : Nat}) ->
  dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n,
    Lg.St.set(Lg.St.store(Lg.St.store(Lg.St.set(Lg.St.set(st, Mc.R.dk(), dk), Mc.R.dr(), 0), 1n, dk, 0), 1n, dk, Lg.St.reg(st, Mc.R.fl())), Mc.R.fl(), dk),
    dec.rm(L, dk), Con{dk, D}>:
  match inv:
    case dec.PartInv{+hrm, +hraq, +hram, +hfl, +hact, +hd_cells, +hnoref, +hcnt, +hap, +hclo, +hrem_in,
      +hrts, +hfrs, +hchs, +hai, +hnbf, +hnbc, +eheld, +hsub, +hlen, +hagr, +him, +himga, +hsame,
      +enx, +hstat, +hvstat, +haq_cells, +haq_ct, +emk, +emeas}:
      +LD = List.append(&2, U32, L, D)
      +L2 = dec.rm(L, dk)
      +D2 = {Con{dk, D} : List<&2, U32>}
      +LD2 = List.append(&2, U32, L2, D2)
      +A = {Con{aq, List.append(&2, U32, LD, D_ext)} : List<&2, U32>}
      +A2 = {Con{aq, List.append(&2, U32, LD2, D_ext)} : List<&2, U32>}
      +fl0 = Lg.St.reg(st, Mc.R.fl())
      +st_a = Lg.St.set(st, Mc.R.dk(), dk)
      +st_b = Lg.St.set(st_a, Mc.R.dr(), 0)
      +st_c = Lg.St.store(st_b, 1n, dk, 0)
      +st_d = Lg.St.store(st_c, 1n, dk, fl0)
      +st_e = Lg.St.set(st_d, Mc.R.fl(), dk)
      +m = Lg.St.cells(st)
      +m_c = Cr.Cir.Cells.set(m, dk, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, dk), 0))
      +m_d = Cr.Cir.Cells.set(m_c, dk, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m_c, dk), fl0))
      +ec_a = Lg.cells.set(st, Mc.R.dk(), dk)
      +ec_b = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st_b), Lg.St.cells(st_a), m, Lg.cells.set(st_a, Mc.R.dr(), 0), ec_a)
      +ec_c = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st_c),
        Cr.Cir.Cells.set(Lg.St.cells(st_b), dk, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(st_b), dk), 0)), m_c,
        Lg.cells.store(st_b, 1n, dk, 0),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, dk, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(z, dk), 0)), Lg.St.cells(st_b), m, ec_b))
      +ec_d = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st_d),
        Cr.Cir.Cells.set(Lg.St.cells(st_c), dk, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(st_c), dk), fl0)), m_d,
        Lg.cells.store(st_c, 1n, dk, fl0),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, dk, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(z, dk), fl0)), Lg.St.cells(st_c), m_c, ec_c))
      +ec_e = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st_e), Lg.St.cells(st_d), m_d, Lg.cells.set(st_d, Mc.R.fl(), dk), ec_d)
      +enx_b = Equal.trans(U32, Lg.St.next(st_b), Lg.St.next(st_a), Lg.St.next(st), Lg.next.set(st_a, Mc.R.dr(), 0), Lg.next.set(st, Mc.R.dk(), dk))
      +enx_d = Equal.trans(U32, Lg.St.next(st_d), Lg.St.next(st_c), Lg.St.next(st), Lg.next.store(st_c, 1n, dk, fl0),
        Equal.trans(U32, Lg.St.next(st_c), Lg.St.next(st_b), Lg.St.next(st), Lg.next.store(st_b, 1n, dk, 0), enx_b))
      +enx_e = Equal.trans(U32, Lg.St.next(st_e), Lg.St.next(st_d), Lg.St.next(st), Lg.next.set(st_d, Mc.R.fl(), dk), enx_d)
      +hfx = K.bool.and_r(Hp.Part(x, st, A), Hp.Fix(x, st), hrm)
      +hnr = dec.fix_parts(x, st, hfx, {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}, _ => _ => _ => _ => _ => _ => h => _ => _ => _ => h)
      +hdk_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.dk(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.dk(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dk(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnr), {==})
      +hdr_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.dr(), Lg.St.nregs(st_a)), Nat.is_lt(Mc.R.dr(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dr(), z), Lg.St.nregs(st_a), Mc.Mach.regs(),
          Equal.trans(Nat, Lg.St.nregs(st_a), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.dk(), dk), hnr)), {==})
      +hnr_d = Equal.trans(Nat, Lg.St.nregs(st_d), Lg.St.nregs(st_c), Mc.Mach.regs(), Lg.nregs.store(st_c, 1n, dk, fl0),
        Equal.trans(Nat, Lg.St.nregs(st_c), Lg.St.nregs(st_b), Mc.Mach.regs(), Lg.nregs.store(st_b, 1n, dk, 0),
          Equal.trans(Nat, Lg.St.nregs(st_b), Lg.St.nregs(st_a), Mc.Mach.regs(), Lg.nregs.set(st_a, Mc.R.dr(), 0),
            Equal.trans(Nat, Lg.St.nregs(st_a), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.dk(), dk), hnr))))
      +hfl_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.fl(), Lg.St.nregs(st_d)), Nat.is_lt(Mc.R.fl(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.fl(), z), Lg.St.nregs(st_d), Mc.Mach.regs(), hnr_d), {==})
      +hm_ld = Equal.trans(Bool, K.Mem(LD, dk), Bool.or(K.Mem(L, dk), K.Mem(D, dk)), True{}, dec.mem_app(L, D, dk), K.bool.or_l(K.Mem(L, dk), K.Mem(D, dk), hmem_dk))
      +hm_A = K.bool.or_r(U32.is_eq(aq, dk), K.Mem(List.append(&2, U32, LD, D_ext), dk),
        Equal.trans(Bool, K.Mem(List.append(&2, U32, LD, D_ext), dk), Bool.or(K.Mem(LD, dk), K.Mem(D_ext, dk)), True{},
          dec.mem_app(LD, D_ext, dk), K.bool.or_l(K.Mem(LD, dk), K.Mem(D_ext, dk), hm_ld)))
      +hrm_e_old = dec.room_set(x, st_d, A, Mc.R.fl(), dk,
        dec.room_store1_in(x, st_c, A, dk, fl0,
          dec.room_store1_in(x, st_b, A, dk, 0,
            dec.room_set(x, st_a, A, Mc.R.dr(), 0, dec.room_set(x, st, A, Mc.R.dk(), dk, hrm, {==}, {==}), {==}, {==}), hm_A), hm_A), {==}, {==})
      +hrm_e = K.bool.and_i(Hp.Part(x, st_e, A2), Hp.Fix(x, st_e),
        Equal.trans(Bool, Hp.Part(x, st_e, A2), Hp.Part(x, st_e, Con{aq, List.append(&2, U32, L2, Con{dk, List.append(&2, U32, D, D_ext)})}), True{},
          Equal.cong(List<&2, U32>, Bool, z => Hp.Part(x, st_e, Con{aq, z}), List.append(&2, U32, LD2, D_ext),
            List.append(&2, U32, L2, Con{dk, List.append(&2, U32, D, D_ext)}), dec.app_assoc(U32, L2, D2, D_ext)),
          dec.part_move_con(x, st_e, aq, L, List.append(&2, U32, D, D_ext), dk,
            Equal.trans(Bool, Hp.Part(x, st_e, Con{aq, List.append(&2, U32, L, List.append(&2, U32, D, D_ext))}),
              Hp.Part(x, st_e, A), True{},
              Equal.cong(List<&2, U32>, Bool, z => Hp.Part(x, st_e, Con{aq, z}), List.append(&2, U32, L, List.append(&2, U32, D, D_ext)),
                List.append(&2, U32, LD, D_ext), Equal.sym(List<&2, U32>, List.append(&2, U32, LD, D_ext), List.append(&2, U32, L, List.append(&2, U32, D, D_ext)), dec.app_assoc(U32, L, D, D_ext))),
              K.bool.and_l(Hp.Part(x, st_e, A), Hp.Fix(x, st_e), hrm_e_old)), hmem_dk)),
        K.bool.and_r(Hp.Part(x, st_e, A), Hp.Fix(x, st_e), hrm_e_old))
      +hraq_e = Equal.trans(Maybe<&2, U32>, Lg.Reg(st_e, Mc.R.aq()), Lg.Reg(st_d, Mc.R.aq()), Some{aq}, dec.reg_set_ne(st_d, Mc.R.fl(), dk, Mc.R.aq(), hfl_lt, {==}),
        Equal.trans(Maybe<&2, U32>, Lg.Reg(st_d, Mc.R.aq()), Lg.Reg(st_c, Mc.R.aq()), Some{aq}, Lg.reg.store(st_c, 1n, dk, fl0, Mc.R.aq()),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(st_c, Mc.R.aq()), Lg.Reg(st_b, Mc.R.aq()), Some{aq}, Lg.reg.store(st_b, 1n, dk, 0, Mc.R.aq()),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(st_b, Mc.R.aq()), Lg.Reg(st_a, Mc.R.aq()), Some{aq}, dec.reg_set_ne(st_a, Mc.R.dr(), 0, Mc.R.aq(), hdr_lt, {==}),
              Equal.trans(Maybe<&2, U32>, Lg.Reg(st_a, Mc.R.aq()), Lg.Reg(st, Mc.R.aq()), Some{aq}, dec.reg_set_ne(st, Mc.R.dk(), dk, Mc.R.aq(), hdk_lt, {==}), hraq)))))
      +hram_e = Equal.trans(Maybe<&2, U32>, Lg.Reg(st_e, Mc.R.am()), Lg.Reg(st_d, Mc.R.am()), Some{mk}, dec.reg_set_ne(st_d, Mc.R.fl(), dk, Mc.R.am(), hfl_lt, {==}),
        Equal.trans(Maybe<&2, U32>, Lg.Reg(st_d, Mc.R.am()), Lg.Reg(st_c, Mc.R.am()), Some{mk}, Lg.reg.store(st_c, 1n, dk, fl0, Mc.R.am()),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(st_c, Mc.R.am()), Lg.Reg(st_b, Mc.R.am()), Some{mk}, Lg.reg.store(st_b, 1n, dk, 0, Mc.R.am()),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(st_b, Mc.R.am()), Lg.Reg(st_a, Mc.R.am()), Some{mk}, dec.reg_set_ne(st_a, Mc.R.dr(), 0, Mc.R.am(), hdr_lt, {==}),
              Equal.trans(Maybe<&2, U32>, Lg.Reg(st_a, Mc.R.am()), Lg.Reg(st, Mc.R.am()), Some{mk}, dec.reg_set_ne(st, Mc.R.dk(), dk, Mc.R.am(), hdk_lt, {==}), hram)))))
      +hnd_ld = dec.nodup_app_l(LD, D_ext, K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, LD, D_ext), aq)), Hp.V.nodup(List.append(&2, U32, LD, D_ext)), dec.room_nodup(x, st, A, hrm)))
      +hnd_L = dec.nodup_app_l(L, D, hnd_ld)
      +hnm_d = dec.disj_mem(L, D, dk, dec.nodup_app_disj(L, D, hnd_ld), hmem_dk)
      +hnm_L2 = dec.rm_mem_self(L, dk, hnd_L)
      +hnz_dk = dec.fix_own_nz(x, st, dk, hfx, dec.room_own_mem(x, st, A, dk, hrm, hm_A))
      +efl_e = dec.st_reg_set_same(st_d, Mc.R.fl(), dk, hfl_lt)
      +efd1_dk = dec.fd_store_same(m_c, dk, 1n, fl0, 1n, {==}, {==})
      +hfd1_d = dec.fd1_agree_trans(D, m, m_c, m_d, dec.fd1_agree_store_out(D, m, dk, 1n, 0, hnm_d), dec.fd1_agree_store_out(D, m_c, dk, 1n, fl0, hnm_d))
      +hfl_e = {(
        %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st_e), m_d, ec_e) : {dec.FlList(D2, _, Lg.St.reg(st_e, Mc.R.fl())) == True{} : Bool}
        %Equal.sym(U32, Lg.St.reg(st_e, Mc.R.fl()), dk, efl_e) : {dec.FlList(D2, m_d, _) == True{} : Bool}
        dec.and3_i(Bool.not(U32.is_zero(dk)), U32.is_eq(dk, dk), dec.FlList(D, m_d, Hp.Fd(1n, m_d, dk)),
          Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_zero(dk), False{}, hnz_dk), dec.u32_eq_refl(dk),
          Equal.trans(Bool, dec.FlList(D, m_d, Hp.Fd(1n, m_d, dk)), dec.FlList(D, m_d, fl0), True{},
            Equal.cong(U32, Bool, z => dec.FlList(D, m_d, z), Hp.Fd(1n, m_d, dk), fl0, efd1_dk),
            dec.fl_list_agree(D, m, m_d, fl0, hfd1_d, hfl)))
      ) : {dec.FlList(D2, Lg.St.cells(st_e), Lg.St.reg(st_e, Mc.R.fl())) == True{} : Bool}}
      +hagr_st_d2 = Hp.agree.trans(D2, m, m_c, m_d, Hp.agree.store1(D2, m, dk, 0), Hp.agree.store1(D2, m_c, dk, fl0))
      +hact_e = Equal.trans(Bool, dec.AllCounted(D2, Lg.St.cells(st_e)), dec.AllCounted(D2, m_d), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.AllCounted(D2, z), Lg.St.cells(st_e), m_d, ec_e),
        dec.all_counted_agree(D2, m, m_d, hagr_st_d2, K.bool.and_i(Hp.V.counted(m, dk), dec.AllCounted(D, m), hct_dk, hact)))
      +hd_cells_e = K.bool.and_i(K.Mem(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c), dk),
        R.Live.sub(D, Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c)), hdk_cells, hd_cells)
      +hagr_st_ld2 = Hp.agree.trans(LD2, m, m_c, m_d, Hp.agree.store1(LD2, m, dk, 0), Hp.agree.store1(LD2, m_c, dk, fl0))
      +hnoref_dk_m = Equal.trans(Bool,
        Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(LD2, m, dk), Hp.V.occ(rem2, dk)), Hp.Rt.count(rs, dk)), 0n),
        Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(LD, m, dk), Hp.V.occ(rem2, dk)), Hp.Rt.count(rs, dk)), 0n), True{},
        Equal.cong(Nat, Bool, z => Nat.is_eq(Nat.add(Nat.add(z, Hp.V.occ(rem2, dk)), Hp.Rt.count(rs, dk)), 0n),
          Hp.V.refs(LD2, m, dk), Hp.V.refs(LD, m, dk), dec.refs_move_ld(L, D, m, dk, dk, hmem_dk)),
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), Nat.add(Nat.add(Hp.V.refs(LD, m, dk), Hp.V.occ(rem2, dk)), Hp.Rt.count(rs, dk)), 0n, ez_tot))
      +hnoref_e = Equal.trans(Bool, dec.NoRefRem(D2, LD2, rem2, Lg.St.cells(st_e), rs), dec.NoRefRem(D2, LD2, rem2, m_d, rs), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.NoRefRem(D2, LD2, rem2, z, rs), Lg.St.cells(st_e), m_d, ec_e),
        dec.noref_rem_agree(D2, LD2, rem2, m, m_d, rs, hagr_st_ld2,
          K.bool.and_i(Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(LD2, m, dk), Hp.V.occ(rem2, dk)), Hp.Rt.count(rs, dk)), 0n),
            dec.NoRefRem(D, LD2, rem2, m, rs), hnoref_dk_m,
            dec.noref_rem_move(D, L, D, dk, rem2, m, rs, hmem_dk, dec.noref_rem_tail(D, LD, dk, rem2, m, rs, hnoref)))))
      +hcnt_L2_c = dec.cnt_rem_rm_cs(L, LD, rem2, m_c, rs, dk,
        dec.cnt_rem_store1_dec(L, LD, dk, rem2, m, 0, rs,
          Equal.sym(Nat, Nat.add(Nat.add(Hp.V.refs(LD, m, dk), Hp.V.occ(rem2, dk)), Hp.Rt.count(rs, dk)), 0n, ez_tot), hcnt))
      +hcnt_e = Equal.trans(Bool, dec.CntRem(L2, LD2, rem2, Lg.St.cells(st_e), rs), dec.CntRem(L2, LD2, rem2, m_d, rs), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.CntRem(L2, LD2, rem2, z, rs), Lg.St.cells(st_e), m_d, ec_e),
        dec.cnt_rem_agree(L2, LD2, rem2, m_c, m_d, rs, Hp.agree.store1(L2, m_c, dk, fl0),
          dec.fd1_agree_store_out(L2, m_c, dk, 1n, fl0, hnm_L2), Hp.agree.store1(LD2, m_c, dk, fl0),
          dec.cnt_rem_move_ld(L2, L, D, dk, rem2, m_c, rs, hmem_dk, hcnt_L2_c)))
      +hap_e = Equal.trans(Bool, dec.all_pos(L2, Lg.St.cells(st_e)), dec.all_pos(L2, m_d), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.all_pos(L2, z), Lg.St.cells(st_e), m_d, ec_e),
        dec.all_pos_store_out(L2, m_c, dk, 1n, fl0, hnm_L2,
          dec.all_pos_store_out(L2, m, dk, 1n, 0, hnm_L2, dec.all_pos_rm(L, m, dk, hap))))
      +ez_1 = dec.nat_zero_add_l(Nat.add(Hp.V.refs(LD, m, dk), Hp.V.occ(rem2, dk)), Hp.Rt.count(rs, dk), ez_tot)
      +ez_rt = dec.nat_zero_add_r(Nat.add(Hp.V.refs(LD, m, dk), Hp.V.occ(rem2, dk)), Hp.Rt.count(rs, dk), ez_tot)
      +ez_rf = dec.nat_zero_add_l(Hp.V.refs(LD, m, dk), Hp.V.occ(rem2, dk), ez_1)
      +ez_oc = dec.nat_zero_add_r(Hp.V.refs(LD, m, dk), Hp.V.occ(rem2, dk), ez_1)
      +ez_rf_L = dec.nat_zero_add_l(Hp.V.refs(L, m, dk), Hp.V.refs(D, m, dk),
        Equal.trans(Nat, Nat.add(Hp.V.refs(L, m, dk), Hp.V.refs(D, m, dk)), Hp.V.refs(LD, m, dk), 0n,
          Equal.sym(Nat, Hp.V.refs(LD, m, dk), Nat.add(Hp.V.refs(L, m, dk), Hp.V.refs(D, m, dk)), dec.refs_app(L, D, m, dk)), ez_rf))
      +hnm_rem2 = K.bool.case(K.Mem(rem2, dk), {K.Mem(rem2, dk) == False{} : Bool},
        hm => Empty.absurd({K.Mem(rem2, dk) == False{} : Bool},
          N.not_succ_le(0n, N.le_rw_r(1n, Hp.V.occ(rem2, dk), 0n, ez_oc, dec.v_occ_pos(rem2, dk, hm)))),
        hn => hn)
      +him_st = Equal.trans(Bool, dec.ImAgree(Hp.Cx.im(x), m, Lg.St.cells(st_e)), dec.ImAgree(Hp.Cx.im(x), m, m_d), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.ImAgree(Hp.Cx.im(x), m, z), Lg.St.cells(st_e), m_d, ec_e),
        dec.im_agree_trans(Hp.Cx.im(x), m, m_c, m_d, dec.im_agree_store1(Hp.Cx.im(x), m, dk, 0), dec.im_agree_store1(Hp.Cx.im(x), m_c, dk, fl0)))
      +hclo_e = dec.clo_go_agree(LD2, x, st, st_e, L2,
        Equal.trans(Bool, Hp.Agree(LD2, m, Lg.St.cells(st_e)), Hp.Agree(LD2, m, m_d), True{},
          Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(LD2, m, z), Lg.St.cells(st_e), m_d, ec_e), hagr_st_ld2),
        him_st, dec.clo_go_move(L, D, x, st, L2, dk, hmem_dk, dec.clo_go_rm_target(LD, x, st, L, dk, ez_rf, hclo)))
      +hrem_in_e = Equal.trans(Bool, Hp.V.all.in(rem2, x, st_e, L2), Hp.V.all.in(rem2, x, st, L2), True{},
        dec.im_agree_v_all_in(rem2, x, st, st_e, L2, him_st),
        dec.v_all_in_rm(rem2, x, st, L, dk, hnm_rem2, K.bool.and_r(Hp.V.in(x, st, L, dk), Hp.V.all.in(rem2, x, st, L), hrem_in)))
      +hlt_dk = dec.and3_1(U32.is_lt(Hp.Tg(m, dk), 19), Bool.not(Hp.Fl(m, dk, Mc.F.static())), Bool.not(Hp.Fl(m, dk, Mc.F.build())), hct_dk)
      +hns_dk = K.bool.not_t(Hp.Fl(m, dk, Mc.F.static()),
        dec.and3_2(U32.is_lt(Hp.Tg(m, dk), 19), Bool.not(Hp.Fl(m, dk, Mc.F.static())), Bool.not(Hp.Fl(m, dk, Mc.F.build())), hct_dk))
      +ez_L_rt = Equal.trans(Nat, Nat.add(Hp.V.refs(L, m, dk), Hp.Rt.count(rs, dk)), Nat.add(0n, 0n), 0n,
        Equal.trans(Nat, Nat.add(Hp.V.refs(L, m, dk), Hp.Rt.count(rs, dk)), Nat.add(0n, Hp.Rt.count(rs, dk)), Nat.add(0n, 0n),
          Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(rs, dk)), Hp.V.refs(L, m, dk), 0n, ez_rf_L),
          Equal.cong(Nat, Nat, z => Nat.add(0n, z), Hp.Rt.count(rs, dk), 0n, ez_rt)), {==})
      +hnm_held = dec.v_held_not_zero_ref(x, st, L, rs, fs, chs, dk, hfx, hrts, hfrs, hchs, hnbf, hnbc, hai, hlt_dk, hns_dk, ez_L_rt)
      +hai_L2 = dec.v_all_in_rm(Hp.V.held(st, rs, fs, chs), x, st, L, dk, hnm_held, hai)
      +hsub_e = K.bool.and_i(K.Mem(L0, aq), R.Live.sub(LD2, L0),
        K.bool.and_l(K.Mem(L0, aq), R.Live.sub(LD, L0), hsub),
        dec.live_sub_move(L, D, dk, L0, hmem_dk, K.bool.and_r(K.Mem(L0, aq), R.Live.sub(LD, L0), hsub)))
      +elen_ld = dec.len_move(L, D, dk, hmem_dk)
      +hlen_e = Equal.trans(Bool, Nat.is_le(1n+List.length(&2, U32, LD2), List.length(&2, U32, L0)),
        Nat.is_le(1n+List.length(&2, U32, LD), List.length(&2, U32, L0)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(1n+z, List.length(&2, U32, L0)), List.length(&2, U32, LD2), List.length(&2, U32, LD), elen_ld), hlen)
      +hagr_0_e = Hp.agree.trans(Con{aq, LD2}, Lg.St.cells(st0), m, Lg.St.cells(st_e),
        K.bool.and_i(Hp.V.same(Lg.St.cells(st0), m, aq), Hp.Agree(LD2, Lg.St.cells(st0), m),
          K.bool.and_l(Hp.V.same(Lg.St.cells(st0), m, aq), Hp.Agree(LD, Lg.St.cells(st0), m), hagr),
          dec.agree_move(L, D, dk, Lg.St.cells(st0), m, hmem_dk, K.bool.and_r(Hp.V.same(Lg.St.cells(st0), m, aq), Hp.Agree(LD, Lg.St.cells(st0), m), hagr))),
        Equal.trans(Bool, Hp.Agree(Con{aq, LD2}, m, Lg.St.cells(st_e)), Hp.Agree(Con{aq, LD2}, m, m_d), True{},
          Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Con{aq, LD2}, m, z), Lg.St.cells(st_e), m_d, ec_e),
          Hp.agree.trans(Con{aq, LD2}, m, m_c, m_d, Hp.agree.store1(Con{aq, LD2}, m, dk, 0), Hp.agree.store1(Con{aq, LD2}, m_c, dk, fl0))))
      +him_e = dec.im_agree_trans(Hp.Cx.im(x), Lg.St.cells(st0), m, Lg.St.cells(st_e), him, him_st)
      +hout1 = K.bool.or_l(Nat.is_eq(1n, 1n) || U32.is_lt(Hp.Cx.im(x), dk), U32.is_le(Mc.I.cache(), dk) && U32.is_lt(dk, Mc.I.table()),
        K.bool.or_l(Nat.is_eq(1n, 1n), U32.is_lt(Hp.Cx.im(x), dk), {==}))
      +himga_e = dec.img_agree_trans(x, Lg.St.cells(st0), m, Lg.St.cells(st_e), himga,
        Equal.trans(Bool, I.ImgOK.agree(x, m, Lg.St.cells(st_e)), I.ImgOK.agree(x, m, m_d), True{},
          Equal.cong(Cr.Cir.Cells, Bool, z => I.ImgOK.agree(x, m, z), Lg.St.cells(st_e), m_d, ec_e),
          dec.img_agree_trans(x, m, m_c, m_d, I.img.store(x, m, dk, 1n, 0, hout1), I.img.store(x, m_c, dk, 1n, fl0, hout1))))
      +hsame_e = dec.same_trans(st0, st, st_e, Mc.M.dec.scr(), hsame,
        dec.same_trans(st, st_a, st_e, Mc.M.dec.scr(), dec.same_set(st, Mc.R.dk(), dk, Mc.M.dec.scr(), {==}),
          dec.same_trans(st_a, st_b, st_e, Mc.M.dec.scr(), dec.same_set(st_a, Mc.R.dr(), 0, Mc.M.dec.scr(), {==}),
            dec.same_trans(st_b, st_c, st_e, Mc.M.dec.scr(), dec.same_store(st_b, 1n, dk, 0, Mc.M.dec.scr()),
              dec.same_trans(st_c, st_d, st_e, Mc.M.dec.scr(), dec.same_store(st_c, 1n, dk, fl0, Mc.M.dec.scr()),
                dec.same_set(st_d, Mc.R.fl(), dk, Mc.M.dec.scr(), {==}))))))
      +estat_e = Equal.trans(Nat, R.Stat(st_e), R.Stat(st_d), R.Stat(st), dec.stat_set(st_d, Mc.R.fl(), dk),
        Equal.trans(Nat, R.Stat(st_d), R.Stat(st_c), R.Stat(st), dec.stat_store1(st_c, dk, fl0),
          Equal.trans(Nat, R.Stat(st_c), R.Stat(st_b), R.Stat(st), dec.stat_store1(st_b, dk, 0),
            Equal.trans(Nat, R.Stat(st_b), R.Stat(st_a), R.Stat(st), dec.stat_set(st_a, Mc.R.dr(), 0), dec.stat_set(st, Mc.R.dk(), dk)))))
      +hstat_e = Equal.trans(Bool, Nat.is_le(R.Stat(st_e), R.Stat(st0)), Nat.is_le(R.Stat(st), R.Stat(st0)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, R.Stat(st0)), R.Stat(st_e), R.Stat(st), estat_e), hstat)
      +evstat = dec.v_stat_agree(L2, m, Lg.St.cells(st_e),
        Equal.trans(Bool, Hp.Agree(L2, m, Lg.St.cells(st_e)), Hp.Agree(L2, m, m_d), True{},
          Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(L2, m, z), Lg.St.cells(st_e), m_d, ec_e),
          Hp.agree.trans(L2, m, m_c, m_d, Hp.agree.store1(L2, m, dk, 0), Hp.agree.store1(L2, m_c, dk, fl0))))
      +hvstat_e = dec.fromT(Nat.is_le(Hp.V.stat(L2, Lg.St.cells(st_e)), 6144n),
        N.le_rw_l(Hp.V.stat(L2, m), Hp.V.stat(L2, Lg.St.cells(st_e)), 6144n,
          Equal.sym(Nat, Hp.V.stat(L2, Lg.St.cells(st_e)), Hp.V.stat(L2, m), evstat),
          N.le_trans(Hp.V.stat(L2, m), Hp.V.stat(L, m), 6144n, dec.v_stat_rm(L, m, dk), N.toLe(Hp.V.stat(L, m), 6144n, hvstat))))
      +haq_ct_e = K.bool.and_l(Hp.V.counted(Lg.St.cells(st_e), aq), True{},
        dec.all_counted_agree([aq], m, Lg.St.cells(st_e),
          Equal.trans(Bool, Hp.Agree([aq], m, Lg.St.cells(st_e)), Hp.Agree([aq], m, m_d), True{},
            Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree([aq], m, z), Lg.St.cells(st_e), m_d, ec_e),
            Hp.agree.trans([aq], m, m_c, m_d, Hp.agree.store1([aq], m, dk, 0), Hp.agree.store1([aq], m_c, dk, fl0))),
          K.bool.and_i(Hp.V.counted(m, aq), True{}, haq_ct, {==})))
      +hlt_b = Equal.trans(Bool, U32.is_lt(Hp.Tg(Lg.St.cells(st_b), dk), 19), U32.is_lt(Hp.Tg(m, dk), 19), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => U32.is_lt(Hp.Tg(z, dk), 19), Lg.St.cells(st_b), m, ec_b), hlt_dk)
      +hlt_c = Equal.trans(Bool, U32.is_lt(Hp.Tg(Lg.St.cells(st_c), dk), 19), U32.is_lt(Hp.Tg(m, dk), 19), True{},
        Equal.trans(Bool, U32.is_lt(Hp.Tg(Lg.St.cells(st_c), dk), 19), U32.is_lt(Hp.Tg(m_c, dk), 19), U32.is_lt(Hp.Tg(m, dk), 19),
          Equal.cong(Cr.Cir.Cells, Bool, z => U32.is_lt(Hp.Tg(z, dk), 19), Lg.St.cells(st_c), m_c, ec_c),
          Equal.cong(U32, Bool, f0 => U32.is_lt(U32.and(f0, 63), 19), Hp.Fd(0n, m_c, dk), Hp.Fd(0n, m, dk),
            dec.v_same_fd0(m, m_c, dk, K.bool.and_l(Hp.V.same(m, m_c, dk), True{}, Hp.agree.store1([dk], m, dk, 0))))), hlt_dk)
      dec.rfc_set(x, st, L2, rs, fs, chs, Mc.R.dk(), dk, hdk_lt, {==}, hrts, hfrs, hchs, hnbf, hnbc, hai_L2,
        dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st_e, L2, D2>,
        hr_a => hf_a => hc_a => eh_a => hnbf_a => hnbc_a => hai_a =>
          dec.rfc_set(x, st_a, L2, rs, fs, chs, Mc.R.dr(), 0, hdr_lt, {==}, hr_a, hf_a, hc_a, hnbf_a, hnbc_a, hai_a,
            dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st_e, L2, D2>,
            hr_b => hf_b => hc_b => eh_b => hnbf_b => hnbc_b => hai_b =>
              dec.rfc_store1_lt19(x, st_b, L2, rs, fs, chs, dk, 0, hlt_b, hr_b, hf_b, hc_b, hnbf_b, hnbc_b, hai_b,
                dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st_e, L2, D2>,
                hr_c => hf_c => hc_c => eh_c => hnbf_c => hnbc_c => hai_c =>
                  dec.rfc_store1_lt19(x, st_c, L2, rs, fs, chs, dk, fl0, hlt_c, hr_c, hf_c, hc_c, hnbf_c, hnbc_c, hai_c,
                    dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st_e, L2, D2>,
                    hr_d => hf_d => hc_d => eh_d => hnbf_d => hnbc_d => hai_d =>
                      dec.rfc_set(x, st_d, L2, rs, fs, chs, Mc.R.fl(), dk, hfl_lt, {==}, hr_d, hf_d, hc_d, hnbf_d, hnbc_d, hai_d,
                        dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st_e, L2, D2>,
                        hr_e => hf_e => hc_e => eh_e => hnbf_e => hnbc_e => hai_e =>
                          dec.PartInv{hrm_e, hraq_e, hram_e, hfl_e, hact_e, hd_cells_e, hnoref_e, hcnt_e, hap_e, hclo_e, hrem_in_e,
                            hr_e, hf_e, hc_e, hai_e, hnbf_e, hnbc_e,
                            Equal.trans(List<&2, U32>, Hp.V.held(st_e, rs, fs, chs), Hp.V.held(st_d, rs, fs, chs), Hp.V.held(st0, rs, fs, chs), eh_e,
                              Equal.trans(List<&2, U32>, Hp.V.held(st_d, rs, fs, chs), Hp.V.held(st_c, rs, fs, chs), Hp.V.held(st0, rs, fs, chs), eh_d,
                                Equal.trans(List<&2, U32>, Hp.V.held(st_c, rs, fs, chs), Hp.V.held(st_b, rs, fs, chs), Hp.V.held(st0, rs, fs, chs), eh_c,
                                  Equal.trans(List<&2, U32>, Hp.V.held(st_b, rs, fs, chs), Hp.V.held(st_a, rs, fs, chs), Hp.V.held(st0, rs, fs, chs), eh_b,
                                    Equal.trans(List<&2, U32>, Hp.V.held(st_a, rs, fs, chs), Hp.V.held(st, rs, fs, chs), Hp.V.held(st0, rs, fs, chs), eh_a, eheld))))),
                            hsub_e, hlen_e, hagr_0_e, him_e, himga_e, hsame_e,
                            Equal.trans(U32, Lg.St.next(st_e), Lg.St.next(st), Lg.St.next(st0), enx_e, enx),
                            hstat_e, hvstat_e, haq_cells, haq_ct_e, emk,
                            Equal.trans(Nat, List.length(&2, U32, LD2), List.length(&2, U32, LD), n, elen_ld, emeas)})))))

def dec.part_inv_dec_zero(+x: Hp.Cx, +st0: Cr.Cir.State, +L0: List<&2, U32>, +D_ext: List<&2, U32>,
  +c: U32, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +aq: U32, +mk: U32, +dk: U32, +rem2: List<&2, U32>, +n: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +D: List<&2, U32>, +rc: U32,
  inv: dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, Con{dk, rem2}, n, st, L, D>,
  +hmem_dk: {K.Mem(L, dk) == True{} : Bool},
  +hct_dk: {Hp.V.counted(Lg.St.cells(st), dk) == True{} : Bool},
  +hdk_cells: {K.Mem(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c), dk) == True{} : Bool},
  +erc: {U32.to_nat(rc) == Nat.add(Nat.add(Hp.V.refs(List.append(&2, U32, L, D), Lg.St.cells(st), dk), Hp.V.occ(rem2, dk)), Hp.Rt.count(rs, dk)) : Nat},
  +hz_rc: {U32.is_zero(rc) == True{} : Bool}) ->
  dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n,
    Lg.St.set(Lg.St.store(Lg.St.store(Lg.St.set(Lg.St.set(st, Mc.R.dk(), dk), Mc.R.dr(), rc), 1n, dk, rc), 1n, dk, Lg.St.reg(st, Mc.R.fl())), Mc.R.fl(), dk),
    dec.rm(L, dk), Con{dk, D}>:
  +ez_rc = K.u32.is_zero_t(rc, hz_rc)
  +ez_tot = Equal.trans(Nat, Nat.add(Nat.add(Hp.V.refs(List.append(&2, U32, L, D), Lg.St.cells(st), dk), Hp.V.occ(rem2, dk)), Hp.Rt.count(rs, dk)),
    U32.to_nat(rc), 0n,
    Equal.sym(Nat, U32.to_nat(rc), Nat.add(Nat.add(Hp.V.refs(List.append(&2, U32, L, D), Lg.St.cells(st), dk), Hp.V.occ(rem2, dk)), Hp.Rt.count(rs, dk)), erc),
    Equal.cong(U32, Nat, z => U32.to_nat(z), rc, 0, ez_rc))
  %Equal.sym(U32, rc, 0, ez_rc) :
    dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n,
      Lg.St.set(Lg.St.store(Lg.St.store(Lg.St.set(Lg.St.set(st, Mc.R.dk(), dk), Mc.R.dr(), _), 1n, dk, _), 1n, dk, Lg.St.reg(st, Mc.R.fl())), Mc.R.fl(), dk),
      dec.rm(L, dk), Con{dk, D}>
  dec.part_inv_dec_zero.step(x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, dk, rem2, n, st, L, D, inv, hmem_dk, hct_dk, hdk_cells, ez_tot)

def dec.free_part_nonstatic(+x: Hp.Cx, +st0: Cr.Cir.State, +L0: List<&2, U32>, +D_ext: List<&2, U32>,
  +c: U32, +d: Nat, +t_c: Bk.Term, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +aq: U32, +mk: U32, +dk: U32, +rem2: List<&2, U32>, +n: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +D: List<&2, U32>,
  +he_c: {Hp.V.tm(U32.to_nat(Lg.St.next(st0)), x, Lg.St.cells(st0), c, d) == Some{t_c} : Maybe<&2, Bk.Term>},
  inv: dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, Con{dk, rem2}, n, st, L, D>,
  +hptr_dk: {K.Mem(Hp.Ptrs(Lg.St.cells(st0), aq), dk) == True{} : Bool},
  +hns_dk: {Hp.Fl(Lg.St.cells(st), dk, Mc.F.static()) == False{} : Bool}) ->
  Lg.Tot(Mc.M.do([
      Mc.M.set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(Mc.R.dk())), Mc.M.c(1))),
      Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.dr())),
      Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
        Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())),
        Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))]))]),
    Lg.St.set(st, Mc.R.dk(), dk), 0n,
    st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No):
  match inv:
    case dec.PartInv{+hrm, +hraq, +hram, +hfl, +hact, +hd_cells, +hnoref, +hcnt, +hap, +hclo, +hrem_in,
      +hrts, +hfrs, +hchs, +hai, +hnbf, +hnbc, +eheld, +hsub, +hlen, +hagr, +him, +himga, +hsame,
      +enx, +hstat, +hvstat, +haq_cells, +haq_ct, +emk, +emeas}:
      +LD = List.append(&2, U32, L, D)
      +A = {Con{aq, List.append(&2, U32, LD, D_ext)} : List<&2, U32>}
      +m = Lg.St.cells(st)
      +m0 = Lg.St.cells(st0)
      +g = U32.to_nat(Lg.St.next(st0))
      +hfx = K.bool.and_r(Hp.Part(x, st, A), Hp.Fix(x, st), hrm)
      +hnr = dec.fix_parts(x, st, hfx, {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}, _ => _ => _ => _ => _ => _ => h => _ => _ => _ => h)
      +hin_dk = K.bool.and_l(Hp.V.in(x, st, L, dk), Hp.V.all.in(rem2, x, st, L), hrem_in)
      +hni_dk = Equal.trans(Bool, Hp.V.img(x, m, dk), Bool.and(Bool.not(U32.is_zero(dk)) && U32.is_le(dk, Hp.Cx.im(x)), False{}), False{},
        Equal.cong(Bool, Bool, z => Bool.and(Bool.not(U32.is_zero(dk)) && U32.is_le(dk, Hp.Cx.im(x)), z), Hp.Fl(m, dk, Mc.F.static()), False{}, hns_dk),
        dec.and_false_r(Bool.not(U32.is_zero(dk)) && U32.is_le(dk, Hp.Cx.im(x))))
      +hmem_dk = dec.or_fl_t(K.Mem(L, dk), Hp.V.img(x, m, dk), hni_dk, hin_dk)
      +hdk_cells = dec.v_cells_closed(g, x, m0, c, d, t_c, aq, dk, he_c, haq_cells, hptr_dk)
      +hagr_ld = K.bool.and_r(Hp.V.same(m0, m, aq), Hp.Agree(LD, m0, m), hagr)
      +hm_ld = Equal.trans(Bool, K.Mem(LD, dk), Bool.or(K.Mem(L, dk), K.Mem(D, dk)), True{}, dec.mem_app(L, D, dk), K.bool.or_l(K.Mem(L, dk), K.Mem(D, dk), hmem_dk))
      +e0_dk = dec.v_same_fd0(m0, m, dk, dec.agree_mem(LD, m0, m, dk, hagr_ld, hm_ld))
      +hct_dk = dec.tm_le_elim(g, x, m0, dk, Pg.Term.size(t_c), dec.v_cells_in_tm(g, x, m0, c, d, t_c, dk, he_c, hdk_cells),
        {Hp.V.counted(m, dk) == True{} : Bool},
        ddk => tdk => he_dk => _ => (
          +hlt0 = dec.v_tm_some_tg_lt19(g, x, m0, dk, ddk, tdk, he_dk)
          +hnb0 = dec.v_tm_some_nobuild(g, x, m0, dk, ddk, tdk, he_dk)
          +hlt = Equal.trans(Bool, U32.is_lt(Hp.Tg(m, dk), 19), U32.is_lt(Hp.Tg(m0, dk), 19), True{},
            Equal.cong(U32, Bool, f0 => U32.is_lt(U32.and(f0, 63), 19), Hp.Fd(0n, m, dk), Hp.Fd(0n, m0, dk), e0_dk), hlt0)
          +hnb = Equal.trans(Bool, Hp.Fl(m, dk, Mc.F.build()), Hp.Fl(m0, dk, Mc.F.build()), False{},
            Equal.cong(U32, Bool, f0 => U32.is_ne(U32.and(f0, Mc.F.build()), 0), Hp.Fd(0n, m, dk), Hp.Fd(0n, m0, dk), e0_dk), hnb0)
          dec.and3_i(U32.is_lt(Hp.Tg(m, dk), 19), Bool.not(Hp.Fl(m, dk, Mc.F.static())), Bool.not(Hp.Fl(m, dk, Mc.F.build())),
            hlt, Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m, dk, Mc.F.static()), False{}, hns_dk),
            Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m, dk, Mc.F.build()), False{}, hnb))))
      +hlt_dk = dec.and3_1(U32.is_lt(Hp.Tg(m, dk), 19), Bool.not(Hp.Fl(m, dk, Mc.F.static())), Bool.not(Hp.Fl(m, dk, Mc.F.build())), hct_dk)
      +ecnt_dk = dec.cnt_rem_mem(L, LD, Con{dk, rem2}, m, rs, dk, hcnt, hmem_dk, hct_dk)
      +eocc_dk = Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.V.occ(rem2, dk)), U32.is_eq(dk, dk), True{}, dec.u32_eq_refl(dk))
      +ecnt_s = Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m, dk)),
        Nat.add(Nat.add(Hp.V.refs(LD, m, dk), 1n+Hp.V.occ(rem2, dk)), Hp.Rt.count(rs, dk)),
        1n+Nat.add(Nat.add(Hp.V.refs(LD, m, dk), Hp.V.occ(rem2, dk)), Hp.Rt.count(rs, dk)),
        Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m, dk)),
          Nat.add(Nat.add(Hp.V.refs(LD, m, dk), Hp.V.occ(Con{dk, rem2}, dk)), Hp.Rt.count(rs, dk)),
          Nat.add(Nat.add(Hp.V.refs(LD, m, dk), 1n+Hp.V.occ(rem2, dk)), Hp.Rt.count(rs, dk)),
          ecnt_dk, Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Hp.V.refs(LD, m, dk), z), Hp.Rt.count(rs, dk)),
            Hp.V.occ(Con{dk, rem2}, dk), 1n+Hp.V.occ(rem2, dk), eocc_dk)),
        Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(rs, dk)),
          Nat.add(Hp.V.refs(LD, m, dk), 1n+Hp.V.occ(rem2, dk)), 1n+Nat.add(Hp.V.refs(LD, m, dk), Hp.V.occ(rem2, dk)),
          dec.nat_add_succ_r(Hp.V.refs(LD, m, dk), Hp.V.occ(rem2, dk))))
      +rc = U32.sub(Hp.Fd(1n, m, dk), 1)
      +erc = dec.u32_to_nat_sub1(Hp.Fd(1n, m, dk), Nat.add(Nat.add(Hp.V.refs(LD, m, dk), Hp.V.occ(rem2, dk)), Hp.Rt.count(rs, dk)), ecnt_s)
      +st_a = Lg.St.set(st, Mc.R.dk(), dk)
      +st_b = Lg.St.set(st_a, Mc.R.dr(), rc)
      +st_c = Lg.St.store(st_b, 1n, dk, rc)
      +st_d = Lg.St.store(st_c, 1n, dk, Lg.St.reg(st, Mc.R.fl()))
      +st_e = Lg.St.set(st_d, Mc.R.fl(), dk)
      +hdk_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.dk(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.dk(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dk(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnr), {==})
      +hdr_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.dr(), Lg.St.nregs(st_a)), Nat.is_lt(Mc.R.dr(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dr(), z), Lg.St.nregs(st_a), Mc.Mach.regs(),
          Equal.trans(Nat, Lg.St.nregs(st_a), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.dk(), dk), hnr)), {==})
      +hfl_lt_a = Equal.trans(Bool, Nat.is_lt(Mc.R.fl(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.fl(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.fl(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnr), {==})
      +hfl_lt_d = Equal.trans(Bool, Nat.is_lt(Mc.R.fl(), Lg.St.nregs(st_d)), Nat.is_lt(Mc.R.fl(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.fl(), z), Lg.St.nregs(st_d), Mc.Mach.regs(),
          Equal.trans(Nat, Lg.St.nregs(st_d), Lg.St.nregs(st_c), Mc.Mach.regs(), Lg.nregs.store(st_c, 1n, dk, Lg.St.reg(st, Mc.R.fl())),
            Equal.trans(Nat, Lg.St.nregs(st_c), Lg.St.nregs(st_b), Mc.Mach.regs(), Lg.nregs.store(st_b, 1n, dk, rc),
              Equal.trans(Nat, Lg.St.nregs(st_b), Lg.St.nregs(st_a), Mc.Mach.regs(), Lg.nregs.set(st_a, Mc.R.dr(), rc),
                Equal.trans(Nat, Lg.St.nregs(st_a), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.dk(), dk), hnr))))), {==})
      +hm_A = K.bool.or_r(U32.is_eq(aq, dk), K.Mem(List.append(&2, U32, LD, D_ext), dk),
        Equal.trans(Bool, K.Mem(List.append(&2, U32, LD, D_ext), dk), Bool.or(K.Mem(LD, dk), K.Mem(D_ext, dk)), True{},
          dec.mem_app(LD, D_ext, dk), K.bool.or_l(K.Mem(LD, dk), K.Mem(D_ext, dk), hm_ld)))
      +hc_dk = dec.fix_own_is_cell(x, st, dk, hfx, dec.room_own_mem(x, st, A, dk, hrm, hm_A))
      +hc_dk_a = {(
        %Equal.sym(U32, Lg.St.image(st_a), Lg.St.image(st), dec.st_image_set(st, Mc.R.dk(), dk)) :
          {Cr.Cir.is_cell(dk, _, Lg.St.first(st_a), Lg.St.next(st_a)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.first(st_a), Lg.St.first(st), dec.st_first_set(st, Mc.R.dk(), dk)) :
          {Cr.Cir.is_cell(dk, Lg.St.image(st), _, Lg.St.next(st_a)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.next(st_a), Lg.St.next(st), Lg.next.set(st, Mc.R.dk(), dk)) :
          {Cr.Cir.is_cell(dk, Lg.St.image(st), Lg.St.first(st), _) == True{} : Bool}
        hc_dk
      ) : {Lg.St.is_cell(st_a, dk) == True{} : Bool}}
      +hc_dk_b = {(
        %Equal.sym(U32, Lg.St.image(st_b), Lg.St.image(st_a), dec.st_image_set(st_a, Mc.R.dr(), rc)) :
          {Cr.Cir.is_cell(dk, _, Lg.St.first(st_b), Lg.St.next(st_b)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.first(st_b), Lg.St.first(st_a), dec.st_first_set(st_a, Mc.R.dr(), rc)) :
          {Cr.Cir.is_cell(dk, Lg.St.image(st_a), _, Lg.St.next(st_b)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.next(st_b), Lg.St.next(st_a), Lg.next.set(st_a, Mc.R.dr(), rc)) :
          {Cr.Cir.is_cell(dk, Lg.St.image(st_a), Lg.St.first(st_a), _) == True{} : Bool}
        hc_dk_a
      ) : {Lg.St.is_cell(st_b, dk) == True{} : Bool}}
      +hc_dk_c = {(
        %Equal.sym(U32, Lg.St.image(st_c), Lg.St.image(st_b), dec.st_image_store(st_b, 1n, dk, rc)) :
          {Cr.Cir.is_cell(dk, _, Lg.St.first(st_c), Lg.St.next(st_c)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.first(st_c), Lg.St.first(st_b), dec.st_first_store(st_b, 1n, dk, rc)) :
          {Cr.Cir.is_cell(dk, Lg.St.image(st_b), _, Lg.St.next(st_c)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.next(st_c), Lg.St.next(st_b), Lg.next.store(st_b, 1n, dk, rc)) :
          {Cr.Cir.is_cell(dk, Lg.St.image(st_b), Lg.St.first(st_b), _) == True{} : Bool}
        hc_dk_b
      ) : {Lg.St.is_cell(st_c, dk) == True{} : Bool}}
      +hr_dk_a = dec.reg_set_same(st, Mc.R.dk(), dk, hdk_lt)
      +hr_dk_b = Equal.trans(Maybe<&2, U32>, Lg.Reg(st_b, Mc.R.dk()), Lg.Reg(st_a, Mc.R.dk()), Some{dk}, dec.reg_set_ne(st_a, Mc.R.dr(), rc, Mc.R.dk(), hdr_lt, {==}), hr_dk_a)
      +hr_dr_b = dec.reg_set_same(st_a, Mc.R.dr(), rc, hdr_lt)
      +hr_dk_c = Equal.trans(Maybe<&2, U32>, Lg.Reg(st_c, Mc.R.dk()), Lg.Reg(st_b, Mc.R.dk()), Some{dk}, Lg.reg.store(st_b, 1n, dk, rc, Mc.R.dk()), hr_dk_b)
      +hr_dr_c = Equal.trans(Maybe<&2, U32>, Lg.Reg(st_c, Mc.R.dr()), Lg.Reg(st_b, Mc.R.dr()), Some{rc}, Lg.reg.store(st_b, 1n, dk, rc, Mc.R.dr()), hr_dr_b)
      +hr_fl_c = Equal.trans(Maybe<&2, U32>, Lg.Reg(st_c, Mc.R.fl()), Lg.Reg(st_b, Mc.R.fl()), Some{Lg.St.reg(st, Mc.R.fl())}, Lg.reg.store(st_b, 1n, dk, rc, Mc.R.fl()),
        Equal.trans(Maybe<&2, U32>, Lg.Reg(st_b, Mc.R.fl()), Lg.Reg(st_a, Mc.R.fl()), Some{Lg.St.reg(st, Mc.R.fl())}, dec.reg_set_ne(st_a, Mc.R.dr(), rc, Mc.R.fl(), hdr_lt, {==}),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(st_a, Mc.R.fl()), Lg.Reg(st, Mc.R.fl()), Some{Lg.St.reg(st, Mc.R.fl())}, dec.reg_set_ne(st, Mc.R.dk(), dk, Mc.R.fl(), hdk_lt, {==}),
            Lg.reg.some(st, Mc.R.fl(), hfl_lt_a))))
      +hr_dk_d = Equal.trans(Maybe<&2, U32>, Lg.Reg(st_d, Mc.R.dk()), Lg.Reg(st_c, Mc.R.dk()), Some{dk}, Lg.reg.store(st_c, 1n, dk, Lg.St.reg(st, Mc.R.fl()), Mc.R.dk()), hr_dk_c)
      +ev_sub = dec.eval_op(Wa.Wasm.Op.sub{}, Mc.M.f(1n, Mc.M.g(Mc.R.dk())), Mc.M.c(1), st_a, Hp.Fd(1n, m, dk), 1,
        Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(1n, Mc.M.g(Mc.R.dk())), st_a), Some{Hp.Fd(1n, Lg.St.cells(st_a), dk)}, Some{Hp.Fd(1n, m, dk)},
          dec.eval_field_g(1n, Mc.R.dk(), st_a, dk, hr_dk_a, hc_dk_a),
          Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(1n, z, dk)}, Lg.St.cells(st_a), m, Lg.cells.set(st, Mc.R.dk(), dk))), {==})
      +ev_eq0 = dec.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.dr()), Mc.M.c(0), st_c, rc, 0, hr_dr_c, {==})
      +inv_orig = {dec.PartInv{hrm, hraq, hram, hfl, hact, hd_cells, hnoref, hcnt, hap, hclo, hrem_in,
        hrts, hfrs, hchs, hai, hnbf, hnbc, eheld, hsub, hlen, hagr, him, himga, hsame, enx, hstat, hvstat, haq_cells, haq_ct, emk, emeas}
        : dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, Con{dk, rem2}, n, st, L, D>}
      hw_rc = K.bool.case(U32.is_zero(rc),
        Lg.Tot(Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
            Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())),
            Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))])), st_c, 0n,
          st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No),
        hz => dec.tot_when_t(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)),
          Mc.M.do([Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())), Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))]), st_c,
          st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>,
          Bool.to_u32(U32.is_eq(rc, 0)), ev_eq0,
          Equal.trans(Bool, U32.is_zero(Bool.to_u32(U32.is_zero(rc))), Bool.not(U32.is_zero(rc)), False{},
            dec.u32_zero_to_u32(U32.is_zero(rc)), Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_zero(rc), True{}, hz)),
          Lg.tot.seq(Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk())), Cr.Cir.Stmt.nop{}}, st_c, 0n,
            st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No,
            dec.tot_store(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl()), st_c,
              t => Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk())), Cr.Cir.Stmt.nop{}}, t, 0n,
                st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No),
              dk, Lg.St.reg(st, Mc.R.fl()), hr_dk_c, hr_fl_c, hc_dk_c,
              Lg.tot.seq(Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk())), Cr.Cir.Stmt.nop{}, st_d, 0n,
                st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No,
                dec.tot_set(Mc.R.fl(), Mc.M.g(Mc.R.dk()), st_d,
                  t => Lg.Tot(Cr.Cir.Stmt.nop{}, t, 0n,
                    st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No),
                  dk, hr_dk_d, hfl_lt_d,
                  dec.tot_nop(st_e, st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>,
                    (dec.rm(L, dk), (Con{dk, D}, dec.part_inv_dec_zero(x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, dk, rem2, n, st, L, D, rc,
                      inv_orig, hmem_dk, hct_dk, hdk_cells, erc, hz))))))))),
        hnz => dec.tot_when_f(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)),
          Mc.M.do([Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())), Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))]), st_c,
          st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>,
          Bool.to_u32(U32.is_eq(rc, 0)), ev_eq0,
          Equal.trans(Bool, U32.is_zero(Bool.to_u32(U32.is_zero(rc))), Bool.not(U32.is_zero(rc)), True{},
            dec.u32_zero_to_u32(U32.is_zero(rc)), Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_zero(rc), False{}, hnz)),
          (L, (D, dec.part_inv_dec_pos(x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, dk, rem2, n, st, L, D, rc, inv_orig, hmem_dk, hlt_dk, erc, hnz)))))
      Lg.tot.seq(Mc.M.set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(Mc.R.dk())), Mc.M.c(1))),
        Cr.Cir.Stmt.seq{Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.dr())),
          Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
            Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())),
            Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))])), Cr.Cir.Stmt.nop{}}}, st_a, 0n,
        st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No,
        dec.tot_set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(Mc.R.dk())), Mc.M.c(1)), st_a,
          t => Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.dr())),
            Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
              Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())),
              Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))])), Cr.Cir.Stmt.nop{}}}, t, 0n,
            st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No),
          rc, ev_sub, hdr_lt,
          Lg.tot.seq(Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.dr())),
            Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
              Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())),
              Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))])), Cr.Cir.Stmt.nop{}}, st_b, 0n,
            st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No,
            dec.tot_store(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.dr()), st_b,
              t => Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())),
                Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))])), Cr.Cir.Stmt.nop{}}, t, 0n,
                st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No),
              dk, rc, hr_dk_b, hr_dr_b, hc_dk_b,
              Lg.tot.seq(Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())),
                Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))])), Cr.Cir.Stmt.nop{}, st_c, 0n,
                st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No,
                Lg.tot.wk(Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                  Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())),
                  Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))])), st_c, 0n, 0n,
                  st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>,
                  t => Lg.Tot(Cr.Cir.Stmt.nop{}, t, 0n,
                    st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No),
                  Lg.No, Lg.No, {==},
                  t => q => dec.tot_nop(t, st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, q),
                  k => t => h => h, hw_rc))))))

def dec.free_part_spec(+k: Nat, +bit: U32,
  +x: Hp.Cx, +st0: Cr.Cir.State, +L0: List<&2, U32>, +D_ext: List<&2, U32>,
  +c: U32, +d: Nat, +t_c: Bk.Term, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +aq: U32, +mk: U32, +rem: List<&2, U32>, +rem2: List<&2, U32>, +n: Nat,
  +st: Cr.Cir.State, +L: List<&2, U32>, +D: List<&2, U32>,
  +he_c: {Hp.V.tm(U32.to_nat(Lg.St.next(st0)), x, Lg.St.cells(st0), c, d) == Some{t_c} : Maybe<&2, Bk.Term>},
  inv: dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem, n, st, L, D>,
  +erem: {rem == Hp.V.opt(U32.and(mk, bit), Hp.Fd(k, Lg.St.cells(st), aq), rem2) : List<&2, U32>},
  hk_ptr: @+hb:{U32.is_zero(U32.and(mk, bit)) == False{} : Bool} -> {K.Mem(Hp.Ptrs(Lg.St.cells(st0), aq), Hp.Fd(k, Lg.St.cells(st), aq)) == True{} : Bool}) ->
  Lg.Tot(Mc.M.free.part(k, bit), st, 0n,
    st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No):
  match inv:
    case dec.PartInv{+hrm, +hraq, +hram, +hfl, +hact, +hd_cells, +hnoref, +hcnt, +hap, +hclo, +hrem_in,
      +hrts, +hfrs, +hchs, +hai, +hnbf, +hnbc, +eheld, +hsub, +hlen, +hagr, +him, +himga, +hsame,
      +enx, +hstat, +hvstat, +haq_cells, +haq_ct, +emk, +emeas}:
      +inv0 = {dec.PartInv{hrm, hraq, hram, hfl, hact, hd_cells, hnoref, hcnt, hap, hclo, hrem_in,
        hrts, hfrs, hchs, hai, hnbf, hnbc, eheld, hsub, hlen, hagr, him, himga, hsame, enx, hstat, hvstat, haq_cells, haq_ct, emk, emeas}
        : dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem, n, st, L, D>}
      +LD = List.append(&2, U32, L, D)
      +A = {Con{aq, List.append(&2, U32, LD, D_ext)} : List<&2, U32>}
      +ev_cond = dec.eval_op(Wa.Wasm.Op.ne{}, Mc.M.and(Mc.M.g(Mc.R.am()), Mc.M.c(bit)), Mc.M.c(0), st, U32.and(mk, bit), 0,
        dec.eval_op(Wa.Wasm.Op.and{}, Mc.M.g(Mc.R.am()), Mc.M.c(bit), st, mk, bit, hram, {==}), {==})
      K.bool.case(U32.is_zero(U32.and(mk, bit)),
        Lg.Tot(Mc.M.free.part(k, bit), st, 0n,
          st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No),
        hz => (
          +erem2 = Equal.trans(List<&2, U32>, rem, Hp.V.opt(U32.and(mk, bit), Hp.Fd(k, Lg.St.cells(st), aq), rem2), rem2, erem,
            Equal.cong(Bool, List<&2, U32>, z => Bool.pick(List<&2, U32>, z, rem2, Con{Hp.Fd(k, Lg.St.cells(st), aq), rem2}),
              U32.is_zero(U32.and(mk, bit)), True{}, hz))
          dec.tot_when_f(Mc.M.ne(Mc.M.and(Mc.M.g(Mc.R.am()), Mc.M.c(bit)), Mc.M.c(0)),
            Mc.M.do([Mc.M.set(Mc.R.dk(), Mc.M.f(k, Mc.M.g(Mc.R.aq()))),
              Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.dk()), Mc.F.static())), Mc.M.do([
                Mc.M.set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(Mc.R.dk())), Mc.M.c(1))),
                Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.dr())),
                Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                  Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())),
                  Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))]))]))]),
            st, st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>,
            Bool.to_u32(U32.is_ne(U32.and(mk, bit), 0)), ev_cond,
            Equal.trans(Bool, U32.is_zero(Bool.to_u32(Bool.not(U32.is_zero(U32.and(mk, bit))))), Bool.not(Bool.not(U32.is_zero(U32.and(mk, bit)))), True{},
              dec.u32_zero_to_u32(Bool.not(U32.is_zero(U32.and(mk, bit)))),
              Equal.cong(Bool, Bool, z => Bool.not(Bool.not(z)), U32.is_zero(U32.and(mk, bit)), True{}, hz)),
            (L, (D, (%erem2 : dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, _, n, st, L, D>
              inv0))))),
        hnz => (
          +dk = Hp.Fd(k, Lg.St.cells(st), aq)
          +erem_c = Equal.trans(List<&2, U32>, rem, Hp.V.opt(U32.and(mk, bit), dk, rem2), Con{dk, rem2}, erem,
            Equal.cong(Bool, List<&2, U32>, z => Bool.pick(List<&2, U32>, z, rem2, Con{dk, rem2}),
              U32.is_zero(U32.and(mk, bit)), False{}, hnz))
          +inv_c = {(
            %erem_c : dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, _, n, st, L, D>
            inv0
          ) : dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, Con{dk, rem2}, n, st, L, D>}
          +hfx = K.bool.and_r(Hp.Part(x, st, A), Hp.Fix(x, st), hrm)
          +hnr = dec.fix_parts(x, st, hfx, {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}, _ => _ => _ => _ => _ => _ => h => _ => _ => _ => h)
          +hdk_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.dk(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.dk(), Mc.Mach.regs()), True{},
            Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dk(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnr), {==})
          +hc_aq = dec.fix_own_is_cell(x, st, aq, hfx, dec.room_own_mem(x, st, A, aq, hrm,
            K.bool.or_l(U32.is_eq(aq, aq), K.Mem(List.append(&2, U32, LD, D_ext), aq), dec.u32_eq_refl(aq))))
          +ev_dk = dec.eval_field_g(k, Mc.R.aq(), st, aq, hraq, hc_aq)
          +st_a = Lg.St.set(st, Mc.R.dk(), dk)
          +hsub_LA = dec.live_sub_con_r(L, aq, List.append(&2, U32, LD, D_ext),
            dec.live_sub_trans(L, LD, List.append(&2, U32, LD, D_ext),
              dec.live_sub_app_l(L, D),
              dec.live_sub_app_l(LD, D_ext)))
          +hin_dk = K.bool.and_l(Hp.V.in(x, st, L, dk), Hp.V.all.in(rem2, x, st, L),
            Equal.trans(Bool, Hp.V.all.in(Con{dk, rem2}, x, st, L), Hp.V.all.in(rem, x, st, L), True{},
              Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L), Con{dk, rem2}, rem, Equal.sym(List<&2, U32>, rem, Con{dk, rem2}, erem_c)), hrem_in))
          +hc_dk = dec.v_in_is_cell(x, st, L, A, dk, hrm, hsub_LA, hin_dk)
          +hc_dk_a = {(
            %Equal.sym(U32, Lg.St.image(st_a), Lg.St.image(st), dec.st_image_set(st, Mc.R.dk(), dk)) :
              {Cr.Cir.is_cell(dk, _, Lg.St.first(st_a), Lg.St.next(st_a)) == True{} : Bool}
            %Equal.sym(U32, Lg.St.first(st_a), Lg.St.first(st), dec.st_first_set(st, Mc.R.dk(), dk)) :
              {Cr.Cir.is_cell(dk, Lg.St.image(st), _, Lg.St.next(st_a)) == True{} : Bool}
            %Equal.sym(U32, Lg.St.next(st_a), Lg.St.next(st), Lg.next.set(st, Mc.R.dk(), dk)) :
              {Cr.Cir.is_cell(dk, Lg.St.image(st), Lg.St.first(st), _) == True{} : Bool}
            hc_dk
          ) : {Lg.St.is_cell(st_a, dk) == True{} : Bool}}
          +ev_nst = Equal.trans(Maybe<&2, U32>,
            Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.dk()), Mc.F.static())), st_a),
            Some{Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(Lg.St.cells(st_a), dk, Mc.F.static()))))},
            Some{Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(Lg.St.cells(st), dk, Mc.F.static()))))},
            dec.eval_not_flag(Mc.R.dk(), Mc.F.static(), st_a, dk, dec.reg_set_same(st, Mc.R.dk(), dk, hdk_lt), hc_dk_a),
            Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(z, dk, Mc.F.static()))))},
              Lg.St.cells(st_a), Lg.St.cells(st), Lg.cells.set(st, Mc.R.dk(), dk)))
          hwhen_st = K.bool.case(Hp.Fl(Lg.St.cells(st), dk, Mc.F.static()),
            Lg.Tot(Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.dk()), Mc.F.static())), Mc.M.do([
              Mc.M.set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(Mc.R.dk())), Mc.M.c(1))),
              Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.dr())),
              Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())),
                Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))]))])), st_a, 0n,
              st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No),
            hst => dec.tot_when_f(Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.dk()), Mc.F.static())),
              Mc.M.do([
                Mc.M.set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(Mc.R.dk())), Mc.M.c(1))),
                Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.dr())),
                Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                  Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())),
                  Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))]))]), st_a,
              st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>,
              Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(Lg.St.cells(st), dk, Mc.F.static())))), ev_nst,
              Equal.cong(Bool, Bool, z => U32.is_zero(Bool.to_u32(U32.is_zero(Bool.to_u32(z)))), Hp.Fl(Lg.St.cells(st), dk, Mc.F.static()), True{}, hst),
              (L, (D, dec.part_inv_set_dk(x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, dk, rem2, n, st, L, D, inv_c, hst)))),
            hnst => dec.tot_when_t(Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.dk()), Mc.F.static())),
              Mc.M.do([
                Mc.M.set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(Mc.R.dk())), Mc.M.c(1))),
                Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.dr())),
                Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                  Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())),
                  Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))]))]), st_a,
              st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>,
              Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(Lg.St.cells(st), dk, Mc.F.static())))), ev_nst,
              Equal.cong(Bool, Bool, z => U32.is_zero(Bool.to_u32(U32.is_zero(Bool.to_u32(z)))), Hp.Fl(Lg.St.cells(st), dk, Mc.F.static()), False{}, hnst),
              dec.free_part_nonstatic(x, st0, L0, D_ext, c, d, t_c, rs, fs, chs, aq, mk, dk, rem2, n, st, L, D, he_c, inv_c, hk_ptr(hnz), hnst)))
          dec.tot_when_t(Mc.M.ne(Mc.M.and(Mc.M.g(Mc.R.am()), Mc.M.c(bit)), Mc.M.c(0)),
            Mc.M.do([Mc.M.set(Mc.R.dk(), Mc.M.f(k, Mc.M.g(Mc.R.aq()))),
              Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.dk()), Mc.F.static())), Mc.M.do([
                Mc.M.set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(Mc.R.dk())), Mc.M.c(1))),
                Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.dr())),
                Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                  Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())),
                  Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))]))]))]),
            st, st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>,
            Bool.to_u32(U32.is_ne(U32.and(mk, bit), 0)), ev_cond,
            Equal.trans(Bool, U32.is_zero(Bool.to_u32(Bool.not(U32.is_zero(U32.and(mk, bit))))), Bool.not(Bool.not(U32.is_zero(U32.and(mk, bit)))), False{},
              dec.u32_zero_to_u32(Bool.not(U32.is_zero(U32.and(mk, bit)))),
              Equal.cong(Bool, Bool, z => Bool.not(Bool.not(z)), U32.is_zero(U32.and(mk, bit)), False{}, hnz)),
            Lg.tot.seq(Mc.M.set(Mc.R.dk(), Mc.M.f(k, Mc.M.g(Mc.R.aq()))),
              Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.dk()), Mc.F.static())), Mc.M.do([
                Mc.M.set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(Mc.R.dk())), Mc.M.c(1))),
                Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.dr())),
                Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                  Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())),
                  Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))]))])), Cr.Cir.Stmt.nop{}}, st, 0n,
              st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No,
              dec.tot_set(Mc.R.dk(), Mc.M.f(k, Mc.M.g(Mc.R.aq())), st,
                t => Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.dk()), Mc.F.static())), Mc.M.do([
                  Mc.M.set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(Mc.R.dk())), Mc.M.c(1))),
                  Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.dr())),
                  Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                    Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())),
                    Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))]))])), Cr.Cir.Stmt.nop{}}, t, 0n,
                  st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No),
                dk, ev_dk, hdk_lt,
                Lg.tot.seq(Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.dk()), Mc.F.static())), Mc.M.do([
                  Mc.M.set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(Mc.R.dk())), Mc.M.c(1))),
                  Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.dr())),
                  Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                    Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())),
                    Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))]))])), Cr.Cir.Stmt.nop{}, st_a, 0n,
                  st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No,
                  Lg.tot.wk(Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.dk()), Mc.F.static())), Mc.M.do([
                    Mc.M.set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(Mc.R.dk())), Mc.M.c(1))),
                    Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.dr())),
                    Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                      Mc.M.st(1n, Mc.M.g(Mc.R.dk()), Mc.M.g(Mc.R.fl())),
                      Mc.M.set(Mc.R.fl(), Mc.M.g(Mc.R.dk()))]))])), st_a, 0n, 0n,
                    st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>,
                    t => Lg.Tot(Cr.Cir.Stmt.nop{}, t, 0n,
                      st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, Lg.No),
                    Lg.No, Lg.No, {==},
                    t => q => dec.tot_nop(t, st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2, n, st2, L2, D2>, q),
                    j => t => h => h, hwhen_st)))))))

# ==============================================================================
# Section 3D (Part 2): Loop transitions, while_loop, dec_hd, and R.dec.spec
# ==============================================================================

def dec.v_is_some(r: Maybe<&2, Bk.Term>, +t: Bk.Term, +h: {Hp.V.is(r, t) == True{} : Bool}, -G: Type,
  k: @+t2:Bk.Term -> @+he:{r == Some{t2} : Maybe<&2, Bk.Term>} -> G) -> G:
  match r:
    case None{}: K.bool.ff(G, h)
    case Some{+t2}: k(t2, {==})

def dec.hd_elim(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +D: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {dec.HD(x, st, L, D, rs, fs, chs) == True{} : Bool}, -G: Type,
  k: @+hrm:{Hp.Room(x, st, List.append(&2, U32, L, D)) == True{} : Bool} ->
     @+hcnt:{Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool} ->
     @+hclo:{Hp.Clo(x, st, L) == True{} : Bool} ->
     @+hrts:{Hp.Rts(rs, x, st) == True{} : Bool} ->
     @+hfrs:{Hp.Frs(fs, x, st) == True{} : Bool} ->
     @+hchs:{Hp.Chs(chs, x, st) == True{} : Bool} ->
     @+hcov:{Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool} -> G) -> G:
  +A = List.append(&2, U32, L, D)
  +p1 = Hp.Room(x, st, A)
  +p2 = Hp.Cnt(Lg.St.cells(st), L, rs)
  +p3 = Hp.Clo(x, st, L)
  +p4 = Hp.Rts(rs, x, st)
  +p5 = Hp.Frs(fs, x, st)
  +p6 = Hp.Chs(chs, x, st)
  +p7 = Hp.Cov(x, st, L, rs, fs, chs)
  +h16 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h)
  +h7 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, h)
  +h15 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, h16)
  +h6 = K.bool.and_r(p1 && p2 && p3 && p4 && p5, p6, h16)
  +h14 = K.bool.and_l(p1 && p2 && p3 && p4, p5, h15)
  +h5 = K.bool.and_r(p1 && p2 && p3 && p4, p5, h15)
  +h13 = K.bool.and_l(p1 && p2 && p3, p4, h14)
  +h4 = K.bool.and_r(p1 && p2 && p3, p4, h14)
  +h12 = K.bool.and_l(p1 && p2, p3, h13)
  +h3 = K.bool.and_r(p1 && p2, p3, h13)
  k(K.bool.and_l(p1, p2, h12), K.bool.and_r(p1, p2, h12), h3, h4, h5, h6, h7)

def dec.hd_mk(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +D: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hrm: {Hp.Room(x, st, List.append(&2, U32, L, D)) == True{} : Bool},
  +hcnt: {Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool},
  +hclo: {Hp.Clo(x, st, L) == True{} : Bool},
  +hrts: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hfrs: {Hp.Frs(fs, x, st) == True{} : Bool},
  +hchs: {Hp.Chs(chs, x, st) == True{} : Bool},
  +hcov: {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {dec.HD(x, st, L, D, rs, fs, chs) == True{} : Bool}:
  +A = List.append(&2, U32, L, D)
  +p1 = Hp.Room(x, st, A)
  +p2 = Hp.Cnt(Lg.St.cells(st), L, rs)
  +p3 = Hp.Clo(x, st, L)
  +p4 = Hp.Rts(rs, x, st)
  +p5 = Hp.Frs(fs, x, st)
  +p6 = Hp.Chs(chs, x, st)
  +p7 = Hp.Cov(x, st, L, rs, fs, chs)
  K.bool.and_i(p1 && p2 && p3 && p4 && p5 && p6, p7,
    K.bool.and_i(p1 && p2 && p3 && p4 && p5, p6,
      K.bool.and_i(p1 && p2 && p3 && p4, p5,
        K.bool.and_i(p1 && p2 && p3, p4,
          K.bool.and_i(p1 && p2, p3, K.bool.and_i(p1, p2, hrm, hcnt), hclo), hrts), hfrs), hchs), hcov)

def dec.cnt_go_drop_static(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>,
  +c: U32, +d: Nat, +t: Bk.Term, +rs: List<&2, Hp.Rt>,
  +hst: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +hcnt: {Hp.Cnt.go(cs, m, L, Con{Hp.Rt{c, d, t}, rs}) == True{} : Bool}) ->
  {Hp.Cnt.go(cs, m, L, rs) == True{} : Bool}:
  match cs:
    case Nil{}: {==}
    case Con{+u, +rest}:
      +p_old = Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Hp.V.refs(L, m, u), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, u)))
      +h1 = K.bool.and_l(p_old, Hp.Cnt.go(rest, m, L, Con{Hp.Rt{c, d, t}, rs}), hcnt)
      +hr = K.bool.and_r(p_old, Hp.Cnt.go(rest, m, L, Con{Hp.Rt{c, d, t}, rs}), hcnt)
      +hu = K.bool.case(Hp.V.counted(m, u),
        {Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Hp.V.refs(L, m, u), Hp.Rt.count(rs, u))) == True{} : Bool},
        hct => (
          +hns = K.bool.not_t(Hp.Fl(m, u, Mc.F.static()),
            dec.and3_2(U32.is_lt(Hp.Tg(m, u), 19), Bool.not(Hp.Fl(m, u, Mc.F.static())), Bool.not(Hp.Fl(m, u, Mc.F.build())), hct))
          +hne = K.bool.case(U32.is_eq(c, u), {U32.is_eq(c, u) == False{} : Bool},
            heq => K.bool.tf({U32.is_eq(c, u) == False{} : Bool},
              Equal.trans(Bool, True{}, Hp.Fl(m, c, Mc.F.static()), False{},
                Equal.sym(Bool, Hp.Fl(m, c, Mc.F.static()), True{}, hst),
                Equal.trans(Bool, Hp.Fl(m, c, Mc.F.static()), Hp.Fl(m, u, Mc.F.static()), False{},
                  Equal.cong(U32, Bool, z => Hp.Fl(m, z, Mc.F.static()), c, u, dec.u32_eq_ok(c, u, heq)), hns))),
            hn => hn)
          +h1b = dec.or_fr_t(Bool.not(Hp.V.counted(m, u)),
            Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Hp.V.refs(L, m, u), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, u))),
            Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.counted(m, u), True{}, hct), h1)
          +ert = Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.Rt.count(rs, u)), U32.is_eq(c, u), False{}, hne)
          K.bool.or_r(Bool.not(Hp.V.counted(m, u)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Hp.V.refs(L, m, u), Hp.Rt.count(rs, u))),
            Equal.trans(Bool, Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Hp.V.refs(L, m, u), Hp.Rt.count(rs, u))),
              Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Hp.V.refs(L, m, u), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, u))), True{},
              Equal.cong(Nat, Bool, z => Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Hp.V.refs(L, m, u), z)),
                Hp.Rt.count(rs, u), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, u),
                Equal.sym(Nat, Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, u), Hp.Rt.count(rs, u), ert)), h1b))),
        hnct => K.bool.or_l(Bool.not(Hp.V.counted(m, u)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Hp.V.refs(L, m, u), Hp.Rt.count(rs, u))),
          Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.counted(m, u), False{}, hnct)))
      K.bool.and_i(Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Hp.V.refs(L, m, u), Hp.Rt.count(rs, u))),
        Hp.Cnt.go(rest, m, L, rs), hu, dec.cnt_go_drop_static(rest, m, L, c, d, t, rs, hst, hr))

def dec.cov_go_drop_static(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +c: U32, +d: Nat, +t: Bk.Term, +t2: Bk.Term, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +he_c: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, d) == Some{t2} : Maybe<&2, Bk.Term>},
  +hst: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == True{} : Bool},
  +hcg: {Hp.Cov.go(cs, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs)) == True{} : Bool}) ->
  {Hp.Cov.go(cs, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)) == True{} : Bool}:
  match cs:
    case Nil{}: {==}
    case Con{+u, +rest}:
      +m = Lg.St.cells(st)
      +g = U32.to_nat(Lg.St.next(st))
      +hs1 = Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs)
      +hs2 = Hp.V.held(st, rs, fs, chs)
      +p1 = Bool.not(Hp.Fl(m, u, Mc.F.build())) && Hp.V.st.ok(m, u) && (Hp.Fl(m, u, Mc.F.static()) || K.Mem(hs1, u))
      +h1 = K.bool.and_l(p1, Hp.Cov.go(rest, m, hs1), hcg)
      +hr = K.bool.and_r(p1, Hp.Cov.go(rest, m, hs1), hcg)
      +hnb = dec.and3_1(Bool.not(Hp.Fl(m, u, Mc.F.build())), Hp.V.st.ok(m, u), Hp.Fl(m, u, Mc.F.static()) || K.Mem(hs1, u), h1)
      +hso = dec.and3_2(Bool.not(Hp.Fl(m, u, Mc.F.build())), Hp.V.st.ok(m, u), Hp.Fl(m, u, Mc.F.static()) || K.Mem(hs1, u), h1)
      +hcv = dec.and3_3(Bool.not(Hp.Fl(m, u, Mc.F.build())), Hp.V.st.ok(m, u), Hp.Fl(m, u, Mc.F.static()) || K.Mem(hs1, u), h1)
      +fc_cc = List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st))
      +ehs1 = dec.app_assoc(U32, Hp.V.cells(g, m, c), Hp.Rts.cells(rs, st), fc_cc)
      +hcv2 = dec.or_elim(Hp.Fl(m, u, Mc.F.static()), K.Mem(hs1, u), {Hp.Fl(m, u, Mc.F.static()) || K.Mem(hs2, u) == True{} : Bool}, hcv,
        hs_u => K.bool.or_l(Hp.Fl(m, u, Mc.F.static()), K.Mem(hs2, u), hs_u),
        hm1 => (
          +hm1b = Equal.trans(Bool, Bool.or(K.Mem(Hp.V.cells(g, m, c), u), K.Mem(hs2, u)), K.Mem(hs1, u), True{},
            Equal.trans(Bool, Bool.or(K.Mem(Hp.V.cells(g, m, c), u), K.Mem(hs2, u)),
              K.Mem(List.append(&2, U32, Hp.V.cells(g, m, c), hs2), u), K.Mem(hs1, u),
              Equal.sym(Bool, K.Mem(List.append(&2, U32, Hp.V.cells(g, m, c), hs2), u), Bool.or(K.Mem(Hp.V.cells(g, m, c), u), K.Mem(hs2, u)),
                dec.mem_app(Hp.V.cells(g, m, c), hs2, u)),
              Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, u), List.append(&2, U32, Hp.V.cells(g, m, c), hs2), hs1,
                Equal.sym(List<&2, U32>, hs1, List.append(&2, U32, Hp.V.cells(g, m, c), hs2), ehs1))), hm1)
          dec.or_elim(K.Mem(Hp.V.cells(g, m, c), u), K.Mem(hs2, u), {Hp.Fl(m, u, Mc.F.static()) || K.Mem(hs2, u) == True{} : Bool}, hm1b,
            hmc => K.bool.or_l(Hp.Fl(m, u, Mc.F.static()), K.Mem(hs2, u), dec.v_cells_static(g, x, m, c, d, t2, u, he_c, hst, hmc)),
            hm2 => K.bool.or_r(Hp.Fl(m, u, Mc.F.static()), K.Mem(hs2, u), hm2))))
      K.bool.and_i(Bool.not(Hp.Fl(m, u, Mc.F.build())) && Hp.V.st.ok(m, u) && (Hp.Fl(m, u, Mc.F.static()) || K.Mem(hs2, u)),
        Hp.Cov.go(rest, m, hs2), dec.and3_i(Bool.not(Hp.Fl(m, u, Mc.F.build())), Hp.V.st.ok(m, u), Hp.Fl(m, u, Mc.F.static()) || K.Mem(hs2, u), hnb, hso, hcv2),
        dec.cov_go_drop_static(rest, x, st, c, d, t, t2, rs, fs, chs, he_c, hst, hr))

def dec.cnt_go_to_cnt_rem_rt(cs: List<&2, U32>, +L: List<&2, U32>, +m: Cr.Cir.Cells,
  +c: U32, +d: Nat, +t: Bk.Term, +rs: List<&2, Hp.Rt>,
  +hcnt: {Hp.Cnt.go(cs, m, L, Con{Hp.Rt{c, d, t}, rs}) == True{} : Bool}) ->
  {dec.CntRem(cs, L, [c], m, rs) == True{} : Bool}:
  match cs:
    case Nil{}: {==}
    case Con{+u, +rest}:
      +p1 = Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Hp.V.refs(L, m, u), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, u)))
      +h1 = K.bool.and_l(p1, Hp.Cnt.go(rest, m, L, Con{Hp.Rt{c, d, t}, rs}), hcnt)
      +hr = K.bool.and_r(p1, Hp.Cnt.go(rest, m, L, Con{Hp.Rt{c, d, t}, rs}), hcnt)
      +eocc = dec.nat_add_zero_r(Bool.pick(Nat, U32.is_eq(c, u), 1n, 0n))
      +eadd = Equal.trans(Nat,
        Nat.add(Nat.add(Hp.V.refs(L, m, u), Hp.V.occ([c], u)), Hp.Rt.count(rs, u)),
        Nat.add(Nat.add(Hp.V.refs(L, m, u), Bool.pick(Nat, U32.is_eq(c, u), 1n, 0n)), Hp.Rt.count(rs, u)),
        Nat.add(Hp.V.refs(L, m, u), Nat.add(Bool.pick(Nat, U32.is_eq(c, u), 1n, 0n), Hp.Rt.count(rs, u))),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.add(Hp.V.refs(L, m, u), z), Hp.Rt.count(rs, u)),
          Hp.V.occ([c], u), Bool.pick(Nat, U32.is_eq(c, u), 1n, 0n), eocc),
        dec.nat_add_assoc(Hp.V.refs(L, m, u), Bool.pick(Nat, U32.is_eq(c, u), 1n, 0n), Hp.Rt.count(rs, u)))
      +hu = Equal.trans(Bool,
        Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(L, m, u), Hp.V.occ([c], u)), Hp.Rt.count(rs, u))),
        p1, True{},
        Equal.cong(Nat, Bool, z => Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), z),
          Nat.add(Nat.add(Hp.V.refs(L, m, u), Hp.V.occ([c], u)), Hp.Rt.count(rs, u)),
          Nat.add(Hp.V.refs(L, m, u), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, u)), eadd), h1)
      K.bool.and_i(Bool.not(Hp.V.counted(m, u)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, u)), Nat.add(Nat.add(Hp.V.refs(L, m, u), Hp.V.occ([c], u)), Hp.Rt.count(rs, u))),
        dec.CntRem(rest, L, [c], m, rs), hu, dec.cnt_go_to_cnt_rem_rt(rest, L, m, c, d, t, rs, hr))

def dec.part_inv_of_loop_st(+x: Hp.Cx, +st0: Cr.Cir.State, +L0: List<&2, U32>, +D_ext: List<&2, U32>,
  +c: U32, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +aq: U32, +n: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +D: List<&2, U32>,
  inv: dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st, L, Con{aq, D}>,
  +emeas: {List.length(&2, U32, List.append(&2, U32, L, Con{aq, D})) == 1n+n : Nat}) ->
  dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, Hp.V.mask(Lg.St.cells(st0), aq), Hp.Ptrs(Lg.St.cells(st0), aq), n,
    Lg.St.set(Lg.St.set(Lg.St.set(st, Mc.R.aq(), aq), Mc.R.fl(), Hp.Fd(1n, Lg.St.cells(st), aq)), Mc.R.am(), Hp.V.mask(Lg.St.cells(st0), aq)), L, D>:
  match inv:
    case dec.LoopInv{+hrm, +hfl, +hact, +hd_cells, +hnoref, +hcnt, +hap, +hclo,
      +hrts, +hfrs, +hchs, +hai, +hnbf, +hnbc, +eheld, +hsub, +hlen, +hagr, +him, +himga, +hsame, +enx, +hstat, +hvstat}:
      +m = Lg.St.cells(st)
      +m0 = Lg.St.cells(st0)
      +mk = Hp.V.mask(m0, aq)
      +fl1 = Hp.Fd(1n, m, aq)
      +st1 = Lg.St.set(st, Mc.R.aq(), aq)
      +st2 = Lg.St.set(st1, Mc.R.fl(), fl1)
      +st3 = Lg.St.set(st2, Mc.R.am(), mk)
      +LD0 = List.append(&2, U32, L, Con{aq, D})
      +LD = List.append(&2, U32, L, D)
      +A0 = List.append(&2, U32, LD0, D_ext)
      +A1 = {Con{aq, List.append(&2, U32, LD, D_ext)} : List<&2, U32>}
      +hfx = K.bool.and_r(Hp.Part(x, st, A0), Hp.Fix(x, st), hrm)
      +hnr = dec.fix_parts(x, st, hfx, {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}, _ => _ => _ => _ => _ => _ => h => _ => _ => _ => h)
      +haq_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.aq(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.aq(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.aq(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnr), {==})
      +hnr1 = Equal.trans(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.aq(), aq), hnr)
      +hfl_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.fl(), Lg.St.nregs(st1)), Nat.is_lt(Mc.R.fl(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.fl(), z), Lg.St.nregs(st1), Mc.Mach.regs(), hnr1), {==})
      +hnr2 = Equal.trans(Nat, Lg.St.nregs(st2), Lg.St.nregs(st1), Mc.Mach.regs(), Lg.nregs.set(st1, Mc.R.fl(), fl1), hnr1)
      +ham_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.am(), Lg.St.nregs(st2)), Nat.is_lt(Mc.R.am(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.am(), z), Lg.St.nregs(st2), Mc.Mach.regs(), hnr2), {==})
      +ec1 = Lg.cells.set(st, Mc.R.aq(), aq)
      +ec2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st1), m, Lg.cells.set(st1, Mc.R.fl(), fl1), ec1)
      +ec3 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st3), Lg.St.cells(st2), m, Lg.cells.set(st2, Mc.R.am(), mk), ec2)
      +enx3 = Equal.trans(U32, Lg.St.next(st3), Lg.St.next(st2), Lg.St.next(st), Lg.next.set(st2, Mc.R.am(), mk),
        Equal.trans(U32, Lg.St.next(st2), Lg.St.next(st1), Lg.St.next(st), Lg.next.set(st1, Mc.R.fl(), fl1), Lg.next.set(st, Mc.R.aq(), aq)))
      +hp_pull = Equal.trans(Bool, Hp.Part(x, st, A1), Hp.Part(x, st, Con{aq, List.append(&2, U32, L, List.append(&2, U32, D, D_ext))}), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.Part(x, st, Con{aq, z}), List.append(&2, U32, LD, D_ext), List.append(&2, U32, L, List.append(&2, U32, D, D_ext)),
          dec.app_assoc(U32, L, D, D_ext)),
        dec.part_pull_mid(x, st, L, aq, List.append(&2, U32, D, D_ext),
          Equal.trans(Bool, Hp.Part(x, st, List.append(&2, U32, L, Con{aq, List.append(&2, U32, D, D_ext)})), Hp.Part(x, st, A0), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.Part(x, st, z), List.append(&2, U32, L, Con{aq, List.append(&2, U32, D, D_ext)}), A0,
              Equal.sym(List<&2, U32>, A0, List.append(&2, U32, L, Con{aq, List.append(&2, U32, D, D_ext)}), dec.app_assoc(U32, L, Con{aq, D}, D_ext))),
            K.bool.and_l(Hp.Part(x, st, A0), Hp.Fix(x, st), hrm))))
      +hrm3 = dec.room_set(x, st2, A1, Mc.R.am(), mk,
        dec.room_set(x, st1, A1, Mc.R.fl(), fl1,
          dec.room_set(x, st, A1, Mc.R.aq(), aq, K.bool.and_i(Hp.Part(x, st, A1), Hp.Fix(x, st), hp_pull, hfx), {==}, {==}), {==}, {==}), {==}, {==})
      +hraq3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, Mc.R.aq()), Lg.Reg(st2, Mc.R.aq()), Some{aq},
        dec.reg_set_ne(st2, Mc.R.am(), mk, Mc.R.aq(), ham_lt, {==}),
        Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.aq()), Lg.Reg(st1, Mc.R.aq()), Some{aq},
          dec.reg_set_ne(st1, Mc.R.fl(), fl1, Mc.R.aq(), hfl_lt, {==}), dec.reg_set_same(st, Mc.R.aq(), aq, haq_lt)))
      +hram3 = dec.reg_set_same(st2, Mc.R.am(), mk, ham_lt)
      +hfl_tail = dec.and3_3(Bool.not(U32.is_zero(Lg.St.reg(st, Mc.R.fl()))), U32.is_eq(Lg.St.reg(st, Mc.R.fl()), aq), dec.FlList(D, m, fl1), hfl)
      +efl3 = Equal.trans(U32, Lg.St.reg(st3, Mc.R.fl()), Lg.St.reg(st2, Mc.R.fl()), fl1,
        dec.st_reg_set_ne(st2, Mc.R.am(), mk, Mc.R.fl(), ham_lt, {==}), dec.st_reg_set_same(st1, Mc.R.fl(), fl1, hfl_lt))
      +hfl3 = {(
        %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st3), m, ec3) : {dec.FlList(D, _, Lg.St.reg(st3, Mc.R.fl())) == True{} : Bool}
        %Equal.sym(U32, Lg.St.reg(st3, Mc.R.fl()), fl1, efl3) : {dec.FlList(D, m, _) == True{} : Bool}
        hfl_tail
      ) : {dec.FlList(D, Lg.St.cells(st3), Lg.St.reg(st3, Mc.R.fl())) == True{} : Bool}}
      +haq_ct0 = K.bool.and_l(Hp.V.counted(m, aq), dec.AllCounted(D, m), hact)
      +hact_d = K.bool.and_r(Hp.V.counted(m, aq), dec.AllCounted(D, m), hact)
      +hact3 = Equal.trans(Bool, dec.AllCounted(D, Lg.St.cells(st3)), dec.AllCounted(D, m), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.AllCounted(D, z), Lg.St.cells(st3), m, ec3), hact_d)
      +haq_cells = K.bool.and_l(K.Mem(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, c), aq),
        R.Live.sub(D, Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, c)), hd_cells)
      +hd_cells3 = K.bool.and_r(K.Mem(Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, c), aq),
        R.Live.sub(D, Hp.V.cells(U32.to_nat(Lg.St.next(st0)), m0, c)), hd_cells)
      +hagr_pull = dec.agree_pull_mid(L, aq, D, m0, m, hagr)
      +hsame_aq = K.bool.and_l(Hp.V.same(m0, m, aq), Hp.Agree(LD, m0, m), hagr_pull)
      +eptrs = Equal.sym(List<&2, U32>, Hp.Ptrs(m0, aq), Hp.Ptrs(m, aq), dec.v_same_ptrs(m0, m, aq, hsame_aq))
      +hnoref_d = K.bool.and_r(Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(LD0, m, aq), Hp.V.occ([], aq)), Hp.Rt.count(rs, aq)), 0n),
        dec.NoRefRem(D, LD0, [], m, rs), hnoref)
      +hnoref_pull = dec.noref_rem_pull(D, L, aq, D, m, rs, hnoref_d)
      +hnoref3 = Equal.trans(Bool, dec.NoRefRem(D, LD, Hp.Ptrs(m0, aq), Lg.St.cells(st3), rs), dec.NoRefRem(D, LD, Hp.Ptrs(m, aq), m, rs), True{},
        Equal.trans(Bool, dec.NoRefRem(D, LD, Hp.Ptrs(m0, aq), Lg.St.cells(st3), rs), dec.NoRefRem(D, LD, Hp.Ptrs(m0, aq), m, rs), dec.NoRefRem(D, LD, Hp.Ptrs(m, aq), m, rs),
          Equal.cong(Cr.Cir.Cells, Bool, z => dec.NoRefRem(D, LD, Hp.Ptrs(m0, aq), z, rs), Lg.St.cells(st3), m, ec3),
          Equal.cong(List<&2, U32>, Bool, z => dec.NoRefRem(D, LD, z, m, rs), Hp.Ptrs(m0, aq), Hp.Ptrs(m, aq), Equal.sym(List<&2, U32>, Hp.Ptrs(m, aq), Hp.Ptrs(m0, aq), eptrs))),
        hnoref_pull)
      +hcnt_pull = dec.cnt_rem_pull(L, L, aq, D, m, rs, hcnt)
      +hcnt3 = Equal.trans(Bool, dec.CntRem(L, LD, Hp.Ptrs(m0, aq), Lg.St.cells(st3), rs), dec.CntRem(L, LD, Hp.Ptrs(m, aq), m, rs), True{},
        Equal.trans(Bool, dec.CntRem(L, LD, Hp.Ptrs(m0, aq), Lg.St.cells(st3), rs), dec.CntRem(L, LD, Hp.Ptrs(m0, aq), m, rs), dec.CntRem(L, LD, Hp.Ptrs(m, aq), m, rs),
          Equal.cong(Cr.Cir.Cells, Bool, z => dec.CntRem(L, LD, Hp.Ptrs(m0, aq), z, rs), Lg.St.cells(st3), m, ec3),
          Equal.cong(List<&2, U32>, Bool, z => dec.CntRem(L, LD, z, m, rs), Hp.Ptrs(m0, aq), Hp.Ptrs(m, aq), Equal.sym(List<&2, U32>, Hp.Ptrs(m, aq), Hp.Ptrs(m0, aq), eptrs))),
        hcnt_pull)
      +hap3 = Equal.trans(Bool, dec.all_pos(L, Lg.St.cells(st3)), dec.all_pos(L, m), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.all_pos(L, z), Lg.St.cells(st3), m, ec3), hap)
      +hclo_s = Equal.trans(Bool, Bool.and(Hp.Clo.go(L, x, st, L), Hp.Clo.go(Con{aq, D}, x, st, L)), Hp.Clo.go(LD0, x, st, L), True{},
        Equal.sym(Bool, Hp.Clo.go(LD0, x, st, L), Bool.and(Hp.Clo.go(L, x, st, L), Hp.Clo.go(Con{aq, D}, x, st, L)), dec.clo_go_app(L, Con{aq, D}, x, st, L)), hclo)
      +hclo_L = K.bool.and_l(Hp.Clo.go(L, x, st, L), Hp.Clo.go(Con{aq, D}, x, st, L), hclo_s)
      +hclo_aD = K.bool.and_r(Hp.Clo.go(L, x, st, L), Hp.Clo.go(Con{aq, D}, x, st, L), hclo_s)
      +hrem_in0 = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(m, aq), x, st, L), Hp.Clo.go(D, x, st, L), hclo_aD)
      +hclo_D = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(m, aq), x, st, L), Hp.Clo.go(D, x, st, L), hclo_aD)
      +hclo_LD = Equal.trans(Bool, Hp.Clo.go(LD, x, st, L), Bool.and(Hp.Clo.go(L, x, st, L), Hp.Clo.go(D, x, st, L)), True{},
        dec.clo_go_app(L, D, x, st, L), K.bool.and_i(Hp.Clo.go(L, x, st, L), Hp.Clo.go(D, x, st, L), hclo_L, hclo_D))
      +him_st = Equal.trans(Bool, dec.ImAgree(Hp.Cx.im(x), m, Lg.St.cells(st3)), dec.ImAgree(Hp.Cx.im(x), m, m), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.ImAgree(Hp.Cx.im(x), m, z), Lg.St.cells(st3), m, ec3), dec.im_agree_refl(Hp.Cx.im(x), m))
      +hclo3 = dec.clo_go_agree(LD, x, st, st3, L,
        Equal.trans(Bool, Hp.Agree(LD, m, Lg.St.cells(st3)), Hp.Agree(LD, m, m), True{},
          Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(LD, m, z), Lg.St.cells(st3), m, ec3), Hp.agree.refl(LD, m)), him_st, hclo_LD)
      +hrem_in3 = Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m0, aq), x, st3, L), Hp.V.all.in(Hp.Ptrs(m, aq), x, st, L), True{},
        Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m0, aq), x, st3, L), Hp.V.all.in(Hp.Ptrs(m0, aq), x, st, L), Hp.V.all.in(Hp.Ptrs(m, aq), x, st, L),
          dec.im_agree_v_all_in(Hp.Ptrs(m0, aq), x, st, st3, L, him_st),
          Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L), Hp.Ptrs(m0, aq), Hp.Ptrs(m, aq), Equal.sym(List<&2, U32>, Hp.Ptrs(m, aq), Hp.Ptrs(m0, aq), eptrs))),
        hrem_in0)
      +hsub3 = dec.live_sub_pull_mid(L, aq, D, L0, hsub)
      +elen_pull = dec.len_pull_mid(L, aq, D)
      +hlen3 = Equal.trans(Bool, Nat.is_le(1n+List.length(&2, U32, LD), List.length(&2, U32, L0)),
        Nat.is_le(List.length(&2, U32, LD0), List.length(&2, U32, L0)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, List.length(&2, U32, L0)), 1n+List.length(&2, U32, LD), List.length(&2, U32, LD0),
          Equal.sym(Nat, List.length(&2, U32, LD0), 1n+List.length(&2, U32, LD), elen_pull)), hlen)
      +hagr3 = Equal.trans(Bool, Hp.Agree(Con{aq, LD}, m0, Lg.St.cells(st3)), Hp.Agree(Con{aq, LD}, m0, m), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(Con{aq, LD}, m0, z), Lg.St.cells(st3), m, ec3), hagr_pull)
      +him3 = Equal.trans(Bool, dec.ImAgree(Hp.Cx.im(x), m0, Lg.St.cells(st3)), dec.ImAgree(Hp.Cx.im(x), m0, m), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.ImAgree(Hp.Cx.im(x), m0, z), Lg.St.cells(st3), m, ec3), him)
      +himga3 = Equal.trans(Bool, I.ImgOK.agree(x, m0, Lg.St.cells(st3)), I.ImgOK.agree(x, m0, m), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => I.ImgOK.agree(x, m0, z), Lg.St.cells(st3), m, ec3), himga)
      +hsame3 = dec.same_trans(st0, st, st3, Mc.M.dec.scr(), hsame,
        dec.same_trans(st, st1, st3, Mc.M.dec.scr(), dec.same_set(st, Mc.R.aq(), aq, Mc.M.dec.scr(), {==}),
          dec.same_trans(st1, st2, st3, Mc.M.dec.scr(), dec.same_set(st1, Mc.R.fl(), fl1, Mc.M.dec.scr(), {==}),
            dec.same_set(st2, Mc.R.am(), mk, Mc.M.dec.scr(), {==}))))
      +estat3 = Equal.trans(Nat, R.Stat(st3), R.Stat(st2), R.Stat(st), dec.stat_set(st2, Mc.R.am(), mk),
        Equal.trans(Nat, R.Stat(st2), R.Stat(st1), R.Stat(st), dec.stat_set(st1, Mc.R.fl(), fl1), dec.stat_set(st, Mc.R.aq(), aq)))
      +hstat3 = Equal.trans(Bool, Nat.is_le(R.Stat(st3), R.Stat(st0)), Nat.is_le(R.Stat(st), R.Stat(st0)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, R.Stat(st0)), R.Stat(st3), R.Stat(st), estat3), hstat)
      +hvstat3 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(L, Lg.St.cells(st3)), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => Nat.is_le(Hp.V.stat(L, z), 6144n), Lg.St.cells(st3), m, ec3), hvstat)
      +haq_ct3 = Equal.trans(Bool, Hp.V.counted(Lg.St.cells(st3), aq), Hp.V.counted(m, aq), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => Hp.V.counted(z, aq), Lg.St.cells(st3), m, ec3), haq_ct0)
      +emeas3 = Equal.cong(Nat, Nat, z => Nat.pred(z), 1n+List.length(&2, U32, LD), 1n+n,
        Equal.trans(Nat, 1n+List.length(&2, U32, LD), List.length(&2, U32, LD0), 1n+n,
          Equal.sym(Nat, List.length(&2, U32, LD0), 1n+List.length(&2, U32, LD), elen_pull), emeas))
      dec.rfc_set(x, st, L, rs, fs, chs, Mc.R.aq(), aq, haq_lt, {==}, hrts, hfrs, hchs, hnbf, hnbc, hai,
        dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, Hp.Ptrs(m0, aq), n, st3, L, D>,
        hr1 => hf1 => hc1 => eh1 => hnbf1 => hnbc1 => hai1 =>
          dec.rfc_set(x, st1, L, rs, fs, chs, Mc.R.fl(), fl1, hfl_lt, {==}, hr1, hf1, hc1, hnbf1, hnbc1, hai1,
            dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, Hp.Ptrs(m0, aq), n, st3, L, D>,
            hr2 => hf2 => hc2 => eh2 => hnbf2 => hnbc2 => hai2 =>
              dec.rfc_set(x, st2, L, rs, fs, chs, Mc.R.am(), mk, ham_lt, {==}, hr2, hf2, hc2, hnbf2, hnbc2, hai2,
                dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, Hp.Ptrs(m0, aq), n, st3, L, D>,
                hr3 => hf3 => hc3 => eh3 => hnbf3 => hnbc3 => hai3 =>
                  dec.PartInv{hrm3, hraq3, hram3, hfl3, hact3, hd_cells3, hnoref3, hcnt3, hap3, hclo3, hrem_in3,
                    hr3, hf3, hc3, hai3, hnbf3, hnbc3,
                    Equal.trans(List<&2, U32>, Hp.V.held(st3, rs, fs, chs), Hp.V.held(st2, rs, fs, chs), Hp.V.held(st0, rs, fs, chs), eh3,
                      Equal.trans(List<&2, U32>, Hp.V.held(st2, rs, fs, chs), Hp.V.held(st1, rs, fs, chs), Hp.V.held(st0, rs, fs, chs), eh2,
                        Equal.trans(List<&2, U32>, Hp.V.held(st1, rs, fs, chs), Hp.V.held(st, rs, fs, chs), Hp.V.held(st0, rs, fs, chs), eh1, eheld))),
                    hsub3, hlen3, hagr3, him3, himga3, hsame3,
                    Equal.trans(U32, Lg.St.next(st3), Lg.St.next(st), Lg.St.next(st0), enx3, enx),
                    hstat3, hvstat3, haq_cells, haq_ct3, {==}, emeas3})))

def dec.loop_inv_of_release(+x: Hp.Cx, +st0: Cr.Cir.State, +L0: List<&2, U32>, +D_ext: List<&2, U32>,
  +c: U32, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +aq: U32, +mk: U32, +n: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +D: List<&2, U32>,
  inv: dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, [], n, st, L, D>) ->
  dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, R.Release.st(st, aq), L, D> &
    {List.length(&2, U32, List.append(&2, U32, L, D)) == n : Nat}:
  match inv:
    case dec.PartInv{+hrm, +hraq, +hram, +hfl, +hact, +hd_cells, +hnoref, +hcnt, +hap, +hclo, +hrem_in,
      +hrts, +hfrs, +hchs, +hai, +hnbf, +hnbc, +eheld, +hsub, +hlen, +hagr, +him, +himga, +hsame,
      +enx, +hstat, +hvstat, +haq_cells, +haq_ct, +emk, +emeas}:
      +LD = List.append(&2, U32, L, D)
      +A = List.append(&2, U32, LD, D_ext)
      +st3 = R.Release.st(st, aq)
      +s1 = Lg.St.store(st, 0n, aq, Mc.K.free())
      +s2 = Lg.St.store(s1, 1n, aq, Lg.St.reg(st, Mc.R.free()))
      +m = Lg.St.cells(st)
      +m1 = Cr.Cir.Cells.set(m, aq, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m, aq), Mc.K.free()))
      +m2 = Cr.Cir.Cells.set(m1, aq, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, aq), Lg.St.reg(st, Mc.R.free())))
      +ec3 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st3), Lg.St.cells(s2), m2, Lg.cells.set(s2, Mc.R.free(), aq),
        Equal.trans(Cr.Cir.Cells, Lg.St.cells(s2),
          Cr.Cir.Cells.set(Lg.St.cells(s1), aq, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(s1), aq), Lg.St.reg(st, Mc.R.free()))), m2,
          Lg.cells.store(s1, 1n, aq, Lg.St.reg(st, Mc.R.free())),
          Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, aq, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(z, aq), Lg.St.reg(st, Mc.R.free()))),
            Lg.St.cells(s1), m1, Lg.cells.store(st, 0n, aq, Mc.K.free()))))
      +enx3 = Equal.trans(U32, Lg.St.next(st3), Lg.St.next(s2), Lg.St.next(st), Lg.next.set(s2, Mc.R.free(), aq),
        Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), Lg.St.next(st),
          Lg.next.store(s1, 1n, aq, Lg.St.reg(st, Mc.R.free())), Lg.next.store(st, 0n, aq, Mc.K.free())))
      +hfx = K.bool.and_r(Hp.Part(x, st, Con{aq, A}), Hp.Fix(x, st), hrm)
      +hnr = dec.fix_parts(x, st, hfx, {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}, _ => _ => _ => _ => _ => _ => h => _ => _ => _ => h)
      +hfr_lt2 = Equal.trans(Bool, Nat.is_lt(Mc.R.free(), Lg.St.nregs(s2)), Nat.is_lt(Mc.R.free(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.free(), z), Lg.St.nregs(s2), Mc.Mach.regs(),
          Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), Mc.Mach.regs(), Lg.nregs.store(s1, 1n, aq, Lg.St.reg(st, Mc.R.free())),
            Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.store(st, 0n, aq, Mc.K.free()), hnr))), {==})
      +hoa = dec.room_own_mem(x, st, Con{aq, A}, aq, hrm, K.bool.or_l(U32.is_eq(aq, aq), K.Mem(A, aq), dec.u32_eq_refl(aq)))
      +hgt = dec.fix_own_gt_im(x, st, aq, hfx, hoa)
      +hnm_A = K.bool.not_t(K.Mem(A, aq), K.bool.and_l(Bool.not(K.Mem(A, aq)), Hp.V.nodup(A), dec.room_nodup(x, st, Con{aq, A}, hrm)))
      +hnm_LD = dec.or_fl(K.Mem(LD, aq), K.Mem(D_ext, aq),
        Equal.trans(Bool, Bool.or(K.Mem(LD, aq), K.Mem(D_ext, aq)), K.Mem(A, aq), False{},
          Equal.sym(Bool, K.Mem(A, aq), Bool.or(K.Mem(LD, aq), K.Mem(D_ext, aq)), dec.mem_app(LD, D_ext, aq)), hnm_A))
      +hnm_L = dec.or_fl(K.Mem(L, aq), K.Mem(D, aq),
        Equal.trans(Bool, Bool.or(K.Mem(L, aq), K.Mem(D, aq)), K.Mem(LD, aq), False{},
          Equal.sym(Bool, K.Mem(LD, aq), Bool.or(K.Mem(L, aq), K.Mem(D, aq)), dec.mem_app(L, D, aq)), hnm_LD))
      +hnm_D = dec.or_fr(K.Mem(L, aq), K.Mem(D, aq),
        Equal.trans(Bool, Bool.or(K.Mem(L, aq), K.Mem(D, aq)), K.Mem(LD, aq), False{},
          Equal.sym(Bool, K.Mem(LD, aq), Bool.or(K.Mem(L, aq), K.Mem(D, aq)), dec.mem_app(L, D, aq)), hnm_LD))
      +hrm3 = dec.part_release(x, st, aq, A, hrm)
      +hagr_st_ld = Hp.agree.trans(LD, m, m1, m2, Hp.agree.store.out(LD, m, aq, 0n, Mc.K.free(), hnm_LD), Hp.agree.store1(LD, m1, aq, Lg.St.reg(st, Mc.R.free())))
      +hagr_st_L = Hp.agree.trans(L, m, m1, m2, Hp.agree.store.out(L, m, aq, 0n, Mc.K.free(), hnm_L), Hp.agree.store1(L, m1, aq, Lg.St.reg(st, Mc.R.free())))
      +hagr_st_D = Hp.agree.trans(D, m, m1, m2, Hp.agree.store.out(D, m, aq, 0n, Mc.K.free(), hnm_D), Hp.agree.store1(D, m1, aq, Lg.St.reg(st, Mc.R.free())))
      +hfd1_L = dec.fd1_agree_trans(L, m, m1, m2, dec.fd1_agree_store_out(L, m, aq, 0n, Mc.K.free(), hnm_L),
        dec.fd1_agree_store_out(L, m1, aq, 1n, Lg.St.reg(st, Mc.R.free()), hnm_L))
      +hfd1_D = dec.fd1_agree_trans(D, m, m1, m2, dec.fd1_agree_store_out(D, m, aq, 0n, Mc.K.free(), hnm_D),
        dec.fd1_agree_store_out(D, m1, aq, 1n, Lg.St.reg(st, Mc.R.free()), hnm_D))
      +efl3 = Equal.trans(U32, Lg.St.reg(st3, Mc.R.fl()), Lg.St.reg(s2, Mc.R.fl()), Lg.St.reg(st, Mc.R.fl()),
        dec.st_reg_set_ne(s2, Mc.R.free(), aq, Mc.R.fl(), hfr_lt2, {==}),
        Equal.trans(U32, Lg.St.reg(s2, Mc.R.fl()), Lg.St.reg(s1, Mc.R.fl()), Lg.St.reg(st, Mc.R.fl()),
          dec.st_reg_store(s1, 1n, aq, Lg.St.reg(st, Mc.R.free()), Mc.R.fl()), dec.st_reg_store(st, 0n, aq, Mc.K.free(), Mc.R.fl())))
      +hfl3 = {(
        %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st3), m2, ec3) : {dec.FlList(D, _, Lg.St.reg(st3, Mc.R.fl())) == True{} : Bool}
        %Equal.sym(U32, Lg.St.reg(st3, Mc.R.fl()), Lg.St.reg(st, Mc.R.fl()), efl3) : {dec.FlList(D, m2, _) == True{} : Bool}
        dec.fl_list_agree(D, m, m2, Lg.St.reg(st, Mc.R.fl()), hfd1_D, hfl)
      ) : {dec.FlList(D, Lg.St.cells(st3), Lg.St.reg(st3, Mc.R.fl())) == True{} : Bool}}
      +hact3 = Equal.trans(Bool, dec.AllCounted(D, Lg.St.cells(st3)), dec.AllCounted(D, m2), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.AllCounted(D, z), Lg.St.cells(st3), m2, ec3),
        dec.all_counted_agree(D, m, m2, hagr_st_D, hact))
      +hnoref3 = Equal.trans(Bool, dec.NoRefRem(D, LD, [], Lg.St.cells(st3), rs), dec.NoRefRem(D, LD, [], m2, rs), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.NoRefRem(D, LD, [], z, rs), Lg.St.cells(st3), m2, ec3),
        dec.noref_rem_agree(D, LD, [], m, m2, rs, hagr_st_ld, hnoref))
      +hcnt3 = Equal.trans(Bool, dec.CntRem(L, LD, [], Lg.St.cells(st3), rs), dec.CntRem(L, LD, [], m2, rs), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.CntRem(L, LD, [], z, rs), Lg.St.cells(st3), m2, ec3),
        dec.cnt_rem_agree(L, LD, [], m, m2, rs, hagr_st_L, hfd1_L, hagr_st_ld, hcnt))
      +hap3 = Equal.trans(Bool, dec.all_pos(L, Lg.St.cells(st3)), dec.all_pos(L, m2), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.all_pos(L, z), Lg.St.cells(st3), m2, ec3),
        dec.all_pos_store_out(L, m1, aq, 1n, Lg.St.reg(st, Mc.R.free()), hnm_L, dec.all_pos_store_out(L, m, aq, 0n, Mc.K.free(), hnm_L, hap)))
      +him_st = Equal.trans(Bool, dec.ImAgree(Hp.Cx.im(x), m, Lg.St.cells(st3)), dec.ImAgree(Hp.Cx.im(x), m, m2), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.ImAgree(Hp.Cx.im(x), m, z), Lg.St.cells(st3), m2, ec3),
        dec.im_agree_trans(Hp.Cx.im(x), m, m1, m2, dec.im_agree_store_own(x, st, aq, 0n, Mc.K.free(), hfx, hoa), dec.im_agree_store1(Hp.Cx.im(x), m1, aq, Lg.St.reg(st, Mc.R.free()))))
      +hclo3 = dec.clo_go_agree(LD, x, st, st3, L,
        Equal.trans(Bool, Hp.Agree(LD, m, Lg.St.cells(st3)), Hp.Agree(LD, m, m2), True{},
          Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(LD, m, z), Lg.St.cells(st3), m2, ec3), hagr_st_ld), him_st, hclo)
      +hsub3 = K.bool.and_r(K.Mem(L0, aq), R.Live.sub(LD, L0), hsub)
      +hlen3 = dec.fromT(Nat.is_le(List.length(&2, U32, LD), List.length(&2, U32, L0)),
        N.le_trans(List.length(&2, U32, LD), 1n+List.length(&2, U32, LD), List.length(&2, U32, L0),
          N.le_succ(List.length(&2, U32, LD), List.length(&2, U32, LD), N.le_refl(List.length(&2, U32, LD))),
          N.toLe(1n+List.length(&2, U32, LD), List.length(&2, U32, L0), hlen)))
      +hagr3 = Hp.agree.trans(LD, Lg.St.cells(st0), m, Lg.St.cells(st3),
        K.bool.and_r(Hp.V.same(Lg.St.cells(st0), m, aq), Hp.Agree(LD, Lg.St.cells(st0), m), hagr),
        Equal.trans(Bool, Hp.Agree(LD, m, Lg.St.cells(st3)), Hp.Agree(LD, m, m2), True{},
          Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(LD, m, z), Lg.St.cells(st3), m2, ec3), hagr_st_ld))
      +him3 = dec.im_agree_trans(Hp.Cx.im(x), Lg.St.cells(st0), m, Lg.St.cells(st3), him, him_st)
      +hout0 = K.bool.or_l(Nat.is_eq(0n, 1n) || U32.is_lt(Hp.Cx.im(x), aq), U32.is_le(Mc.I.cache(), aq) && U32.is_lt(aq, Mc.I.table()),
        K.bool.or_r(Nat.is_eq(0n, 1n), U32.is_lt(Hp.Cx.im(x), aq), hgt))
      +hout1 = K.bool.or_l(Nat.is_eq(1n, 1n) || U32.is_lt(Hp.Cx.im(x), aq), U32.is_le(Mc.I.cache(), aq) && U32.is_lt(aq, Mc.I.table()),
        K.bool.or_l(Nat.is_eq(1n, 1n), U32.is_lt(Hp.Cx.im(x), aq), {==}))
      +himga3 = dec.img_agree_trans(x, Lg.St.cells(st0), m, Lg.St.cells(st3), himga,
        Equal.trans(Bool, I.ImgOK.agree(x, m, Lg.St.cells(st3)), I.ImgOK.agree(x, m, m2), True{},
          Equal.cong(Cr.Cir.Cells, Bool, z => I.ImgOK.agree(x, m, z), Lg.St.cells(st3), m2, ec3),
          dec.img_agree_trans(x, m, m1, m2, I.img.store(x, m, aq, 0n, Mc.K.free(), hout0), I.img.store(x, m1, aq, 1n, Lg.St.reg(st, Mc.R.free()), hout1))))
      +hsame3 = dec.same_trans(st0, st, st3, Mc.M.dec.scr(), hsame,
        dec.same_trans(st, s1, st3, Mc.M.dec.scr(), dec.same_store(st, 0n, aq, Mc.K.free(), Mc.M.dec.scr()),
          dec.same_trans(s1, s2, st3, Mc.M.dec.scr(), dec.same_store(s1, 1n, aq, Lg.St.reg(st, Mc.R.free()), Mc.M.dec.scr()),
            dec.same_set(s2, Mc.R.free(), aq, Mc.M.dec.scr(), {==}))))
      +estat_s2 = Equal.trans(Nat, R.Stat(st3), R.Stat(s2), R.Stat(s1), dec.stat_set(s2, Mc.R.free(), aq), dec.stat_store1(s1, aq, Lg.St.reg(st, Mc.R.free())))
      +hstat3 = dec.fromT(Nat.is_le(R.Stat(st3), R.Stat(st0)),
        N.le_rw_l(R.Stat(s1), R.Stat(st3), R.Stat(st0), Equal.sym(Nat, R.Stat(st3), R.Stat(s1), estat_s2),
          N.le_trans(R.Stat(s1), R.Stat(st), R.Stat(st0), dec.stat_store_free(st, aq), N.toLe(R.Stat(st), R.Stat(st0), hstat))))
      +hvstat3 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(L, Lg.St.cells(st3)), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(L, Lg.St.cells(st3)), Hp.V.stat(L, m),
          dec.v_stat_agree(L, m, Lg.St.cells(st3),
            Equal.trans(Bool, Hp.Agree(L, m, Lg.St.cells(st3)), Hp.Agree(L, m, m2), True{},
              Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(L, m, z), Lg.St.cells(st3), m2, ec3), hagr_st_L))), hvstat)
      dec.rfc_release(x, st, L, rs, fs, chs, aq, hfx, hoa, hnm_L, hrts, hfrs, hchs, hnbf, hnbc, hai,
        dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st3, L, D> & {List.length(&2, U32, LD) == n : Nat},
        hr3 => hf3 => hc3 => eh3 => hnbf3 => hnbc3 => hai3 =>
          (dec.LoopInv{hrm3, hfl3, hact3, hd_cells, hnoref3, hcnt3, hap3, hclo3, hr3, hf3, hc3, hai3, hnbf3, hnbc3,
            Equal.trans(List<&2, U32>, Hp.V.held(st3, rs, fs, chs), Hp.V.held(st, rs, fs, chs), Hp.V.held(st0, rs, fs, chs), eh3, eheld),
            hsub3, hlen3, hagr3, him3, himga3, hsame3,
            Equal.trans(U32, Lg.St.next(st3), Lg.St.next(st), Lg.St.next(st0), enx3, enx), hstat3, hvstat3}, emeas))

def dec.while_body(+x: Hp.Cx, +st0: Cr.Cir.State, +L0: List<&2, U32>, +D_ext: List<&2, U32>,
  +c: U32, +d: Nat, +t_c: Bk.Term, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +aq: U32, +n: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +D: List<&2, U32>,
  +he_c: {Hp.V.tm(U32.to_nat(Lg.St.next(st0)), x, Lg.St.cells(st0), c, d) == Some{t_c} : Maybe<&2, Bk.Term>},
  inv: dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st, L, Con{aq, D}>,
  +emeas: {List.length(&2, U32, List.append(&2, U32, L, Con{aq, D})) == 1n+n : Nat}) ->
  Lg.Tot(Mc.M.do([
      Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
      Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
      Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
      Mc.M.free.part(2n, 1),
      Mc.M.free.part(3n, 2),
      Mc.M.free.part(4n, 4),
      Mc.M.release(Mc.R.aq())]), st, 0n,
    st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> ->
      dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st2, L2, D2> & {List.length(&2, U32, List.append(&2, U32, L2, D2)) == n : Nat}, Lg.No):
  match inv:
    case dec.LoopInv{+hrm, +hfl, +hact, +hd_cells, +hnoref, +hcnt, +hap, +hclo,
      +hrts, +hfrs, +hchs, +hai, +hnbf, +hnbc, +eheld, +hsub, +hlen, +hagr, +him, +himga, +hsame, +enx, +hstat, +hvstat}:
      +inv0 = {dec.LoopInv{hrm, hfl, hact, hd_cells, hnoref, hcnt, hap, hclo,
        hrts, hfrs, hchs, hai, hnbf, hnbc, eheld, hsub, hlen, hagr, him, himga, hsame, enx, hstat, hvstat}
        : dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st, L, Con{aq, D}>}
      +m = Lg.St.cells(st)
      +m0 = Lg.St.cells(st0)
      +mk = Hp.V.mask(m0, aq)
      +fl1 = Hp.Fd(1n, m, aq)
      +st1 = Lg.St.set(st, Mc.R.aq(), aq)
      +st2 = Lg.St.set(st1, Mc.R.fl(), fl1)
      +st3 = Lg.St.set(st2, Mc.R.am(), mk)
      +LD0 = List.append(&2, U32, L, Con{aq, D})
      +A0 = List.append(&2, U32, LD0, D_ext)
      +hfx = K.bool.and_r(Hp.Part(x, st, A0), Hp.Fix(x, st), hrm)
      +hnr = dec.fix_parts(x, st, hfx, {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}, _ => _ => _ => _ => _ => _ => h => _ => _ => _ => h)
      +himg = dec.fix_parts(x, st, hfx, {Hp.ImgOK(x, m) == True{} : Bool}, h => _ => _ => _ => _ => _ => _ => _ => _ => _ => h)
      +haq_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.aq(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.aq(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.aq(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnr), {==})
      +hfl_lt0 = Equal.trans(Bool, Nat.is_lt(Mc.R.fl(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.fl(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.fl(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnr), {==})
      +hnr1 = Equal.trans(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.aq(), aq), hnr)
      +hfl_lt1 = Equal.trans(Bool, Nat.is_lt(Mc.R.fl(), Lg.St.nregs(st1)), Nat.is_lt(Mc.R.fl(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.fl(), z), Lg.St.nregs(st1), Mc.Mach.regs(), hnr1), {==})
      +hnr2 = Equal.trans(Nat, Lg.St.nregs(st2), Lg.St.nregs(st1), Mc.Mach.regs(), Lg.nregs.set(st1, Mc.R.fl(), fl1), hnr1)
      +ham_lt2 = Equal.trans(Bool, Nat.is_lt(Mc.R.am(), Lg.St.nregs(st2)), Nat.is_lt(Mc.R.am(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.am(), z), Lg.St.nregs(st2), Mc.Mach.regs(), hnr2), {==})
      +eaq_fl = dec.u32_eq_ok(Lg.St.reg(st, Mc.R.fl()), aq,
        dec.and3_2(Bool.not(U32.is_zero(Lg.St.reg(st, Mc.R.fl()))), U32.is_eq(Lg.St.reg(st, Mc.R.fl()), aq), dec.FlList(D, m, fl1), hfl))
      +hr_fl0 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st, Mc.R.fl()), Some{Lg.St.reg(st, Mc.R.fl())}, Some{aq},
        Lg.reg.some(st, Mc.R.fl(), hfl_lt0), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Lg.St.reg(st, Mc.R.fl()), aq, eaq_fl))
      +hm_aq_LD0 = Equal.trans(Bool, K.Mem(LD0, aq), Bool.or(K.Mem(L, aq), K.Mem(Con{aq, D}, aq)), True{}, dec.mem_app(L, Con{aq, D}, aq),
        K.bool.or_r(K.Mem(L, aq), K.Mem(Con{aq, D}, aq), K.bool.or_l(U32.is_eq(aq, aq), K.Mem(D, aq), dec.u32_eq_refl(aq))))
      +hm_aq_A0 = Equal.trans(Bool, K.Mem(A0, aq), Bool.or(K.Mem(LD0, aq), K.Mem(D_ext, aq)), True{}, dec.mem_app(LD0, D_ext, aq),
        K.bool.or_l(K.Mem(LD0, aq), K.Mem(D_ext, aq), hm_aq_LD0))
      +hc_aq0 = dec.fix_own_is_cell(x, st, aq, hfx, dec.room_own_mem(x, st, A0, aq, hrm, hm_aq_A0))
      +hc_aq1 = {(
        %Equal.sym(U32, Lg.St.image(st1), Lg.St.image(st), dec.st_image_set(st, Mc.R.aq(), aq)) :
          {Cr.Cir.is_cell(aq, _, Lg.St.first(st1), Lg.St.next(st1)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.first(st1), Lg.St.first(st), dec.st_first_set(st, Mc.R.aq(), aq)) :
          {Cr.Cir.is_cell(aq, Lg.St.image(st), _, Lg.St.next(st1)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.next(st1), Lg.St.next(st), Lg.next.set(st, Mc.R.aq(), aq)) :
          {Cr.Cir.is_cell(aq, Lg.St.image(st), Lg.St.first(st), _) == True{} : Bool}
        hc_aq0
      ) : {Lg.St.is_cell(st1, aq) == True{} : Bool}}
      +hc_aq2 = {(
        %Equal.sym(U32, Lg.St.image(st2), Lg.St.image(st1), dec.st_image_set(st1, Mc.R.fl(), fl1)) :
          {Cr.Cir.is_cell(aq, _, Lg.St.first(st2), Lg.St.next(st2)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st1), dec.st_first_set(st1, Mc.R.fl(), fl1)) :
          {Cr.Cir.is_cell(aq, Lg.St.image(st1), _, Lg.St.next(st2)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st1), Lg.next.set(st1, Mc.R.fl(), fl1)) :
          {Cr.Cir.is_cell(aq, Lg.St.image(st1), Lg.St.first(st1), _) == True{} : Bool}
        hc_aq1
      ) : {Lg.St.is_cell(st2, aq) == True{} : Bool}}
      +hr_aq1 = dec.reg_set_same(st, Mc.R.aq(), aq, haq_lt)
      +hr_aq2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.aq()), Lg.Reg(st1, Mc.R.aq()), Some{aq},
        dec.reg_set_ne(st1, Mc.R.fl(), fl1, Mc.R.aq(), hfl_lt1, {==}), hr_aq1)
      +ev_fl1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(1n, Mc.M.g(Mc.R.aq())), st1), Some{Hp.Fd(1n, Lg.St.cells(st1), aq)}, Some{fl1},
        dec.eval_field_g(1n, Mc.R.aq(), st1, aq, hr_aq1, hc_aq1),
        Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(1n, z, aq)}, Lg.St.cells(st1), m, Lg.cells.set(st, Mc.R.aq(), aq)))
      +haq_ct = K.bool.and_l(Hp.V.counted(m, aq), dec.AllCounted(D, m), hact)
      +hlt_aq = dec.and3_1(U32.is_lt(Hp.Tg(m, aq), 19), Bool.not(Hp.Fl(m, aq, Mc.F.static())), Bool.not(Hp.Fl(m, aq, Mc.F.build())), haq_ct)
      +hnb_aq = K.bool.not_t(Hp.Fl(m, aq, Mc.F.build()),
        dec.and3_3(U32.is_lt(Hp.Tg(m, aq), 19), Bool.not(Hp.Fl(m, aq, Mc.F.static())), Bool.not(Hp.Fl(m, aq, Mc.F.build())), haq_ct))
      +ec2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st1), m, Lg.cells.set(st1, Mc.R.fl(), fl1), Lg.cells.set(st, Mc.R.aq(), aq))
      +hfx2 = dec.fix_set(x, st1, Mc.R.fl(), fl1, dec.fix_set(x, st, Mc.R.aq(), aq, hfx, {==}), {==})
      +htbl2 = dec.fix_tbl_is_cell(x, st2, Hp.Tg(Lg.St.cells(st2), aq), hfx2,
        Equal.trans(Bool, U32.is_lt(Hp.Tg(Lg.St.cells(st2), aq), 19), U32.is_lt(Hp.Tg(m, aq), 19), True{},
          Equal.cong(Cr.Cir.Cells, Bool, z => U32.is_lt(Hp.Tg(z, aq), 19), Lg.St.cells(st2), m, ec2), hlt_aq))
      +htbl_ok = I.img.table(x, m, Hp.Tg(m, aq), himg, hlt_aq)
      +emk_tbl = dec.u32_eq_ok(Hp.Fd(2n, m, U32.add(Mc.I.table(), Hp.Tg(m, aq))), Hs.Tbl.mask(Hp.Tg(m, aq)),
        K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, U32.add(Mc.I.table(), Hp.Tg(m, aq))), Hs.Tbl.mask(Hp.Tg(m, aq))),
          Nat.is_eq(U32.to_nat(U32.and(Hp.Fd(3n, m, U32.add(Mc.I.table(), Hp.Tg(m, aq))), 3)), Hs.Tbl.bind(Hp.Tg(m, aq), 2n)),
          K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, U32.add(Mc.I.table(), Hp.Tg(m, aq))), Hs.Tbl.mask(Hp.Tg(m, aq))) &&
            Nat.is_eq(U32.to_nat(U32.and(Hp.Fd(3n, m, U32.add(Mc.I.table(), Hp.Tg(m, aq))), 3)), Hs.Tbl.bind(Hp.Tg(m, aq), 2n)),
            Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, U32.add(Mc.I.table(), Hp.Tg(m, aq))), 2n), 3)), Hs.Tbl.bind(Hp.Tg(m, aq), 3n)),
            K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, U32.add(Mc.I.table(), Hp.Tg(m, aq))), Hs.Tbl.mask(Hp.Tg(m, aq))) &&
              Nat.is_eq(U32.to_nat(U32.and(Hp.Fd(3n, m, U32.add(Mc.I.table(), Hp.Tg(m, aq))), 3)), Hs.Tbl.bind(Hp.Tg(m, aq), 2n)) &&
              Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, U32.add(Mc.I.table(), Hp.Tg(m, aq))), 2n), 3)), Hs.Tbl.bind(Hp.Tg(m, aq), 3n)),
              Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, U32.add(Mc.I.table(), Hp.Tg(m, aq))), 4n), 3)), Hs.Tbl.bind(Hp.Tg(m, aq), 4n)),
              K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, U32.add(Mc.I.table(), Hp.Tg(m, aq))), Hs.Tbl.mask(Hp.Tg(m, aq))) &&
                Nat.is_eq(U32.to_nat(U32.and(Hp.Fd(3n, m, U32.add(Mc.I.table(), Hp.Tg(m, aq))), 3)), Hs.Tbl.bind(Hp.Tg(m, aq), 2n)) &&
                Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, U32.add(Mc.I.table(), Hp.Tg(m, aq))), 2n), 3)), Hs.Tbl.bind(Hp.Tg(m, aq), 3n)) &&
                Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, U32.add(Mc.I.table(), Hp.Tg(m, aq))), 4n), 3)), Hs.Tbl.bind(Hp.Tg(m, aq), 4n)),
                Hp.V.beq(U32.is_ne(Hp.Fd(4n, m, U32.add(Mc.I.table(), Hp.Tg(m, aq))), 0), Hs.Tbl.former(Hp.Tg(m, aq))), htbl_ok)))))
      +e0_aq = dec.v_same_fd0(m0, m, aq, dec.agree_mem(LD0, m0, m, aq, hagr, hm_aq_LD0))
      +emk_0 = Equal.trans(U32, Hp.Fd(2n, m, U32.add(Mc.I.table(), Hp.Tg(m, aq))), Hs.Tbl.mask(Hp.Tg(m, aq)), mk, emk_tbl,
        Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m, aq)), Hp.V.mask(m, aq), mk,
          Equal.sym(U32, Hp.V.mask(m, aq), Hs.Tbl.mask(Hp.Tg(m, aq)), dec.v_mask_nobuild(m, aq, hnb_aq)),
          Equal.cong(U32, U32, f0 => Bool.pick(U32, U32.is_ne(U32.and(f0, Mc.F.build()), 0),
            U32.and(Hs.Tbl.mask(U32.and(f0, 63)), U32.not(U32.shrn(U32.and(f0, 57344), 13n))), Hs.Tbl.mask(U32.and(f0, 63))),
            Hp.Fd(0n, m, aq), Hp.Fd(0n, m0, aq), e0_aq)))
      +ev_mk = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.entry(2n, Mc.M.g(Mc.R.aq())), st2),
        Some{Hp.Fd(2n, Lg.St.cells(st2), U32.add(Mc.I.table(), Hp.Tg(Lg.St.cells(st2), aq)))}, Some{mk},
        dec.eval_entry2(Mc.R.aq(), st2, aq, hr_aq2, hc_aq2, htbl2),
        Equal.trans(Maybe<&2, U32>, Some{Hp.Fd(2n, Lg.St.cells(st2), U32.add(Mc.I.table(), Hp.Tg(Lg.St.cells(st2), aq)))},
          Some{Hp.Fd(2n, m, U32.add(Mc.I.table(), Hp.Tg(m, aq)))}, Some{mk},
          Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(2n, z, U32.add(Mc.I.table(), Hp.Tg(z, aq)))}, Lg.St.cells(st2), m, ec2),
          Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(2n, m, U32.add(Mc.I.table(), Hp.Tg(m, aq))), mk, emk_0)))
      +rem2_1 = Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m0, aq), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m0, aq), []))
      +rem2_2 = Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m0, aq), [])
      +p3 = dec.part_inv_of_loop_st(x, st0, L0, D_ext, c, rs, fs, chs, aq, n, st, L, D, inv0, emeas)
      +e2_3 = Equal.sym(U32, Hp.Fd(2n, Lg.St.cells(st3), aq), Hp.Fd(2n, m0, aq),
        dec.v_same_fd2(m0, Lg.St.cells(st3), aq,
          Equal.trans(Bool, Hp.V.same(m0, Lg.St.cells(st3), aq), Hp.V.same(m0, m, aq), True{},
            Equal.cong(Cr.Cir.Cells, Bool, z => Hp.V.same(m0, z, aq), Lg.St.cells(st3), m,
              Equal.trans(Cr.Cir.Cells, Lg.St.cells(st3), Lg.St.cells(st2), m, Lg.cells.set(st2, Mc.R.am(), mk), ec2)),
            dec.agree_mem(LD0, m0, m, aq, hagr, hm_aq_LD0))))
      t_fp1 = dec.free_part_spec(2n, 1, x, st0, L0, D_ext, c, d, t_c, rs, fs, chs, aq, mk, Hp.Ptrs(m0, aq), rem2_1, n, st3, L, D, he_c, p3,
        Equal.cong(U32, List<&2, U32>, z => Hp.V.opt(U32.and(mk, 1), z, rem2_1), Hp.Fd(2n, m0, aq), Hp.Fd(2n, Lg.St.cells(st3), aq), e2_3),
        hb => Equal.trans(Bool, K.Mem(Hp.Ptrs(m0, aq), Hp.Fd(2n, Lg.St.cells(st3), aq)), K.Mem(Hp.Ptrs(m0, aq), Hp.Fd(2n, m0, aq)), True{},
          Equal.cong(U32, Bool, z => K.Mem(Hp.Ptrs(m0, aq), z), Hp.Fd(2n, Lg.St.cells(st3), aq), Hp.Fd(2n, m0, aq),
            Equal.sym(U32, Hp.Fd(2n, m0, aq), Hp.Fd(2n, Lg.St.cells(st3), aq), e2_3)),
          dec.v_opt_mem_l(U32.and(mk, 1), Hp.Fd(2n, m0, aq), rem2_1, hb)))
      t_rest = Lg.tot.wk(Mc.M.free.part(2n, 1), st3, 0n, 0n,
        st4 => &L4:List<&2, U32> -> &D4:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2_1, n, st4, L4, D4>,
        st4 => Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.free.part(3n, 2), Cr.Cir.Stmt.seq{Mc.M.free.part(4n, 4), Cr.Cir.Stmt.seq{Mc.M.release(Mc.R.aq()), Cr.Cir.Stmt.nop{}}}}, st4, 0n,
          st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st2, L2, D2> & {List.length(&2, U32, List.append(&2, U32, L2, D2)) == n : Nat}, Lg.No),
        Lg.No, Lg.No, {==},
        st4 => q4 => (
          match q4:
            case (+L4, (+D4, +p4)):
              +e3_4 = match p4:
                case dec.PartInv{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, +hagr4, _, _, _, _, _, _, _, _, _, _}:
                  dec.v_same_fd3(m0, Lg.St.cells(st4), aq, K.bool.and_l(Hp.V.same(m0, Lg.St.cells(st4), aq), Hp.Agree(List.append(&2, U32, L4, D4), m0, Lg.St.cells(st4)), hagr4))
              t_fp2 = dec.free_part_spec(3n, 2, x, st0, L0, D_ext, c, d, t_c, rs, fs, chs, aq, mk, rem2_1, rem2_2, n, st4, L4, D4, he_c, p4,
                Equal.cong(U32, List<&2, U32>, z => Hp.V.opt(U32.and(mk, 2), z, rem2_2), Hp.Fd(3n, m0, aq), Hp.Fd(3n, Lg.St.cells(st4), aq),
                  Equal.sym(U32, Hp.Fd(3n, Lg.St.cells(st4), aq), Hp.Fd(3n, m0, aq), e3_4)),
                hb => Equal.trans(Bool, K.Mem(Hp.Ptrs(m0, aq), Hp.Fd(3n, Lg.St.cells(st4), aq)), K.Mem(Hp.Ptrs(m0, aq), Hp.Fd(3n, m0, aq)), True{},
                  Equal.cong(U32, Bool, z => K.Mem(Hp.Ptrs(m0, aq), z), Hp.Fd(3n, Lg.St.cells(st4), aq), Hp.Fd(3n, m0, aq), e3_4),
                  dec.v_opt_mem_r(U32.and(mk, 1), Hp.Fd(2n, m0, aq), rem2_1, Hp.Fd(3n, m0, aq),
                    dec.v_opt_mem_l(U32.and(mk, 2), Hp.Fd(3n, m0, aq), rem2_2, hb))))
              Lg.tot.seq(Mc.M.free.part(3n, 2), Cr.Cir.Stmt.seq{Mc.M.free.part(4n, 4), Cr.Cir.Stmt.seq{Mc.M.release(Mc.R.aq()), Cr.Cir.Stmt.nop{}}}, st4, 0n,
                st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st2, L2, D2> & {List.length(&2, U32, List.append(&2, U32, L2, D2)) == n : Nat}, Lg.No,
                Lg.tot.wk(Mc.M.free.part(3n, 2), st4, 0n, 0n,
                  st5 => &L5:List<&2, U32> -> &D5:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, rem2_2, n, st5, L5, D5>,
                  st5 => Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.free.part(4n, 4), Cr.Cir.Stmt.seq{Mc.M.release(Mc.R.aq()), Cr.Cir.Stmt.nop{}}}, st5, 0n,
                    st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st2, L2, D2> & {List.length(&2, U32, List.append(&2, U32, L2, D2)) == n : Nat}, Lg.No),
                  Lg.No, Lg.No, {==},
                  st5 => q5 => (
                    match q5:
                      case (+L5, (+D5, +p5)):
                        +e4_5 = match p5:
                          case dec.PartInv{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, +hagr5, _, _, _, _, _, _, _, _, _, _}:
                            dec.v_same_fd4(m0, Lg.St.cells(st5), aq, K.bool.and_l(Hp.V.same(m0, Lg.St.cells(st5), aq), Hp.Agree(List.append(&2, U32, L5, D5), m0, Lg.St.cells(st5)), hagr5))
                        t_fp3 = dec.free_part_spec(4n, 4, x, st0, L0, D_ext, c, d, t_c, rs, fs, chs, aq, mk, rem2_2, [], n, st5, L5, D5, he_c, p5,
                          Equal.cong(U32, List<&2, U32>, z => Hp.V.opt(U32.and(mk, 4), z, []), Hp.Fd(4n, m0, aq), Hp.Fd(4n, Lg.St.cells(st5), aq),
                            Equal.sym(U32, Hp.Fd(4n, Lg.St.cells(st5), aq), Hp.Fd(4n, m0, aq), e4_5)),
                          hb => Equal.trans(Bool, K.Mem(Hp.Ptrs(m0, aq), Hp.Fd(4n, Lg.St.cells(st5), aq)), K.Mem(Hp.Ptrs(m0, aq), Hp.Fd(4n, m0, aq)), True{},
                            Equal.cong(U32, Bool, z => K.Mem(Hp.Ptrs(m0, aq), z), Hp.Fd(4n, Lg.St.cells(st5), aq), Hp.Fd(4n, m0, aq), e4_5),
                            dec.v_opt_mem_r(U32.and(mk, 1), Hp.Fd(2n, m0, aq), rem2_1, Hp.Fd(4n, m0, aq),
                              dec.v_opt_mem_r(U32.and(mk, 2), Hp.Fd(3n, m0, aq), rem2_2, Hp.Fd(4n, m0, aq),
                                dec.v_opt_mem_l(U32.and(mk, 4), Hp.Fd(4n, m0, aq), [], hb)))))
                        Lg.tot.seq(Mc.M.free.part(4n, 4), Cr.Cir.Stmt.seq{Mc.M.release(Mc.R.aq()), Cr.Cir.Stmt.nop{}}, st5, 0n,
                          st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st2, L2, D2> & {List.length(&2, U32, List.append(&2, U32, L2, D2)) == n : Nat}, Lg.No,
                          Lg.tot.wk(Mc.M.free.part(4n, 4), st5, 0n, 0n,
                            st6 => &L6:List<&2, U32> -> &D6:List<&2, U32> -> dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, [], n, st6, L6, D6>,
                            st6 => Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.release(Mc.R.aq()), Cr.Cir.Stmt.nop{}}, st6, 0n,
                              st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st2, L2, D2> & {List.length(&2, U32, List.append(&2, U32, L2, D2)) == n : Nat}, Lg.No),
                            Lg.No, Lg.No, {==},
                            st6 => q6 => (
                              match q6:
                                case (+L6, (+D6, p6)):
                                  match p6:
                                    case dec.PartInv{+hrm6, +hraq6, +hram6, +hfl6, +hact6, +hd_cells6, +hnoref6, +hcnt6, +hap6, +hclo6, +hrem_in6,
                                      +hrts6, +hfrs6, +hchs6, +hai6, +hnbf6, +hnbc6, +eheld6, +hsub6, +hlen6, +hagr6, +him6, +himga6, +hsame6,
                                      +enx6, +hstat6, +hvstat6, +haq_cells6, +haq_ct6, +emk6, +emeas6}:
                                      +p6_orig = {dec.PartInv{hrm6, hraq6, hram6, hfl6, hact6, hd_cells6, hnoref6, hcnt6, hap6, hclo6, hrem_in6,
                                        hrts6, hfrs6, hchs6, hai6, hnbf6, hnbc6, eheld6, hsub6, hlen6, hagr6, him6, himga6, hsame6,
                                        enx6, hstat6, hvstat6, haq_cells6, haq_ct6, emk6, emeas6}
                                        : dec.PartInv<x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, [], n, st6, L6, D6>}
                                      +A6 = {Con{aq, List.append(&2, U32, List.append(&2, U32, L6, D6), D_ext)} : List<&2, U32>}
                                      +hfx6 = K.bool.and_r(Hp.Part(x, st6, A6), Hp.Fix(x, st6), hrm6)
                                      +hnr6 = dec.fix_parts(x, st6, hfx6, {Lg.St.nregs(st6) == Mc.Mach.regs() : Nat}, _ => _ => _ => _ => _ => _ => h => _ => _ => _ => h)
                                      +hfr_lt6 = Equal.trans(Bool, Nat.is_lt(Mc.R.free(), Lg.St.nregs(st6)), Nat.is_lt(Mc.R.free(), Mc.Mach.regs()), True{},
                                        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.free(), z), Lg.St.nregs(st6), Mc.Mach.regs(), hnr6), {==})
                                      +hc_aq6 = dec.fix_own_is_cell(x, st6, aq, hfx6, dec.room_own_mem(x, st6, A6, aq, hrm6,
                                        K.bool.or_l(U32.is_eq(aq, aq), K.Mem(List.append(&2, U32, List.append(&2, U32, L6, D6), D_ext), aq), dec.u32_eq_refl(aq))))
                                      Lg.tot.seq(Mc.M.release(Mc.R.aq()), Cr.Cir.Stmt.nop{}, st6, 0n,
                                        st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st2, L2, D2> & {List.length(&2, U32, List.append(&2, U32, L2, D2)) == n : Nat}, Lg.No,
                                        dec.tot_release(Mc.R.aq(), st6, aq,
                                          t => Lg.Tot(Cr.Cir.Stmt.nop{}, t, 0n,
                                            st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st2, L2, D2> & {List.length(&2, U32, List.append(&2, U32, L2, D2)) == n : Nat}, Lg.No),
                                          hraq6, hc_aq6, hfr_lt6,
                                          dec.tot_nop(R.Release.st(st6, aq),
                                            st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st2, L2, D2> & {List.length(&2, U32, List.append(&2, U32, L2, D2)) == n : Nat},
                                            (L6, (D6, dec.loop_inv_of_release(x, st0, L0, D_ext, c, rs, fs, chs, aq, mk, n, st6, L6, D6, p6_orig))))))),
                            k => t => h => h, t_fp3))),
                  k => t => h => h, t_fp2))),
        k => t => h => h, t_fp1)
      Lg.tot.seq(Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
        Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
          Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
            Cr.Cir.Stmt.seq{Mc.M.free.part(2n, 1), Cr.Cir.Stmt.seq{Mc.M.free.part(3n, 2), Cr.Cir.Stmt.seq{Mc.M.free.part(4n, 4), Cr.Cir.Stmt.seq{Mc.M.release(Mc.R.aq()), Cr.Cir.Stmt.nop{}}}}}}}, st, 0n,
        st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st2, L2, D2> & {List.length(&2, U32, List.append(&2, U32, L2, D2)) == n : Nat}, Lg.No,
        dec.tot_set(Mc.R.aq(), Mc.M.g(Mc.R.fl()), st,
          t => Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
            Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
              Cr.Cir.Stmt.seq{Mc.M.free.part(2n, 1), Cr.Cir.Stmt.seq{Mc.M.free.part(3n, 2), Cr.Cir.Stmt.seq{Mc.M.free.part(4n, 4), Cr.Cir.Stmt.seq{Mc.M.release(Mc.R.aq()), Cr.Cir.Stmt.nop{}}}}}}}, t, 0n,
            st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st2, L2, D2> & {List.length(&2, U32, List.append(&2, U32, L2, D2)) == n : Nat}, Lg.No),
          aq, hr_fl0, haq_lt,
          Lg.tot.seq(Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
            Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
              Cr.Cir.Stmt.seq{Mc.M.free.part(2n, 1), Cr.Cir.Stmt.seq{Mc.M.free.part(3n, 2), Cr.Cir.Stmt.seq{Mc.M.free.part(4n, 4), Cr.Cir.Stmt.seq{Mc.M.release(Mc.R.aq()), Cr.Cir.Stmt.nop{}}}}}}, st1, 0n,
            st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st2, L2, D2> & {List.length(&2, U32, List.append(&2, U32, L2, D2)) == n : Nat}, Lg.No,
            dec.tot_set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq())), st1,
              t => Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
                Cr.Cir.Stmt.seq{Mc.M.free.part(2n, 1), Cr.Cir.Stmt.seq{Mc.M.free.part(3n, 2), Cr.Cir.Stmt.seq{Mc.M.free.part(4n, 4), Cr.Cir.Stmt.seq{Mc.M.release(Mc.R.aq()), Cr.Cir.Stmt.nop{}}}}}}, t, 0n,
                st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st2, L2, D2> & {List.length(&2, U32, List.append(&2, U32, L2, D2)) == n : Nat}, Lg.No),
              fl1, ev_fl1, hfl_lt1,
              Lg.tot.seq(Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
                Cr.Cir.Stmt.seq{Mc.M.free.part(2n, 1), Cr.Cir.Stmt.seq{Mc.M.free.part(3n, 2), Cr.Cir.Stmt.seq{Mc.M.free.part(4n, 4), Cr.Cir.Stmt.seq{Mc.M.release(Mc.R.aq()), Cr.Cir.Stmt.nop{}}}}}, st2, 0n,
                st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st2, L2, D2> & {List.length(&2, U32, List.append(&2, U32, L2, D2)) == n : Nat}, Lg.No,
                dec.tot_set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq())), st2,
                  t => Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.free.part(2n, 1), Cr.Cir.Stmt.seq{Mc.M.free.part(3n, 2), Cr.Cir.Stmt.seq{Mc.M.free.part(4n, 4), Cr.Cir.Stmt.seq{Mc.M.release(Mc.R.aq()), Cr.Cir.Stmt.nop{}}}}}, t, 0n,
                    st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st2, L2, D2> & {List.length(&2, U32, List.append(&2, U32, L2, D2)) == n : Nat}, Lg.No),
                  mk, ev_mk, ham_lt2,
                  Lg.tot.seq(Mc.M.free.part(2n, 1), Cr.Cir.Stmt.seq{Mc.M.free.part(3n, 2), Cr.Cir.Stmt.seq{Mc.M.free.part(4n, 4), Cr.Cir.Stmt.seq{Mc.M.release(Mc.R.aq()), Cr.Cir.Stmt.nop{}}}}, st3, 0n,
                    st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st2, L2, D2> & {List.length(&2, U32, List.append(&2, U32, L2, D2)) == n : Nat}, Lg.No, t_rest)))))))

def dec.loop_exit_post(+x: Hp.Cx, +st0: Cr.Cir.State, +L0: List<&2, U32>, +D_ext: List<&2, U32>,
  +c: U32, +d: Nat, +t_c: Bk.Term, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +st: Cr.Cir.State, +L: List<&2, U32>,
  +hfx0: {Hp.Fix(x, st0) == True{} : Bool},
  +he_c: {Hp.V.tm(U32.to_nat(Lg.St.next(st0)), x, Lg.St.cells(st0), c, d) == Some{t_c} : Maybe<&2, Bk.Term>},
  +hcg0: {Hp.Cov.go(L0, Lg.St.cells(st0), Hp.V.held(st0, Con{Hp.Rt{c, d, t_c}, rs}, fs, chs)) == True{} : Bool},
  inv: dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st, L, []>) ->
  {dec.HD(x, st, L, D_ext, rs, fs, chs) && R.Kept(st0, st, L, Mc.M.dec.scr()) && R.Shrunk(L, L0) &&
    U32.is_eq(Lg.St.next(st), Lg.St.next(st0)) && Nat.is_le(R.Stat(st), R.Stat(st0)) &&
    I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)) == True{} : Bool}:
  match inv:
    case dec.LoopInv{+hrm, +hfl, +hact, +hd_cells, +hnoref, +hcnt, +hap, +hclo,
      +hrts, +hfrs, +hchs, +hai, +hnbf, +hnbc, +eheld, +hsub, +hlen, +hagr, +him, +himga, +hsame, +enx, +hstat, +hvstat}:
      +el = dec.app_nil(U32, L)
      +hrm2 = Equal.trans(Bool, Hp.Room(x, st, List.append(&2, U32, L, D_ext)), Hp.Room(x, st, List.append(&2, U32, List.append(&2, U32, L, []), D_ext)), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.Room(x, st, List.append(&2, U32, z, D_ext)), L, List.append(&2, U32, L, []),
          Equal.sym(List<&2, U32>, List.append(&2, U32, L, []), L, el)), hrm)
      +hcnt2 = dec.cnt_rem_to_cnt_go(L, L, Lg.St.cells(st), rs,
        Equal.trans(Bool, dec.CntRem(L, L, [], Lg.St.cells(st), rs), dec.CntRem(L, List.append(&2, U32, L, []), [], Lg.St.cells(st), rs), True{},
          Equal.cong(List<&2, U32>, Bool, z => dec.CntRem(L, z, [], Lg.St.cells(st), rs), L, List.append(&2, U32, L, []),
            Equal.sym(List<&2, U32>, List.append(&2, U32, L, []), L, el)), hcnt))
      +hclo2 = Equal.trans(Bool, Hp.Clo(x, st, L), Hp.Clo.go(List.append(&2, U32, L, []), x, st, L), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.Clo.go(z, x, st, L), L, List.append(&2, U32, L, []),
          Equal.sym(List<&2, U32>, List.append(&2, U32, L, []), L, el)), hclo)
      +hsub2 = Equal.trans(Bool, R.Live.sub(L, L0), R.Live.sub(List.append(&2, U32, L, []), L0), True{},
        Equal.cong(List<&2, U32>, Bool, z => R.Live.sub(z, L0), L, List.append(&2, U32, L, []),
          Equal.sym(List<&2, U32>, List.append(&2, U32, L, []), L, el)), hsub)
      +hlen2 = Equal.trans(Bool, Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, L0)),
        Nat.is_le(List.length(&2, U32, List.append(&2, U32, L, [])), List.length(&2, U32, L0)), True{},
        Equal.cong(List<&2, U32>, Bool, z => Nat.is_le(List.length(&2, U32, z), List.length(&2, U32, L0)), L, List.append(&2, U32, L, []),
          Equal.sym(List<&2, U32>, List.append(&2, U32, L, []), L, el)), hlen)
      +hagr2 = Equal.trans(Bool, Hp.Agree(L, Lg.St.cells(st0), Lg.St.cells(st)), Hp.Agree(List.append(&2, U32, L, []), Lg.St.cells(st0), Lg.St.cells(st)), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.Agree(z, Lg.St.cells(st0), Lg.St.cells(st)), L, List.append(&2, U32, L, []),
          Equal.sym(List<&2, U32>, List.append(&2, U32, L, []), L, el)), hagr)
      +hcg2 = dec.cov_go_of_no_orphan(L, x, st0, st, L0, L, c, d, t_c, rs, fs, chs, enx, hfx0, he_c, hcg0, hsub2, dec.live_sub_refl(L),
        hagr2, him, hclo2, hcnt2, hap, hrts, hfrs, hchs, hnbf, hnbc, eheld)
      +hcov2 = dec.and3_i(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)), Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L),
        Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcg2, hai, hvstat)
      +hhd = dec.hd_mk(x, st, L, D_ext, rs, fs, chs, hrm2, hcnt2, hclo2, hrts, hfrs, hchs, hcov2)
      +hkept = K.bool.and_i(Hp.Agree(L, Lg.St.cells(st0), Lg.St.cells(st)), R.Same(st0, st, Mc.M.dec.scr()), hagr2, hsame)
      +hshr = K.bool.and_i(R.Live.sub(L, L0), Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, L0)), hsub2, hlen2)
      +hnxeq = Equal.trans(Bool, U32.is_eq(Lg.St.next(st), Lg.St.next(st0)), U32.is_eq(Lg.St.next(st0), Lg.St.next(st0)), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Lg.St.next(st0)), Lg.St.next(st), Lg.St.next(st0), enx), dec.u32_eq_refl(Lg.St.next(st0)))
      K.bool.and_i(dec.HD(x, st, L, D_ext, rs, fs, chs) && R.Kept(st0, st, L, Mc.M.dec.scr()) && R.Shrunk(L, L0) &&
        U32.is_eq(Lg.St.next(st), Lg.St.next(st0)) && Nat.is_le(R.Stat(st), R.Stat(st0)), I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)),
        K.bool.and_i(dec.HD(x, st, L, D_ext, rs, fs, chs) && R.Kept(st0, st, L, Mc.M.dec.scr()) && R.Shrunk(L, L0) &&
          U32.is_eq(Lg.St.next(st), Lg.St.next(st0)), Nat.is_le(R.Stat(st), R.Stat(st0)),
          K.bool.and_i(dec.HD(x, st, L, D_ext, rs, fs, chs) && R.Kept(st0, st, L, Mc.M.dec.scr()) && R.Shrunk(L, L0),
            U32.is_eq(Lg.St.next(st), Lg.St.next(st0)),
            K.bool.and_i(dec.HD(x, st, L, D_ext, rs, fs, chs) && R.Kept(st0, st, L, Mc.M.dec.scr()), R.Shrunk(L, L0),
              K.bool.and_i(dec.HD(x, st, L, D_ext, rs, fs, chs), R.Kept(st0, st, L, Mc.M.dec.scr()), hhd, hkept), hshr), hnxeq), hstat), himga)

def dec.while_done(+x: Hp.Cx, +st0: Cr.Cir.State, +L0: List<&2, U32>, +D_ext: List<&2, U32>,
  +c: U32, +d: Nat, +t_c: Bk.Term, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +st: Cr.Cir.State, +L: List<&2, U32>,
  +hfx0: {Hp.Fix(x, st0) == True{} : Bool},
  +he_c: {Hp.V.tm(U32.to_nat(Lg.St.next(st0)), x, Lg.St.cells(st0), c, d) == Some{t_c} : Maybe<&2, Bk.Term>},
  +hcg0: {Hp.Cov.go(L0, Lg.St.cells(st0), Hp.V.held(st0, Con{Hp.Rt{c, d, t_c}, rs}, fs, chs)) == True{} : Bool},
  +inv: dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st, L, []>) ->
  Lg.Tot(Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
      Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
      Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
      Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
      Mc.M.free.part(2n, 1),
      Mc.M.free.part(3n, 2),
      Mc.M.free.part(4n, 4),
      Mc.M.release(Mc.R.aq())])), st, 0n,
    st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st0, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L0) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st0)) && Nat.is_le(R.Stat(st2), R.Stat(st0)) &&
      I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st2)) == True{} : Bool}, Lg.No):
  +fl_v = Lg.St.reg(st, Mc.R.fl())
  +hr_fl = match inv:
    case dec.LoopInv{+hrm, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      +hfx = K.bool.and_r(Hp.Part(x, st, List.append(&2, U32, List.append(&2, U32, L, []), D_ext)), Hp.Fix(x, st), hrm)
      +hnr = dec.fix_parts(x, st, hfx, {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}, _ => _ => _ => _ => _ => _ => h => _ => _ => _ => h)
      Lg.reg.some(st, Mc.R.fl(), Equal.trans(Bool, Nat.is_lt(Mc.R.fl(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.fl(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.fl(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnr), {==}))
  +ev_c = dec.eval_op(Wa.Wasm.Op.ne{}, Mc.M.g(Mc.R.fl()), Mc.M.c(0), st, fl_v, 0, hr_fl, {==})
  +hz = match inv:
    case dec.LoopInv{_, +hfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Equal.trans(Bool, U32.is_zero(Bool.to_u32(Bool.not(U32.is_zero(fl_v)))), Bool.not(Bool.not(U32.is_zero(fl_v))), True{},
        dec.u32_zero_to_u32(Bool.not(U32.is_zero(fl_v))), Equal.cong(Bool, Bool, z => Bool.not(Bool.not(z)), U32.is_zero(fl_v), True{}, hfl))
  Lg.tot.while.done(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
      Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
      Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
      Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
      Mc.M.free.part(2n, 1),
      Mc.M.free.part(3n, 2),
      Mc.M.free.part(4n, 4),
      Mc.M.release(Mc.R.aq())]), st, 0n,
    st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st0, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L0) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st0)) && Nat.is_le(R.Stat(st2), R.Stat(st0)) &&
      I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st2)) == True{} : Bool}, Lg.No,
    Bool.to_u32(U32.is_ne(fl_v, 0)), ev_c, hz,
    (L, dec.loop_exit_post(x, st0, L0, D_ext, c, d, t_c, rs, fs, chs, st, L, hfx0, he_c, hcg0, inv)))

def dec.while_loop(n: Nat, +x: Hp.Cx, +st0: Cr.Cir.State, +L0: List<&2, U32>, +D_ext: List<&2, U32>,
  +c: U32, +d: Nat, +t_c: Bk.Term, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +st: Cr.Cir.State, +L: List<&2, U32>, +D: List<&2, U32>,
  +hfx0: {Hp.Fix(x, st0) == True{} : Bool},
  +he_c: {Hp.V.tm(U32.to_nat(Lg.St.next(st0)), x, Lg.St.cells(st0), c, d) == Some{t_c} : Maybe<&2, Bk.Term>},
  +hcg0: {Hp.Cov.go(L0, Lg.St.cells(st0), Hp.V.held(st0, Con{Hp.Rt{c, d, t_c}, rs}, fs, chs)) == True{} : Bool},
  +inv: dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st, L, D>,
  +emeas: {List.length(&2, U32, List.append(&2, U32, L, D)) == n : Nat}) ->
  Lg.Tot(Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
      Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
      Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
      Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
      Mc.M.free.part(2n, 1),
      Mc.M.free.part(3n, 2),
      Mc.M.free.part(4n, 4),
      Mc.M.release(Mc.R.aq())])), st, 0n,
    st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st0, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L0) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st0)) && Nat.is_le(R.Stat(st2), R.Stat(st0)) &&
      I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st2)) == True{} : Bool}, Lg.No):
  match n:
    case 0n:
      match D:
        case Nil{}:
          dec.while_done(x, st0, L0, D_ext, c, d, t_c, rs, fs, chs, st, L, hfx0, he_c, hcg0, inv)
        case Con{+aq, +Dr}:
          +elen = Equal.trans(Nat, 1n+List.length(&2, U32, List.append(&2, U32, L, Dr)), List.length(&2, U32, List.append(&2, U32, L, Con{aq, Dr})), 0n,
            Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, L, Con{aq, Dr})), 1n+List.length(&2, U32, List.append(&2, U32, L, Dr)), dec.len_pull_mid(L, aq, Dr)), emeas)
          Empty.absurd(Lg.Tot(Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
              Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
              Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
              Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
              Mc.M.free.part(2n, 1),
              Mc.M.free.part(3n, 2),
              Mc.M.free.part(4n, 4),
              Mc.M.release(Mc.R.aq())])), st, 0n,
            st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st0, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L0) &&
              U32.is_eq(Lg.St.next(st2), Lg.St.next(st0)) && Nat.is_le(R.Stat(st2), R.Stat(st0)) &&
              I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
            N.not_succ_le(0n, N.le_rw_r(1n, 1n+List.length(&2, U32, List.append(&2, U32, L, Dr)), 0n, elen, N.le_zero(List.length(&2, U32, List.append(&2, U32, L, Dr))))))
    case 1n+m_n:
      match D:
        case Nil{}:
          dec.while_done(x, st0, L0, D_ext, c, d, t_c, rs, fs, chs, st, L, hfx0, he_c, hcg0, inv)
        case Con{+aq, +Dr}:
          +fl_v = Lg.St.reg(st, Mc.R.fl())
          +hr_fl = match inv:
            case dec.LoopInv{+hrm, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
              +hfx = K.bool.and_r(Hp.Part(x, st, List.append(&2, U32, List.append(&2, U32, L, Con{aq, Dr}), D_ext)), Hp.Fix(x, st), hrm)
              +hnr = dec.fix_parts(x, st, hfx, {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}, _ => _ => _ => _ => _ => _ => h => _ => _ => _ => h)
              Lg.reg.some(st, Mc.R.fl(), Equal.trans(Bool, Nat.is_lt(Mc.R.fl(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.fl(), Mc.Mach.regs()), True{},
                Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.fl(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnr), {==}))
          +ev_c = dec.eval_op(Wa.Wasm.Op.ne{}, Mc.M.g(Mc.R.fl()), Mc.M.c(0), st, fl_v, 0, hr_fl, {==})
          +hnz = match inv:
            case dec.LoopInv{_, +hfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
              +hnb = dec.and3_1(Bool.not(U32.is_zero(fl_v)), U32.is_eq(fl_v, aq), dec.FlList(Dr, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), aq)), hfl)
              Equal.trans(Bool, U32.is_zero(Bool.to_u32(Bool.not(U32.is_zero(fl_v)))), Bool.not(Bool.not(U32.is_zero(fl_v))), False{},
                dec.u32_zero_to_u32(Bool.not(U32.is_zero(fl_v))), Equal.cong(Bool, Bool, z => Bool.not(z), Bool.not(U32.is_zero(fl_v)), True{}, hnb))
          t_b = dec.while_body(x, st0, L0, D_ext, c, d, t_c, rs, fs, chs, aq, m_n, st, L, Dr, he_c, inv, emeas)
          Lg.tot.while.step(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
              Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
              Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
              Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
              Mc.M.free.part(2n, 1),
              Mc.M.free.part(3n, 2),
              Mc.M.free.part(4n, 4),
              Mc.M.release(Mc.R.aq())]), st, 0n,
            st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st0, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L0) &&
              U32.is_eq(Lg.St.next(st2), Lg.St.next(st0)) && Nat.is_le(R.Stat(st2), R.Stat(st0)) &&
              I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st2)) == True{} : Bool}, Lg.No,
            Bool.to_u32(U32.is_ne(fl_v, 0)), ev_c, hnz,
            Lg.tot.wk(Mc.M.do([
                Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
                Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
                Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
                Mc.M.free.part(2n, 1),
                Mc.M.free.part(3n, 2),
                Mc.M.free.part(4n, 4),
                Mc.M.release(Mc.R.aq())]), st, 0n, 0n,
              st2 => &L2:List<&2, U32> -> &D2:List<&2, U32> -> dec.LoopInv<x, st0, L0, D_ext, c, rs, fs, chs, st2, L2, D2> & {List.length(&2, U32, List.append(&2, U32, L2, D2)) == m_n : Nat},
              st2 => Lg.Tot(Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
                  Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
                  Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
                  Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
                  Mc.M.free.part(2n, 1),
                  Mc.M.free.part(3n, 2),
                  Mc.M.free.part(4n, 4),
                  Mc.M.release(Mc.R.aq())])), st2, 0n,
                st3 => &L3:List<&2, U32> -> {dec.HD(x, st3, L3, D_ext, rs, fs, chs) && R.Kept(st0, st3, L3, Mc.M.dec.scr()) && R.Shrunk(L3, L0) &&
                  U32.is_eq(Lg.St.next(st3), Lg.St.next(st0)) && Nat.is_le(R.Stat(st3), R.Stat(st0)) &&
                  I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st3)) == True{} : Bool}, Lg.No),
              Lg.No, Lg.No, {==},
              st2 => q2 => (
                match q2:
                  case (+L2, (+D2, (inv2, +em2))):
                    dec.while_loop(m_n, x, st0, L0, D_ext, c, d, t_c, rs, fs, chs, st2, L2, D2, hfx0, he_c, hcg0, inv2, em2)),
              k => t => h => h, t_b))

def dec.dec_hd_static(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +D_ext: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +d: Nat, +t: Bk.Term, +t2: Bk.Term,
  +hs: {dec.HD(x, st, L, D_ext, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool},
  +he_c: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, d) == Some{t2} : Maybe<&2, Bk.Term>},
  +hst: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == True{} : Bool}) ->
  {dec.HD(x, st, L, D_ext, rs, fs, chs) && R.Kept(st, st, L, Mc.M.dec.scr()) && R.Shrunk(L, L) &&
    U32.is_eq(Lg.St.next(st), Lg.St.next(st)) && Nat.is_le(R.Stat(st), R.Stat(st)) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)) == True{} : Bool}:
  dec.hd_elim(x, st, L, D_ext, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hs,
    {dec.HD(x, st, L, D_ext, rs, fs, chs) && R.Kept(st, st, L, Mc.M.dec.scr()) && R.Shrunk(L, L) &&
      U32.is_eq(Lg.St.next(st), Lg.St.next(st)) && Nat.is_le(R.Stat(st), R.Stat(st)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st)) == True{} : Bool},
    hrm => hcnt => hclo => hrts => hfrs => hchs => hcov => (
      +m = Lg.St.cells(st)
      +g = U32.to_nat(Lg.St.next(st))
      +hs1 = Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs)
      +hs2 = Hp.V.held(st, rs, fs, chs)
      +hcg1 = dec.and3_1(Hp.Cov.go(L, m, hs1), Hp.V.all.in(hs1, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hai1 = dec.and3_2(Hp.Cov.go(L, m, hs1), Hp.V.all.in(hs1, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hvst = dec.and3_3(Hp.Cov.go(L, m, hs1), Hp.V.all.in(hs1, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hrts2 = dec.and4_4(Hp.V.own(x, st, c) || Hp.V.img(x, m, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Hp.V.held.at(x, st, c, d, t), Hp.Rts(rs, x, st), hrts)
      +hcnt2 = dec.cnt_go_drop_static(L, m, L, c, d, t, rs, hst, hcnt)
      +hcg2 = dec.cov_go_drop_static(L, x, st, c, d, t, t2, rs, fs, chs, he_c, hst, hcg1)
      +fc_cc = List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st))
      +ehs1 = dec.app_assoc(U32, Hp.V.cells(g, m, c), Hp.Rts.cells(rs, st), fc_cc)
      +hai2 = K.bool.and_r(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(hs2, x, st, L),
        Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(hs2, x, st, L)), Hp.V.all.in(hs1, x, st, L), True{},
          Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(hs2, x, st, L)),
            Hp.V.all.in(List.append(&2, U32, Hp.V.cells(g, m, c), hs2), x, st, L), Hp.V.all.in(hs1, x, st, L),
            Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, Hp.V.cells(g, m, c), hs2), x, st, L),
              Bool.and(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(hs2, x, st, L)), dec.v_all_in_app(Hp.V.cells(g, m, c), hs2, x, st, L)),
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L), List.append(&2, U32, Hp.V.cells(g, m, c), hs2), hs1,
              Equal.sym(List<&2, U32>, hs1, List.append(&2, U32, Hp.V.cells(g, m, c), hs2), ehs1))), hai1))
      +hhd = dec.hd_mk(x, st, L, D_ext, rs, fs, chs, hrm, hcnt2, hclo, hrts2, hfrs, hchs,
        dec.and3_i(Hp.Cov.go(L, m, hs2), Hp.V.all.in(hs2, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcg2, hai2, hvst))
      +hkept = K.bool.and_i(Hp.Agree(L, m, m), R.Same(st, st, Mc.M.dec.scr()), Hp.agree.refl(L, m), dec.same_refl(st, Mc.M.dec.scr()))
      K.bool.and_i(dec.HD(x, st, L, D_ext, rs, fs, chs) && R.Kept(st, st, L, Mc.M.dec.scr()) && R.Shrunk(L, L) &&
        U32.is_eq(Lg.St.next(st), Lg.St.next(st)) && Nat.is_le(R.Stat(st), R.Stat(st)), I.ImgOK.agree(x, m, m),
        K.bool.and_i(dec.HD(x, st, L, D_ext, rs, fs, chs) && R.Kept(st, st, L, Mc.M.dec.scr()) && R.Shrunk(L, L) &&
          U32.is_eq(Lg.St.next(st), Lg.St.next(st)), Nat.is_le(R.Stat(st), R.Stat(st)),
          K.bool.and_i(dec.HD(x, st, L, D_ext, rs, fs, chs) && R.Kept(st, st, L, Mc.M.dec.scr()) && R.Shrunk(L, L),
            U32.is_eq(Lg.St.next(st), Lg.St.next(st)),
            K.bool.and_i(dec.HD(x, st, L, D_ext, rs, fs, chs) && R.Kept(st, st, L, Mc.M.dec.scr()), R.Shrunk(L, L),
              K.bool.and_i(dec.HD(x, st, L, D_ext, rs, fs, chs), R.Kept(st, st, L, Mc.M.dec.scr()), hhd, hkept), dec.shrunk_refl(L)),
            dec.u32_eq_refl(Lg.St.next(st))), dec.fromT(Nat.is_le(R.Stat(st), R.Stat(st)), N.le_refl(R.Stat(st)))),
        dec.img_agree_refl(x, m))))

def dec.dec_hd_pos(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +D_ext: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +d: Nat, +t: Bk.Term, +t2: Bk.Term, +rc: U32,
  +hs: {dec.HD(x, st, L, D_ext, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool},
  +he_c: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, d) == Some{t2} : Maybe<&2, Bk.Term>},
  +hmem_c: {K.Mem(L, c) == True{} : Bool},
  +hlt_c: {U32.is_lt(Hp.Tg(Lg.St.cells(st), c), 19) == True{} : Bool},
  +erc: {U32.to_nat(rc) == Nat.add(Hp.V.refs(L, Lg.St.cells(st), c), Hp.Rt.count(rs, c)) : Nat},
  +hnz_rc: {U32.is_zero(rc) == False{} : Bool}) ->
  {dec.HD(x, Lg.St.store(Lg.St.set(st, Mc.R.dr(), rc), 1n, c, rc), L, D_ext, rs, fs, chs) &&
    R.Kept(st, Lg.St.store(Lg.St.set(st, Mc.R.dr(), rc), 1n, c, rc), L, Mc.M.dec.scr()) && R.Shrunk(L, L) &&
    U32.is_eq(Lg.St.next(Lg.St.store(Lg.St.set(st, Mc.R.dr(), rc), 1n, c, rc)), Lg.St.next(st)) &&
    Nat.is_le(R.Stat(Lg.St.store(Lg.St.set(st, Mc.R.dr(), rc), 1n, c, rc)), R.Stat(st)) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(Lg.St.store(Lg.St.set(st, Mc.R.dr(), rc), 1n, c, rc))) == True{} : Bool}:
  dec.hd_elim(x, st, L, D_ext, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hs,
    {dec.HD(x, Lg.St.store(Lg.St.set(st, Mc.R.dr(), rc), 1n, c, rc), L, D_ext, rs, fs, chs) &&
      R.Kept(st, Lg.St.store(Lg.St.set(st, Mc.R.dr(), rc), 1n, c, rc), L, Mc.M.dec.scr()) && R.Shrunk(L, L) &&
      U32.is_eq(Lg.St.next(Lg.St.store(Lg.St.set(st, Mc.R.dr(), rc), 1n, c, rc)), Lg.St.next(st)) &&
      Nat.is_le(R.Stat(Lg.St.store(Lg.St.set(st, Mc.R.dr(), rc), 1n, c, rc)), R.Stat(st)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(Lg.St.store(Lg.St.set(st, Mc.R.dr(), rc), 1n, c, rc))) == True{} : Bool},
    hrm => hcnt => hclo => hrts => hfrs => hchs => hcov => (
      +m = Lg.St.cells(st)
      +g = U32.to_nat(Lg.St.next(st))
      +st_a = Lg.St.set(st, Mc.R.dr(), rc)
      +st_b = Lg.St.store(st_a, 1n, c, rc)
      +m_b = Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), rc))
      +ec_a = Lg.cells.set(st, Mc.R.dr(), rc)
      +ec_b = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st_b),
        Cr.Cir.Cells.set(Lg.St.cells(st_a), c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(st_a), c), rc)), m_b,
        Lg.cells.store(st_a, 1n, c, rc),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(z, c), rc)), Lg.St.cells(st_a), m, ec_a))
      +enx_b = Equal.trans(U32, Lg.St.next(st_b), Lg.St.next(st_a), Lg.St.next(st), Lg.next.store(st_a, 1n, c, rc), Lg.next.set(st, Mc.R.dr(), rc))
      +A = List.append(&2, U32, L, D_ext)
      +hfx = K.bool.and_r(Hp.Part(x, st, A), Hp.Fix(x, st), hrm)
      +hnr = dec.fix_parts(x, st, hfx, {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}, _ => _ => _ => _ => _ => _ => h => _ => _ => _ => h)
      +hdr_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.dr(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.dr(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dr(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnr), {==})
      +hm_A = Equal.trans(Bool, K.Mem(A, c), Bool.or(K.Mem(L, c), K.Mem(D_ext, c)), True{}, dec.mem_app(L, D_ext, c), K.bool.or_l(K.Mem(L, c), K.Mem(D_ext, c), hmem_c))
      +hrm_b = dec.room_store1_in(x, st_a, A, c, rc, dec.room_set(x, st, A, Mc.R.dr(), rc, hrm, {==}, {==}), hm_A)
      +hs1 = Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs)
      +hs2 = Hp.V.held(st, rs, fs, chs)
      +hcg1 = dec.and3_1(Hp.Cov.go(L, m, hs1), Hp.V.all.in(hs1, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hai1 = dec.and3_2(Hp.Cov.go(L, m, hs1), Hp.V.all.in(hs1, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hvst = dec.and3_3(Hp.Cov.go(L, m, hs1), Hp.V.all.in(hs1, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +fc_cc = List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st))
      +ehs1 = dec.app_assoc(U32, Hp.V.cells(g, m, c), Hp.Rts.cells(rs, st), fc_cc)
      +hai_rs = K.bool.and_r(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(hs2, x, st, L),
        Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(hs2, x, st, L)), Hp.V.all.in(hs1, x, st, L), True{},
          Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(hs2, x, st, L)),
            Hp.V.all.in(List.append(&2, U32, Hp.V.cells(g, m, c), hs2), x, st, L), Hp.V.all.in(hs1, x, st, L),
            Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, Hp.V.cells(g, m, c), hs2), x, st, L),
              Bool.and(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(hs2, x, st, L)), dec.v_all_in_app(Hp.V.cells(g, m, c), hs2, x, st, L)),
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L), List.append(&2, U32, Hp.V.cells(g, m, c), hs2), hs1,
              Equal.sym(List<&2, U32>, hs1, List.append(&2, U32, Hp.V.cells(g, m, c), hs2), ehs1))), hai1))
      +hai_fc_cc = K.bool.and_r(Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L), Hp.V.all.in(fc_cc, x, st, L),
        Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L), Hp.V.all.in(fc_cc, x, st, L)), Hp.V.all.in(hs2, x, st, L), True{},
          Equal.sym(Bool, Hp.V.all.in(hs2, x, st, L), Bool.and(Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L), Hp.V.all.in(fc_cc, x, st, L)),
            dec.v_all_in_app(Hp.Rts.cells(rs, st), fc_cc, x, st, L)), hai_rs))
      +hai_fc = K.bool.and_l(Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L),
        Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L)),
          Hp.V.all.in(fc_cc, x, st, L), True{},
          Equal.sym(Bool, Hp.V.all.in(fc_cc, x, st, L),
            Bool.and(Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L)),
            dec.v_all_in_app(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st), x, st, L)), hai_fc_cc))
      +hai_cc = K.bool.and_r(Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L),
        Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L)),
          Hp.V.all.in(fc_cc, x, st, L), True{},
          Equal.sym(Bool, Hp.V.all.in(fc_cc, x, st, L),
            Bool.and(Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L)),
            dec.v_all_in_app(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st), x, st, L)), hai_fc_cc))
      +hnbf0 = dec.frs_nodes_nobuild(fs, x, st, L, hs1, Lg.St.reg(st, Mc.R.sp()), hfx,
        K.bool.and_r(Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), hfrs), hai_fc, hcg1)
      +hnbc0 = dec.chs_nodes_nobuild(chs, x, st, L, hs1, hfx,
        K.bool.and_r(Hp.V.nodup(Hp.Chs.nodes(chs, m)), Hp.Chs.all(chs, x, st), hchs), hai_cc, hcg1)
      +hap0 = dec.all_pos_of_hd.go(L, x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hfx, hcnt, hrts, hfrs, hchs, hcov, hnbf0, hnbc0, dec.live_sub_refl(L))
      +hap_b = Equal.trans(Bool, dec.all_pos(L, Lg.St.cells(st_b)), dec.all_pos(L, m_b), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.all_pos(L, z), Lg.St.cells(st_b), m_b, ec_b), dec.all_pos_store1(L, m, c, rc, hnz_rc, hap0))
      +erc0 = Equal.trans(Nat, U32.to_nat(rc), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)),
        Nat.add(Nat.add(Hp.V.refs(L, m, c), 0n), Hp.Rt.count(rs, c)), erc,
        Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(rs, c)), Hp.V.refs(L, m, c), Nat.add(Hp.V.refs(L, m, c), 0n),
          Equal.sym(Nat, Nat.add(Hp.V.refs(L, m, c), 0n), Hp.V.refs(L, m, c), dec.nat_add_zero_r(Hp.V.refs(L, m, c)))))
      +hcnt_b = dec.cnt_rem_to_cnt_go(L, L, Lg.St.cells(st_b), rs,
        Equal.trans(Bool, dec.CntRem(L, L, [], Lg.St.cells(st_b), rs), dec.CntRem(L, L, [], m_b, rs), True{},
          Equal.cong(Cr.Cir.Cells, Bool, z => dec.CntRem(L, L, [], z, rs), Lg.St.cells(st_b), m_b, ec_b),
          dec.cnt_rem_store1_dec(L, L, c, [], m, rc, rs, erc0, dec.cnt_go_to_cnt_rem_rt(L, L, m, c, d, t, rs, hcnt))))
      +hagr_b = Equal.trans(Bool, Hp.Agree(L, m, Lg.St.cells(st_b)), Hp.Agree(L, m, m_b), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(L, m, z), Lg.St.cells(st_b), m_b, ec_b), Hp.agree.store1(L, m, c, rc))
      +him_b = Equal.trans(Bool, dec.ImAgree(Hp.Cx.im(x), m, Lg.St.cells(st_b)), dec.ImAgree(Hp.Cx.im(x), m, m_b), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.ImAgree(Hp.Cx.im(x), m, z), Lg.St.cells(st_b), m_b, ec_b), dec.im_agree_store1(Hp.Cx.im(x), m, c, rc))
      +hclo_b = dec.clo_go_agree(L, x, st, st_b, L, hagr_b, him_b, hclo)
      +hrts_rs = dec.and4_4(Hp.V.own(x, st, c) || Hp.V.img(x, m, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Hp.V.held.at(x, st, c, d, t), Hp.Rts(rs, x, st), hrts)
      +hlt_a = Equal.trans(Bool, U32.is_lt(Hp.Tg(Lg.St.cells(st_a), c), 19), U32.is_lt(Hp.Tg(m, c), 19), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => U32.is_lt(Hp.Tg(z, c), 19), Lg.St.cells(st_a), m, ec_a), hlt_c)
      +hsame_b = dec.same_trans(st, st_a, st_b, Mc.M.dec.scr(), dec.same_set(st, Mc.R.dr(), rc, Mc.M.dec.scr(), {==}), dec.same_store(st_a, 1n, c, rc, Mc.M.dec.scr()))
      +estat_b = Equal.trans(Nat, R.Stat(st_b), R.Stat(st_a), R.Stat(st), dec.stat_store1(st_a, c, rc), dec.stat_set(st, Mc.R.dr(), rc))
      +hstat_b = Equal.trans(Bool, Nat.is_le(R.Stat(st_b), R.Stat(st)), Nat.is_le(R.Stat(st), R.Stat(st)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, R.Stat(st)), R.Stat(st_b), R.Stat(st), estat_b), dec.fromT(Nat.is_le(R.Stat(st), R.Stat(st)), N.le_refl(R.Stat(st))))
      +hvstat_b = Equal.trans(Bool, Nat.is_le(Hp.V.stat(L, Lg.St.cells(st_b)), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(L, Lg.St.cells(st_b)), Hp.V.stat(L, m), dec.v_stat_agree(L, m, Lg.St.cells(st_b), hagr_b)), hvst)
      +hout1 = K.bool.or_l(Nat.is_eq(1n, 1n) || U32.is_lt(Hp.Cx.im(x), c), U32.is_le(Mc.I.cache(), c) && U32.is_lt(c, Mc.I.table()),
        K.bool.or_l(Nat.is_eq(1n, 1n), U32.is_lt(Hp.Cx.im(x), c), {==}))
      +himga_b = Equal.trans(Bool, I.ImgOK.agree(x, m, Lg.St.cells(st_b)), I.ImgOK.agree(x, m, m_b), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => I.ImgOK.agree(x, m, z), Lg.St.cells(st_b), m_b, ec_b), I.img.store(x, m, c, 1n, rc, hout1))
      +hnxeq_b = Equal.trans(Bool, U32.is_eq(Lg.St.next(st_b), Lg.St.next(st)), U32.is_eq(Lg.St.next(st), Lg.St.next(st)), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Lg.St.next(st)), Lg.St.next(st_b), Lg.St.next(st), enx_b), dec.u32_eq_refl(Lg.St.next(st)))
      dec.rfc_set(x, st, L, rs, fs, chs, Mc.R.dr(), rc, hdr_lt, {==}, hrts_rs, hfrs, hchs, hnbf0, hnbc0, hai_rs,
        {dec.HD(x, st_b, L, D_ext, rs, fs, chs) && R.Kept(st, st_b, L, Mc.M.dec.scr()) && R.Shrunk(L, L) &&
          U32.is_eq(Lg.St.next(st_b), Lg.St.next(st)) && Nat.is_le(R.Stat(st_b), R.Stat(st)) &&
          I.ImgOK.agree(x, m, Lg.St.cells(st_b)) == True{} : Bool},
        hr_a => hf_a => hc_a => eh_a => hnbf_a => hnbc_a => hai_a =>
          dec.rfc_store1_lt19(x, st_a, L, rs, fs, chs, c, rc, hlt_a, hr_a, hf_a, hc_a, hnbf_a, hnbc_a, hai_a,
            {dec.HD(x, st_b, L, D_ext, rs, fs, chs) && R.Kept(st, st_b, L, Mc.M.dec.scr()) && R.Shrunk(L, L) &&
              U32.is_eq(Lg.St.next(st_b), Lg.St.next(st)) && Nat.is_le(R.Stat(st_b), R.Stat(st)) &&
              I.ImgOK.agree(x, m, Lg.St.cells(st_b)) == True{} : Bool},
            hr_b => hf_b => hc_b => eh_b => hnbf_b => hnbc_b => hai_b => (
              +eh_tot = Equal.trans(List<&2, U32>, Hp.V.held(st_b, rs, fs, chs), Hp.V.held(st_a, rs, fs, chs), hs2, eh_b, eh_a)
              +hcg_b = dec.cov_go_of_no_orphan(L, x, st, st_b, L, L, c, d, t2, rs, fs, chs, enx_b, hfx, he_c,
                hcg1, dec.live_sub_refl(L), dec.live_sub_refl(L), hagr_b, him_b, hclo_b, hcnt_b, hap_b, hr_b, hf_b, hc_b, hnbf_b, hnbc_b, eh_tot)
              +hhd_b = dec.hd_mk(x, st_b, L, D_ext, rs, fs, chs, hrm_b, hcnt_b, hclo_b, hr_b, hf_b, hc_b,
                dec.and3_i(Hp.Cov.go(L, Lg.St.cells(st_b), Hp.V.held(st_b, rs, fs, chs)), Hp.V.all.in(Hp.V.held(st_b, rs, fs, chs), x, st_b, L),
                  Nat.is_le(Hp.V.stat(L, Lg.St.cells(st_b)), 6144n), hcg_b, hai_b, hvstat_b))
              +hkept_b = K.bool.and_i(Hp.Agree(L, m, Lg.St.cells(st_b)), R.Same(st, st_b, Mc.M.dec.scr()), hagr_b, hsame_b)
              K.bool.and_i(dec.HD(x, st_b, L, D_ext, rs, fs, chs) && R.Kept(st, st_b, L, Mc.M.dec.scr()) && R.Shrunk(L, L) &&
                U32.is_eq(Lg.St.next(st_b), Lg.St.next(st)) && Nat.is_le(R.Stat(st_b), R.Stat(st)), I.ImgOK.agree(x, m, Lg.St.cells(st_b)),
                K.bool.and_i(dec.HD(x, st_b, L, D_ext, rs, fs, chs) && R.Kept(st, st_b, L, Mc.M.dec.scr()) && R.Shrunk(L, L) &&
                  U32.is_eq(Lg.St.next(st_b), Lg.St.next(st)), Nat.is_le(R.Stat(st_b), R.Stat(st)),
                  K.bool.and_i(dec.HD(x, st_b, L, D_ext, rs, fs, chs) && R.Kept(st, st_b, L, Mc.M.dec.scr()) && R.Shrunk(L, L),
                    U32.is_eq(Lg.St.next(st_b), Lg.St.next(st)),
                    K.bool.and_i(dec.HD(x, st_b, L, D_ext, rs, fs, chs) && R.Kept(st, st_b, L, Mc.M.dec.scr()), R.Shrunk(L, L),
                      K.bool.and_i(dec.HD(x, st_b, L, D_ext, rs, fs, chs), R.Kept(st, st_b, L, Mc.M.dec.scr()), hhd_b, hkept_b),
                      dec.shrunk_refl(L)), hnxeq_b), hstat_b), himga_b))))))

def dec.loop_inv_init.step(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +D_ext: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +d: Nat, +t: Bk.Term, +t2: Bk.Term,
  +hs: {dec.HD(x, st, L, D_ext, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool},
  +he_c: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, d) == Some{t2} : Maybe<&2, Bk.Term>},
  +hmem_c: {K.Mem(L, c) == True{} : Bool},
  +hct_c: {Hp.V.counted(Lg.St.cells(st), c) == True{} : Bool},
  +ez_tot: {Nat.add(Hp.V.refs(L, Lg.St.cells(st), c), Hp.Rt.count(rs, c)) == 0n : Nat}) ->
  dec.LoopInv<x, st, L, D_ext, c, rs, fs, chs,
    Lg.St.set(Lg.St.store(Lg.St.set(st, Mc.R.dr(), 0), 1n, c, 0), Mc.R.fl(), c), dec.rm(L, c), [c]>:
  dec.hd_elim(x, st, L, D_ext, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hs,
    dec.LoopInv<x, st, L, D_ext, c, rs, fs, chs,
      Lg.St.set(Lg.St.store(Lg.St.set(st, Mc.R.dr(), 0), 1n, c, 0), Mc.R.fl(), c), dec.rm(L, c), [c]>,
    hrm => hcnt => hclo => hrts => hfrs => hchs => hcov => (
      +m = Lg.St.cells(st)
      +g = U32.to_nat(Lg.St.next(st))
      +L1 = dec.rm(L, c)
      +LD1 = List.append(&2, U32, L1, [c])
      +A = List.append(&2, U32, L, D_ext)
      +A1 = List.append(&2, U32, LD1, D_ext)
      +st_a = Lg.St.set(st, Mc.R.dr(), 0)
      +st_b = Lg.St.store(st_a, 1n, c, 0)
      +st_c = Lg.St.set(st_b, Mc.R.fl(), c)
      +m_b = Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), 0))
      +ec_a = Lg.cells.set(st, Mc.R.dr(), 0)
      +ec_b = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st_b),
        Cr.Cir.Cells.set(Lg.St.cells(st_a), c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(st_a), c), 0)), m_b,
        Lg.cells.store(st_a, 1n, c, 0),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(z, c), 0)), Lg.St.cells(st_a), m, ec_a))
      +ec_c = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st_c), Lg.St.cells(st_b), m_b, Lg.cells.set(st_b, Mc.R.fl(), c), ec_b)
      +enx_c = Equal.trans(U32, Lg.St.next(st_c), Lg.St.next(st_b), Lg.St.next(st), Lg.next.set(st_b, Mc.R.fl(), c),
        Equal.trans(U32, Lg.St.next(st_b), Lg.St.next(st_a), Lg.St.next(st), Lg.next.store(st_a, 1n, c, 0), Lg.next.set(st, Mc.R.dr(), 0)))
      +hfx = K.bool.and_r(Hp.Part(x, st, A), Hp.Fix(x, st), hrm)
      +hnr = dec.fix_parts(x, st, hfx, {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}, _ => _ => _ => _ => _ => _ => h => _ => _ => _ => h)
      +hdr_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.dr(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.dr(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dr(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnr), {==})
      +hfl_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.fl(), Lg.St.nregs(st_b)), Nat.is_lt(Mc.R.fl(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.fl(), z), Lg.St.nregs(st_b), Mc.Mach.regs(),
          Equal.trans(Nat, Lg.St.nregs(st_b), Lg.St.nregs(st_a), Mc.Mach.regs(), Lg.nregs.store(st_a, 1n, c, 0),
            Equal.trans(Nat, Lg.St.nregs(st_a), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.dr(), 0), hnr))), {==})
      +hm_A = Equal.trans(Bool, K.Mem(A, c), Bool.or(K.Mem(L, c), K.Mem(D_ext, c)), True{}, dec.mem_app(L, D_ext, c), K.bool.or_l(K.Mem(L, c), K.Mem(D_ext, c), hmem_c))
      +hrm_old = dec.room_set(x, st_b, A, Mc.R.fl(), c,
        dec.room_store1_in(x, st_a, A, c, 0, dec.room_set(x, st, A, Mc.R.dr(), 0, hrm, {==}, {==}), hm_A), {==}, {==})
      +hrm_c = K.bool.and_i(Hp.Part(x, st_c, A1), Hp.Fix(x, st_c),
        Equal.trans(Bool, Hp.Part(x, st_c, A1), Hp.Part(x, st_c, List.append(&2, U32, L1, Con{c, D_ext})), True{},
          Equal.cong(List<&2, U32>, Bool, z => Hp.Part(x, st_c, z), A1, List.append(&2, U32, L1, Con{c, D_ext}), dec.app_assoc(U32, L1, [c], D_ext)),
          dec.part_move_elem(x, st_c, L, D_ext, c, K.bool.and_l(Hp.Part(x, st_c, A), Hp.Fix(x, st_c), hrm_old), hmem_c)),
        K.bool.and_r(Hp.Part(x, st_c, A), Hp.Fix(x, st_c), hrm_old))
      +hnz_c = dec.fix_own_nz(x, st, c, hfx, dec.room_own_mem(x, st, A, c, hrm, hm_A))
      +efl_c = dec.st_reg_set_same(st_b, Mc.R.fl(), c, hfl_lt)
      +efd1_c = dec.fd_store_same(m, c, 1n, 0, 1n, {==}, {==})
      +hfl_c = {(
        %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st_c), m_b, ec_c) : {dec.FlList([c], _, Lg.St.reg(st_c, Mc.R.fl())) == True{} : Bool}
        %Equal.sym(U32, Lg.St.reg(st_c, Mc.R.fl()), c, efl_c) : {dec.FlList([c], m_b, _) == True{} : Bool}
        dec.and3_i(Bool.not(U32.is_zero(c)), U32.is_eq(c, c), U32.is_zero(Hp.Fd(1n, m_b, c)),
          Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_zero(c), False{}, hnz_c), dec.u32_eq_refl(c),
          Equal.cong(U32, Bool, z => U32.is_zero(z), Hp.Fd(1n, m_b, c), 0, efd1_c))
      ) : {dec.FlList([c], Lg.St.cells(st_c), Lg.St.reg(st_c, Mc.R.fl())) == True{} : Bool}}
      +hact_c = Equal.trans(Bool, dec.AllCounted([c], Lg.St.cells(st_c)), dec.AllCounted([c], m_b), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.AllCounted([c], z), Lg.St.cells(st_c), m_b, ec_c),
        dec.all_counted_agree([c], m, m_b, Hp.agree.store1([c], m, c, 0), K.bool.and_i(Hp.V.counted(m, c), True{}, hct_c, {==})))
      +hd_cells = K.bool.and_i(K.Mem(Hp.V.cells(g, m, c), c), True{}, dec.v_cells_head(g, x, m, c, d, t2, he_c), {==})
      +erefs_mv = Equal.trans(Nat, Hp.V.refs(LD1, m, c), Hp.V.refs(List.append(&2, U32, L, []), m, c), Hp.V.refs(L, m, c),
        dec.refs_move_ld(L, [], m, c, c, hmem_c),
        Equal.cong(List<&2, U32>, Nat, z => Hp.V.refs(z, m, c), List.append(&2, U32, L, []), L, dec.app_nil(U32, L)))
      +hnoref_c = Equal.trans(Bool, dec.NoRefRem([c], LD1, [], Lg.St.cells(st_c), rs), dec.NoRefRem([c], LD1, [], m_b, rs), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.NoRefRem([c], LD1, [], z, rs), Lg.St.cells(st_c), m_b, ec_c),
        dec.noref_rem_agree([c], LD1, [], m, m_b, rs, Hp.agree.store1(LD1, m, c, 0),
          K.bool.and_i(Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(LD1, m, c), 0n), Hp.Rt.count(rs, c)), 0n), True{},
            Equal.trans(Bool, Nat.is_eq(Nat.add(Nat.add(Hp.V.refs(LD1, m, c), 0n), Hp.Rt.count(rs, c)), 0n),
              Nat.is_eq(Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), 0n), True{},
              Equal.cong(Nat, Bool, z => Nat.is_eq(Nat.add(z, Hp.Rt.count(rs, c)), 0n), Nat.add(Hp.V.refs(LD1, m, c), 0n), Hp.V.refs(L, m, c),
                Equal.trans(Nat, Nat.add(Hp.V.refs(LD1, m, c), 0n), Hp.V.refs(LD1, m, c), Hp.V.refs(L, m, c), dec.nat_add_zero_r(Hp.V.refs(LD1, m, c)), erefs_mv)),
              Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), 0n, ez_tot)), {==})))
      +ez0 = Equal.sym(Nat, Nat.add(Nat.add(Hp.V.refs(L, m, c), 0n), Hp.Rt.count(rs, c)), 0n,
        Equal.trans(Nat, Nat.add(Nat.add(Hp.V.refs(L, m, c), 0n), Hp.Rt.count(rs, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), 0n,
          Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(rs, c)), Nat.add(Hp.V.refs(L, m, c), 0n), Hp.V.refs(L, m, c), dec.nat_add_zero_r(Hp.V.refs(L, m, c))), ez_tot))
      +hcnt_L1 = dec.cnt_rem_rm_cs(L, L, [], m_b, rs, c,
        dec.cnt_rem_store1_dec(L, L, c, [], m, 0, rs, ez0, dec.cnt_go_to_cnt_rem_rt(L, L, m, c, d, t, rs, hcnt)))
      +hcnt_c = Equal.trans(Bool, dec.CntRem(L1, LD1, [], Lg.St.cells(st_c), rs), dec.CntRem(L1, LD1, [], m_b, rs), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.CntRem(L1, LD1, [], z, rs), Lg.St.cells(st_c), m_b, ec_c),
        dec.cnt_rem_move_ld(L1, L, [], c, [], m_b, rs, hmem_c,
          Equal.trans(Bool, dec.CntRem(L1, List.append(&2, U32, L, []), [], m_b, rs), dec.CntRem(L1, L, [], m_b, rs), True{},
            Equal.cong(List<&2, U32>, Bool, z => dec.CntRem(L1, z, [], m_b, rs), List.append(&2, U32, L, []), L, dec.app_nil(U32, L)), hcnt_L1)))
      +hs1 = Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs)
      +hs2 = Hp.V.held(st, rs, fs, chs)
      +hcg1 = dec.and3_1(Hp.Cov.go(L, m, hs1), Hp.V.all.in(hs1, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hai1 = dec.and3_2(Hp.Cov.go(L, m, hs1), Hp.V.all.in(hs1, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hvst = dec.and3_3(Hp.Cov.go(L, m, hs1), Hp.V.all.in(hs1, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +fc_cc = List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st))
      +ehs1 = dec.app_assoc(U32, Hp.V.cells(g, m, c), Hp.Rts.cells(rs, st), fc_cc)
      +hai_rs = K.bool.and_r(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(hs2, x, st, L),
        Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(hs2, x, st, L)), Hp.V.all.in(hs1, x, st, L), True{},
          Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(hs2, x, st, L)),
            Hp.V.all.in(List.append(&2, U32, Hp.V.cells(g, m, c), hs2), x, st, L), Hp.V.all.in(hs1, x, st, L),
            Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, Hp.V.cells(g, m, c), hs2), x, st, L),
              Bool.and(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(hs2, x, st, L)), dec.v_all_in_app(Hp.V.cells(g, m, c), hs2, x, st, L)),
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L), List.append(&2, U32, Hp.V.cells(g, m, c), hs2), hs1,
              Equal.sym(List<&2, U32>, hs1, List.append(&2, U32, Hp.V.cells(g, m, c), hs2), ehs1))), hai1))
      +hai_fc_cc = K.bool.and_r(Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L), Hp.V.all.in(fc_cc, x, st, L),
        Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L), Hp.V.all.in(fc_cc, x, st, L)), Hp.V.all.in(hs2, x, st, L), True{},
          Equal.sym(Bool, Hp.V.all.in(hs2, x, st, L), Bool.and(Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L), Hp.V.all.in(fc_cc, x, st, L)),
            dec.v_all_in_app(Hp.Rts.cells(rs, st), fc_cc, x, st, L)), hai_rs))
      +hai_fc = K.bool.and_l(Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L),
        Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L)),
          Hp.V.all.in(fc_cc, x, st, L), True{},
          Equal.sym(Bool, Hp.V.all.in(fc_cc, x, st, L),
            Bool.and(Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L)),
            dec.v_all_in_app(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st), x, st, L)), hai_fc_cc))
      +hai_cc = K.bool.and_r(Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L),
        Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L)),
          Hp.V.all.in(fc_cc, x, st, L), True{},
          Equal.sym(Bool, Hp.V.all.in(fc_cc, x, st, L),
            Bool.and(Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L)),
            dec.v_all_in_app(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st), x, st, L)), hai_fc_cc))
      +hnbf0 = dec.frs_nodes_nobuild(fs, x, st, L, hs1, Lg.St.reg(st, Mc.R.sp()), hfx,
        K.bool.and_r(Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), hfrs), hai_fc, hcg1)
      +hnbc0 = dec.chs_nodes_nobuild(chs, x, st, L, hs1, hfx,
        K.bool.and_r(Hp.V.nodup(Hp.Chs.nodes(chs, m)), Hp.Chs.all(chs, x, st), hchs), hai_cc, hcg1)
      +hnd_L = dec.nodup_app_l(L, D_ext, dec.room_nodup(x, st, A, hrm))
      +hnm_L1 = dec.rm_mem_self(L, c, hnd_L)
      +hap0 = dec.all_pos_of_hd.go(L, x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hfx, hcnt, hrts, hfrs, hchs, hcov, hnbf0, hnbc0, dec.live_sub_refl(L))
      +hap_c = Equal.trans(Bool, dec.all_pos(L1, Lg.St.cells(st_c)), dec.all_pos(L1, m_b), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.all_pos(L1, z), Lg.St.cells(st_c), m_b, ec_c),
        dec.all_pos_store_out(L1, m, c, 1n, 0, hnm_L1, dec.all_pos_rm(L, m, c, hap0)))
      +ez_rf = dec.nat_zero_add_l(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c), ez_tot)
      +hagr_c = Equal.trans(Bool, Hp.Agree(LD1, m, Lg.St.cells(st_c)), Hp.Agree(LD1, m, m_b), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(LD1, m, z), Lg.St.cells(st_c), m_b, ec_c), Hp.agree.store1(LD1, m, c, 0))
      +him_c = Equal.trans(Bool, dec.ImAgree(Hp.Cx.im(x), m, Lg.St.cells(st_c)), dec.ImAgree(Hp.Cx.im(x), m, m_b), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => dec.ImAgree(Hp.Cx.im(x), m, z), Lg.St.cells(st_c), m_b, ec_c), dec.im_agree_store1(Hp.Cx.im(x), m, c, 0))
      +hclo_c = dec.clo_go_agree(LD1, x, st, st_c, L1, hagr_c, him_c,
        dec.clo_go_move(L, [], x, st, L1, c, hmem_c,
          Equal.trans(Bool, Hp.Clo.go(List.append(&2, U32, L, []), x, st, L1), Hp.Clo.go(L, x, st, L1), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.Clo.go(z, x, st, L1), List.append(&2, U32, L, []), L, dec.app_nil(U32, L)),
            dec.clo_go_rm_target(L, x, st, L, c, ez_rf, hclo))))
      +hrts_rs = dec.and4_4(Hp.V.own(x, st, c) || Hp.V.img(x, m, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Hp.V.held.at(x, st, c, d, t), Hp.Rts(rs, x, st), hrts)
      +hlt_c = dec.and3_1(U32.is_lt(Hp.Tg(m, c), 19), Bool.not(Hp.Fl(m, c, Mc.F.static())), Bool.not(Hp.Fl(m, c, Mc.F.build())), hct_c)
      +hns_c = K.bool.not_t(Hp.Fl(m, c, Mc.F.static()),
        dec.and3_2(U32.is_lt(Hp.Tg(m, c), 19), Bool.not(Hp.Fl(m, c, Mc.F.static())), Bool.not(Hp.Fl(m, c, Mc.F.build())), hct_c))
      +hnm_held = dec.v_held_not_zero_ref(x, st, L, rs, fs, chs, c, hfx, hrts_rs, hfrs, hchs, hnbf0, hnbc0, hai_rs, hlt_c, hns_c, ez_tot)
      +hai_L1 = dec.v_all_in_rm(hs2, x, st, L, c, hnm_held, hai_rs)
      +hlt_a = Equal.trans(Bool, U32.is_lt(Hp.Tg(Lg.St.cells(st_a), c), 19), U32.is_lt(Hp.Tg(m, c), 19), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => U32.is_lt(Hp.Tg(z, c), 19), Lg.St.cells(st_a), m, ec_a), hlt_c)
      +hsub_c = dec.live_sub_move(L, [], c, L, hmem_c,
        Equal.trans(Bool, R.Live.sub(List.append(&2, U32, L, []), L), R.Live.sub(L, L), True{},
          Equal.cong(List<&2, U32>, Bool, z => R.Live.sub(z, L), List.append(&2, U32, L, []), L, dec.app_nil(U32, L)), dec.live_sub_refl(L)))
      +elen_c = Equal.trans(Nat, List.length(&2, U32, LD1), List.length(&2, U32, List.append(&2, U32, L, [])), List.length(&2, U32, L),
        dec.len_move(L, [], c, hmem_c), Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), List.append(&2, U32, L, []), L, dec.app_nil(U32, L)))
      +hlen_c = Equal.trans(Bool, Nat.is_le(List.length(&2, U32, LD1), List.length(&2, U32, L)), Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, L)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, List.length(&2, U32, L)), List.length(&2, U32, LD1), List.length(&2, U32, L), elen_c),
        dec.fromT(Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, L)), N.le_refl(List.length(&2, U32, L))))
      +hout1 = K.bool.or_l(Nat.is_eq(1n, 1n) || U32.is_lt(Hp.Cx.im(x), c), U32.is_le(Mc.I.cache(), c) && U32.is_lt(c, Mc.I.table()),
        K.bool.or_l(Nat.is_eq(1n, 1n), U32.is_lt(Hp.Cx.im(x), c), {==}))
      +himga_c = Equal.trans(Bool, I.ImgOK.agree(x, m, Lg.St.cells(st_c)), I.ImgOK.agree(x, m, m_b), True{},
        Equal.cong(Cr.Cir.Cells, Bool, z => I.ImgOK.agree(x, m, z), Lg.St.cells(st_c), m_b, ec_c), I.img.store(x, m, c, 1n, 0, hout1))
      +hsame_c = dec.same_trans(st, st_a, st_c, Mc.M.dec.scr(), dec.same_set(st, Mc.R.dr(), 0, Mc.M.dec.scr(), {==}),
        dec.same_trans(st_a, st_b, st_c, Mc.M.dec.scr(), dec.same_store(st_a, 1n, c, 0, Mc.M.dec.scr()), dec.same_set(st_b, Mc.R.fl(), c, Mc.M.dec.scr(), {==})))
      +estat_c = Equal.trans(Nat, R.Stat(st_c), R.Stat(st_b), R.Stat(st), dec.stat_set(st_b, Mc.R.fl(), c),
        Equal.trans(Nat, R.Stat(st_b), R.Stat(st_a), R.Stat(st), dec.stat_store1(st_a, c, 0), dec.stat_set(st, Mc.R.dr(), 0)))
      +hstat_c = Equal.trans(Bool, Nat.is_le(R.Stat(st_c), R.Stat(st)), Nat.is_le(R.Stat(st), R.Stat(st)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, R.Stat(st)), R.Stat(st_c), R.Stat(st), estat_c),
        dec.fromT(Nat.is_le(R.Stat(st), R.Stat(st)), N.le_refl(R.Stat(st))))
      +evstat = dec.v_stat_agree(L1, m, Lg.St.cells(st_c),
        Equal.trans(Bool, Hp.Agree(L1, m, Lg.St.cells(st_c)), Hp.Agree(L1, m, m_b), True{},
          Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(L1, m, z), Lg.St.cells(st_c), m_b, ec_c), Hp.agree.store1(L1, m, c, 0)))
      +hvstat_c = dec.fromT(Nat.is_le(Hp.V.stat(L1, Lg.St.cells(st_c)), 6144n),
        N.le_rw_l(Hp.V.stat(L1, m), Hp.V.stat(L1, Lg.St.cells(st_c)), 6144n,
          Equal.sym(Nat, Hp.V.stat(L1, Lg.St.cells(st_c)), Hp.V.stat(L1, m), evstat),
          N.le_trans(Hp.V.stat(L1, m), Hp.V.stat(L, m), 6144n, dec.v_stat_rm(L, m, c), N.toLe(Hp.V.stat(L, m), 6144n, hvst))))
      dec.rfc_set(x, st, L1, rs, fs, chs, Mc.R.dr(), 0, hdr_lt, {==}, hrts_rs, hfrs, hchs, hnbf0, hnbc0, hai_L1,
        dec.LoopInv<x, st, L, D_ext, c, rs, fs, chs, st_c, L1, [c]>,
        hr_a => hf_a => hc_a => eh_a => hnbf_a => hnbc_a => hai_a =>
          dec.rfc_store1_lt19(x, st_a, L1, rs, fs, chs, c, 0, hlt_a, hr_a, hf_a, hc_a, hnbf_a, hnbc_a, hai_a,
            dec.LoopInv<x, st, L, D_ext, c, rs, fs, chs, st_c, L1, [c]>,
            hr_b => hf_b => hc_b => eh_b => hnbf_b => hnbc_b => hai_b =>
              dec.rfc_set(x, st_b, L1, rs, fs, chs, Mc.R.fl(), c, hfl_lt, {==}, hr_b, hf_b, hc_b, hnbf_b, hnbc_b, hai_b,
                dec.LoopInv<x, st, L, D_ext, c, rs, fs, chs, st_c, L1, [c]>,
                hr_c => hf_c => hc_c => eh_c => hnbf_c => hnbc_c => hai_c =>
                  dec.LoopInv{hrm_c, hfl_c, hact_c, hd_cells, hnoref_c, hcnt_c, hap_c, hclo_c, hr_c, hf_c, hc_c, hai_c, hnbf_c, hnbc_c,
                    Equal.trans(List<&2, U32>, Hp.V.held(st_c, rs, fs, chs), Hp.V.held(st_b, rs, fs, chs), hs2, eh_c,
                      Equal.trans(List<&2, U32>, Hp.V.held(st_b, rs, fs, chs), Hp.V.held(st_a, rs, fs, chs), hs2, eh_b, eh_a)),
                    hsub_c, hlen_c, hagr_c, him_c, himga_c, hsame_c, enx_c, hstat_c, hvstat_c})))))

def dec.loop_inv_init(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +D_ext: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +d: Nat, +t: Bk.Term, +t2: Bk.Term, +rc: U32,
  +hs: {dec.HD(x, st, L, D_ext, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool},
  +he_c: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, d) == Some{t2} : Maybe<&2, Bk.Term>},
  +hmem_c: {K.Mem(L, c) == True{} : Bool},
  +hct_c: {Hp.V.counted(Lg.St.cells(st), c) == True{} : Bool},
  +erc: {U32.to_nat(rc) == Nat.add(Hp.V.refs(L, Lg.St.cells(st), c), Hp.Rt.count(rs, c)) : Nat},
  +hz_rc: {U32.is_zero(rc) == True{} : Bool}) ->
  dec.LoopInv<x, st, L, D_ext, c, rs, fs, chs,
    Lg.St.set(Lg.St.store(Lg.St.set(st, Mc.R.dr(), rc), 1n, c, rc), Mc.R.fl(), c), dec.rm(L, c), [c]>:
  +ez_rc = K.u32.is_zero_t(rc, hz_rc)
  +ez_tot = Equal.trans(Nat, Nat.add(Hp.V.refs(L, Lg.St.cells(st), c), Hp.Rt.count(rs, c)), U32.to_nat(rc), 0n,
    Equal.sym(Nat, U32.to_nat(rc), Nat.add(Hp.V.refs(L, Lg.St.cells(st), c), Hp.Rt.count(rs, c)), erc),
    Equal.cong(U32, Nat, z => U32.to_nat(z), rc, 0, ez_rc))
  %Equal.sym(U32, rc, 0, ez_rc) :
    dec.LoopInv<x, st, L, D_ext, c, rs, fs, chs,
      Lg.St.set(Lg.St.store(Lg.St.set(st, Mc.R.dr(), _), 1n, c, _), Mc.R.fl(), c), dec.rm(L, c), [c]>
  dec.loop_inv_init.step(x, st, L, D_ext, rs, fs, chs, c, d, t, t2, hs, he_c, hmem_c, hct_c, ez_tot)

def dec.dec_hd_nonstatic(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +D_ext: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat, +c: U32, +d: Nat, +t: Bk.Term, +t2: Bk.Term,
  +hs: {dec.HD(x, st, L, D_ext, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool},
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hw: {K.Has(Mc.M.dec.scr(), r) == False{} : Bool},
  +he_c: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, d) == Some{t2} : Maybe<&2, Bk.Term>},
  +hns_c: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == False{} : Bool}) ->
  Lg.Tot(Mc.M.do([
      Mc.M.set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
      Mc.M.st(1n, Mc.M.g(r), Mc.M.g(Mc.R.dr())),
      Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
        Mc.M.set(Mc.R.fl(), Mc.M.g(r)),
        Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
          Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
          Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
          Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
          Mc.M.free.part(2n, 1),
          Mc.M.free.part(3n, 2),
          Mc.M.free.part(4n, 4),
          Mc.M.release(Mc.R.aq())]))]))]), st, 0n,
    st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No):
  dec.hd_elim(x, st, L, D_ext, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hs,
    Lg.Tot(Mc.M.do([
        Mc.M.set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
        Mc.M.st(1n, Mc.M.g(r), Mc.M.g(Mc.R.dr())),
        Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
          Mc.M.set(Mc.R.fl(), Mc.M.g(r)),
          Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
            Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
            Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
            Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
            Mc.M.free.part(2n, 1),
            Mc.M.free.part(3n, 2),
            Mc.M.free.part(4n, 4),
            Mc.M.release(Mc.R.aq())]))]))]), st, 0n,
      st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
        U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
        I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
    hrm => hcnt => hclo => hrts => hfrs => hchs => hcov => (
      +m = Lg.St.cells(st)
      +g = U32.to_nat(Lg.St.next(st))
      +A = List.append(&2, U32, L, D_ext)
      +hfx = K.bool.and_r(Hp.Part(x, st, A), Hp.Fix(x, st), hrm)
      +hnr = dec.fix_parts(x, st, hfx, {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}, _ => _ => _ => _ => _ => _ => h => _ => _ => _ => h)
      +hs1 = Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs)
      +hs2 = Hp.V.held(st, rs, fs, chs)
      +hcg1 = dec.and3_1(Hp.Cov.go(L, m, hs1), Hp.V.all.in(hs1, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hai1 = dec.and3_2(Hp.Cov.go(L, m, hs1), Hp.V.all.in(hs1, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +fc_cc = List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st))
      +ehs1 = dec.app_assoc(U32, Hp.V.cells(g, m, c), Hp.Rts.cells(rs, st), fc_cc)
      +hai_c = K.bool.and_l(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(hs2, x, st, L),
        Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(hs2, x, st, L)), Hp.V.all.in(hs1, x, st, L), True{},
          Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(hs2, x, st, L)),
            Hp.V.all.in(List.append(&2, U32, Hp.V.cells(g, m, c), hs2), x, st, L), Hp.V.all.in(hs1, x, st, L),
            Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, Hp.V.cells(g, m, c), hs2), x, st, L),
              Bool.and(Hp.V.all.in(Hp.V.cells(g, m, c), x, st, L), Hp.V.all.in(hs2, x, st, L)), dec.v_all_in_app(Hp.V.cells(g, m, c), hs2, x, st, L)),
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L), List.append(&2, U32, Hp.V.cells(g, m, c), hs2), hs1,
              Equal.sym(List<&2, U32>, hs1, List.append(&2, U32, Hp.V.cells(g, m, c), hs2), ehs1))), hai1))
      +hin_c = dec.v_all_in_mem(Hp.V.cells(g, m, c), x, st, L, c, hai_c, dec.v_cells_head(g, x, m, c, d, t2, he_c))
      +hni_c = Equal.trans(Bool, Hp.V.img(x, m, c), Bool.and(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), False{}), False{},
        Equal.cong(Bool, Bool, z => Bool.and(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), z), Hp.Fl(m, c, Mc.F.static()), False{}, hns_c),
        dec.and_false_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x))))
      +hmem_c = dec.or_fl_t(K.Mem(L, c), Hp.V.img(x, m, c), hni_c, hin_c)
      +hlt_c = dec.v_tm_some_tg_lt19(g, x, m, c, d, t2, he_c)
      +hnb_c = dec.v_tm_some_nobuild(g, x, m, c, d, t2, he_c)
      +hct_c = dec.and3_i(U32.is_lt(Hp.Tg(m, c), 19), Bool.not(Hp.Fl(m, c, Mc.F.static())), Bool.not(Hp.Fl(m, c, Mc.F.build())),
        hlt_c, Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m, c, Mc.F.static()), False{}, hns_c),
        Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(m, c, Mc.F.build()), False{}, hnb_c))
      +ecnt_c = dec.cnt_go_mem(L, m, L, Con{Hp.Rt{c, d, t}, rs}, c, hcnt, hmem_c, hct_c)
      +ert_c = Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.Rt.count(rs, c)), U32.is_eq(c, c), True{}, dec.u32_eq_refl(c))
      +ecnt_s = Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), 1n+Hp.Rt.count(rs, c)),
        1n+Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)),
        Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, c)),
          Nat.add(Hp.V.refs(L, m, c), 1n+Hp.Rt.count(rs, c)), ecnt_c,
          Equal.cong(Nat, Nat, z => Nat.add(Hp.V.refs(L, m, c), z), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, c), 1n+Hp.Rt.count(rs, c), ert_c)),
        dec.nat_add_succ_r(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)))
      +rc = U32.sub(Hp.Fd(1n, m, c), 1)
      +erc = dec.u32_to_nat_sub1(Hp.Fd(1n, m, c), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), ecnt_s)
      +st_a = Lg.St.set(st, Mc.R.dr(), rc)
      +st_b = Lg.St.store(st_a, 1n, c, rc)
      +st_c = Lg.St.set(st_b, Mc.R.fl(), c)
      +hdr_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.dr(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.dr(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dr(), z), Lg.St.nregs(st), Mc.Mach.regs(), hnr), {==})
      +hfl_lt_b = Equal.trans(Bool, Nat.is_lt(Mc.R.fl(), Lg.St.nregs(st_b)), Nat.is_lt(Mc.R.fl(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.fl(), z), Lg.St.nregs(st_b), Mc.Mach.regs(),
          Equal.trans(Nat, Lg.St.nregs(st_b), Lg.St.nregs(st_a), Mc.Mach.regs(), Lg.nregs.store(st_a, 1n, c, rc),
            Equal.trans(Nat, Lg.St.nregs(st_a), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.dr(), rc), hnr))), {==})
      +hne_dr = dec.or_fl(Nat.is_eq(Mc.R.dr(), r), K.Has([Mc.R.aq(), Mc.R.am(), Mc.R.fl(), Mc.R.dk()], r),
        dec.or_fr(Nat.is_eq(Mc.R.free(), r), K.Has([Mc.R.dr(), Mc.R.aq(), Mc.R.am(), Mc.R.fl(), Mc.R.dk()], r), hw))
      +hc_c = dec.and4_2(Hp.V.own(x, st, c) || Hp.V.img(x, m, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Hp.V.held.at(x, st, c, d, t), Hp.Rts(rs, x, st), hrts)
      +hc_c_a = {(
        %Equal.sym(U32, Lg.St.image(st_a), Lg.St.image(st), dec.st_image_set(st, Mc.R.dr(), rc)) :
          {Cr.Cir.is_cell(c, _, Lg.St.first(st_a), Lg.St.next(st_a)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.first(st_a), Lg.St.first(st), dec.st_first_set(st, Mc.R.dr(), rc)) :
          {Cr.Cir.is_cell(c, Lg.St.image(st), _, Lg.St.next(st_a)) == True{} : Bool}
        %Equal.sym(U32, Lg.St.next(st_a), Lg.St.next(st), Lg.next.set(st, Mc.R.dr(), rc)) :
          {Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), _) == True{} : Bool}
        hc_c
      ) : {Lg.St.is_cell(st_a, c) == True{} : Bool}}
      +hr_r_a = Equal.trans(Maybe<&2, U32>, Lg.Reg(st_a, r), Lg.Reg(st, r), Some{c}, dec.reg_set_ne(st, Mc.R.dr(), rc, r, hdr_lt, hne_dr), hr)
      +hr_dr_a = dec.reg_set_same(st, Mc.R.dr(), rc, hdr_lt)
      +hr_r_b = Equal.trans(Maybe<&2, U32>, Lg.Reg(st_b, r), Lg.Reg(st_a, r), Some{c}, Lg.reg.store(st_a, 1n, c, rc, r), hr_r_a)
      +hr_dr_b = Equal.trans(Maybe<&2, U32>, Lg.Reg(st_b, Mc.R.dr()), Lg.Reg(st_a, Mc.R.dr()), Some{rc}, Lg.reg.store(st_a, 1n, c, rc, Mc.R.dr()), hr_dr_a)
      +ev_sub = dec.eval_op(Wa.Wasm.Op.sub{}, Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1), st, Hp.Fd(1n, m, c), 1, dec.eval_field_g(1n, r, st, c, hr, hc_c), {==})
      +ev_eq0 = dec.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.dr()), Mc.M.c(0), st_b, rc, 0, hr_dr_b, {==})
      hw_rc = K.bool.case(U32.is_zero(rc),
        Lg.Tot(Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
            Mc.M.set(Mc.R.fl(), Mc.M.g(r)),
            Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
              Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
              Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
              Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
              Mc.M.free.part(2n, 1),
              Mc.M.free.part(3n, 2),
              Mc.M.free.part(4n, 4),
              Mc.M.release(Mc.R.aq())]))])), st_b, 0n,
          st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
            I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
        hz => dec.tot_when_t(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)),
          Mc.M.do([
            Mc.M.set(Mc.R.fl(), Mc.M.g(r)),
            Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
              Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
              Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
              Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
              Mc.M.free.part(2n, 1),
              Mc.M.free.part(3n, 2),
              Mc.M.free.part(4n, 4),
              Mc.M.release(Mc.R.aq())]))]), st_b,
          st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
            I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
          Bool.to_u32(U32.is_eq(rc, 0)), ev_eq0,
          Equal.trans(Bool, U32.is_zero(Bool.to_u32(U32.is_zero(rc))), Bool.not(U32.is_zero(rc)), False{},
            dec.u32_zero_to_u32(U32.is_zero(rc)), Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_zero(rc), True{}, hz)),
          Lg.tot.seq(Mc.M.set(Mc.R.fl(), Mc.M.g(r)),
            Cr.Cir.Stmt.seq{Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
              Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
              Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
              Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
              Mc.M.free.part(2n, 1),
              Mc.M.free.part(3n, 2),
              Mc.M.free.part(4n, 4),
              Mc.M.release(Mc.R.aq())])), Cr.Cir.Stmt.nop{}}, st_b, 0n,
            st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
              U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
              I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No,
            dec.tot_set(Mc.R.fl(), Mc.M.g(r), st_b,
              t_s => Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
                Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
                Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
                Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
                Mc.M.free.part(2n, 1),
                Mc.M.free.part(3n, 2),
                Mc.M.free.part(4n, 4),
                Mc.M.release(Mc.R.aq())])), Cr.Cir.Stmt.nop{}}, t_s, 0n,
                st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
                  U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
                  I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
              c, hr_r_b, hfl_lt_b,
              Lg.tot.seq(Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
                Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
                Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
                Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
                Mc.M.free.part(2n, 1),
                Mc.M.free.part(3n, 2),
                Mc.M.free.part(4n, 4),
                Mc.M.release(Mc.R.aq())])), Cr.Cir.Stmt.nop{}, st_c, 0n,
                st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
                  U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
                  I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No,
                Lg.tot.wk(Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
                  Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
                  Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
                  Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
                  Mc.M.free.part(2n, 1),
                  Mc.M.free.part(3n, 2),
                  Mc.M.free.part(4n, 4),
                  Mc.M.release(Mc.R.aq())])), st_c, 0n, 0n,
                  st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
                    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
                    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
                  t_s => Lg.Tot(Cr.Cir.Stmt.nop{}, t_s, 0n,
                    st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
                      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
                      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
                  Lg.No, Lg.No, {==},
                  t_s => q => dec.tot_nop(t_s,
                    st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
                      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
                      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, q),
                  k => t_s => h => h,
                  dec.while_loop(List.length(&2, U32, List.append(&2, U32, dec.rm(L, c), [c])), x, st, L, D_ext, c, d, t2, rs, fs, chs,
                    st_c, dec.rm(L, c), [c], hfx, he_c, hcg1,
                    dec.loop_inv_init(x, st, L, D_ext, rs, fs, chs, c, d, t, t2, rc, hs, he_c, hmem_c, hct_c, erc, hz), {==}))))),
        hnz => dec.tot_when_f(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)),
          Mc.M.do([
            Mc.M.set(Mc.R.fl(), Mc.M.g(r)),
            Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
              Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
              Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
              Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
              Mc.M.free.part(2n, 1),
              Mc.M.free.part(3n, 2),
              Mc.M.free.part(4n, 4),
              Mc.M.release(Mc.R.aq())]))]), st_b,
          st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
            I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
          Bool.to_u32(U32.is_eq(rc, 0)), ev_eq0,
          Equal.trans(Bool, U32.is_zero(Bool.to_u32(U32.is_zero(rc))), Bool.not(U32.is_zero(rc)), True{},
            dec.u32_zero_to_u32(U32.is_zero(rc)), Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_zero(rc), False{}, hnz)),
          (L, dec.dec_hd_pos(x, st, L, D_ext, rs, fs, chs, c, d, t, t2, rc, hs, he_c, hmem_c, hlt_c, erc, hnz))))
      Lg.tot.seq(Mc.M.set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
        Cr.Cir.Stmt.seq{Mc.M.st(1n, Mc.M.g(r), Mc.M.g(Mc.R.dr())),
          Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
            Mc.M.set(Mc.R.fl(), Mc.M.g(r)),
            Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
              Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
              Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
              Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
              Mc.M.free.part(2n, 1),
              Mc.M.free.part(3n, 2),
              Mc.M.free.part(4n, 4),
              Mc.M.release(Mc.R.aq())]))])), Cr.Cir.Stmt.nop{}}}, st, 0n,
        st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
          U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
          I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No,
        dec.tot_set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)), st,
          t_s => Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.st(1n, Mc.M.g(r), Mc.M.g(Mc.R.dr())),
            Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
              Mc.M.set(Mc.R.fl(), Mc.M.g(r)),
              Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
                Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
                Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
                Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
                Mc.M.free.part(2n, 1),
                Mc.M.free.part(3n, 2),
                Mc.M.free.part(4n, 4),
                Mc.M.release(Mc.R.aq())]))])), Cr.Cir.Stmt.nop{}}}, t_s, 0n,
            st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
              U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
              I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
          rc, ev_sub, hdr_lt,
          Lg.tot.seq(Mc.M.st(1n, Mc.M.g(r), Mc.M.g(Mc.R.dr())),
            Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
              Mc.M.set(Mc.R.fl(), Mc.M.g(r)),
              Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
                Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
                Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
                Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
                Mc.M.free.part(2n, 1),
                Mc.M.free.part(3n, 2),
                Mc.M.free.part(4n, 4),
                Mc.M.release(Mc.R.aq())]))])), Cr.Cir.Stmt.nop{}}, st_a, 0n,
            st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
              U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
              I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No,
            dec.tot_store(1n, Mc.M.g(r), Mc.M.g(Mc.R.dr()), st_a,
              t_s => Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                Mc.M.set(Mc.R.fl(), Mc.M.g(r)),
                Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
                  Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
                  Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
                  Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
                  Mc.M.free.part(2n, 1),
                  Mc.M.free.part(3n, 2),
                  Mc.M.free.part(4n, 4),
                  Mc.M.release(Mc.R.aq())]))])), Cr.Cir.Stmt.nop{}}, t_s, 0n,
                st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
                  U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
                  I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
              c, rc, hr_r_a, hr_dr_a, hc_c_a,
              Lg.tot.seq(Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                Mc.M.set(Mc.R.fl(), Mc.M.g(r)),
                Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
                  Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
                  Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
                  Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
                  Mc.M.free.part(2n, 1),
                  Mc.M.free.part(3n, 2),
                  Mc.M.free.part(4n, 4),
                  Mc.M.release(Mc.R.aq())]))])), Cr.Cir.Stmt.nop{}, st_b, 0n,
                st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
                  U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
                  I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No,
                Lg.tot.wk(Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                  Mc.M.set(Mc.R.fl(), Mc.M.g(r)),
                  Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
                    Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
                    Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
                    Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
                    Mc.M.free.part(2n, 1),
                    Mc.M.free.part(3n, 2),
                    Mc.M.free.part(4n, 4),
                    Mc.M.release(Mc.R.aq())]))])), st_b, 0n, 0n,
                  st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
                    U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
                    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
                  t_s => Lg.Tot(Cr.Cir.Stmt.nop{}, t_s, 0n,
                    st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
                      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
                      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
                  Lg.No, Lg.No, {==},
                  t_s => q => dec.tot_nop(t_s,
                    st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
                      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
                      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, q),
                  k => t_s => h => h, hw_rc)))))))))

def dec.dec_hd(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +D_ext: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat, +c: U32, +d: Nat, +t: Bk.Term,
  +hs: {dec.HD(x, st, L, D_ext, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool},
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hw: {K.Has(Mc.M.dec.scr(), r) == False{} : Bool}) ->
  Lg.Tot(Mc.M.dec(r), st, 0n,
    st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No):
  dec.hd_elim(x, st, L, D_ext, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hs,
    Lg.Tot(Mc.M.dec(r), st, 0n,
      st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
        U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
        I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
    _ => _ => _ => hrts => _ => _ => _ => (
      +m = Lg.St.cells(st)
      +hc_c = dec.and4_2(Hp.V.own(x, st, c) || Hp.V.img(x, m, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Hp.V.held.at(x, st, c, d, t), Hp.Rts(rs, x, st), hrts)
      +hha = dec.and4_3(Hp.V.own(x, st, c) || Hp.V.img(x, m, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
        Hp.V.held.at(x, st, c, d, t), Hp.Rts(rs, x, st), hrts)
      +hvis = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d), hha)
      dec.v_is_some(Hp.V.at(x, st, c, d), t, hvis,
        Lg.Tot(Mc.M.dec(r), st, 0n,
          st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
            I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
        t2 => he_c => (
          +hnz_c = dec.v_tm_some_nz(U32.to_nat(Lg.St.next(st)), x, m, c, d, t2, he_c)
          +ev_ne0 = dec.eval_op(Wa.Wasm.Op.ne{}, Mc.M.g(r), Mc.M.c(0), st, c, 0, hr, {==})
          +ev_nst = dec.eval_not_flag(r, Mc.F.static(), st, c, hr, hc_c)
          hinner = K.bool.case(Hp.Fl(m, c, Mc.F.static()),
            Lg.Tot(Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.do([
              Mc.M.set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
              Mc.M.st(1n, Mc.M.g(r), Mc.M.g(Mc.R.dr())),
              Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                Mc.M.set(Mc.R.fl(), Mc.M.g(r)),
                Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
                  Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
                  Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
                  Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
                  Mc.M.free.part(2n, 1),
                  Mc.M.free.part(3n, 2),
                  Mc.M.free.part(4n, 4),
                  Mc.M.release(Mc.R.aq())]))]))])), st, 0n,
              st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
                U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
                I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool}, Lg.No),
            hst => dec.tot_when_f(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.do([
              Mc.M.set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
              Mc.M.st(1n, Mc.M.g(r), Mc.M.g(Mc.R.dr())),
              Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                Mc.M.set(Mc.R.fl(), Mc.M.g(r)),
                Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
                  Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
                  Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
                  Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
                  Mc.M.free.part(2n, 1),
                  Mc.M.free.part(3n, 2),
                  Mc.M.free.part(4n, 4),
                  Mc.M.release(Mc.R.aq())]))]))]), st,
              st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
                U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
                I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
              Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(m, c, Mc.F.static())))), ev_nst,
              Equal.cong(Bool, Bool, z => U32.is_zero(Bool.to_u32(U32.is_zero(Bool.to_u32(z)))), Hp.Fl(m, c, Mc.F.static()), True{}, hst),
              (L, dec.dec_hd_static(x, st, L, D_ext, rs, fs, chs, c, d, t, t2, hs, he_c, hst))),
            hnst => dec.tot_when_t(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.do([
              Mc.M.set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
              Mc.M.st(1n, Mc.M.g(r), Mc.M.g(Mc.R.dr())),
              Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                Mc.M.set(Mc.R.fl(), Mc.M.g(r)),
                Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
                  Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
                  Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
                  Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
                  Mc.M.free.part(2n, 1),
                  Mc.M.free.part(3n, 2),
                  Mc.M.free.part(4n, 4),
                  Mc.M.release(Mc.R.aq())]))]))]), st,
              st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
                U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
                I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
              Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(m, c, Mc.F.static())))), ev_nst,
              Equal.cong(Bool, Bool, z => U32.is_zero(Bool.to_u32(U32.is_zero(Bool.to_u32(z)))), Hp.Fl(m, c, Mc.F.static()), False{}, hnst),
              dec.dec_hd_nonstatic(x, st, L, D_ext, rs, fs, chs, r, c, d, t, t2, hs, hr, hw, he_c, hnst)))
          dec.tot_when_t(Mc.M.ne(Mc.M.g(r), Mc.M.c(0)),
            Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.do([
              Mc.M.set(Mc.R.dr(), Mc.M.sub(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
              Mc.M.st(1n, Mc.M.g(r), Mc.M.g(Mc.R.dr())),
              Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.dr()), Mc.M.c(0)), Mc.M.do([
                Mc.M.set(Mc.R.fl(), Mc.M.g(r)),
                Mc.M.while(Mc.M.ne(Mc.M.g(Mc.R.fl()), Mc.M.c(0)), Mc.M.do([
                  Mc.M.set(Mc.R.aq(), Mc.M.g(Mc.R.fl())),
                  Mc.M.set(Mc.R.fl(), Mc.M.f(1n, Mc.M.g(Mc.R.aq()))),
                  Mc.M.set(Mc.R.am(), Mc.M.entry(2n, Mc.M.g(Mc.R.aq()))),
                  Mc.M.free.part(2n, 1),
                  Mc.M.free.part(3n, 2),
                  Mc.M.free.part(4n, 4),
                  Mc.M.release(Mc.R.aq())]))]))])), st,
            st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, D_ext, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
              U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
              I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
            Bool.to_u32(U32.is_ne(c, 0)), ev_ne0,
            Equal.trans(Bool, U32.is_zero(Bool.to_u32(Bool.not(U32.is_zero(c)))), Bool.not(Bool.not(U32.is_zero(c))), False{},
              dec.u32_zero_to_u32(Bool.not(U32.is_zero(c))), Equal.cong(Bool, Bool, z => Bool.not(Bool.not(z)), U32.is_zero(c), False{}, hnz_c)),
            hinner)))))

def R.dec.spec(x, st, L, rs, fs, chs, r, c, d, t, hs, hr, hw):
  Lg.tot.wk(Mc.M.dec(r), st, 0n, 0n,
    st2 => &L2:List<&2, U32> -> {dec.HD(x, st2, L2, [], rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
    Lg.No, Lg.No, {==},
    st2 => q => (
      match q:
        case (+L2, +hq):
          +h15 = K.bool.and_l(dec.HD(x, st2, L2, [], rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), hq)
          +h6 = K.bool.and_r(dec.HD(x, st2, L2, [], rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), hq)
          +h14 = K.bool.and_l(dec.HD(x, st2, L2, [], rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), Nat.is_le(R.Stat(st2), R.Stat(st)), h15)
          +h5 = K.bool.and_r(dec.HD(x, st2, L2, [], rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), Nat.is_le(R.Stat(st2), R.Stat(st)), h15)
          +h13 = K.bool.and_l(dec.HD(x, st2, L2, [], rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L),
            U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), h14)
          +h4 = K.bool.and_r(dec.HD(x, st2, L2, [], rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L),
            U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), h14)
          +h12 = K.bool.and_l(dec.HD(x, st2, L2, [], rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()), R.Shrunk(L2, L), h13)
          +h3 = K.bool.and_r(dec.HD(x, st2, L2, [], rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()), R.Shrunk(L2, L), h13)
          +h1 = K.bool.and_l(dec.HD(x, st2, L2, [], rs, fs, chs), R.Kept(st, st2, L2, Mc.M.dec.scr()), h12)
          +h2 = K.bool.and_r(dec.HD(x, st2, L2, [], rs, fs, chs), R.Kept(st, st2, L2, Mc.M.dec.scr()), h12)
          (L2, K.bool.and_i(Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)),
            K.bool.and_i(Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
              U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), Nat.is_le(R.Stat(st2), R.Stat(st)),
              K.bool.and_i(Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L),
                U32.is_eq(Lg.St.next(st2), Lg.St.next(st)),
                K.bool.and_i(Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, Mc.M.dec.scr()), R.Shrunk(L2, L),
                  K.bool.and_i(Hp.H(x, st2, L2, rs, fs, chs), R.Kept(st, st2, L2, Mc.M.dec.scr()),
                    dec.hd_to_h(x, st2, L2, rs, fs, chs, h1), h2), h3), h4), h5), h6))),
    k => t_s => h => h,
    dec.dec_hd(x, st, L, [], rs, fs, chs, r, c, d, t, dec.h_to_hd(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hs), hr, hw))

# Open goals (Section 4 next)

def R.release_arg.spec(x, st, L, rs, fs, chs, a, c, ag, as, hs, hr, hw):
  ?TODO

def R.release_all.spec(x, st, L, rs, fs, chs, l, c, as, hs, hr, hw):
  ?TODO
