# compiler: layer B4, the proof of walk.spec
# ==========================================
#
# One def per law (M.walk: structural recursion on the case tree tt via
# Lg.tot.while.step / Lg.tot.while.done, mirroring AM.walk case by case).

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
import ./prims.bend as RP
import ./nth.bend as RN
import ./dec.bend as RD

# =============================================================================
# Section 1: Basic Bool, Nat, U32, List, State, Same, Hw, Stat helpers
# =============================================================================

def wk.fromT(b: Bool, h: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, h)

def wk.or_elim(a: Bool, b: Bool, -G: Type, +h: {Bool.or(a, b) == True{} : Bool},
  fa: @+ha: {a == True{} : Bool} -> G, fb: @+hb: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      fa({==})
    case False{}:
      fb(h)

def wk.or_fl(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      h

def wk.or_fr(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.bool.tf({b == False{} : Bool}, h)

def wk.not_f_inv(a: Bool, +h: {Bool.not(a) == False{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.bool.tf({False{} == True{} : Bool}, h)

def wk.beq_ok(a: Bool, b: Bool, +h: {Hp.V.beq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.bool.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)

def wk.beq_refl(a: Bool) -> {Hp.V.beq(a, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def wk.some_eq(-A: Data, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, a), Some{a}, Some{b}, e)

def wk.none_ne_some(-A: Data, -G: Type, +a: A, +e: {None{} == Some{a} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%e : K.maybe.T(A, _); Unit{}))

def wk.tr(-A: Data, -P: A -> Type, -a: A, -b: A, +e: {a == b : A}, h: P(a)) -> P(b):
  %e : P(_)
  h

def wk.cmp_eq_bit(ab: Bool, bb: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(ab, bb, c)) == True{} : Bool}) ->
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

def wk.cmp_eq_tail(ab: Bool, bb: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(ab, bb, c)) == True{} : Bool}) ->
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

def wk.word_eq_ok(+n: Nat, +a: Word(n), +b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) ->
  {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +eb = wk.cmp_eq_bit(ab, bb, Word.cmp(p, at, bt), h)
          +et = wk.word_eq_ok(p, at, bt, wk.cmp_eq_tail(ab, bb, Word.cmp(p, at, bt), h))
          %eb : {WCon{ab, at} == WCon{_, bt} : Word(1n+p)}
          %et : {WCon{ab, at} == WCon{ab, _} : Word(1n+p)}
          {==}

def wk.u32_eq_ok(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{aw} U32{bw}:
      Equal.cong(Word(32n), U32, w => U32{w}, aw, bw, wk.word_eq_ok(32n, aw, bw, h))

def wk.word_cmp_refl(+n: Nat, a: Word(n)) -> {Word.cmp(n, a, a) == EQ{} : Cmp}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          %Equal.sym(Cmp, Word.cmp(p, at, at), EQ{}, wk.word_cmp_refl(p, at)) :
            {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
          {==}
        case WCon{True{}, +at}:
          %Equal.sym(Cmp, Word.cmp(p, at, at), EQ{}, wk.word_cmp_refl(p, at)) :
            {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
          {==}

def wk.u32_eq_refl(a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{w}:
      Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, w, w), EQ{}, wk.word_cmp_refl(32n, w))

def wk.u32_eq_sym(+a: U32, +b: U32) -> {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool}:
  K.bool.case(U32.is_eq(a, b), {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool},
    ht => (
      +e = wk.u32_eq_ok(a, b, ht)
      %e : {U32.is_eq(a, _) == U32.is_eq(_, a) : Bool}
      {==}),
    hf => K.bool.case(U32.is_eq(b, a), {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool},
      ht2 => (
        +e = wk.u32_eq_ok(b, a, ht2)
        K.bool.tf2({U32.is_eq(a, b) == U32.is_eq(b, a) : Bool}, U32.is_eq(a, b),
          Equal.trans(Bool, U32.is_eq(a, b), U32.is_eq(b, b), True{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, b), a, b, Equal.sym(U32, b, a, e)), wk.u32_eq_refl(b)), hf)),
      hf2 => Equal.trans(Bool, U32.is_eq(a, b), False{}, U32.is_eq(b, a), hf, Equal.sym(Bool, U32.is_eq(b, a), False{}, hf2))))

def wk.mb_is_some(m: Maybe<&2, U32>, +v: U32, +h: {I.Mb.is(m, v) == True{} : Bool}) -> {m == Some{v} : Maybe<&2, U32>}:
  match m:
    case Some{+u}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, u, v, wk.u32_eq_ok(u, v, h))
    case None{}:
      K.bool.ff({None{} == Some{v} : Maybe<&2, U32>}, h)

def wk.mb_is_of(+m: Maybe<&2, U32>, +v: U32, +e: {m == Some{v} : Maybe<&2, U32>}) -> {I.Mb.is(m, v) == True{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, m, Some{v}, e) : {I.Mb.is(_, v) == True{} : Bool}
  wk.u32_eq_refl(v)

def wk.st_reg_of(+st: Cr.Cir.State, +r: Nat, +v: U32, +e: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {Lg.St.reg(st, r) == v : U32}:
  Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Lg.Reg(st, r), Some{v}, e)

def wk.v_is_some(r: Maybe<&2, Bk.Term>, +t: Bk.Term, +h: {Hp.V.is(r, t) == True{} : Bool}) -> {r == Some{t} : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+u}:
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h))
    case None{}:
      K.bool.ff({None{} == Some{t} : Maybe<&2, Bk.Term>}, h)

def wk.v_is_of(+r: Maybe<&2, Bk.Term>, +t: Bk.Term, +e: {r == Some{t} : Maybe<&2, Bk.Term>}) -> {Hp.V.is(r, t) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Bk.Term>, r, Some{t}, e) : {Hp.V.is(_, t) == True{} : Bool}
  C.term.is_eq_refl(t)

# Nat order and arithmetic
# ------------------------

def wk.nat_add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, N.add_zero(b))
    case 1n+p:
      %Equal.sym(Nat, Nat.add(p, b), Nat.add(b, p), wk.nat_add_comm(p, b)) : {1n+_ == Nat.add(b, 1n+p) : Nat}
      Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), N.add_succ_r(b, p))

def wk.nat_add_assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), wk.nat_add_assoc(p, b, c))

def wk.nat_add_le_l(+a: Nat, +b: Nat, +c: Nat, h: N.Le(a, b)) -> N.Le(Nat.add(a, c), Nat.add(b, c)):
  match a b:
    case 0n _:
      N.le_add_l(b, c)
    case 1n+p 0n:
      Empty.absurd(N.Le(1n+Nat.add(p, c), c), h)
    case 1n+p 1n+q:
      wk.nat_add_le_l(p, q, c, h)

def wk.nat_add_le_r(+a: Nat, +b: Nat, +c: Nat, h: N.Le(b, c)) -> N.Le(Nat.add(a, b), Nat.add(a, c)):
  match a:
    case 0n:
      h
    case 1n+p:
      wk.nat_add_le_r(p, b, c, h)

def wk.nat_le_add(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: N.Le(a, b), h2: N.Le(c, d)) -> N.Le(Nat.add(a, c), Nat.add(b, d)):
  N.le_trans(Nat.add(a, c), Nat.add(b, c), Nat.add(b, d), wk.nat_add_le_l(a, b, c, h1), wk.nat_add_le_r(b, c, d, h2))

def wk.nat_mul_le_r(+k: Nat, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(Nat.mul(k, a), Nat.mul(k, b)):
  match k:
    case 0n:
      Unit{}
    case 1n+p:
      wk.nat_le_add(a, b, Nat.mul(p, a), Nat.mul(p, b), h, wk.nat_mul_le_r(p, a, b, h))

def wk.nat_mul2_add(+a: Nat, +b: Nat) -> {Nat.mul(2n, Nat.add(a, b)) == Nat.add(Nat.mul(2n, a), Nat.mul(2n, b)) : Nat}:
  +ea = Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(a, 0n), a, N.add_zero(a))
  +eb = Equal.cong(Nat, Nat, z => Nat.add(b, z), Nat.add(b, 0n), b, N.add_zero(b))
  +eab = Equal.cong(Nat, Nat, z => Nat.add(Nat.add(a, b), z), Nat.add(Nat.add(a, b), 0n), Nat.add(a, b), N.add_zero(Nat.add(a, b)))
  +s1 = wk.nat_add_assoc(a, b, Nat.add(a, b))
  +s2 = Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(b, Nat.add(a, b)), Nat.add(Nat.add(b, a), b),
    Equal.sym(Nat, Nat.add(Nat.add(b, a), b), Nat.add(b, Nat.add(a, b)), wk.nat_add_assoc(b, a, b)))
  +s3 = Equal.cong(Nat, Nat, z => Nat.add(a, Nat.add(z, b)), Nat.add(b, a), Nat.add(a, b), wk.nat_add_comm(b, a))
  +s4 = Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(Nat.add(a, b), b), Nat.add(a, Nat.add(b, b)), wk.nat_add_assoc(a, b, b))
  +s5 = Equal.sym(Nat, Nat.add(Nat.add(a, a), Nat.add(b, b)), Nat.add(a, Nat.add(a, Nat.add(b, b))), wk.nat_add_assoc(a, a, Nat.add(b, b)))
  +mid = Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(a, b)), Nat.add(a, Nat.add(b, Nat.add(a, b))),
    Nat.add(Nat.add(a, a), Nat.add(b, b)), s1,
    Equal.trans(Nat, Nat.add(a, Nat.add(b, Nat.add(a, b))), Nat.add(a, Nat.add(Nat.add(b, a), b)),
      Nat.add(Nat.add(a, a), Nat.add(b, b)), s2,
      Equal.trans(Nat, Nat.add(a, Nat.add(Nat.add(b, a), b)), Nat.add(a, Nat.add(Nat.add(a, b), b)),
        Nat.add(Nat.add(a, a), Nat.add(b, b)), s3,
        Equal.trans(Nat, Nat.add(a, Nat.add(Nat.add(a, b), b)), Nat.add(a, Nat.add(a, Nat.add(b, b))),
          Nat.add(Nat.add(a, a), Nat.add(b, b)), s4, s5))))
  +rhs = Equal.trans(Nat, Nat.add(Nat.add(a, a), Nat.add(b, b)), Nat.add(Nat.mul(2n, a), Nat.add(b, b)),
    Nat.add(Nat.mul(2n, a), Nat.mul(2n, b)),
    Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(b, b)), Nat.add(a, a), Nat.mul(2n, a), Equal.sym(Nat, Nat.mul(2n, a), Nat.add(a, a), ea)),
    Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(2n, a), z), Nat.add(b, b), Nat.mul(2n, b), Equal.sym(Nat, Nat.mul(2n, b), Nat.add(b, b), eb)))
  Equal.trans(Nat, Nat.mul(2n, Nat.add(a, b)), Nat.add(Nat.add(a, b), Nat.add(a, b)), Nat.add(Nat.mul(2n, a), Nat.mul(2n, b)),
    eab, Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(a, b)), Nat.add(Nat.add(a, a), Nat.add(b, b)),
      Nat.add(Nat.mul(2n, a), Nat.mul(2n, b)), mid, rhs))

def wk.nat_max_l(+a: Nat, +b: Nat) -> N.Le(a, Nat.max(a, b)):
  match a b:
    case 0n _:
      N.le_zero(b)
    case 1n+p 0n:
      N.le_refl(p)
    case 1n+p 1n+q:
      wk.nat_max_l(p, q)

def wk.nat_max_r(+a: Nat, +b: Nat) -> N.Le(b, Nat.max(a, b)):
  match a b:
    case 0n _:
      N.le_refl(b)
    case 1n+p 0n:
      N.le_zero(p)
    case 1n+p 1n+q:
      wk.nat_max_r(p, q)

def wk.nat_max_lub(+a: Nat, +b: Nat, +c: Nat, ha: N.Le(a, c), hb: N.Le(b, c)) -> N.Le(Nat.max(a, b), c):
  match a b:
    case 0n _:
      hb
    case 1n+p 0n:
      ha
    case 1n+p 1n+q:
      match c:
        case 0n:
          Empty.absurd(N.Le(1n+Nat.max(p, q), 0n), ha)
        case 1n+r:
          wk.nat_max_lub(p, q, r, ha, hb)

def wk.nat_sub_add(+a: Nat, +b: Nat, h: N.Le(a, b)) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      Empty.absurd({1n+Nat.add(p, 0n) == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, Nat.sub(q, p)), q, wk.nat_sub_add(p, q, h))

def wk.nat_sub_succ_l(+a: Nat, +b: Nat, h: N.Le(a, b)) -> {Nat.sub(1n+b, a) == 1n+Nat.sub(b, a) : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      Empty.absurd({Nat.sub(0n, p) == 1n+0n : Nat}, h)
    case 1n+p 1n+q:
      wk.nat_sub_succ_l(p, q, h)

def wk.nat_sub_le(+a: Nat, +b: Nat) -> N.Le(Nat.sub(a, b), a):
  match a b:
    case 0n _:
      Unit{}
    case 1n+p 0n:
      N.le_refl(p)
    case 1n+p 1n+q:
      N.le_succ(Nat.sub(p, q), p, wk.nat_sub_le(p, q))

def wk.nat_lt_of_le_succ(a: Nat, b: Nat, h: N.Le(1n+a, b)) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 1n+p 1n+q:
      wk.nat_lt_of_le_succ(p, q, h)

def wk.nat_le_succ_of_lt(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      K.bool.ff(N.Le(1n, 0n), h)
    case 0n 1n+q:
      N.le_zero(q)
    case 1n+p 0n:
      K.bool.ff(N.Le(2n+p, 0n), h)
    case 1n+p 1n+q:
      wk.nat_le_succ_of_lt(p, q, h)

def wk.nat_lt_f_le(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == False{} : Bool}) -> N.Le(b, a):
  match a b:
    case 0n 0n:
      Unit{}
    case 0n 1n+q:
      K.bool.tf(N.Le(1n+q, 0n), h)
    case 1n+p 0n:
      Unit{}
    case 1n+p 1n+q:
      wk.nat_lt_f_le(p, q, h)

def wk.le_double_inv(a: Nat, b: Nat, h: N.Le(Nat.double(a), Nat.double(b))) -> N.Le(a, b):
  match a b:
    case 0n _:
      N.le_zero(b)
    case 1n+p 0n:
      Empty.absurd(N.Le(1n+p, 0n), h)
    case 1n+p 1n+q:
      wk.le_double_inv(p, q, h)

def wk.le_odd_even_inv(a: Nat, b: Nat, h: N.Le(1n+Nat.double(a), Nat.double(b))) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      h
    case 0n 1n+q:
      N.le_zero(q)
    case 1n+p 0n:
      Empty.absurd(N.Le(2n+p, 0n), h)
    case 1n+p 1n+q:
      wk.le_odd_even_inv(p, q, h)

# U32 order and arithmetic
# ------------------------

def wk.cmp_lt_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: N.T(Cmp.is_lt(c))) -> N.Le(1n+x, y):
  match c:
    case LT{}:
      h
    case EQ{}:
      Empty.absurd(N.Le(1n+x, y), e)
    case GT{}:
      Empty.absurd(N.Le(1n+x, y), e)

def wk.u32_lt_nat(+a: U32, +b: U32, +e: {U32.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  wk.cmp_lt_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_lt(a, b), e))

def wk.u32_le_nat(+a: U32, +b: U32, +e: {U32.is_le(a, b) == True{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  N.rel_le(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_le(a, b), e))

def wk.cmp_lt_f_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), +e: {Cmp.is_lt(c) == False{} : Bool}) -> N.Le(y, x):
  match c:
    case LT{}:
      K.bool.tf(N.Le(y, x), e)
    case EQ{}:
      N.le_rw_r(y, y, x, Equal.sym(Nat, x, y, h), N.le_refl(y))
    case GT{}:
      N.weaken(y, x, h)

def wk.u32_lt_f_nat(+a: U32, +b: U32, +e: {U32.is_lt(a, b) == False{} : Bool}) -> N.Le(U32.to_nat(b), U32.to_nat(a)):
  wk.cmp_lt_f_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

def wk.cmp_le_of_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), le: N.Le(x, y)) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, h, le)))

def wk.u32_le_of_nat(+a: U32, +b: U32, le: N.Le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_le(a, b) == True{} : Bool}:
  wk.cmp_le_of_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), le)

def wk.cmp_lt_of_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), lt: N.Le(1n+x, y)) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, h), lt)))
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, h, N.weaken(x, y, lt))))

def wk.u32_lt_of_nat(+a: U32, +b: U32, lt: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) -> {U32.is_lt(a, b) == True{} : Bool}:
  wk.cmp_lt_of_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), lt)

def wk.u32_ne_of_lt(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  K.bool.case(U32.is_eq(a, b), {U32.is_eq(a, b) == False{} : Bool},
    ht => (
      +e = wk.u32_eq_ok(a, b, ht)
      +h1 = wk.u32_lt_nat(a, b, h)
      Empty.absurd({U32.is_eq(a, b) == False{} : Bool},
        N.not_succ_le(U32.to_nat(a), N.le_rw_r(1n+U32.to_nat(a), U32.to_nat(b), U32.to_nat(a),
          Equal.cong(U32, Nat, z => U32.to_nat(z), b, a, Equal.sym(U32, a, b, e)), h1)))),
    hf => hf)

def wk.word_inc_nat(+n: Nat, w: Word(n), u: Word(n), h: N.Le(1n+Word.to_nat(n, w), Word.to_nat(n, u))) ->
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
          +ht = wk.le_double_inv(1n+Word.to_nat(p, wt), Word.to_nat(p, ut), h)
          %Equal.sym(Nat, Word.to_nat(p, Word.inc(p, wt)), 1n+Word.to_nat(p, wt), wk.word_inc_nat(p, wt, ut, ht)) :
            {Nat.double(_) == 2n+Nat.double(Word.to_nat(p, wt)) : Nat}
          {==}
        case WCon{True{}, +wt} WCon{True{}, +ut}:
          +ht = wk.le_odd_even_inv(Word.to_nat(p, wt), Word.to_nat(p, ut), h)
          %Equal.sym(Nat, Word.to_nat(p, Word.inc(p, wt)), 1n+Word.to_nat(p, wt), wk.word_inc_nat(p, wt, ut, ht)) :
            {Nat.double(_) == 2n+Nat.double(Word.to_nat(p, wt)) : Nat}
          {==}

def wk.u32_inc_nat(a: U32, b: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a b:
    case U32{w} U32{u}:
      wk.word_inc_nat(32n, w, u, h)

def wk.from_nat_to_nat(+n: Nat, +b: U32, +h: N.Le(n, U32.to_nat(b))) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +ep = wk.from_nat_to_nat(p, b, N.weaken(p, U32.to_nat(b), h))
      +hp = N.le_rw_l(1n+p, 1n+U32.to_nat(U32.from_nat(p)), U32.to_nat(b),
        Equal.cong(Nat, Nat, z => 1n+z, p, U32.to_nat(U32.from_nat(p)), Equal.sym(Nat, U32.to_nat(U32.from_nat(p)), p, ep)), h)
      Equal.trans(Nat, U32.to_nat(U32.inc(U32.from_nat(p))), 1n+U32.to_nat(U32.from_nat(p)), 1n+p,
        wk.u32_inc_nat(U32.from_nat(p), b, hp), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(U32.from_nat(p)), p, ep))

def wk.cmp_eq_of_nat_eq(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: {x == y : Nat}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, e), h)))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_rw_r(1n+y, x, y, e, h)))

def wk.u32_eq_of_nat_eq(+a: U32, +b: U32, +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  wk.u32_eq_ok(a, b, wk.cmp_eq_of_nat_eq(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e))

def wk.from_nat_of_to_nat(+a: U32) -> {U32.from_nat(U32.to_nat(a)) == a : U32}:
  wk.u32_eq_of_nat_eq(U32.from_nat(U32.to_nat(a)), a, wk.from_nat_to_nat(U32.to_nat(a), a, N.le_refl(U32.to_nat(a))))

def wk.adc_zero_f(+n: Nat, a: Word(n)) -> {Word.adc(n, a, K.word.zero(n), False{}, False{}) == a : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, at, K.word.zero(p), False{}, False{}), at, wk.adc_zero_f(p, at))
        case WCon{True{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, at, K.word.zero(p), False{}, False{}), at, wk.adc_zero_f(p, at))

def wk.adc_zero_t(+n: Nat, a: Word(n)) -> {Word.adc(n, a, K.word.zero(n), False{}, True{}) == Word.inc(n, a) : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, at, K.word.zero(p), False{}, False{}), at, wk.adc_zero_f(p, at))
        case WCon{True{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, at, K.word.zero(p), False{}, True{}), Word.inc(p, at), wk.adc_zero_t(p, at))

def wk.word_add_one(+p: Nat, a: Word(1n+p)) -> {Word.add(1n+p, a, N.bit(1n+p, 0n)) == Word.inc(1n+p, a) : Word(1n+p)}:
  match a:
    case WCon{False{}, +at}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
        Word.adc(p, at, K.word.zero(p), False{}, False{}), at, wk.adc_zero_f(p, at))
    case WCon{True{}, +at}:
      Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
        Word.adc(p, at, K.word.zero(p), False{}, True{}), Word.inc(p, at), wk.adc_zero_t(p, at))

def wk.u32_add_one(a: U32) -> {U32.add(a, 1) == U32.inc(a) : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.add(32n, w, N.bit(32n, 0n)), Word.inc(32n, w), wk.word_add_one(31n, w))

# List and Mem helpers
# --------------------

def wk.append_nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z}, List.append(&2, A, rest, Nil{}), rest, wk.append_nil(A, rest))

def wk.append_assoc(-A: Data, xs: List<&2, A>, ys: List<&2, A>, zs: List<&2, A>) ->
  {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z},
        List.append(&2, A, List.append(&2, A, rest, ys), zs), List.append(&2, A, rest, List.append(&2, A, ys, zs)),
        wk.append_assoc(A, rest, ys, zs))

def wk.len_append(-A: Data, xs: List<&2, A>, ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.append(&2, A, rest, ys)),
        Nat.add(List.length(&2, A, rest), List.length(&2, A, ys)), wk.len_append(A, rest, ys))

def wk.mem_append(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32) ->
  {K.Mem(List.append(&2, U32, xs, ys), c) == Bool.or(K.Mem(xs, c), K.Mem(ys, c)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      +ih = wk.mem_append(rest, ys, c)
      K.bool.case(U32.is_eq(x, c),
        {Bool.or(U32.is_eq(x, c), K.Mem(List.append(&2, U32, rest, ys), c)) ==
          Bool.or(Bool.or(U32.is_eq(x, c), K.Mem(rest, c)), K.Mem(ys, c)) : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_eq(x, c), True{}, ht) :
            {Bool.or(_, K.Mem(List.append(&2, U32, rest, ys), c)) == Bool.or(Bool.or(_, K.Mem(rest, c)), K.Mem(ys, c)) : Bool}
          {==}),
        hf => (
          %Equal.sym(Bool, U32.is_eq(x, c), False{}, hf) :
            {Bool.or(_, K.Mem(List.append(&2, U32, rest, ys), c)) == Bool.or(Bool.or(_, K.Mem(rest, c)), K.Mem(ys, c)) : Bool}
          ih))

def wk.mem_append_l(+xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32, +h: {K.Mem(xs, c) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, xs, ys), c) == True{} : Bool}:
  Equal.trans(Bool, K.Mem(List.append(&2, U32, xs, ys), c), Bool.or(K.Mem(xs, c), K.Mem(ys, c)), True{},
    wk.mem_append(xs, ys, c), K.bool.or_l(K.Mem(xs, c), K.Mem(ys, c), h))

def wk.mem_append_r(+xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32, +h: {K.Mem(ys, c) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, xs, ys), c) == True{} : Bool}:
  Equal.trans(Bool, K.Mem(List.append(&2, U32, xs, ys), c), Bool.or(K.Mem(xs, c), K.Mem(ys, c)), True{},
    wk.mem_append(xs, ys, c), K.bool.or_r(K.Mem(xs, c), K.Mem(ys, c), h))

def wk.nodup_not_mem_r(+xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +hn: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}, +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {K.Mem(ys, c) == False{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Mem(ys, c) == False{} : Bool}, hm)
    case Con{+x, +rest}:
      +h1 = K.bool.not_t(K.Mem(List.append(&2, U32, rest, ys), x),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), hn))
      +h2 = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), hn)
      wk.or_elim(U32.is_eq(x, c), K.Mem(rest, c), {K.Mem(ys, c) == False{} : Bool}, hm,
        heq => (
          +ex = wk.u32_eq_ok(x, c, heq)
          +h1b = Equal.trans(Bool, Bool.or(K.Mem(rest, x), K.Mem(ys, x)), K.Mem(List.append(&2, U32, rest, ys), x), False{},
            Equal.sym(Bool, K.Mem(List.append(&2, U32, rest, ys), x), Bool.or(K.Mem(rest, x), K.Mem(ys, x)), wk.mem_append(rest, ys, x)), h1)
          %Equal.sym(U32, x, c, ex) : {K.Mem(ys, _) == False{} : Bool}
          wk.or_fr(K.Mem(rest, x), K.Mem(ys, x), h1b)),
        hr => wk.nodup_not_mem_r(rest, ys, c, h2, hr))

def wk.nodup_not_mem_l(+xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +hn: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}, +hm: {K.Mem(ys, c) == True{} : Bool}) ->
  {K.Mem(xs, c) == False{} : Bool}:
  K.bool.case(K.Mem(xs, c), {K.Mem(xs, c) == False{} : Bool},
    ht => K.bool.tf2({K.Mem(xs, c) == False{} : Bool}, K.Mem(ys, c), hm, wk.nodup_not_mem_r(xs, ys, c, hn, ht)),
    hf => hf)

def wk.nodup_append_r(+xs: List<&2, U32>, +ys: List<&2, U32>,
  +hn: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}) -> {Hp.V.nodup(ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      hn
    case Con{+x, +rest}:
      wk.nodup_append_r(rest, ys, K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)),
        Hp.V.nodup(List.append(&2, U32, rest, ys)), hn))

def wk.nodup_move_front(+xs: List<&2, U32>, +a: U32, +ys: List<&2, U32>,
  +hn: {Hp.V.nodup(List.append(&2, U32, xs, Con{a, ys})) == True{} : Bool}) ->
  {Hp.V.nodup(Con{a, List.append(&2, U32, xs, ys)}) == True{} : Bool}:
  match xs:
    case Nil{}:
      hn
    case Con{+x, +rest}:
      +hnot = K.bool.not_t(K.Mem(List.append(&2, U32, rest, Con{a, ys}), x),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, Con{a, ys}), x)),
          Hp.V.nodup(List.append(&2, U32, rest, Con{a, ys})), hn))
      +hnd = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, Con{a, ys}), x)),
        Hp.V.nodup(List.append(&2, U32, rest, Con{a, ys})), hn)
      +hnot_s = Equal.trans(Bool, Bool.or(K.Mem(rest, x), Bool.or(U32.is_eq(a, x), K.Mem(ys, x))),
        K.Mem(List.append(&2, U32, rest, Con{a, ys}), x), False{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, rest, Con{a, ys}), x),
          Bool.or(K.Mem(rest, x), K.Mem(Con{a, ys}, x)), wk.mem_append(rest, Con{a, ys}, x)), hnot)
      +hx_rest = wk.or_fl(K.Mem(rest, x), Bool.or(U32.is_eq(a, x), K.Mem(ys, x)), hnot_s)
      +hx_ay = wk.or_fr(K.Mem(rest, x), Bool.or(U32.is_eq(a, x), K.Mem(ys, x)), hnot_s)
      +ha_x = wk.or_fl(U32.is_eq(a, x), K.Mem(ys, x), hx_ay)
      +hx_ys = wk.or_fr(U32.is_eq(a, x), K.Mem(ys, x), hx_ay)
      +hx_ry = Equal.trans(Bool, K.Mem(List.append(&2, U32, rest, ys), x), Bool.or(K.Mem(rest, x), K.Mem(ys, x)), False{},
        wk.mem_append(rest, ys, x), K.bool.or_f(K.Mem(rest, x), K.Mem(ys, x), hx_rest, hx_ys))
      +ih = wk.nodup_move_front(rest, a, ys, hnd)
      +ha_ry = K.bool.not_t(K.Mem(List.append(&2, U32, rest, ys), a),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)), ih))
      +hnd_ry = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)), ih)
      +hx_a = Equal.trans(Bool, U32.is_eq(x, a), U32.is_eq(a, x), False{}, wk.u32_eq_sym(x, a), ha_x)
      +ha_xry = K.bool.or_f(U32.is_eq(x, a), K.Mem(List.append(&2, U32, rest, ys), a), hx_a, ha_ry)
      K.bool.and_i(Bool.not(K.Mem(Con{x, List.append(&2, U32, rest, ys)}, a)),
        Hp.V.nodup(Con{x, List.append(&2, U32, rest, ys)}),
        K.bool.not_f(K.Mem(Con{x, List.append(&2, U32, rest, ys)}, a), ha_xry),
        K.bool.and_i(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)),
          K.bool.not_f(K.Mem(List.append(&2, U32, rest, ys), x), hx_ry), hnd_ry))

def wk.remove(xs: List<&2, U32>, +a: U32) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{+x, rest}:
      Bool.pick(List<&2, U32>, U32.is_eq(x, a), rest, Con{x, wk.remove(rest, a)})

def wk.remove_len(xs: List<&2, U32>, +a: U32, +hm: {K.Mem(xs, a) == True{} : Bool}) ->
  {1n+List.length(&2, U32, wk.remove(xs, a)) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      K.bool.ff({1n == 0n : Nat}, hm)
    case Con{+x, +rest}:
      K.bool.case(U32.is_eq(x, a),
        {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, U32.is_eq(x, a), rest, Con{x, wk.remove(rest, a)})) == 1n+List.length(&2, U32, rest) : Nat},
        ht => (
          %Equal.sym(Bool, U32.is_eq(x, a), True{}, ht) :
            {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, _, rest, Con{x, wk.remove(rest, a)})) == 1n+List.length(&2, U32, rest) : Nat}
          {==}),
        hf => (
          +hr = wk.or_elim(U32.is_eq(x, a), K.Mem(rest, a), {K.Mem(rest, a) == True{} : Bool}, hm,
            ht => K.bool.tf2({K.Mem(rest, a) == True{} : Bool}, U32.is_eq(x, a), ht, hf), h => h)
          %Equal.sym(Bool, U32.is_eq(x, a), False{}, hf) :
            {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, _, rest, Con{x, wk.remove(rest, a)})) == 1n+List.length(&2, U32, rest) : Nat}
          Equal.cong(Nat, Nat, z => 1n+z, 1n+List.length(&2, U32, wk.remove(rest, a)), List.length(&2, U32, rest),
            wk.remove_len(rest, a, hr))))

def wk.remove_mem(xs: List<&2, U32>, +a: U32, +b: U32, +hne: {U32.is_eq(a, b) == False{} : Bool}, +hm: {K.Mem(xs, b) == True{} : Bool}) ->
  {K.Mem(wk.remove(xs, a), b) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({False{} == True{} : Bool}, hm)
    case Con{+x, +rest}:
      K.bool.case(U32.is_eq(x, a),
        {K.Mem(Bool.pick(List<&2, U32>, U32.is_eq(x, a), rest, Con{x, wk.remove(rest, a)}), b) == True{} : Bool},
        ht => (
          +exa = wk.u32_eq_ok(x, a, ht)
          +hxb = Equal.trans(Bool, U32.is_eq(x, b), U32.is_eq(a, b), False{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, b), x, a, exa), hne)
          +hr = wk.or_elim(U32.is_eq(x, b), K.Mem(rest, b), {K.Mem(rest, b) == True{} : Bool}, hm,
            ht2 => K.bool.tf2({K.Mem(rest, b) == True{} : Bool}, U32.is_eq(x, b), ht2, hxb), h => h)
          %Equal.sym(Bool, U32.is_eq(x, a), True{}, ht) :
            {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{x, wk.remove(rest, a)}), b) == True{} : Bool}
          hr),
        hf => (
          %Equal.sym(Bool, U32.is_eq(x, a), False{}, hf) :
            {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{x, wk.remove(rest, a)}), b) == True{} : Bool}
          wk.or_elim(U32.is_eq(x, b), K.Mem(rest, b), {Bool.or(U32.is_eq(x, b), K.Mem(wk.remove(rest, a), b)) == True{} : Bool}, hm,
            ht2 => K.bool.or_l(U32.is_eq(x, b), K.Mem(wk.remove(rest, a), b), ht2),
            hr => K.bool.or_r(U32.is_eq(x, b), K.Mem(wk.remove(rest, a), b), wk.remove_mem(rest, a, b, hne, hr)))))

def wk.sub_remove(+xs: List<&2, U32>, +ys: List<&2, U32>, +a: U32,
  +hnot: {K.Mem(xs, a) == False{} : Bool}, +hsub: {R.Live.sub(xs, ys) == True{} : Bool}) ->
  {R.Live.sub(xs, wk.remove(ys, a)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hxa = wk.or_fl(U32.is_eq(x, a), K.Mem(rest, a), hnot)
      +hax = Equal.trans(Bool, U32.is_eq(a, x), U32.is_eq(x, a), False{}, wk.u32_eq_sym(a, x), hxa)
      +hra = wk.or_fr(U32.is_eq(x, a), K.Mem(rest, a), hnot)
      +hmx = K.bool.and_l(K.Mem(ys, x), R.Live.sub(rest, ys), hsub)
      +hsr = K.bool.and_r(K.Mem(ys, x), R.Live.sub(rest, ys), hsub)
      K.bool.and_i(K.Mem(wk.remove(ys, a), x), R.Live.sub(rest, wk.remove(ys, a)),
        wk.remove_mem(ys, a, x, hax, hmx), wk.sub_remove(rest, ys, a, hra, hsr))

def wk.nodup_sub_len(xs: List<&2, U32>, +ys: List<&2, U32>,
  +hnd: {Hp.V.nodup(xs) == True{} : Bool}, +hsub: {R.Live.sub(xs, ys) == True{} : Bool}) ->
  N.Le(List.length(&2, U32, xs), List.length(&2, U32, ys)):
  match xs:
    case Nil{}:
      N.le_zero(List.length(&2, U32, ys))
    case Con{+x, +rest}:
      +hnot = K.bool.not_t(K.Mem(rest, x), K.bool.and_l(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), hnd))
      +hndr = K.bool.and_r(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), hnd)
      +hmx = K.bool.and_l(K.Mem(ys, x), R.Live.sub(rest, ys), hsub)
      +hsr = K.bool.and_r(K.Mem(ys, x), R.Live.sub(rest, ys), hsub)
      +ih = wk.nodup_sub_len(rest, wk.remove(ys, x), hndr, wk.sub_remove(rest, ys, x, hnot, hsr))
      N.le_rw_r(1n+List.length(&2, U32, rest), 1n+List.length(&2, U32, wk.remove(ys, x)), List.length(&2, U32, ys),
        wk.remove_len(ys, x, hmx), ih)

# Cells and State helpers
# -----------------------

def wk.cells_get_set_same(+m: Cr.Cir.Cells, +c: U32, +v: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), c) == v : Cr.Cir.Cell}:
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), c),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(c, c), v, Cr.Cir.Cells.get(m, c)), v,
    Lg.cells.get_set(m, c, v, c),
    Equal.cong(Bool, Cr.Cir.Cell, z => Bool.pick(Cr.Cir.Cell, z, v, Cr.Cir.Cells.get(m, c)),
      U32.is_eq(c, c), True{}, wk.u32_eq_refl(c)))

def wk.cells_get_set_ne(+m: Cr.Cir.Cells, +c: U32, +v: Cr.Cir.Cell, +j: U32, +hn: {U32.is_eq(c, j) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), j) == Cr.Cir.Cells.get(m, j) : Cr.Cir.Cell}:
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), j),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(c, j), v, Cr.Cir.Cells.get(m, j)), Cr.Cir.Cells.get(m, j),
    Lg.cells.get_set(m, c, v, j),
    Equal.cong(Bool, Cr.Cir.Cell, z => Bool.pick(Cr.Cir.Cell, z, v, Cr.Cir.Cells.get(m, j)),
      U32.is_eq(c, j), False{}, hn))

def wk.fd_store_same(+m: Cr.Cir.Cells, +k: Nat, +c: U32, +v: U32, +j: Nat,
  +hk: {Nat.is_le(k, 4n) == True{} : Bool}, +hj: {Nat.is_le(j, 4n) == True{} : Bool}) ->
  {Hp.Fd(j, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), c) ==
    Bool.pick(U32, Nat.is_eq(k, j), v, Hp.Fd(j, m, c)) : U32}:
  +e1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(j, z),
    Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), c),
    Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v),
    wk.cells_get_set_same(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)))
  Equal.trans(U32, Hp.Fd(j, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), c),
    Cr.Cir.Cell.get(j, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)),
    Bool.pick(U32, Nat.is_eq(k, j), v, Hp.Fd(j, m, c)),
    e1, Lg.cell.get_set(k, Cr.Cir.Cells.get(m, c), v, j, hk, hj))

def wk.fd_store_ne(+m: Cr.Cir.Cells, +k: Nat, +c: U32, +v: U32, +j: Nat, +o: U32, +hn: {U32.is_eq(c, o) == False{} : Bool}) ->
  {Hp.Fd(j, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), o) == Hp.Fd(j, m, o) : U32}:
  Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(j, z),
    Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), o),
    Cr.Cir.Cells.get(m, o), wk.cells_get_set_ne(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v), o, hn))

def wk.fd_store_other_field(+m: Cr.Cir.Cells, +k: Nat, +c: U32, +v: U32, +j: Nat, +o: U32,
  +hk: {Nat.is_le(k, 4n) == True{} : Bool}, +hj: {Nat.is_le(j, 4n) == True{} : Bool}, +hne: {Nat.is_eq(k, j) == False{} : Bool}) ->
  {Hp.Fd(j, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), o) == Hp.Fd(j, m, o) : U32}:
  K.bool.case(U32.is_eq(c, o),
    {Hp.Fd(j, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), o) == Hp.Fd(j, m, o) : U32},
    ht => (
      +ec = wk.u32_eq_ok(c, o, ht)
      %Equal.sym(U32, c, o, ec) : {Hp.Fd(j, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), _) == Hp.Fd(j, m, _) : U32}
      Equal.trans(U32, Hp.Fd(j, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), c),
        Bool.pick(U32, Nat.is_eq(k, j), v, Hp.Fd(j, m, c)), Hp.Fd(j, m, c),
        wk.fd_store_same(m, k, c, v, j, hk, hj),
        Equal.cong(Bool, U32, z => Bool.pick(U32, z, v, Hp.Fd(j, m, c)), Nat.is_eq(k, j), False{}, hne))),
    hf => wk.fd_store_ne(m, k, c, v, j, o, hf))

# Same, Hw, Stat helpers
# ----------------------

def wk.regs_kept_refl(rs: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat) -> {Lg.Regs.kept(rs, rs, ws, i) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(x, x), Lg.Regs.kept(rest, rest, ws, 1n+i),
        K.bool.or_r(K.Has(ws, i), U32.is_eq(x, x), wk.u32_eq_refl(x)), wk.regs_kept_refl(rest, ws, 1n+i))

def wk.regs_kept_trans(r1: List<&2, U32>, r2: List<&2, U32>, r3: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat,
  +h1: {Lg.Regs.kept(r1, r2, ws, i) == True{} : Bool}, +h2: {Lg.Regs.kept(r2, r3, ws, i) == True{} : Bool}) ->
  {Lg.Regs.kept(r1, r3, ws, i) == True{} : Bool}:
  match r1 r2 r3:
    case Nil{} Nil{} Nil{}:
      {==}
    case Con{+x, xr} Con{+y, yr} Con{+z, zr}:
      +a1 = K.bool.and_l(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), h1)
      +b1 = K.bool.and_r(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), h1)
      +a2 = K.bool.and_l(K.Has(ws, i) || U32.is_eq(y, z), Lg.Regs.kept(yr, zr, ws, 1n+i), h2)
      +b2 = K.bool.and_r(K.Has(ws, i) || U32.is_eq(y, z), Lg.Regs.kept(yr, zr, ws, 1n+i), h2)
      +hd = wk.or_elim(K.Has(ws, i), U32.is_eq(x, y), {K.Has(ws, i) || U32.is_eq(x, z) == True{} : Bool}, a1,
        hw => K.bool.or_l(K.Has(ws, i), U32.is_eq(x, z), hw),
        hxy => wk.or_elim(K.Has(ws, i), U32.is_eq(y, z), {K.Has(ws, i) || U32.is_eq(x, z) == True{} : Bool}, a2,
          hw => K.bool.or_l(K.Has(ws, i), U32.is_eq(x, z), hw),
          hyz => (
            +exz = Equal.trans(U32, x, y, z, wk.u32_eq_ok(x, y, hxy), wk.u32_eq_ok(y, z, hyz))
            %Equal.sym(U32, x, z, exz) : {K.Has(ws, i) || U32.is_eq(x, _) == True{} : Bool}
            K.bool.or_r(K.Has(ws, i), U32.is_eq(x, x), wk.u32_eq_refl(x)))))
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(x, z), Lg.Regs.kept(xr, zr, ws, 1n+i), hd, wk.regs_kept_trans(xr, yr, zr, ws, 1n+i, b1, b2))
    case Nil{} Con{_, _} _:
      K.bool.ff({Lg.Regs.kept(Nil{}, r3, ws, i) == True{} : Bool}, h1)
    case Con{_, _} Nil{} _:
      K.bool.ff({Lg.Regs.kept(r1, r3, ws, i) == True{} : Bool}, h1)
    case Nil{} Nil{} Con{_, _}:
      K.bool.ff({Lg.Regs.kept(Nil{}, r3, ws, i) == True{} : Bool}, h2)
    case Con{_, _} Con{_, _} Nil{}:
      K.bool.ff({Lg.Regs.kept(r1, Nil{}, ws, i) == True{} : Bool}, h2)

def wk.regs_kept_wk(r1: List<&2, U32>, r2: List<&2, U32>, +ws1: List<&2, Nat>, +ws2: List<&2, Nat>, +i: Nat,
  +hs: {K.Sub(ws1, ws2) == True{} : Bool}, +h: {Lg.Regs.kept(r1, r2, ws1, i) == True{} : Bool}) ->
  {Lg.Regs.kept(r1, r2, ws2, i) == True{} : Bool}:
  match r1 r2:
    case Nil{} Nil{}:
      {==}
    case Con{+x, xr} Con{+y, yr}:
      +a = K.bool.and_l(K.Has(ws1, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws1, 1n+i), h)
      +b = K.bool.and_r(K.Has(ws1, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws1, 1n+i), h)
      +hd = wk.or_elim(K.Has(ws1, i), U32.is_eq(x, y), {K.Has(ws2, i) || U32.is_eq(x, y) == True{} : Bool}, a,
        hw => K.bool.case(K.Has(ws2, i), {K.Has(ws2, i) || U32.is_eq(x, y) == True{} : Bool},
          ht => K.bool.or_l(K.Has(ws2, i), U32.is_eq(x, y), ht),
          hf => K.bool.tf2({K.Has(ws2, i) || U32.is_eq(x, y) == True{} : Bool}, K.Has(ws1, i), hw, K.sub.has(ws1, ws2, i, hs, hf))),
        heq => K.bool.or_r(K.Has(ws2, i), U32.is_eq(x, y), heq))
      K.bool.and_i(K.Has(ws2, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws2, 1n+i), hd, wk.regs_kept_wk(xr, yr, ws1, ws2, 1n+i, hs, b))
    case Nil{} Con{_, _}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case Con{_, _} Nil{}:
      K.bool.ff({False{} == True{} : Bool}, h)

def wk.regs_kept_set_at(rs: List<&2, U32>, +r: Nat, +v: U32, +ws: List<&2, Nat>, +i: Nat,
  +hw: {K.Has(ws, Nat.add(i, r)) == True{} : Bool}) -> {Lg.Regs.kept(rs, List.set(&2, U32, rs, r, v), ws, i) == True{} : Bool}:
  match rs r:
    case Nil{} _:
      {==}
    case Con{+x, rest} 0n:
      +h0 = Equal.trans(Bool, K.Has(ws, i), K.Has(ws, Nat.add(i, 0n)), True{},
        Equal.cong(Nat, Bool, z => K.Has(ws, z), i, Nat.add(i, 0n), Equal.sym(Nat, Nat.add(i, 0n), i, N.add_zero(i))), hw)
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(x, v), Lg.Regs.kept(rest, rest, ws, 1n+i),
        K.bool.or_l(K.Has(ws, i), U32.is_eq(x, v), h0), wk.regs_kept_refl(rest, ws, 1n+i))
    case Con{+x, rest} 1n+p:
      +h1 = Equal.trans(Bool, K.Has(ws, Nat.add(1n+i, p)), K.Has(ws, Nat.add(i, 1n+p)), True{},
        Equal.cong(Nat, Bool, z => K.Has(ws, z), 1n+Nat.add(i, p), Nat.add(i, 1n+p),
          Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), N.add_succ_r(i, p))), hw)
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(x, x), Lg.Regs.kept(rest, List.set(&2, U32, rest, p, v), ws, 1n+i),
        K.bool.or_r(K.Has(ws, i), U32.is_eq(x, x), wk.u32_eq_refl(x)), wk.regs_kept_set_at(rest, p, v, ws, 1n+i, h1))

def wk.name_eq_refl(xs: List<&2, Word(8n)>) -> {Sd.Name.is_eq(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{b, rest}:
      K.bool.and_i(Cmp.is_eq(Word.cmp(8n, b, b)), Sd.Name.is_eq(rest, rest),
        Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(8n, b, b), EQ{}, wk.word_cmp_refl(8n, b)),
        wk.name_eq_refl(rest))

def wk.name_eq_ok(+xs: List<&2, Word(8n)>, +ys: List<&2, Word(8n)>, +h: {Sd.Name.is_eq(xs, ys) == True{} : Bool}) ->
  {xs == ys : List<&2, Word(8n)>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Con{+x, xr} Con{+y, yr}:
      +eb = wk.word_eq_ok(8n, x, y, K.bool.and_l(Cmp.is_eq(Word.cmp(8n, x, y)), Sd.Name.is_eq(xr, yr), h))
      +er = wk.name_eq_ok(xr, yr, K.bool.and_r(Cmp.is_eq(Word.cmp(8n, x, y)), Sd.Name.is_eq(xr, yr), h))
      %eb : {Con{x, xr} == Con{_, yr} : List<&2, Word(8n)>}
      %er : {Con{x, xr} == Con{x, _} : List<&2, Word(8n)>}
      {==}
    case Nil{} Con{_, _}:
      K.bool.ff({Nil{} == ys : List<&2, Word(8n)>}, h)
    case Con{_, _} Nil{}:
      K.bool.ff({xs == Nil{} : List<&2, Word(8n)>}, h)

def wk.same_refl(+st: Cr.Cir.State, +ws: List<&2, Nat>) -> {R.Same(st, st, ws) == True{} : Bool}:
  +h1 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st), ws, 0n), U32.is_eq(Lg.St.limit(st), Lg.St.limit(st)),
    wk.regs_kept_refl(Lg.St.regs(st), ws, 0n), wk.u32_eq_refl(Lg.St.limit(st)))
  +h2 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st), ws, 0n) && U32.is_eq(Lg.St.limit(st), Lg.St.limit(st)),
    Sd.Name.is_eq(Lg.St.input(st), Lg.St.input(st)), h1, wk.name_eq_refl(Lg.St.input(st)))
  +h3 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st), ws, 0n) && U32.is_eq(Lg.St.limit(st), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st), Lg.St.input(st)), U32.is_eq(Lg.St.first(st), Lg.St.first(st)), h2, wk.u32_eq_refl(Lg.St.first(st)))
  +h4 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st), ws, 0n) && U32.is_eq(Lg.St.limit(st), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(st), Lg.St.image(st)), h3, wk.u32_eq_refl(Lg.St.image(st)))
  +h5 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st), ws, 0n) && U32.is_eq(Lg.St.limit(st), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st), Lg.St.image(st)), U32.is_eq(Lg.St.outn(st), Lg.St.outn(st)), h4, wk.u32_eq_refl(Lg.St.outn(st)))
  K.bool.and_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st), ws, 0n) && U32.is_eq(Lg.St.limit(st), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st), Lg.St.image(st)) && U32.is_eq(Lg.St.outn(st), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st), Lg.St.out(st)), h5, wk.name_eq_refl(Lg.St.out(st)))

def wk.same_trans(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +s3: Cr.Cir.State, +ws: List<&2, Nat>,
  +h12: {R.Same(s1, s2, ws) == True{} : Bool}, +h23: {R.Same(s2, s3, ws) == True{} : Bool}) ->
  {R.Same(s1, s3, ws) == True{} : Bool}:
  +a1 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) &&
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)) && U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)),
    Sd.Name.is_eq(Lg.St.out(s2), Lg.St.out(s1)), h12)
  +ho12 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) &&
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)) && U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)),
    Sd.Name.is_eq(Lg.St.out(s2), Lg.St.out(s1)), h12)
  +a2 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) &&
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), a1)
  +hon12 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) &&
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), a1)
  +a3 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)),
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), a2)
  +him12 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)),
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), a2)
  +a4 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)), a3)
  +hfi12 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)), a3)
  +a5 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)),
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), a4)
  +hin12 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)),
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), a4)
  +hr12 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n), U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)), a5)
  +hli12 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n), U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)), a5)
  +b1 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s2), Lg.St.regs(s3), ws, 0n) && U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) &&
    Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)) && U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)) &&
    U32.is_eq(Lg.St.image(s3), Lg.St.image(s2)) && U32.is_eq(Lg.St.outn(s3), Lg.St.outn(s2)),
    Sd.Name.is_eq(Lg.St.out(s3), Lg.St.out(s2)), h23)
  +ho23 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s2), Lg.St.regs(s3), ws, 0n) && U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) &&
    Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)) && U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)) &&
    U32.is_eq(Lg.St.image(s3), Lg.St.image(s2)) && U32.is_eq(Lg.St.outn(s3), Lg.St.outn(s2)),
    Sd.Name.is_eq(Lg.St.out(s3), Lg.St.out(s2)), h23)
  +b2 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s2), Lg.St.regs(s3), ws, 0n) && U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) &&
    Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)) && U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)) &&
    U32.is_eq(Lg.St.image(s3), Lg.St.image(s2)), U32.is_eq(Lg.St.outn(s3), Lg.St.outn(s2)), b1)
  +hon23 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s2), Lg.St.regs(s3), ws, 0n) && U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) &&
    Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)) && U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)) &&
    U32.is_eq(Lg.St.image(s3), Lg.St.image(s2)), U32.is_eq(Lg.St.outn(s3), Lg.St.outn(s2)), b1)
  +b3 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s2), Lg.St.regs(s3), ws, 0n) && U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) &&
    Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)) && U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)),
    U32.is_eq(Lg.St.image(s3), Lg.St.image(s2)), b2)
  +him23 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s2), Lg.St.regs(s3), ws, 0n) && U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) &&
    Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)) && U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)),
    U32.is_eq(Lg.St.image(s3), Lg.St.image(s2)), b2)
  +b4 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s2), Lg.St.regs(s3), ws, 0n) && U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) &&
    Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)), U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)), b3)
  +hfi23 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s2), Lg.St.regs(s3), ws, 0n) && U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)) &&
    Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)), U32.is_eq(Lg.St.first(s3), Lg.St.first(s2)), b3)
  +b5 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s2), Lg.St.regs(s3), ws, 0n) && U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)),
    Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)), b4)
  +hin23 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s2), Lg.St.regs(s3), ws, 0n) && U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)),
    Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s2)), b4)
  +hr23 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s2), Lg.St.regs(s3), ws, 0n), U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)), b5)
  +hli23 = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s2), Lg.St.regs(s3), ws, 0n), U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s2)), b5)
  +eli = Equal.trans(U32, Lg.St.limit(s3), Lg.St.limit(s2), Lg.St.limit(s1), wk.u32_eq_ok(Lg.St.limit(s3), Lg.St.limit(s2), hli23),
    wk.u32_eq_ok(Lg.St.limit(s2), Lg.St.limit(s1), hli12))
  +ein = Equal.trans(List<&2, Word(8n)>, Lg.St.input(s3), Lg.St.input(s2), Lg.St.input(s1),
    wk.name_eq_ok(Lg.St.input(s3), Lg.St.input(s2), hin23), wk.name_eq_ok(Lg.St.input(s2), Lg.St.input(s1), hin12))
  +efi = Equal.trans(U32, Lg.St.first(s3), Lg.St.first(s2), Lg.St.first(s1), wk.u32_eq_ok(Lg.St.first(s3), Lg.St.first(s2), hfi23),
    wk.u32_eq_ok(Lg.St.first(s2), Lg.St.first(s1), hfi12))
  +eim = Equal.trans(U32, Lg.St.image(s3), Lg.St.image(s2), Lg.St.image(s1), wk.u32_eq_ok(Lg.St.image(s3), Lg.St.image(s2), him23),
    wk.u32_eq_ok(Lg.St.image(s2), Lg.St.image(s1), him12))
  +eon = Equal.trans(U32, Lg.St.outn(s3), Lg.St.outn(s2), Lg.St.outn(s1), wk.u32_eq_ok(Lg.St.outn(s3), Lg.St.outn(s2), hon23),
    wk.u32_eq_ok(Lg.St.outn(s2), Lg.St.outn(s1), hon12))
  +eo = Equal.trans(List<&2, Word(8n)>, Lg.St.out(s3), Lg.St.out(s2), Lg.St.out(s1),
    wk.name_eq_ok(Lg.St.out(s3), Lg.St.out(s2), ho23), wk.name_eq_ok(Lg.St.out(s2), Lg.St.out(s1), ho12))
  +hr13 = wk.regs_kept_trans(Lg.St.regs(s1), Lg.St.regs(s2), Lg.St.regs(s3), ws, 0n, hr12, hr23)
  +p1 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s3), ws, 0n), U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s1)), hr13,
    (%Equal.sym(U32, Lg.St.limit(s3), Lg.St.limit(s1), eli) : {U32.is_eq(_, Lg.St.limit(s1)) == True{} : Bool}; wk.u32_eq_refl(Lg.St.limit(s1))))
  +p2 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s3), ws, 0n) && U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s1)),
    Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s1)), p1,
    (%Equal.sym(List<&2, Word(8n)>, Lg.St.input(s3), Lg.St.input(s1), ein) : {Sd.Name.is_eq(_, Lg.St.input(s1)) == True{} : Bool}; wk.name_eq_refl(Lg.St.input(s1))))
  +p3 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s3), ws, 0n) && U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s1)), U32.is_eq(Lg.St.first(s3), Lg.St.first(s1)), p2,
    (%Equal.sym(U32, Lg.St.first(s3), Lg.St.first(s1), efi) : {U32.is_eq(_, Lg.St.first(s1)) == True{} : Bool}; wk.u32_eq_refl(Lg.St.first(s1))))
  +p4 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s3), ws, 0n) && U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s3), Lg.St.first(s1)),
    U32.is_eq(Lg.St.image(s3), Lg.St.image(s1)), p3,
    (%Equal.sym(U32, Lg.St.image(s3), Lg.St.image(s1), eim) : {U32.is_eq(_, Lg.St.image(s1)) == True{} : Bool}; wk.u32_eq_refl(Lg.St.image(s1))))
  +p5 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s3), ws, 0n) && U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s3), Lg.St.first(s1)) &&
    U32.is_eq(Lg.St.image(s3), Lg.St.image(s1)), U32.is_eq(Lg.St.outn(s3), Lg.St.outn(s1)), p4,
    (%Equal.sym(U32, Lg.St.outn(s3), Lg.St.outn(s1), eon) : {U32.is_eq(_, Lg.St.outn(s1)) == True{} : Bool}; wk.u32_eq_refl(Lg.St.outn(s1))))
  K.bool.and_i(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s3), ws, 0n) && U32.is_eq(Lg.St.limit(s3), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s3), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s3), Lg.St.first(s1)) &&
    U32.is_eq(Lg.St.image(s3), Lg.St.image(s1)) && U32.is_eq(Lg.St.outn(s3), Lg.St.outn(s1)),
    Sd.Name.is_eq(Lg.St.out(s3), Lg.St.out(s1)), p5,
    (%Equal.sym(List<&2, Word(8n)>, Lg.St.out(s3), Lg.St.out(s1), eo) : {Sd.Name.is_eq(_, Lg.St.out(s1)) == True{} : Bool}; wk.name_eq_refl(Lg.St.out(s1))))

def wk.same_wk(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +ws1: List<&2, Nat>, +ws2: List<&2, Nat>,
  +hs: {K.Sub(ws1, ws2) == True{} : Bool}, +h: {R.Same(s1, s2, ws1) == True{} : Bool}) ->
  {R.Same(s1, s2, ws2) == True{} : Bool}:
  +a1 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws1, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) &&
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)) && U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)),
    Sd.Name.is_eq(Lg.St.out(s2), Lg.St.out(s1)), h)
  +ho = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws1, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) &&
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)) && U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)),
    Sd.Name.is_eq(Lg.St.out(s2), Lg.St.out(s1)), h)
  +a2 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws1, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) &&
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), a1)
  +hon = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws1, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) &&
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), a1)
  +a3 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws1, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)),
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), a2)
  +him = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws1, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)),
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), a2)
  +a4 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws1, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)), a3)
  +hfi = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws1, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)), a3)
  +a5 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws1, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)),
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), a4)
  +hin = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws1, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)),
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), a4)
  +hr = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws1, 0n), U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)), a5)
  +hli = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws1, 0n), U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)), a5)
  +hr2 = wk.regs_kept_wk(Lg.St.regs(s1), Lg.St.regs(s2), ws1, ws2, 0n, hs, hr)
  +p1 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws2, 0n), U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)), hr2, hli)
  +p2 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws2, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)),
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), p1, hin)
  +p3 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws2, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)), p2, hfi)
  +p4 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws2, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)),
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), p3, him)
  +p5 = K.bool.and_i(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws2, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) &&
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), p4, hon)
  K.bool.and_i(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws2, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) &&
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)) && U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)),
    Sd.Name.is_eq(Lg.St.out(s2), Lg.St.out(s1)), p5, ho)

def wk.same_set(st: Cr.Cir.State, +r: Nat, +v: U32, +ws: List<&2, Nat>, +hw: {K.Has(ws, r) == True{} : Bool}) ->
  {R.Same(st, Lg.St.set(st, r, v), ws) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, _, _, +first, +image, _, +limit, +input, +out, +outn}:
      +hr = wk.regs_kept_set_at(regs, r, v, ws, 0n, hw)
      +p1 = K.bool.and_i(Lg.Regs.kept(regs, List.set(&2, U32, regs, r, v), ws, 0n), U32.is_eq(limit, limit), hr, wk.u32_eq_refl(limit))
      +p2 = K.bool.and_i(Lg.Regs.kept(regs, List.set(&2, U32, regs, r, v), ws, 0n) && U32.is_eq(limit, limit),
        Sd.Name.is_eq(input, input), p1, wk.name_eq_refl(input))
      +p3 = K.bool.and_i(Lg.Regs.kept(regs, List.set(&2, U32, regs, r, v), ws, 0n) && U32.is_eq(limit, limit) && Sd.Name.is_eq(input, input),
        U32.is_eq(first, first), p2, wk.u32_eq_refl(first))
      +p4 = K.bool.and_i(Lg.Regs.kept(regs, List.set(&2, U32, regs, r, v), ws, 0n) && U32.is_eq(limit, limit) && Sd.Name.is_eq(input, input) &&
        U32.is_eq(first, first), U32.is_eq(image, image), p3, wk.u32_eq_refl(image))
      +p5 = K.bool.and_i(Lg.Regs.kept(regs, List.set(&2, U32, regs, r, v), ws, 0n) && U32.is_eq(limit, limit) && Sd.Name.is_eq(input, input) &&
        U32.is_eq(first, first) && U32.is_eq(image, image), U32.is_eq(outn, outn), p4, wk.u32_eq_refl(outn))
      K.bool.and_i(Lg.Regs.kept(regs, List.set(&2, U32, regs, r, v), ws, 0n) && U32.is_eq(limit, limit) && Sd.Name.is_eq(input, input) &&
        U32.is_eq(first, first) && U32.is_eq(image, image) && U32.is_eq(outn, outn), Sd.Name.is_eq(out, out), p5, wk.name_eq_refl(out))

def wk.same_store(st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32, +ws: List<&2, Nat>) ->
  {R.Same(st, Lg.St.store(st, k, c, v), ws) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, _, _, +first, +image, _, +limit, +input, +out, +outn}:
      wk.same_refl(Cr.Cir.State{regs, Cr.Cir.Cells.none{}, 0, first, image, 0, limit, input, out, outn}, ws)

def wk.same_put(st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell, +ws: List<&2, Nat>) ->
  {R.Same(st, R.Alloc.put(st, c, v), ws) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, _, _, +first, +image, _, +limit, +input, +out, +outn}:
      wk.same_refl(Cr.Cir.State{regs, Cr.Cir.Cells.none{}, 0, first, image, 0, limit, input, out, outn}, ws)

def wk.same_alloc_st_of(z: Bool, st: Cr.Cir.State, +r: Nat, +ws: List<&2, Nat>,
  +hr: {K.Has(ws, r) == True{} : Bool}, +hf: {K.Has(ws, Mc.R.free()) == True{} : Bool}) ->
  {R.Same(st, R.Alloc.st.of(z, st, r), ws) == True{} : Bool}:
  match z:
    case True{}:
      match st:
        case Cr.Cir.State{+regs, _, +next, +first, +image, _, +limit, +input, +out, +outn}:
          wk.same_set(Cr.Cir.State{regs, Cr.Cir.Cells.none{}, next, first, image, 0, limit, input, out, outn}, r, next, ws, hr)
    case False{}:
      +f = Lg.St.reg(st, Mc.R.free())
      +s1 = Lg.St.set(st, r, f)
      +s2 = Lg.St.set(s1, Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f))
      wk.same_trans(st, s2, R.Alloc.put(s2, f, Cr.Cir.Cell.zero()), ws,
        wk.same_trans(st, s1, s2, ws, wk.same_set(st, r, f, ws, hr), wk.same_set(s1, Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f), ws, hf)),
        wk.same_put(s2, f, Cr.Cir.Cell.zero(), ws))

def wk.same_make(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +ws: List<&2, Nat>,
  +hr: {K.Has(ws, r) == True{} : Bool}, +hf: {K.Has(ws, Mc.R.free()) == True{} : Bool}) ->
  {R.Same(st, R.Make.st(st, r, v), ws) == True{} : Bool}:
  wk.same_trans(st, R.Alloc.st(st, r), R.Make.st(st, r, v), ws,
    wk.same_alloc_st_of(U32.is_zero(Lg.St.reg(st, Mc.R.free())), st, r, ws, hr, hf),
    wk.same_put(R.Alloc.st(st, r), R.Alloc.cell(st), v, ws))

def wk.same_reg_kept(r1: List<&2, U32>, r2: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat, +q: Nat,
  +hk: {Lg.Regs.kept(r1, r2, ws, i) == True{} : Bool}, +hnot: {K.Has(ws, Nat.add(i, q)) == False{} : Bool}) ->
  {List.get(&2, U32, r2, q) == List.get(&2, U32, r1, q) : Maybe<&2, U32>}:
  match r1 r2 q:
    case Nil{} Nil{} _:
      {==}
    case Con{+x, xr} Con{+y, yr} 0n:
      +ha = K.bool.and_l(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), hk)
      +hni = Equal.trans(Bool, K.Has(ws, i), K.Has(ws, Nat.add(i, 0n)), False{},
        Equal.cong(Nat, Bool, z => K.Has(ws, z), i, Nat.add(i, 0n), Equal.sym(Nat, Nat.add(i, 0n), i, N.add_zero(i))), hnot)
      +exy = wk.or_elim(K.Has(ws, i), U32.is_eq(x, y), {U32.is_eq(x, y) == True{} : Bool}, ha,
        ht => K.bool.tf2({U32.is_eq(x, y) == True{} : Bool}, K.Has(ws, i), ht, hni), h => h)
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, y, x, Equal.sym(U32, x, y, wk.u32_eq_ok(x, y, exy)))
    case Con{+x, xr} Con{+y, yr} 1n+p:
      +hb = K.bool.and_r(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), hk)
      +hn1 = Equal.trans(Bool, K.Has(ws, Nat.add(1n+i, p)), K.Has(ws, Nat.add(i, 1n+p)), False{},
        Equal.cong(Nat, Bool, z => K.Has(ws, z), 1n+Nat.add(i, p), Nat.add(i, 1n+p),
          Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), N.add_succ_r(i, p))), hnot)
      wk.same_reg_kept(xr, yr, ws, 1n+i, p, hb, hn1)
    case Nil{} Con{_, _} _:
      K.bool.ff({List.get(&2, U32, r2, q) == List.get(&2, U32, Nil{}, q) : Maybe<&2, U32>}, hk)
    case Con{_, _} Nil{} _:
      K.bool.ff({List.get(&2, U32, Nil{}, q) == List.get(&2, U32, r1, q) : Maybe<&2, U32>}, hk)

def wk.same_reg(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +ws: List<&2, Nat>, +q: Nat,
  +hs: {R.Same(s1, s2, ws) == True{} : Bool}, +hnot: {K.Has(ws, q) == False{} : Bool}) ->
  {Lg.Reg(s2, q) == Lg.Reg(s1, q) : Maybe<&2, U32>}:
  +a1 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) &&
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)) && U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)),
    Sd.Name.is_eq(Lg.St.out(s2), Lg.St.out(s1)), hs)
  +a2 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) &&
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), a1)
  +a3 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)),
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), a2)
  +a4 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)), a3)
  +a5 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)),
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), a4)
  +hr = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n), U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)), a5)
  wk.same_reg_kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n, q, hr, hnot)

def wk.hw_same_next(+st: Cr.Cir.State, +st2: Cr.Cir.State, +fi: U32, +n: Nat,
  +he: {Lg.St.next(st2) == Lg.St.next(st) : U32}) -> {R.Hw(st, st2, fi, n) == True{} : Bool}:
  wk.fromT(R.Hw(st, st2, fi, n),
    N.le_rw_l(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st2)),
      Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), n)),
      Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(st), Lg.St.next(st2), Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), he)),
      wk.nat_max_l(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), n))))

def wk.hw_trans(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +s3: Cr.Cir.State, +fi: U32, +n1: Nat, +n2: Nat, +n: Nat,
  +h12: {R.Hw(s1, s2, fi, n1) == True{} : Bool}, +h23: {R.Hw(s2, s3, fi, n2) == True{} : Bool},
  hn1: N.Le(n1, n), hn2: N.Le(n2, n)) -> {R.Hw(s1, s3, fi, n) == True{} : Bool}:
  +l12 = N.toLe(U32.to_nat(Lg.St.next(s2)), Nat.max(U32.to_nat(Lg.St.next(s1)), Nat.add(U32.to_nat(fi), n1)), h12)
  +l23 = N.toLe(U32.to_nat(Lg.St.next(s3)), Nat.max(U32.to_nat(Lg.St.next(s2)), Nat.add(U32.to_nat(fi), n2)), h23)
  +m1 = wk.nat_max_lub(U32.to_nat(Lg.St.next(s1)), Nat.add(U32.to_nat(fi), n1),
    Nat.max(U32.to_nat(Lg.St.next(s1)), Nat.add(U32.to_nat(fi), n)),
    wk.nat_max_l(U32.to_nat(Lg.St.next(s1)), Nat.add(U32.to_nat(fi), n)),
    N.le_trans(Nat.add(U32.to_nat(fi), n1), Nat.add(U32.to_nat(fi), n),
      Nat.max(U32.to_nat(Lg.St.next(s1)), Nat.add(U32.to_nat(fi), n)),
      wk.nat_add_le_r(U32.to_nat(fi), n1, n, hn1), wk.nat_max_r(U32.to_nat(Lg.St.next(s1)), Nat.add(U32.to_nat(fi), n))))
  +m2 = wk.nat_max_lub(U32.to_nat(Lg.St.next(s2)), Nat.add(U32.to_nat(fi), n2),
    Nat.max(U32.to_nat(Lg.St.next(s1)), Nat.add(U32.to_nat(fi), n)),
    N.le_trans(U32.to_nat(Lg.St.next(s2)), Nat.max(U32.to_nat(Lg.St.next(s1)), Nat.add(U32.to_nat(fi), n1)),
      Nat.max(U32.to_nat(Lg.St.next(s1)), Nat.add(U32.to_nat(fi), n)), l12, m1),
    N.le_trans(Nat.add(U32.to_nat(fi), n2), Nat.add(U32.to_nat(fi), n),
      Nat.max(U32.to_nat(Lg.St.next(s1)), Nat.add(U32.to_nat(fi), n)),
      wk.nat_add_le_r(U32.to_nat(fi), n2, n, hn2), wk.nat_max_r(U32.to_nat(Lg.St.next(s1)), Nat.add(U32.to_nat(fi), n))))
  wk.fromT(R.Hw(s1, s3, fi, n),
    N.le_trans(U32.to_nat(Lg.St.next(s3)), Nat.max(U32.to_nat(Lg.St.next(s2)), Nat.add(U32.to_nat(fi), n2)),
      Nat.max(U32.to_nat(Lg.St.next(s1)), Nat.add(U32.to_nat(fi), n)), l23, m2))

def wk.stat_go_eq(n: Nat, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  eq: @+k: U32 -> {Hp.Fl(m2, k, Mc.F.static()) == Hp.Fl(m1, k, Mc.F.static()) : Bool}) ->
  {R.Stat.go(n, m2, c) == R.Stat.go(n, m1, c) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +eh = Equal.cong(Bool, Nat, z => Bool.pick(Nat, z, 1n, 0n), Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m1, c, Mc.F.static()), eq(c))
      +et = wk.stat_go_eq(p, m1, m2, U32.inc(c), eq)
      %eh : {Nat.add(_, R.Stat.go(p, m2, U32.inc(c))) == Nat.add(Bool.pick(Nat, Hp.Fl(m1, c, Mc.F.static()), 1n, 0n), R.Stat.go(p, m1, U32.inc(c))) : Nat}
      %et : {Nat.add(Bool.pick(Nat, Hp.Fl(m1, c, Mc.F.static()), 1n, 0n), _) == Nat.add(Bool.pick(Nat, Hp.Fl(m1, c, Mc.F.static()), 1n, 0n), R.Stat.go(p, m1, U32.inc(c))) : Nat}
      {==}

def wk.stat_go_set_nonstatic(n: Nat, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, +c: U32,
  +hn: {Hp.Fl(Cr.Cir.Cells.set(m, o, v), o, Mc.F.static()) == False{} : Bool}) ->
  N.Le(R.Stat.go(n, Cr.Cir.Cells.set(m, o, v), c), R.Stat.go(n, m, c)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      +ih = wk.stat_go_set_nonstatic(p, m, o, v, U32.inc(c), hn)
      +h1 = K.bool.case(U32.is_eq(o, c),
        N.Le(Bool.pick(Nat, Hp.Fl(Cr.Cir.Cells.set(m, o, v), c, Mc.F.static()), 1n, 0n),
          Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)),
        ht => (
          +ec = wk.u32_eq_ok(o, c, ht)
          +ef = Equal.trans(Bool, Hp.Fl(Cr.Cir.Cells.set(m, o, v), c, Mc.F.static()),
            Hp.Fl(Cr.Cir.Cells.set(m, o, v), o, Mc.F.static()), False{},
            Equal.cong(U32, Bool, z => Hp.Fl(Cr.Cir.Cells.set(m, o, v), z, Mc.F.static()), c, o, Equal.sym(U32, o, c, ec)), hn)
          %Equal.sym(Bool, Hp.Fl(Cr.Cir.Cells.set(m, o, v), c, Mc.F.static()), False{}, ef) :
            N.Le(Bool.pick(Nat, _, 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n))
          N.le_zero(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n))),
        hf => (
          +ec = Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0),
            Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c), Cr.Cir.Cells.get(m, c), wk.cells_get_set_ne(m, o, v, c, hf))
          N.le_rw_l(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n),
            Bool.pick(Nat, Hp.Fl(Cr.Cir.Cells.set(m, o, v), c, Mc.F.static()), 1n, 0n),
            Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n),
            Equal.cong(Bool, Nat, z => Bool.pick(Nat, z, 1n, 0n), Hp.Fl(m, c, Mc.F.static()),
              Hp.Fl(Cr.Cir.Cells.set(m, o, v), c, Mc.F.static()), Equal.sym(Bool, Hp.Fl(Cr.Cir.Cells.set(m, o, v), c, Mc.F.static()),
                Hp.Fl(m, c, Mc.F.static()), ec)),
            N.le_refl(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)))))
      wk.nat_le_add(Bool.pick(Nat, Hp.Fl(Cr.Cir.Cells.set(m, o, v), c, Mc.F.static()), 1n, 0n),
        Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n),
        R.Stat.go(p, Cr.Cir.Cells.set(m, o, v), U32.inc(c)), R.Stat.go(p, m, U32.inc(c)), h1, ih)

def wk.stat_go_succ_r(n: Nat, +m: Cr.Cir.Cells, +c: U32, +b: U32, +hbound: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(b))) ->
  {R.Stat.go(1n+n, m, c) == Nat.add(R.Stat.go(n, m, c), Bool.pick(Nat, Hp.Fl(m, U32.from_nat(Nat.add(U32.to_nat(c), n)), Mc.F.static()), 1n, 0n)) : Nat}:
  match n:
    case 0n:
      +e1 = Equal.trans(U32, U32.from_nat(Nat.add(U32.to_nat(c), 0n)), U32.from_nat(U32.to_nat(c)), c,
        Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), N.add_zero(U32.to_nat(c))),
        wk.from_nat_of_to_nat(c))
      %Equal.sym(U32, U32.from_nat(Nat.add(U32.to_nat(c), 0n)), c, e1) :
        {Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), 0n) == Bool.pick(Nat, Hp.Fl(m, _, Mc.F.static()), 1n, 0n) : Nat}
      N.add_zero(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n))
    case 1n+p:
      +h1 = N.le_trans(1n+U32.to_nat(c), Nat.add(U32.to_nat(c), 1n+p), U32.to_nat(b),
        N.le_rw_r(1n+U32.to_nat(c), Nat.add(U32.to_nat(c), 1n), Nat.add(U32.to_nat(c), 1n+p),
          Equal.sym(Nat, Nat.add(U32.to_nat(c), 1n), 1n+U32.to_nat(c),
            Equal.trans(Nat, Nat.add(U32.to_nat(c), 1n), 1n+Nat.add(U32.to_nat(c), 0n), 1n+U32.to_nat(c),
              N.add_succ_r(U32.to_nat(c), 0n), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), N.add_zero(U32.to_nat(c))))),
          wk.nat_add_le_r(U32.to_nat(c), 1n, 1n+p, N.le_zero(p))), hbound)
      +einc = wk.u32_inc_nat(c, b, h1)
      +esum = Equal.trans(Nat, Nat.add(U32.to_nat(U32.inc(c)), p), Nat.add(1n+U32.to_nat(c), p), Nat.add(U32.to_nat(c), 1n+p),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc),
        Equal.sym(Nat, Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p), N.add_succ_r(U32.to_nat(c), p)))
      +hb2 = N.le_rw_l(Nat.add(U32.to_nat(c), 1n+p), Nat.add(U32.to_nat(U32.inc(c)), p), U32.to_nat(b),
        Equal.sym(Nat, Nat.add(U32.to_nat(U32.inc(c)), p), Nat.add(U32.to_nat(c), 1n+p), esum), hbound)
      +ih = wk.stat_go_succ_r(p, m, U32.inc(c), b, hb2)
      +hd = Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)
      +tl = Bool.pick(Nat, Hp.Fl(m, U32.from_nat(Nat.add(U32.to_nat(U32.inc(c)), p)), Mc.F.static()), 1n, 0n)
      +e1 = Equal.cong(Nat, Nat, z => Nat.add(hd, z), R.Stat.go(1n+p, m, U32.inc(c)), Nat.add(R.Stat.go(p, m, U32.inc(c)), tl), ih)
      +e2 = Equal.sym(Nat, Nat.add(Nat.add(hd, R.Stat.go(p, m, U32.inc(c))), tl), Nat.add(hd, Nat.add(R.Stat.go(p, m, U32.inc(c)), tl)),
        wk.nat_add_assoc(hd, R.Stat.go(p, m, U32.inc(c)), tl))
      +e3 = Equal.cong(Nat, Nat, z => Nat.add(Nat.add(hd, R.Stat.go(p, m, U32.inc(c))), Bool.pick(Nat, Hp.Fl(m, U32.from_nat(z), Mc.F.static()), 1n, 0n)),
        Nat.add(U32.to_nat(U32.inc(c)), p), Nat.add(U32.to_nat(c), 1n+p), esum)
      Equal.trans(Nat, R.Stat.go(2n+p, m, c), Nat.add(hd, Nat.add(R.Stat.go(p, m, U32.inc(c)), tl)),
        Nat.add(R.Stat.go(1n+p, m, c), Bool.pick(Nat, Hp.Fl(m, U32.from_nat(Nat.add(U32.to_nat(c), 1n+p)), Mc.F.static()), 1n, 0n)),
        e1, Equal.trans(Nat, Nat.add(hd, Nat.add(R.Stat.go(p, m, U32.inc(c)), tl)),
          Nat.add(R.Stat.go(1n+p, m, c), tl),
          Nat.add(R.Stat.go(1n+p, m, c), Bool.pick(Nat, Hp.Fl(m, U32.from_nat(Nat.add(U32.to_nat(c), 1n+p)), Mc.F.static()), 1n, 0n)), e2, e3))

def wk.stat_set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {R.Stat(Lg.St.set(st, r, v)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def wk.stat_store_non0(st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32,
  +hk: {Nat.is_le(k, 4n) == True{} : Bool}, +hn0: {Nat.is_eq(k, 0n) == False{} : Bool}) ->
  {R.Stat(Lg.St.store(st, k, c, v)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, +cells, +next, +first, _, _, _, _, _, _}:
      wk.stat_go_eq(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells,
        Cr.Cir.Cells.set(cells, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, c), v)), first,
        o => Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0),
          Hp.Fd(0n, Cr.Cir.Cells.set(cells, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, c), v)), o),
          Hp.Fd(0n, cells, o), wk.fd_store_other_field(cells, k, c, v, 0n, o, hk, {==}, hn0)))

def wk.stat_make_of(z: Bool, st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell,
  +hfn: {U32.is_le(Lg.St.first(st), Lg.St.next(st)) == True{} : Bool},
  +hcap: {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool},
  +hns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0) == False{} : Bool}) ->
  N.Le(R.Stat(R.Alloc.put(R.Alloc.st.of(z, st, r), Bool.pick(U32, z, Lg.St.next(st), Lg.St.reg(st, Mc.R.free())), v)), R.Stat(st)):
  match z:
    case True{}:
      match st:
        case Cr.Cir.State{regs, +cells, +next, +first, image, pages, limit, input, out, outn}:
          +m1 = Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, next, Cr.Cir.Cell.zero()), next, v)
          +hfn_le = wk.u32_le_nat(first, next, hfn)
          +hlt = N.le_trans(1n+U32.to_nat(next), 1n+U32.to_nat(214748364), U32.to_nat(214748365),
            wk.u32_le_nat(next, 214748364, hcap), wk.u32_lt_nat(214748364, 214748365, {==}))
          +einc = wk.u32_inc_nat(next, 214748365, hlt)
          +emc = Equal.trans(Nat, Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)),
            Nat.sub(1n+U32.to_nat(next), U32.to_nat(first)), 1n+Nat.sub(U32.to_nat(next), U32.to_nat(first)),
            Equal.cong(Nat, Nat, w => Nat.sub(w, U32.to_nat(first)), U32.to_nat(U32.inc(next)), 1n+U32.to_nat(next), einc),
            wk.nat_sub_succ_l(U32.to_nat(first), U32.to_nat(next), hfn_le))
          +esub = wk.nat_sub_add(U32.to_nat(first), U32.to_nat(next), hfn_le)
          +hsr = wk.stat_go_succ_r(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m1, first, next,
            N.le_rw_l(U32.to_nat(next), Nat.add(U32.to_nat(first), Nat.sub(U32.to_nat(next), U32.to_nat(first))), U32.to_nat(next),
              Equal.sym(Nat, Nat.add(U32.to_nat(first), Nat.sub(U32.to_nat(next), U32.to_nat(first))), U32.to_nat(next), esub),
              N.le_refl(U32.to_nat(next))))
          +efn = Equal.trans(U32, U32.from_nat(Nat.add(U32.to_nat(first), Nat.sub(U32.to_nat(next), U32.to_nat(first)))),
            U32.from_nat(U32.to_nat(next)), next,
            Equal.cong(Nat, U32, w => U32.from_nat(w), Nat.add(U32.to_nat(first), Nat.sub(U32.to_nat(next), U32.to_nat(first))),
              U32.to_nat(next), esub), wk.from_nat_of_to_nat(next))
          +efl = Equal.trans(Bool, Hp.Fl(m1, next, Mc.F.static()), U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0), False{},
            Equal.cong(Cr.Cir.Cell, Bool, w => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, w), Mc.F.static()), 0),
              Cr.Cir.Cells.get(m1, next), v, wk.cells_get_set_same(Cr.Cir.Cells.set(cells, next, Cr.Cir.Cell.zero()), next, v)), hns)
          +efl2 = Equal.trans(Bool, Hp.Fl(m1, U32.from_nat(Nat.add(U32.to_nat(first), Nat.sub(U32.to_nat(next), U32.to_nat(first)))), Mc.F.static()),
            Hp.Fl(m1, next, Mc.F.static()), False{},
            Equal.cong(U32, Bool, w => Hp.Fl(m1, w, Mc.F.static()),
              U32.from_nat(Nat.add(U32.to_nat(first), Nat.sub(U32.to_nat(next), U32.to_nat(first)))), next, efn), efl)
          +eq_go = Equal.trans(Nat, R.Stat.go(Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)), m1, first),
            R.Stat.go(1n+Nat.sub(U32.to_nat(next), U32.to_nat(first)), m1, first),
            R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m1, first),
            Equal.cong(Nat, Nat, w => R.Stat.go(w, m1, first), Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)),
              1n+Nat.sub(U32.to_nat(next), U32.to_nat(first)), emc),
            Equal.trans(Nat, R.Stat.go(1n+Nat.sub(U32.to_nat(next), U32.to_nat(first)), m1, first),
              Nat.add(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m1, first),
                Bool.pick(Nat, Hp.Fl(m1, U32.from_nat(Nat.add(U32.to_nat(first), Nat.sub(U32.to_nat(next), U32.to_nat(first)))), Mc.F.static()), 1n, 0n)),
              R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m1, first), hsr,
              Equal.trans(Nat, Nat.add(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m1, first),
                  Bool.pick(Nat, Hp.Fl(m1, U32.from_nat(Nat.add(U32.to_nat(first), Nat.sub(U32.to_nat(next), U32.to_nat(first)))), Mc.F.static()), 1n, 0n)),
                Nat.add(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m1, first), 0n),
                R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m1, first),
                Equal.cong(Bool, Nat, w => Nat.add(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m1, first), Bool.pick(Nat, w, 1n, 0n)),
                  Hp.Fl(m1, U32.from_nat(Nat.add(U32.to_nat(first), Nat.sub(U32.to_nat(next), U32.to_nat(first)))), Mc.F.static()), False{}, efl2),
                N.add_zero(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m1, first)))))
          +le1 = wk.stat_go_set_nonstatic(Nat.sub(U32.to_nat(next), U32.to_nat(first)), Cr.Cir.Cells.set(cells, next, Cr.Cir.Cell.zero()), next, v, first, efl)
          +ez = Equal.cong(Cr.Cir.Cell, Bool, w => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, w), Mc.F.static()), 0),
            Cr.Cir.Cells.get(Cr.Cir.Cells.set(cells, next, Cr.Cir.Cell.zero()), next), Cr.Cir.Cell.zero(),
            wk.cells_get_set_same(cells, next, Cr.Cir.Cell.zero()))
          +le2 = wk.stat_go_set_nonstatic(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, next, Cr.Cir.Cell.zero(), first, ez)
          N.le_rw_l(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m1, first),
            R.Stat.go(Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)), m1, first),
            R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, first),
            Equal.sym(Nat, R.Stat.go(Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)), m1, first),
              R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m1, first), eq_go),
            N.le_trans(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m1, first),
              R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), Cr.Cir.Cells.set(cells, next, Cr.Cir.Cell.zero()), first),
              R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, first), le1, le2))
    case False{}:
      match st:
        case Cr.Cir.State{regs, +cells, +next, +first, image, pages, limit, input, out, outn}:
          +f = Lg.St.reg(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, Mc.R.free())
          +m0 = Cr.Cir.Cells.set(cells, f, Cr.Cir.Cell.zero())
          +m1 = Cr.Cir.Cells.set(m0, f, v)
          +efl = Equal.trans(Bool, Hp.Fl(m1, f, Mc.F.static()), U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0), False{},
            Equal.cong(Cr.Cir.Cell, Bool, w => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, w), Mc.F.static()), 0),
              Cr.Cir.Cells.get(m1, f), v, wk.cells_get_set_same(m0, f, v)), hns)
          +ez = Equal.cong(Cr.Cir.Cell, Bool, w => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, w), Mc.F.static()), 0),
            Cr.Cir.Cells.get(m0, f), Cr.Cir.Cell.zero(), wk.cells_get_set_same(cells, f, Cr.Cir.Cell.zero()))
          N.le_trans(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m1, first),
            R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m0, first),
            R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, first),
            wk.stat_go_set_nonstatic(Nat.sub(U32.to_nat(next), U32.to_nat(first)), m0, f, v, first, efl),
            wk.stat_go_set_nonstatic(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, f, Cr.Cir.Cell.zero(), first, ez))

def wk.stat_make_nonstatic(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell,
  +hfn: {U32.is_le(Lg.St.first(st), Lg.St.next(st)) == True{} : Bool},
  +hcap: {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool},
  +hns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0) == False{} : Bool}) ->
  {Nat.is_le(R.Stat(R.Make.st(st, r, v)), R.Stat(st)) == True{} : Bool}:
  wk.fromT(Nat.is_le(R.Stat(R.Make.st(st, r, v)), R.Stat(st)),
    wk.stat_make_of(U32.is_zero(Lg.St.reg(st, Mc.R.free())), st, r, v, hfn, hcap, hns))

def wk.quan_eq_refl(q: Bk.Quan) -> {C.Quan.is_eq(q, q) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def wk.ag_eq_refl(a: A.Ag) -> {R.Ag.is_eq(a, a) == True{} : Bool}:
  match a:
    case A.Ag{q, k, t}:
      K.bool.and_i(C.Quan.is_eq(q, q) && Hp.V.beq(k, k), C.Term.is_eq(t, t),
        K.bool.and_i(C.Quan.is_eq(q, q), Hp.V.beq(k, k), wk.quan_eq_refl(q), wk.beq_refl(k)),
        C.term.is_eq_refl(t))

def wk.ags_eq_refl(as: List<&2, A.Ag>) -> {R.Ags.is_eq(as, as) == True{} : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{a, rest}:
      K.bool.and_i(R.Ag.is_eq(a, a), R.Ags.is_eq(rest, rest), wk.ag_eq_refl(a), wk.ags_eq_refl(rest))

# =============================================================================
# Section 2: Heap, View, Image, Chain, Eval, and Header helpers
# =============================================================================

# Unpacking H and Fix
# -------------------

def wk.h_cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool}:
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h)

def wk.h_chs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Chs(chs, x, st) == True{} : Bool}:
  +h1 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h)
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), h1)

def wk.h_frs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Frs(fs, x, st) == True{} : Bool}:
  +h1 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h)
  +h2 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), h1)
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st), Hp.Frs(fs, x, st), h2)

def wk.h_rts(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Rts(rs, x, st) == True{} : Bool}:
  +h1 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h)
  +h2 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), h1)
  +h3 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st), Hp.Frs(fs, x, st), h2)
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), h3)

def wk.h_clo(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Clo(x, st, L) == True{} : Bool}:
  +h1 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h)
  +h2 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), h1)
  +h3 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st), Hp.Frs(fs, x, st), h2)
  +h4 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), h3)
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), h4)

def wk.h_cnt(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool}:
  +h1 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h)
  +h2 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), h1)
  +h3 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st), Hp.Frs(fs, x, st), h2)
  +h4 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), h3)
  +h5 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), h4)
  K.bool.and_r(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), h5)

def wk.h_room(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Room(x, st, L) == True{} : Bool}:
  +h1 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h)
  +h2 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), h1)
  +h3 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st), Hp.Frs(fs, x, st), h2)
  +h4 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), h3)
  +h5 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), h4)
  K.bool.and_l(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), h5)

def wk.h_part(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Part(x, st, L) == True{} : Bool}:
  K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), wk.h_room(x, st, L, rs, fs, chs, h))

def wk.h_fix(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Fix(x, st) == True{} : Bool}:
  K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), wk.h_room(x, st, L, rs, fs, chs, h))

def wk.h_mk(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hr: {Hp.Room(x, st, L) == True{} : Bool}, +hc: {Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool},
  +hcl: {Hp.Clo(x, st, L) == True{} : Bool}, +hrt: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hf: {Hp.Frs(fs, x, st) == True{} : Bool}, +hch: {Hp.Chs(chs, x, st) == True{} : Bool},
  +hcv: {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}:
  +p1 = K.bool.and_i(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), hr, hc)
  +p2 = K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), p1, hcl)
  +p3 = K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), p2, hrt)
  +p4 = K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st), Hp.Frs(fs, x, st), p3, hf)
  +p5 = K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), p4, hch)
  K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), p5, hcv)

def wk.fix_p1(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), h)

def wk.fix_p2(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool}:
  +h1 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), wk.fix_p1(x, st, h))
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), h1)

def wk.fix_nregs(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) -> {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}:
  K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
      U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364),
      Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), wk.fix_p2(x, st, h)))

def wk.fix_p3(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), wk.fix_p2(x, st, h))

def wk.fix_nx_cap(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) -> {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 214748364), wk.fix_p3(x, st, h))

def wk.fix_p4(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}:
  +h1 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 214748364), wk.fix_p3(x, st, h))
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), h1)

def wk.fix_fi_le_nx(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) -> {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool}:
  +h1 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 214748364), wk.fix_p3(x, st, h))
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), h1)

def wk.fix_im_lt_fi(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) -> {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), wk.fix_p4(x, st, h))

def wk.fix_fi_eq(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) -> {Hp.Cx.fi(x) == Lg.St.first(st) : U32}:
  +h1 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), wk.fix_p4(x, st, h))
  wk.u32_eq_ok(Hp.Cx.fi(x), Lg.St.first(st),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), h1))

def wk.fix_im_eq(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) -> {Hp.Cx.im(x) == Lg.St.image(st) : U32}:
  +h1 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), wk.fix_p4(x, st, h))
  +h2 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), h1)
  wk.u32_eq_ok(Hp.Cx.im(x), Lg.St.image(st), K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), h2))

def wk.fix_imgok(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}) -> {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool}:
  +h1 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), wk.fix_p4(x, st, h))
  +h2 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), h1)
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), h2)

def wk.imgok_im_ge(+x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK(x, m) == True{} : Bool}) -> {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool}:
  +h1 = K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) &&
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book()), h)
  +h2 = K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), h1)
  K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)), Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m), h2)

def wk.fix_is_cell_img(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +hi: {Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  +h1 = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), hi)
  +hnz = K.bool.and_l(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), h1)
  +hle = K.bool.and_r(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), h1)
  +eim = wk.fix_im_eq(x, st, hf)
  +hle2 = Equal.trans(Bool, U32.is_le(c, Lg.St.image(st)), U32.is_le(c, Hp.Cx.im(x)), True{},
    Equal.cong(U32, Bool, z => U32.is_le(c, z), Lg.St.image(st), Hp.Cx.im(x), Equal.sym(U32, Hp.Cx.im(x), Lg.St.image(st), eim)), hle)
  K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
    U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)),
    K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Lg.St.image(st)), hnz, hle2))

def wk.fix_is_cell_own(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +ho: {Hp.V.own(x, st, c) == True{} : Bool}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  +hfi = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), ho)
  +hnx = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), ho)
  +efi = wk.fix_fi_eq(x, st, hf)
  +hfi2 = Equal.trans(Bool, U32.is_le(Lg.St.first(st), c), U32.is_le(Hp.Cx.fi(x), c), True{},
    Equal.cong(U32, Bool, z => U32.is_le(z, c), Lg.St.first(st), Hp.Cx.fi(x), Equal.sym(U32, Hp.Cx.fi(x), Lg.St.first(st), efi)), hfi)
  K.bool.or_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
    U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)),
    K.bool.and_i(U32.is_le(Lg.St.first(st), c), U32.is_lt(c, Lg.St.next(st)), hfi2, hnx))

def wk.own_not_img(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +ho: {Hp.V.own(x, st, c) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(st), c) == False{} : Bool}:
  K.bool.case(Hp.V.img(x, Lg.St.cells(st), c), {Hp.V.img(x, Lg.St.cells(st), c) == False{} : Bool},
    ht => (
      +h1 = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), ht)
      +hcim = wk.u32_le_nat(c, Hp.Cx.im(x), K.bool.and_r(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), h1))
      +himfi = wk.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), wk.fix_im_lt_fi(x, st, hf))
      +hfic = wk.u32_le_nat(Hp.Cx.fi(x), c, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), ho))
      Empty.absurd({Hp.V.img(x, Lg.St.cells(st), c) == False{} : Bool},
        N.not_succ_le(U32.to_nat(Hp.Cx.im(x)),
          N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Hp.Cx.im(x)), himfi,
            N.le_trans(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(c), U32.to_nat(Hp.Cx.im(x)), hfic, hcim))))),
    h => h)

def wk.own_in_L(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +ho: {Hp.V.own(x, st, c) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool}) -> {K.Mem(L, c) == True{} : Bool}:
  wk.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {K.Mem(L, c) == True{} : Bool}, hin,
    h => h, hi => K.bool.tf2({K.Mem(L, c) == True{} : Bool}, Hp.V.img(x, Lg.St.cells(st), c), hi, wk.own_not_img(x, st, c, hf, ho)))

def wk.part_of_some(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {Hp.Part.of(r, x, st, L) == True{} : Bool}) ->
  &F:List<&2, U32> -> {r == Some{F} : Maybe<&2, List<&2, U32>>} &
    {Hp.V.nodup(List.append(&2, U32, L, F)) == True{} : Bool} &
    {Hp.V.all.own(List.append(&2, U32, L, F), x, st) == True{} : Bool} &
    {List.length(&2, U32, List.append(&2, U32, L, F)) == Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))) : Nat}:
  match r:
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      +h1 = K.bool.and_l(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)
      +heq = K.nat.is_eq_ok(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        K.bool.and_r(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
          Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp))
      +hnd = K.bool.and_l(Hp.V.nodup(all), Hp.V.all.own(all, x, st), h1)
      +hao = K.bool.and_r(Hp.V.nodup(all), Hp.V.all.own(all, x, st), h1)
      (F, ({==}, (hnd, (hao, heq))))
    case None{}:
      K.bool.ff(&F:List<&2, U32> -> {None{} == Some{F} : Maybe<&2, List<&2, U32>>} &
        {Hp.V.nodup(List.append(&2, U32, L, F)) == True{} : Bool} &
        {Hp.V.all.own(List.append(&2, U32, L, F), x, st) == True{} : Bool} &
        {List.length(&2, U32, List.append(&2, U32, L, F)) == Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))) : Nat}, hp)

def wk.all_own_mem(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +ha: {Hp.V.all.own(cs, x, st) == True{} : Bool}, +hm: {K.Mem(cs, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.V.own(x, st, c) == True{} : Bool}, hm)
    case Con{+y, rest}:
      +hy = K.bool.and_l(Hp.V.own(x, st, y), Hp.V.all.own(rest, x, st), ha)
      +hr = K.bool.and_r(Hp.V.own(x, st, y), Hp.V.all.own(rest, x, st), ha)
      wk.or_elim(U32.is_eq(y, c), K.Mem(rest, c), {Hp.V.own(x, st, c) == True{} : Bool}, hm,
        heq => (
          +ey = wk.u32_eq_ok(y, c, heq)
          %ey : {Hp.V.own(x, st, _) == True{} : Bool}
          hy),
        hmr => wk.all_own_mem(rest, x, st, c, hr, hmr))

def wk.in_is_cell_of(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +hm: {K.Mem(L, c) == True{} : Bool},
  p: &F:List<&2, U32> -> {Hp.V.free(st) == Some{F} : Maybe<&2, List<&2, U32>>} &
    {Hp.V.nodup(List.append(&2, U32, L, F)) == True{} : Bool} &
    {Hp.V.all.own(List.append(&2, U32, L, F), x, st) == True{} : Bool} &
    {List.length(&2, U32, List.append(&2, U32, L, F)) == Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))) : Nat}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  match p:
    case (+F, (_, (_, (+hao, _)))):
      wk.fix_is_cell_own(x, st, c, hf, wk.all_own_mem(List.append(&2, U32, L, F), x, st, c, hao, wk.mem_append_l(L, F, c, hm)))

def wk.in_is_cell(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hr: {Hp.Room(x, st, L) == True{} : Bool}, +hin: {Hp.V.in(x, st, L, c) == True{} : Bool}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  +hp = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hr)
  +hf = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hr)
  wk.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {Lg.St.is_cell(st, c) == True{} : Bool}, hin,
    hm => wk.in_is_cell_of(x, st, L, c, hf, hm, wk.part_of_some(Hp.V.free(st), x, st, L, hp)),
    hi => wk.fix_is_cell_img(x, st, c, hf, hi))

def wk.part_len_L_of(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  p: &F:List<&2, U32> -> {Hp.V.free(st) == Some{F} : Maybe<&2, List<&2, U32>>} &
    {Hp.V.nodup(List.append(&2, U32, L, F)) == True{} : Bool} &
    {Hp.V.all.own(List.append(&2, U32, L, F), x, st) == True{} : Bool} &
    {List.length(&2, U32, List.append(&2, U32, L, F)) == Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))) : Nat}) ->
  N.Le(List.length(&2, U32, L), U32.to_nat(Lg.St.next(st))):
  match p:
    case (+F, (_, (_, (_, +heq)))):
      +h1 = N.le_add_r(List.length(&2, U32, L), List.length(&2, U32, F))
      +h2 = N.le_rw_r(List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)),
        List.length(&2, U32, List.append(&2, U32, L, F)),
        Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, L, F)), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)),
          wk.len_append(U32, L, F)), h1)
      +h3 = N.le_rw_r(List.length(&2, U32, L), List.length(&2, U32, List.append(&2, U32, L, F)),
        Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), heq, h2)
      N.le_trans(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        U32.to_nat(Lg.St.next(st)), h3, wk.nat_sub_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))))

def wk.part_len_L(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hp: {Hp.Part(x, st, L) == True{} : Bool}) ->
  N.Le(List.length(&2, U32, L), U32.to_nat(Lg.St.next(st))):
  wk.part_len_L_of(x, st, L, wk.part_of_some(Hp.V.free(st), x, st, L, hp))

def wk.put_next(st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell) -> {Lg.St.next(R.Alloc.put(st, c, v)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def wk.alloc_st_f_next(st: Cr.Cir.State, +r: Nat) -> {Lg.St.next(R.Alloc.st.of(False{}, st, r)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def wk.free_zero_eq(n: Nat, +m: Cr.Cir.Cells, +c: U32, +hz: {U32.is_zero(c) == True{} : Bool}) ->
  {Hp.Free.list(n, m, c) == Some{[]} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Bool.pick(Maybe<&2, List<&2, U32>>, z, Some{[]}, None{}),
        U32.is_zero(c), True{}, hz)
    case 1n+k:
      Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(z, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c,
        Hp.Free.list(k, m, Hp.Fd(1n, m, c))), U32.is_zero(c), True{}, hz)

def wk.hw_make_t(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +ht: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) == True{} : Bool},
  p: &F:List<&2, U32> -> {Hp.V.free(st) == Some{F} : Maybe<&2, List<&2, U32>>} &
    {Hp.V.nodup(List.append(&2, U32, L, F)) == True{} : Bool} &
    {Hp.V.all.own(List.append(&2, U32, L, F), x, st) == True{} : Bool} &
    {List.length(&2, U32, List.append(&2, U32, L, F)) == Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))) : Nat}) ->
  {R.Hw(st, R.Make.st(st, r, v), Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool}:
  match p:
    case (+F, (+efr, (_, (_, +heq)))):
      +hfi_nx = wk.u32_le_nat(Hp.Cx.fi(x), Lg.St.next(st), wk.fix_fi_le_nx(x, st, hf))
      +hcap = wk.fix_nx_cap(x, st, hf)
      +hlt = N.le_trans(1n+U32.to_nat(Lg.St.next(st)), 1n+U32.to_nat(214748364), U32.to_nat(214748365),
        wk.u32_le_nat(Lg.St.next(st), 214748364, hcap), wk.u32_lt_nat(214748364, 214748365, {==}))
      +einc = wk.u32_inc_nat(Lg.St.next(st), 214748365, hlt)
      +ef0 = wk.free_zero_eq(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, Mc.R.free()), ht)
      +eF = wk.some_eq(List<&2, U32>, F, [], Equal.trans(Maybe<&2, List<&2, U32>>, Some{F}, Hp.V.free(st), Some{[]},
        Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(st), Some{F}, efr), ef0))
      +eL = Equal.trans(Nat, List.length(&2, U32, L), List.length(&2, U32, List.append(&2, U32, L, [])),
        Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), L, List.append(&2, U32, L, []),
          Equal.sym(List<&2, U32>, List.append(&2, U32, L, []), L, wk.append_nil(U32, L))),
        Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, L, [])), List.length(&2, U32, List.append(&2, U32, L, F)),
          Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
          Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, List.append(&2, U32, L, z)), [], F,
            Equal.sym(List<&2, U32>, F, [], eF)), heq))
      +efL = Equal.trans(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
        Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))),
        U32.to_nat(Lg.St.next(st)),
        Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(Hp.Cx.fi(x)), z), List.length(&2, U32, L),
          Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), eL),
        wk.nat_sub_add(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)), hfi_nx))
      +enx = Equal.trans(U32, Lg.St.next(R.Make.st(st, r, v)), Lg.St.next(R.Alloc.st.of(True{}, st, r)), U32.inc(Lg.St.next(st)),
        Equal.trans(U32, Lg.St.next(R.Alloc.put(R.Alloc.st(st, r), R.Alloc.cell(st), v)), Lg.St.next(R.Alloc.st(st, r)),
          Lg.St.next(R.Alloc.st.of(True{}, st, r)),
          wk.put_next(R.Alloc.st(st, r), R.Alloc.cell(st), v),
          Equal.cong(Bool, U32, z => Lg.St.next(R.Alloc.st.of(z, st, r)), U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, ht)),
        Lg.next.alloc(st, r, R.Alloc.pages(st)))
      +esum = Equal.trans(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
        1n+Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)), 1n+U32.to_nat(Lg.St.next(st)),
        N.add_succ_r(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)), U32.to_nat(Lg.St.next(st)), efL))
      +enx_nat = Equal.trans(Nat, U32.to_nat(Lg.St.next(R.Make.st(st, r, v))), U32.to_nat(U32.inc(Lg.St.next(st))),
        Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
        Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(R.Make.st(st, r, v)), U32.inc(Lg.St.next(st)), enx),
        Equal.trans(Nat, U32.to_nat(U32.inc(Lg.St.next(st))), 1n+U32.to_nat(Lg.St.next(st)),
          Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)), einc,
          Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)), 1n+U32.to_nat(Lg.St.next(st)), esum)))
      wk.fromT(R.Hw(st, R.Make.st(st, r, v), Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
        N.le_rw_l(Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)), U32.to_nat(Lg.St.next(R.Make.st(st, r, v))),
          Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L))),
          Equal.sym(Nat, U32.to_nat(Lg.St.next(R.Make.st(st, r, v))), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)), enx_nat),
          wk.nat_max_r(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))))

def wk.hw_make(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hrm: {Hp.Room(x, st, L) == True{} : Bool}) ->
  {R.Hw(st, R.Make.st(st, r, v), Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool}:
  +hp = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  +hf = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hrm)
  K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
    {R.Hw(st, R.Make.st(st, r, v), Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool},
    ht => wk.hw_make_t(x, st, L, r, v, hf, ht, wk.part_of_some(Hp.V.free(st), x, st, L, hp)),
    hfl => (
      +enx = Equal.trans(U32, Lg.St.next(R.Make.st(st, r, v)), Lg.St.next(R.Alloc.st.of(False{}, st, r)), Lg.St.next(st),
        Equal.trans(U32, Lg.St.next(R.Alloc.put(R.Alloc.st(st, r), R.Alloc.cell(st), v)), Lg.St.next(R.Alloc.st(st, r)),
          Lg.St.next(R.Alloc.st.of(False{}, st, r)),
          wk.put_next(R.Alloc.st(st, r), R.Alloc.cell(st), v),
          Equal.cong(Bool, U32, z => Lg.St.next(R.Alloc.st.of(z, st, r)), U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hfl)),
        wk.alloc_st_f_next(st, r))
      wk.hw_same_next(st, R.Make.st(st, r, v), Hp.Cx.fi(x), 1n+List.length(&2, U32, L), enx)))

# Eval helpers
# ------------

def wk.eval_op(o: Wa.Wasm.Op, a: Cr.Cir.Expr, b: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32, +vb: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{va} : Maybe<&2, U32>}, +hb: {Cr.Cir.eval(b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Cr.Cir.Expr.op{o, a, b}, st) == Some{Wa.Wasm.op(o, va, vb)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st), Some{va}, ha) :
    {Cr.Cir.eval.op(o, _, Cr.Cir.eval(b, st)) == Some{Wa.Wasm.op(o, va, vb)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(b, st), Some{vb}, hb) :
    {Cr.Cir.eval.op(o, Some{va}, _) == Some{Wa.Wasm.op(o, va, vb)} : Maybe<&2, U32>}
  {==}

def wk.eval_eqz(a: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{va} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Cr.Cir.Expr.eqz{a}, st) == Some{Bool.to_u32(U32.is_zero(va))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st), Some{va}, ha) :
    {Cr.Cir.eval.eqz(_) == Some{Bool.to_u32(U32.is_zero(va))} : Maybe<&2, U32>}
  {==}

def wk.eval_field(+k: Nat, a: Cr.Cir.Expr, st: Cr.Cir.State, +c: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{c} : Maybe<&2, U32>}, +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.f(k, a), st) == Some{Hp.Fd(k, Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}), Some{c}, ha) :
        {Cr.Cir.eval.field(k, _, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) ==
          Some{Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(cells, c))} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(c, image, first, next), True{}, hc) :
        {Bool.pick(Maybe<&2, U32>, _, Some{Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(cells, c))}, None{}) ==
          Some{Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(cells, c))} : Maybe<&2, U32>}
      {==}

def wk.eval_tag(a: Cr.Cir.Expr, +st: Cr.Cir.State, +c: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{c} : Maybe<&2, U32>}, +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.tag(a), st) == Some{Hp.Tg(Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  wk.eval_op(Wa.Wasm.Op.and{}, Mc.M.f(0n, a), Mc.M.c(63), st, Hp.Fd(0n, Lg.St.cells(st), c), 63,
    wk.eval_field(0n, a, st, c, ha, hc), {==})

def wk.eval_q(a: Cr.Cir.Expr, +st: Cr.Cir.State, +c: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{c} : Maybe<&2, U32>}, +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.q(a), st) == Some{Hp.Qn(Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  wk.eval_op(Wa.Wasm.Op.and{}, Mc.M.shr(Mc.M.f(0n, a), Mc.M.c(6)), Mc.M.c(3), st,
    U32.shrn(Hp.Fd(0n, Lg.St.cells(st), c), 6n), 3,
    wk.eval_op(Wa.Wasm.Op.shr_u{}, Mc.M.f(0n, a), Mc.M.c(6), st, Hp.Fd(0n, Lg.St.cells(st), c), 6,
      wk.eval_field(0n, a, st, c, ha, hc), {==}), {==})

def wk.eval_flag(a: Cr.Cir.Expr, +fl: U32, +st: Cr.Cir.State, +c: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{c} : Maybe<&2, U32>}, +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.flag(a, fl), st) == Some{Bool.to_u32(Hp.Fl(Lg.St.cells(st), c, fl))} : Maybe<&2, U32>}:
  wk.eval_op(Wa.Wasm.Op.ne{}, Mc.M.and(Mc.M.f(0n, a), Mc.M.c(fl)), Mc.M.c(0), st,
    U32.and(Hp.Fd(0n, Lg.St.cells(st), c), fl), 0,
    wk.eval_op(Wa.Wasm.Op.and{}, Mc.M.f(0n, a), Mc.M.c(fl), st, Hp.Fd(0n, Lg.St.cells(st), c), fl,
      wk.eval_field(0n, a, st, c, ha, hc), {==}), {==})

def wk.word_and_ones(+n: Nat, a: Word(n)) -> {Word.and(n, a, N.ones(n, 0n)) == a : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, at, N.ones(p, 0n)), at, wk.word_and_ones(p, at))
        case WCon{True{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.and(p, at, N.ones(p, 0n)), at, wk.word_and_ones(p, at))

def wk.u32_and_allones(a: U32) -> {U32.and(a, 4294967295) == a : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, N.ones(32n, 0n)), w, wk.word_and_ones(32n, w))

def wk.pick_val(b: Bool, +va: U32, +vb: U32) ->
  {U32.or(U32.and(va, U32.sub(0, Bool.to_u32(b))), U32.and(vb, U32.sub(Bool.to_u32(b), 1))) == Bool.pick(U32, b, va, vb) : U32}:
  match b:
    case True{}:
      +e1 = Equal.cong(U32, U32, z => U32.or(z, U32.and(vb, 0)), U32.and(va, 4294967295), va, wk.u32_and_allones(va))
      +e2 = Equal.cong(U32, U32, z => U32.or(va, z), U32.and(vb, 0), 0, Hs.mask.and_zero(vb))
      Equal.trans(U32, U32.or(U32.and(va, 4294967295), U32.and(vb, 0)), U32.or(va, U32.and(vb, 0)), va, e1,
        Equal.trans(U32, U32.or(va, U32.and(vb, 0)), U32.or(va, 0), va, e2, Hs.mask.or_zero(va)))
    case False{}:
      +e1 = Equal.cong(U32, U32, z => U32.or(z, U32.and(vb, 4294967295)), U32.and(va, 0), 0, Hs.mask.and_zero(va))
      +e2 = Equal.cong(U32, U32, z => U32.or(0, z), U32.and(vb, 4294967295), vb, wk.u32_and_allones(vb))
      Equal.trans(U32, U32.or(U32.and(va, 0), U32.and(vb, 4294967295)), U32.or(0, U32.and(vb, 4294967295)), vb, e1,
        Equal.trans(U32, U32.or(0, U32.and(vb, 4294967295)), U32.or(0, vb), vb, e2, Hs.mask.zero_or(vb)))

def wk.eval_pick(+c: Cr.Cir.Expr, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +cond: Bool, +va: U32, +vb: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{Bool.to_u32(cond)} : Maybe<&2, U32>},
  +ha: {Cr.Cir.eval(a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval(b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.pick(c, a, b), st) == Some{Bool.pick(U32, cond, va, vb)} : Maybe<&2, U32>}:
  +e1 = wk.eval_op(Wa.Wasm.Op.or{}, Mc.M.and(a, Mc.M.sub(Mc.M.c(0), c)), Mc.M.and(b, Mc.M.sub(c, Mc.M.c(1))), st,
    U32.and(va, U32.sub(0, Bool.to_u32(cond))), U32.and(vb, U32.sub(Bool.to_u32(cond), 1)),
    wk.eval_op(Wa.Wasm.Op.and{}, a, Mc.M.sub(Mc.M.c(0), c), st, va, U32.sub(0, Bool.to_u32(cond)), ha,
      wk.eval_op(Wa.Wasm.Op.sub{}, Mc.M.c(0), c, st, 0, Bool.to_u32(cond), {==}, hc)),
    wk.eval_op(Wa.Wasm.Op.and{}, b, Mc.M.sub(c, Mc.M.c(1)), st, vb, U32.sub(Bool.to_u32(cond), 1), hb,
      wk.eval_op(Wa.Wasm.Op.sub{}, c, Mc.M.c(1), st, Bool.to_u32(cond), 1, hc, {==})))
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.pick(c, a, b), st),
    Some{U32.or(U32.and(va, U32.sub(0, Bool.to_u32(cond))), U32.and(vb, U32.sub(Bool.to_u32(cond), 1)))},
    Some{Bool.pick(U32, cond, va, vb)}, e1,
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
      U32.or(U32.and(va, U32.sub(0, Bool.to_u32(cond))), U32.and(vb, U32.sub(Bool.to_u32(cond), 1))),
      Bool.pick(U32, cond, va, vb), wk.pick_val(cond, va, vb)))

# Header bit helpers
# ------------------

def wk.word_and_zero(+n: Nat, w: Word(n)) -> {Word.and(n, w, K.word.zero(n)) == K.word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{_, +wt}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, K.word.zero(p)), K.word.zero(p), wk.word_and_zero(p, wt))

def wk.word_and_bit_step(+p: Nat, +j: Nat, +wt: Word(p),
  r: Or({Word.and(p, wt, N.bit(p, j)) == N.bit(p, j) : Word(p)}, {Word.and(p, wt, N.bit(p, j)) == K.word.zero(p) : Word(p)})) ->
  Or({Word.and(1n+p, WCon{False{}, wt}, N.bit(1n+p, 1n+j)) == N.bit(1n+p, 1n+j) : Word(1n+p)},
     {Word.and(1n+p, WCon{False{}, wt}, N.bit(1n+p, 1n+j)) == K.word.zero(1n+p) : Word(1n+p)}):
  match r:
    case Inl{e}:
      Inl{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, N.bit(p, j)), N.bit(p, j), e)}
    case Inr{e}:
      Inr{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, N.bit(p, j)), K.word.zero(p), e)}

def wk.word_and_bit_step_t(+p: Nat, +j: Nat, +wt: Word(p),
  r: Or({Word.and(p, wt, N.bit(p, j)) == N.bit(p, j) : Word(p)}, {Word.and(p, wt, N.bit(p, j)) == K.word.zero(p) : Word(p)})) ->
  Or({Word.and(1n+p, WCon{True{}, wt}, N.bit(1n+p, 1n+j)) == N.bit(1n+p, 1n+j) : Word(1n+p)},
     {Word.and(1n+p, WCon{True{}, wt}, N.bit(1n+p, 1n+j)) == K.word.zero(1n+p) : Word(1n+p)}):
  match r:
    case Inl{e}:
      Inl{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, N.bit(p, j)), N.bit(p, j), e)}
    case Inr{e}:
      Inr{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, N.bit(p, j)), K.word.zero(p), e)}

def wk.word_and_bit(+n: Nat, +k: Nat, w: Word(n)) ->
  Or({Word.and(n, w, N.bit(n, k)) == N.bit(n, k) : Word(n)}, {Word.and(n, w, N.bit(n, k)) == K.word.zero(n) : Word(n)}):
  match n:
    case 0n:
      match w:
        case WNil{}:
          Inr{{==}}
    case 1n+p:
      match k w:
        case 0n WCon{True{}, +wt}:
          Inl{Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.and(p, wt, K.word.zero(p)), K.word.zero(p), wk.word_and_zero(p, wt))}
        case 0n WCon{False{}, +wt}:
          Inr{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, K.word.zero(p)), K.word.zero(p), wk.word_and_zero(p, wt))}
        case 1n+j WCon{False{}, +wt}:
          wk.word_and_bit_step(p, j, wt, wk.word_and_bit(p, j, wt))
        case 1n+j WCon{True{}, +wt}:
          wk.word_and_bit_step_t(p, j, wt, wk.word_and_bit(p, j, wt))

def wk.u32_and_known_of(+w: Word(32n),
  r: Or({Word.and(32n, w, N.bit(32n, 11n)) == N.bit(32n, 11n) : Word(32n)},
        {Word.and(32n, w, N.bit(32n, 11n)) == K.word.zero(32n) : Word(32n)})) ->
  {U32.and(U32{w}, Mc.F.known()) == Bool.pick(U32, U32.is_ne(U32.and(U32{w}, Mc.F.known()), 0), Mc.F.known(), 0) : U32}:
  match r:
    case Inl{+e}:
      +eu = Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, N.bit(32n, 11n)), N.bit(32n, 11n), e)
      %Equal.sym(U32, U32.and(U32{w}, Mc.F.known()), Mc.F.known(), eu) :
        {_ == Bool.pick(U32, U32.is_ne(_, 0), Mc.F.known(), 0) : U32}
      {==}
    case Inr{+e}:
      +eu = Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, N.bit(32n, 11n)), K.word.zero(32n), e)
      %Equal.sym(U32, U32.and(U32{w}, Mc.F.known()), 0, eu) :
        {_ == Bool.pick(U32, U32.is_ne(_, 0), Mc.F.known(), 0) : U32}
      {==}

def wk.u32_and_known(h: U32) -> {U32.and(h, Mc.F.known()) == Bool.pick(U32, U32.is_ne(U32.and(h, Mc.F.known()), 0), Mc.F.known(), 0) : U32}:
  match h:
    case U32{+w}:
      wk.u32_and_known_of(w, wk.word_and_bit(32n, 11n, w))

def wk.hdr_prj_known_of(k: Bool, r: Bk.Quan) ->
  {U32.and(Bool.pick(U32, k, Mc.F.known(), 0), U32.sub(0, Bool.to_u32(U32.is_ne(Mc.Img.quan(r), 0)))) ==
    Bool.pick(U32, k && El.Quan.live(r), Mc.F.known(), 0) : U32}:
  match k r:
    case True{} Bk.Quan.Q0{}:
      {==}
    case True{} Bk.Quan.Q1{}:
      {==}
    case True{} Bk.Quan.Q2{}:
      {==}
    case False{} Bk.Quan.Q0{}:
      {==}
    case False{} Bk.Quan.Q1{}:
      {==}
    case False{} Bk.Quan.Q2{}:
      {==}

def wk.hdr_prj_known(+h: U32, +k: Bool, +r: Bk.Quan, +hk: {U32.is_ne(U32.and(h, Mc.F.known()), 0) == k : Bool}) ->
  {U32.and(U32.and(h, Mc.F.known()), U32.sub(0, Bool.to_u32(U32.is_ne(Mc.Img.quan(r), 0)))) ==
    Bool.pick(U32, k && El.Quan.live(r), Mc.F.known(), 0) : U32}:
  +ea = Equal.trans(U32, U32.and(h, Mc.F.known()), Bool.pick(U32, U32.is_ne(U32.and(h, Mc.F.known()), 0), Mc.F.known(), 0),
    Bool.pick(U32, k, Mc.F.known(), 0), wk.u32_and_known(h),
    Equal.cong(Bool, U32, z => Bool.pick(U32, z, Mc.F.known(), 0), U32.is_ne(U32.and(h, Mc.F.known()), 0), k, hk))
  %Equal.sym(U32, U32.and(h, Mc.F.known()), Bool.pick(U32, k, Mc.F.known(), 0), ea) :
    {U32.and(_, U32.sub(0, Bool.to_u32(U32.is_ne(Mc.Img.quan(r), 0)))) == Bool.pick(U32, k && El.Quan.live(r), Mc.F.known(), 0) : U32}
  wk.hdr_prj_known_of(k, r)

def wk.hdr_fld(r: Bk.Quan, q: Bk.Quan) ->
  {Bool.pick(U32, U32.is_eq(Mc.Img.quan(r), 1), Mc.Img.quan(q), Mc.Img.quan(r)) == Mc.Img.quan(El.Quan.fld(r, q)) : U32}:
  match r:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def wk.arg_hdr_nonstatic(ag: A.Ag) -> {U32.is_ne(U32.and(R.Arg.header(ag), Mc.F.static()), 0) == False{} : Bool}:
  match ag:
    case A.Ag{q, k, _}:
      match q k:
        case Bk.Quan.Q0{} True{}:
          {==}
        case Bk.Quan.Q0{} False{}:
          {==}
        case Bk.Quan.Q1{} True{}:
          {==}
        case Bk.Quan.Q1{} False{}:
          {==}
        case Bk.Quan.Q2{} True{}:
          {==}
        case Bk.Quan.Q2{} False{}:
          {==}

# View, V.cells, and ImgOK.within helpers
# ---------------------------------------

def wk.v_tm_nz(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {U32.is_zero(c) == False{} : Bool}:
  match g:
    case 0n:
      wk.none_ne_some(Bk.Term, {U32.is_zero(c) == False{} : Bool}, t, e)
    case 1n+f:
      K.bool.case(U32.is_zero(c), {U32.is_zero(c) == False{} : Bool},
        ht => (
          +en = Equal.trans(Maybe<&2, Bk.Term>, None{}, Hp.V.tm(1n+f, x, m, c, d), Some{t},
            Equal.cong(Bool, Maybe<&2, Bk.Term>, z => Hp.V.keep(z,
              Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                q => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), q), q => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), q),
                q => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), q)), x, m, c, d),
              True{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), True{}, ht)), e)
          wk.none_ne_some(Bk.Term, {U32.is_zero(c) == False{} : Bool}, t, en)),
        h => h)

def wk.v_chk_not_build(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  +h1 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) && Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), h)
  +h2 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t), Hp.V.fv.ok(m, c), h1)
  +h3 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t), h2)
  +h4 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), Hp.V.q.ok(Hp.Qn(m, c), t), h3)
  +h5 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
    Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), h4)
  K.bool.not_t(Hp.Fl(m, c, Mc.F.build()), K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())),
    Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)), h5))

def wk.v_chk_st_ok(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.V.st.ok(m, c) == True{} : Bool}:
  K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) && Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), h)

def wk.v_chk_q_ok(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool}:
  +h1 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) && Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), h)
  +h2 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t), Hp.V.fv.ok(m, c), h1)
  +h3 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t), h2)
  K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), Hp.V.q.ok(Hp.Qn(m, c), t), h3)

def wk.v_chk_data(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.Fl(m, c, Mc.F.data()) == El.Term.is_data(t) : Bool}:
  +h1 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) && Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), h)
  +h2 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t), Hp.V.fv.ok(m, c), h1)
  +h3 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t), h2)
  +h4 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), Hp.V.q.ok(Hp.Qn(m, c), t), h3)
  +h5 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
    Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), h4)
  wk.beq_ok(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t),
    K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)), h5))

def wk.v_chk_leaf(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) == True{} : Bool}:
  +h1 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) && Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), h)
  +h2 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t), Hp.V.fv.ok(m, c), h1)
  K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t), h2)

def wk.v_mask_eq(+m: Cr.Cir.Cells, +c: U32, +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}) ->
  {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}:
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 57344), 13n))),
      Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}
  {==}

def wk.v_kid_term(t: Bk.Term, k: Nat) -> Bk.Term:
  Maybe.default(&2, Bk.Term, Hp.V.kid(t, k), Bk.Term.Efq{})

def wk.v_kid_some(t: Bk.Term, k: Nat, +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))) == False{} : Bool}) ->
  {Hp.V.kid(t, k) == Some{wk.v_kid_term(t, k)} : Maybe<&2, Bk.Term>}:
  match t k:
    case Bk.Term.Ann{_, _} 2n:
      {==}
    case Bk.Term.Ann{_, _} 3n:
      {==}
    case Bk.Term.Let{_, _, _} 2n:
      {==}
    case Bk.Term.Let{_, _, _} 3n:
      {==}
    case Bk.Term.Typ{_} 2n:
      {==}
    case Bk.Term.Min{_, _} 2n:
      {==}
    case Bk.Term.Min{_, _} 3n:
      {==}
    case Bk.Term.All{_, _, _} 2n:
      {==}
    case Bk.Term.All{_, _, _} 3n:
      {==}
    case Bk.Term.Lam{_, _} 2n:
      {==}
    case Bk.Term.App{_, _, _} 2n:
      {==}
    case Bk.Term.App{_, _, _} 3n:
      {==}
    case Bk.Term.Sig{_, _, _} 2n:
      {==}
    case Bk.Term.Sig{_, _, _} 3n:
      {==}
    case Bk.Term.Tup{_, _, _} 2n:
      {==}
    case Bk.Term.Tup{_, _, _} 3n:
      {==}
    case Bk.Term.Prj{_} 2n:
      {==}
    case Bk.Term.Mat{_, _, _} 3n:
      {==}
    case Bk.Term.Mat{_, _, _} 4n:
      {==}
    case Bk.Term.Eql{_, _, _} 2n:
      {==}
    case Bk.Term.Eql{_, _, _} 3n:
      {==}
    case Bk.Term.Eql{_, _, _} 4n:
      {==}
    case Bk.Term.Rwt{_, _, _} 2n:
      {==}
    case Bk.Term.Rwt{_, _, _} 3n:
      {==}
    case Bk.Term.Rwt{_, _, _} 4n:
      {==}
    case Bk.Term.Var{_} _:
      K.bool.tf({Hp.V.kid(t, k) == Some{wk.v_kid_term(t, k)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Ref{_} _:
      K.bool.tf({Hp.V.kid(t, k) == Some{wk.v_kid_term(t, k)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Enu{_} _:
      K.bool.tf({Hp.V.kid(t, k) == Some{wk.v_kid_term(t, k)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Lab{_} _:
      K.bool.tf({Hp.V.kid(t, k) == Some{wk.v_kid_term(t, k)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Efq{} _:
      K.bool.tf({Hp.V.kid(t, k) == Some{wk.v_kid_term(t, k)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Rfl{} _:
      K.bool.tf({Hp.V.kid(t, k) == Some{wk.v_kid_term(t, k)} : Maybe<&2, Bk.Term>}, hk)
    case _ 0n:
      K.bool.tf({Hp.V.kid(t, 0n) == Some{wk.v_kid_term(t, 0n)} : Maybe<&2, Bk.Term>}, hk)
    case _ 1n:
      K.bool.tf({Hp.V.kid(t, 1n) == Some{wk.v_kid_term(t, 1n)} : Maybe<&2, Bk.Term>}, hk)
    case _ 5n+_:
      K.bool.tf({Hp.V.kid(t, k) == Some{wk.v_kid_term(t, k)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Ann{_, _} 4n:
      K.bool.tf({Hp.V.kid(t, 4n) == Some{wk.v_kid_term(t, 4n)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Let{_, _, _} 4n:
      K.bool.tf({Hp.V.kid(t, 4n) == Some{wk.v_kid_term(t, 4n)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Typ{_} 3n:
      K.bool.tf({Hp.V.kid(t, 3n) == Some{wk.v_kid_term(t, 3n)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Typ{_} 4n:
      K.bool.tf({Hp.V.kid(t, 4n) == Some{wk.v_kid_term(t, 4n)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Min{_, _} 4n:
      K.bool.tf({Hp.V.kid(t, 4n) == Some{wk.v_kid_term(t, 4n)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.All{_, _, _} 4n:
      K.bool.tf({Hp.V.kid(t, 4n) == Some{wk.v_kid_term(t, 4n)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Lam{_, _} 3n:
      K.bool.tf({Hp.V.kid(t, 3n) == Some{wk.v_kid_term(t, 3n)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Lam{_, _} 4n:
      K.bool.tf({Hp.V.kid(t, 4n) == Some{wk.v_kid_term(t, 4n)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.App{_, _, _} 4n:
      K.bool.tf({Hp.V.kid(t, 4n) == Some{wk.v_kid_term(t, 4n)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Sig{_, _, _} 4n:
      K.bool.tf({Hp.V.kid(t, 4n) == Some{wk.v_kid_term(t, 4n)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Tup{_, _, _} 4n:
      K.bool.tf({Hp.V.kid(t, 4n) == Some{wk.v_kid_term(t, 4n)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Prj{_} 3n:
      K.bool.tf({Hp.V.kid(t, 3n) == Some{wk.v_kid_term(t, 3n)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Prj{_} 4n:
      K.bool.tf({Hp.V.kid(t, 4n) == Some{wk.v_kid_term(t, 4n)} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Mat{_, _, _} 2n:
      K.bool.tf({Hp.V.kid(t, 2n) == Some{wk.v_kid_term(t, 2n)} : Maybe<&2, Bk.Term>}, hk)

def wk.v_cells_more(g: Nat, +h: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +et: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.cells(Nat.add(g, h), m, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      wk.none_ne_some(Bk.Term, {Hp.V.cells(h, m, c) == [] : List<&2, U32>}, t, et)
    case 1n+f:
      +mk = Hp.V.mask(m, c)
      +hnb = wk.v_chk_not_build(x, m, c, d, t, Hp.view.chk(1n+f, x, m, c, d, t, et))
      +emk = wk.v_mask_eq(m, c, hnb)
      +etag = Hp.view.tag(1n+f, x, m, c, d, t, et)
      +e4 = K.bool.case(U32.is_zero(U32.and(mk, 4)),
        {Hp.V.app(U32.and(mk, 4), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), []) ==
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []) : List<&2, U32>},
        ht => (
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 4)), True{}, ht) :
            {Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), [])) ==
              Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])) : List<&2, U32>}
          {==}),
        hf => (
          +hk = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4)), U32.is_zero(U32.and(mk, 4)), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(z, 4)), Hs.Tbl.mask(Hp.Tg(m, c)), mk,
              Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk)), hf)
          +hkt = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 4)), U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4)), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 4)), Hp.V.tag(t), Hp.Tg(m, c),
              Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etag)), hk)
          +ek = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))),
            Hp.V.kid(t, 4n), Some{wk.v_kid_term(t, 4n)}, Hp.view.kid(f, x, m, c, d, 4n, t, et, hk), wk.v_kid_some(t, 4n, hkt))
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 4), z, []),
            Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), Hp.V.cells(f, m, Hp.Fd(4n, m, c)),
            wk.v_cells_more(f, h, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), wk.v_kid_term(t, 4n), ek))))
      +r4_a = Hp.V.app(U32.and(mk, 4), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), [])
      +r4_b = Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])
      +e3 = K.bool.case(U32.is_zero(U32.and(mk, 2)),
        {Hp.V.app(U32.and(mk, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), r4_a) ==
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_b) : List<&2, U32>},
        ht => (
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, ht) :
            {Bool.pick(List<&2, U32>, _, r4_a, List.append(&2, U32, Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), r4_a)) ==
              Bool.pick(List<&2, U32>, _, r4_b, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_b)) : List<&2, U32>}
          e4),
        hf => (
          +hk = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)), U32.is_zero(U32.and(mk, 2)), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(z, 2)), Hs.Tbl.mask(Hp.Tg(m, c)), mk,
              Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk)), hf)
          +hkt = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 2)), U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 2)), Hp.V.tag(t), Hp.Tg(m, c),
              Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etag)), hk)
          +ek = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
            Hp.V.kid(t, 3n), Some{wk.v_kid_term(t, 3n)}, Hp.view.kid(f, x, m, c, d, 3n, t, et, hk), wk.v_kid_some(t, 3n, hkt))
          +ih3 = wk.v_cells_more(f, h, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), wk.v_kid_term(t, 3n), ek)
          %ih3 : {Hp.V.app(U32.and(mk, 2), _, r4_a) == Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_b) : List<&2, U32>}
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), z), r4_a, r4_b, e4)))
      +r3_a = Hp.V.app(U32.and(mk, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), r4_a)
      +r3_b = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_b)
      +e2 = K.bool.case(U32.is_zero(U32.and(mk, 1)),
        {Hp.V.app(U32.and(mk, 1), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)), r3_a) ==
          Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_b) : List<&2, U32>},
        ht => (
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), True{}, ht) :
            {Bool.pick(List<&2, U32>, _, r3_a, List.append(&2, U32, Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)), r3_a)) ==
              Bool.pick(List<&2, U32>, _, r3_b, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_b)) : List<&2, U32>}
          e3),
        hf => (
          +hk = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)), U32.is_zero(U32.and(mk, 1)), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(z, 1)), Hs.Tbl.mask(Hp.Tg(m, c)), mk,
              Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk)), hf)
          +hkt = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 1)), U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 1)), Hp.V.tag(t), Hp.Tg(m, c),
              Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etag)), hk)
          +ek = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
            Hp.V.kid(t, 2n), Some{wk.v_kid_term(t, 2n)}, Hp.view.kid(f, x, m, c, d, 2n, t, et, hk), wk.v_kid_some(t, 2n, hkt))
          +ih2 = wk.v_cells_more(f, h, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), wk.v_kid_term(t, 2n), ek)
          %ih2 : {Hp.V.app(U32.and(mk, 1), _, r3_a) == Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_b) : List<&2, U32>}
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), z), r3_a, r3_b, e3)))
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)), r3_a),
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_b), e2)

def wk.agree_append(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells) ->
  {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == Bool.and(Hp.Agree(xs, m, m2), Hp.Agree(ys, m, m2)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +ih = wk.agree_append(rest, ys, m, m2)
      K.bool.case(Hp.V.same(m, m2, c),
        {Bool.and(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2)) ==
          Bool.and(Bool.and(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2)), Hp.Agree(ys, m, m2)) : Bool},
        ht => (
          %Equal.sym(Bool, Hp.V.same(m, m2, c), True{}, ht) :
            {Bool.and(_, Hp.Agree(List.append(&2, U32, rest, ys), m, m2)) ==
              Bool.and(Bool.and(_, Hp.Agree(rest, m, m2)), Hp.Agree(ys, m, m2)) : Bool}
          ih),
        hf => (
          %Equal.sym(Bool, Hp.V.same(m, m2, c), False{}, hf) :
            {Bool.and(_, Hp.Agree(List.append(&2, U32, rest, ys), m, m2)) ==
              Bool.and(Bool.and(_, Hp.Agree(rest, m, m2)), Hp.Agree(ys, m, m2)) : Bool}
          {==}))

def wk.v_same_fds(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32} & {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32} &
  {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32} & {Hp.Fd(4n, m2, c) == Hp.Fd(4n, m, c) : U32}:
  +h1 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) &&
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h)
  +e4 = wk.u32_eq_ok(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) &&
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h))
  +h2 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h1)
  +e3 = wk.u32_eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h1))
  +e0 = wk.u32_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c),
    K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), h2))
  +e2 = wk.u32_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), h2))
  (e0, (e2, (e3, e4)))

def wk.v_same_f0(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}:
  +h1 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) &&
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h)
  +h2 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h1)
  wk.u32_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c),
    K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), h2))

def wk.v_same_f2(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32}:
  +h1 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) &&
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h)
  +h2 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h1)
  wk.u32_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), h2))

def wk.v_same_f3(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}:
  +h1 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) &&
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h)
  wk.u32_eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), h1))

def wk.v_same_f4(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(4n, m2, c) == Hp.Fd(4n, m, c) : U32}:
  wk.u32_eq_ok(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) &&
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h))

def wk.v_same_mask(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.V.mask(m2, c) == Hp.V.mask(m, c) : U32}:
  +e0 = wk.v_same_f0(m, m2, c, h)
  Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_ne(U32.and(z, Mc.F.build()), 0),
    U32.and(Hs.Tbl.mask(U32.and(z, 63)), U32.not(U32.shrn(U32.and(z, 57344), 13n))),
    Hs.Tbl.mask(U32.and(z, 63))), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)

def wk.v_same_ptrs(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Ptrs(m2, c) == Hp.Ptrs(m, c) : List<&2, U32>}:
  +em = wk.v_same_mask(m, m2, c, h)
  +e2 = wk.v_same_f2(m, m2, c, h)
  +e3 = wk.v_same_f3(m, m2, c, h)
  +e4 = wk.v_same_f4(m, m2, c, h)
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

def wk.v_cells_agree(g: Nat, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {Hp.Agree(Hp.V.cells(g, m, c), m, m2) == True{} : Bool}) ->
  {Hp.V.cells(g, m2, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      {==}
    case 1n+f:
      +mk = Hp.V.mask(m, c)
      +hs = K.bool.and_l(Hp.V.same(m, m2, c),
        Hp.Agree(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), m, m2), ha)
      +hr = K.bool.and_r(Hp.V.same(m, m2, c),
        Hp.Agree(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), m, m2), ha)
      +emk = wk.v_same_mask(m, m2, c, hs)
      +ef2 = wk.v_same_f2(m, m2, c, hs)
      +ef3 = wk.v_same_f3(m, m2, c, hs)
      +ef4 = wk.v_same_f4(m, m2, c, hs)
      +r4_m = Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])
      +r3_m = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_m)
      +hr3 = K.bool.case(U32.is_zero(U32.and(mk, 1)), {Hp.Agree(r3_m, m, m2) == True{} : Bool},
        ht => Equal.trans(Bool, Hp.Agree(r3_m, m, m2), Hp.Agree(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m), m, m2), True{},
          Equal.cong(Bool, Bool, z => Hp.Agree(Bool.pick(List<&2, U32>, z, r3_m, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m)), m, m2),
            True{}, U32.is_zero(U32.and(mk, 1)), Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), True{}, ht)), hr),
        hf => (
          +ha2 = Equal.trans(Bool, Hp.Agree(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m), m, m2),
            Hp.Agree(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m), m, m2), True{},
            Equal.cong(Bool, Bool, z => Hp.Agree(Bool.pick(List<&2, U32>, z, r3_m, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m)), m, m2),
              False{}, U32.is_zero(U32.and(mk, 1)), Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), False{}, hf)), hr)
          K.bool.and_r(Hp.Agree(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), m, m2), Hp.Agree(r3_m, m, m2),
            Equal.trans(Bool, Bool.and(Hp.Agree(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), m, m2), Hp.Agree(r3_m, m, m2)),
              Hp.Agree(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m), m, m2), True{},
              Equal.sym(Bool, Hp.Agree(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m), m, m2),
                Bool.and(Hp.Agree(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), m, m2), Hp.Agree(r3_m, m, m2)),
                wk.agree_append(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m, m, m2)), ha2))))
      +hr4 = K.bool.case(U32.is_zero(U32.and(mk, 2)), {Hp.Agree(r4_m, m, m2) == True{} : Bool},
        ht => Equal.trans(Bool, Hp.Agree(r4_m, m, m2), Hp.Agree(r3_m, m, m2), True{},
          Equal.cong(Bool, Bool, z => Hp.Agree(Bool.pick(List<&2, U32>, z, r4_m, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_m)), m, m2),
            True{}, U32.is_zero(U32.and(mk, 2)), Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, ht)), hr3),
        hf => (
          +ha3 = Equal.trans(Bool, Hp.Agree(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_m), m, m2),
            Hp.Agree(r3_m, m, m2), True{},
            Equal.cong(Bool, Bool, z => Hp.Agree(Bool.pick(List<&2, U32>, z, r4_m, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_m)), m, m2),
              False{}, U32.is_zero(U32.and(mk, 2)), Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), False{}, hf)), hr3)
          K.bool.and_r(Hp.Agree(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m, m2), Hp.Agree(r4_m, m, m2),
            Equal.trans(Bool, Bool.and(Hp.Agree(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m, m2), Hp.Agree(r4_m, m, m2)),
              Hp.Agree(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_m), m, m2), True{},
              Equal.sym(Bool, Hp.Agree(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_m), m, m2),
                Bool.and(Hp.Agree(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m, m2), Hp.Agree(r4_m, m, m2)),
                wk.agree_append(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_m, m, m2)), ha3))))
      +eq4 = K.bool.case(U32.is_zero(U32.and(mk, 4)),
        {Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), []) == r4_m : List<&2, U32>},
        ht => (
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 4)), True{}, ht) :
            {Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), [])) ==
              Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])) : List<&2, U32>}
          {==}),
        hf => (
          +ha4 = Equal.trans(Bool, Hp.Agree(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), m, m2),
            Hp.Agree(r4_m, m, m2), True{},
            Equal.cong(Bool, Bool, z => Hp.Agree(Bool.pick(List<&2, U32>, z, [], List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), m, m2),
              False{}, U32.is_zero(U32.and(mk, 4)), Equal.sym(Bool, U32.is_zero(U32.and(mk, 4)), False{}, hf)), hr4)
          +ha4b = K.bool.and_l(Hp.Agree(Hp.V.cells(f, m, Hp.Fd(4n, m, c)), m, m2), True{},
            Equal.trans(Bool, Bool.and(Hp.Agree(Hp.V.cells(f, m, Hp.Fd(4n, m, c)), m, m2), True{}),
              Hp.Agree(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), m, m2), True{},
              Equal.sym(Bool, Hp.Agree(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), m, m2),
                Bool.and(Hp.Agree(Hp.V.cells(f, m, Hp.Fd(4n, m, c)), m, m2), True{}),
                wk.agree_append(Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], m, m2)), ha4))
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 4), z, []),
            Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), Hp.V.cells(f, m, Hp.Fd(4n, m, c)),
            wk.v_cells_agree(f, m, m2, Hp.Fd(4n, m, c), ha4b))))
      +r4_m2 = Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), [])
      +eq3 = K.bool.case(U32.is_zero(U32.and(mk, 2)),
        {Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), r4_m2) == r3_m : List<&2, U32>},
        ht => (
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, ht) :
            {Bool.pick(List<&2, U32>, _, r4_m2, List.append(&2, U32, Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), r4_m2)) ==
              Bool.pick(List<&2, U32>, _, r4_m, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_m)) : List<&2, U32>}
          eq4),
        hf => (
          +ha3 = Equal.trans(Bool, Hp.Agree(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_m), m, m2),
            Hp.Agree(r3_m, m, m2), True{},
            Equal.cong(Bool, Bool, z => Hp.Agree(Bool.pick(List<&2, U32>, z, r4_m, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_m)), m, m2),
              False{}, U32.is_zero(U32.and(mk, 2)), Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), False{}, hf)), hr3)
          +ha3b = K.bool.and_l(Hp.Agree(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m, m2), Hp.Agree(r4_m, m, m2),
            Equal.trans(Bool, Bool.and(Hp.Agree(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m, m2), Hp.Agree(r4_m, m, m2)),
              Hp.Agree(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_m), m, m2), True{},
              Equal.sym(Bool, Hp.Agree(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_m), m, m2),
                Bool.and(Hp.Agree(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m, m2), Hp.Agree(r4_m, m, m2)),
                wk.agree_append(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_m, m, m2)), ha3))
          +ih3 = wk.v_cells_agree(f, m, m2, Hp.Fd(3n, m, c), ha3b)
          %ih3 : {Hp.V.app(U32.and(mk, 2), _, r4_m2) == r3_m : List<&2, U32>}
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), z), r4_m2, r4_m, eq4)))
      +r3_m2 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), r4_m2)
      +eq2 = K.bool.case(U32.is_zero(U32.and(mk, 1)),
        {Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), r3_m2) ==
          Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m) : List<&2, U32>},
        ht => (
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), True{}, ht) :
            {Bool.pick(List<&2, U32>, _, r3_m2, List.append(&2, U32, Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), r3_m2)) ==
              Bool.pick(List<&2, U32>, _, r3_m, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m)) : List<&2, U32>}
          eq3),
        hf => (
          +ha2 = Equal.trans(Bool, Hp.Agree(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m), m, m2),
            Hp.Agree(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m), m, m2), True{},
            Equal.cong(Bool, Bool, z => Hp.Agree(Bool.pick(List<&2, U32>, z, r3_m, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m)), m, m2),
              False{}, U32.is_zero(U32.and(mk, 1)), Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), False{}, hf)), hr)
          +ha2b = K.bool.and_l(Hp.Agree(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), m, m2), Hp.Agree(r3_m, m, m2),
            Equal.trans(Bool, Bool.and(Hp.Agree(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), m, m2), Hp.Agree(r3_m, m, m2)),
              Hp.Agree(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m), m, m2), True{},
              Equal.sym(Bool, Hp.Agree(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m), m, m2),
                Bool.and(Hp.Agree(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), m, m2), Hp.Agree(r3_m, m, m2)),
                wk.agree_append(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m, m, m2)), ha2))
          +ih2 = wk.v_cells_agree(f, m, m2, Hp.Fd(2n, m, c), ha2b)
          %ih2 : {Hp.V.app(U32.and(mk, 1), _, r3_m2) == Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m) : List<&2, U32>}
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), z), r3_m2, r3_m, eq3)))
      %Equal.sym(U32, Hp.V.mask(m2, c), mk, emk) :
        {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)),
            Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} == Hp.V.cells(1n+f, m, c) : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), ef2) :
        {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, _),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} == Hp.V.cells(1n+f, m, c) : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), ef3) :
        {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, _),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} == Hp.V.cells(1n+f, m, c) : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), ef4) :
        {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, _), [])))} == Hp.V.cells(1n+f, m, c) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), r3_m2),
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m), eq2)

def wk.img_agree_go_at(n: Nat, +c: U32, +o: U32, +b: U32, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hg: {I.ImgOK.agree.go(n, c, m, m2) == True{} : Bool},
  +hb: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(b)),
  +hlo: N.Le(U32.to_nat(c), U32.to_nat(o)),
  +hhi: N.Le(1n+U32.to_nat(o), Nat.add(U32.to_nat(c), n))) ->
  {Hp.V.same(m, m2, o) == True{} : Bool}:
  match n:
    case 0n:
      +h1 = N.le_rw_r(1n+U32.to_nat(o), Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), N.add_zero(U32.to_nat(c)), hhi)
      Empty.absurd({Hp.V.same(m, m2, o) == True{} : Bool},
        N.not_succ_le(U32.to_nat(o), N.le_trans(1n+U32.to_nat(o), U32.to_nat(c), U32.to_nat(o), h1, hlo)))
    case 1n+p:
      +hs = K.bool.and_l(Hp.V.same(m, m2, c), I.ImgOK.agree.go(p, U32.inc(c), m, m2), hg)
      +hr = K.bool.and_r(Hp.V.same(m, m2, c), I.ImgOK.agree.go(p, U32.inc(c), m, m2), hg)
      K.bool.case(U32.is_eq(c, o), {Hp.V.same(m, m2, o) == True{} : Bool},
        ht => (
          +ec = wk.u32_eq_ok(c, o, ht)
          %ec : {Hp.V.same(m, m2, _) == True{} : Bool}
          hs),
        hf => (
          +h1 = N.le_trans(1n+U32.to_nat(c), Nat.add(U32.to_nat(c), 1n+p), U32.to_nat(b),
            N.le_rw_r(1n+U32.to_nat(c), Nat.add(U32.to_nat(c), 1n), Nat.add(U32.to_nat(c), 1n+p),
              Equal.sym(Nat, Nat.add(U32.to_nat(c), 1n), 1n+U32.to_nat(c),
                Equal.trans(Nat, Nat.add(U32.to_nat(c), 1n), 1n+Nat.add(U32.to_nat(c), 0n), 1n+U32.to_nat(c),
                  N.add_succ_r(U32.to_nat(c), 0n), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), N.add_zero(U32.to_nat(c))))),
              wk.nat_add_le_r(U32.to_nat(c), 1n, 1n+p, N.le_zero(p))), hb)
          +einc = wk.u32_inc_nat(c, b, h1)
          +esum = Equal.trans(Nat, Nat.add(U32.to_nat(U32.inc(c)), p), Nat.add(1n+U32.to_nat(c), p), Nat.add(U32.to_nat(c), 1n+p),
            Equal.cong(Nat, Nat, z => Nat.add(z, p), U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc),
            Equal.sym(Nat, Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p), N.add_succ_r(U32.to_nat(c), p)))
          +hb2 = N.le_rw_l(Nat.add(U32.to_nat(c), 1n+p), Nat.add(U32.to_nat(U32.inc(c)), p), U32.to_nat(b),
            Equal.sym(Nat, Nat.add(U32.to_nat(U32.inc(c)), p), Nat.add(U32.to_nat(c), 1n+p), esum), hb)
          +hhi2 = N.le_rw_r(1n+U32.to_nat(o), Nat.add(U32.to_nat(c), 1n+p), Nat.add(U32.to_nat(U32.inc(c)), p),
            Equal.sym(Nat, Nat.add(U32.to_nat(U32.inc(c)), p), Nat.add(U32.to_nat(c), 1n+p), esum), hhi)
          +hco_lt = K.bool.case(U32.is_lt(c, o), N.Le(1n+U32.to_nat(c), U32.to_nat(o)),
            hlt => wk.u32_lt_nat(c, o, hlt),
            hnl => (
              +hoc = wk.u32_lt_f_nat(c, o, hnl)
              +eco = wk.u32_eq_of_nat_eq(c, o, N.le_antisym(U32.to_nat(c), U32.to_nat(o), hlo, hoc))
              K.bool.tf2(N.Le(1n+U32.to_nat(c), U32.to_nat(o)), U32.is_eq(c, o),
                Equal.trans(Bool, U32.is_eq(c, o), U32.is_eq(o, o), True{},
                  Equal.cong(U32, Bool, z => U32.is_eq(z, o), c, o, eco), wk.u32_eq_refl(o)), hf)))
          +hlo2 = N.le_rw_l(1n+U32.to_nat(c), U32.to_nat(U32.inc(c)), U32.to_nat(o),
            Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc), hco_lt)
          wk.img_agree_go_at(p, U32.inc(c), o, b, m, m2, hr, hb2, hlo2, hhi2)))

def wk.img_agree_at(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +hge: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +hcap: {U32.is_le(Hp.Cx.im(x), 214748364) == True{} : Bool},
  +ha: {I.ImgOK.agree(x, m, m2) == True{} : Bool},
  +hin: {Hp.ImgOK.in(x, c) == True{} : Bool}) -> {Hp.V.same(m, m2, c) == True{} : Bool}:
  +h290 = wk.u32_le_nat(290, Hp.Cx.im(x), hge)
  +hn15 = K.bool.case(U32.is_lt(Hp.Cx.im(x), 15), {U32.is_lt(Hp.Cx.im(x), 15) == False{} : Bool},
    ht => Empty.absurd({U32.is_lt(Hp.Cx.im(x), 15) == False{} : Bool},
      N.not_succ_le(U32.to_nat(15), N.le_trans(1n+U32.to_nat(15), U32.to_nat(290), U32.to_nat(15),
        wk.u32_lt_nat(15, 290, {==}),
        N.le_trans(U32.to_nat(290), U32.to_nat(Hp.Cx.im(x)), U32.to_nat(15), h290,
          N.weaken(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(15), wk.u32_lt_nat(Hp.Cx.im(x), 15, ht)))))),
    h => h)
  +hboth = wk.or_elim(U32.is_lt(Hp.Cx.im(x), 15),
    I.ImgOK.agree.go(15n, 1, m, m2) && I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m, m2),
    {I.ImgOK.agree.go(15n, 1, m, m2) && I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m, m2) == True{} : Bool},
    ha, ht => K.bool.tf2({I.ImgOK.agree.go(15n, 1, m, m2) && I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m, m2) == True{} : Bool},
      U32.is_lt(Hp.Cx.im(x), 15), ht, hn15), h => h)
  +hlo15 = K.bool.and_l(I.ImgOK.agree.go(15n, 1, m, m2), I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m, m2), hboth)
  +hhi_im = K.bool.and_r(I.ImgOK.agree.go(15n, 1, m, m2), I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m, m2), hboth)
  wk.or_elim(U32.is_le(1, c) && U32.is_le(c, 15), U32.is_le(Mc.I.book(), c) && U32.is_le(c, Hp.Cx.im(x)),
    {Hp.V.same(m, m2, c) == True{} : Bool}, hin,
    h1 => (
      +hc1 = wk.u32_le_nat(1, c, K.bool.and_l(U32.is_le(1, c), U32.is_le(c, 15), h1))
      +hc15 = wk.u32_le_nat(c, 15, K.bool.and_r(U32.is_le(1, c), U32.is_le(c, 15), h1))
      wk.img_agree_go_at(15n, 1, c, 16, m, m2, hlo15, N.le_refl(16n), hc1, hc15)),
    h2 => (
      +hcb = wk.u32_le_nat(Mc.I.book(), c, K.bool.and_l(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), h2))
      +hcim = wk.u32_le_nat(c, Hp.Cx.im(x), K.bool.and_r(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), h2))
      +h272_c = N.le_trans(U32.to_nat(Mc.I.table()), U32.to_nat(Mc.I.book()), U32.to_nat(c),
        wk.u32_le_nat(Mc.I.table(), Mc.I.book(), {==}), hcb)
      +h271_im = N.le_trans(271n, U32.to_nat(290), U32.to_nat(Hp.Cx.im(x)), wk.u32_le_nat(271, 290, {==}), h290)
      +esum = Equal.trans(Nat, Nat.add(272n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n)),
        1n+Nat.add(271n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n)), 1n+U32.to_nat(Hp.Cx.im(x)),
        {==}, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(271n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n)), U32.to_nat(Hp.Cx.im(x)),
          wk.nat_sub_add(271n, U32.to_nat(Hp.Cx.im(x)), h271_im)))
      +hb = N.le_rw_l(1n+U32.to_nat(Hp.Cx.im(x)), Nat.add(U32.to_nat(Mc.I.table()), Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n)),
        U32.to_nat(214748365), Equal.sym(Nat, Nat.add(U32.to_nat(Mc.I.table()), Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n)),
          1n+U32.to_nat(Hp.Cx.im(x)), esum),
        N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), 1n+U32.to_nat(214748364), U32.to_nat(214748365),
          wk.u32_le_nat(Hp.Cx.im(x), 214748364, hcap), wk.u32_lt_nat(214748364, 214748365, {==})))
      +hhi_c = N.le_rw_r(1n+U32.to_nat(c), 1n+U32.to_nat(Hp.Cx.im(x)),
        Nat.add(U32.to_nat(Mc.I.table()), Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n)),
        Equal.sym(Nat, Nat.add(U32.to_nat(Mc.I.table()), Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n)),
          1n+U32.to_nat(Hp.Cx.im(x)), esum), hcim)
      wk.img_agree_go_at(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), c, 214748365, m, m2, hhi_im, hb, h272_c, hhi_c)))

def wk.img_agree_within(cs: List<&2, U32>, +x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hge: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +hcap: {U32.is_le(Hp.Cx.im(x), 214748364) == True{} : Bool},
  +ha: {I.ImgOK.agree(x, m, m2) == True{} : Bool},
  +hw: {Hp.ImgOK.within(cs, x) == True{} : Bool}) -> {Hp.Agree(cs, m, m2) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      K.bool.and_i(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2),
        wk.img_agree_at(x, m, m2, c, hge, hcap, ha, K.bool.and_l(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x), hw)),
        wk.img_agree_within(rest, x, m, m2, hge, hcap, ha, K.bool.and_r(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x), hw)))

def wk.img_within_append(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx) ->
  {Hp.ImgOK.within(List.append(&2, U32, xs, ys), x) == Bool.and(Hp.ImgOK.within(xs, x), Hp.ImgOK.within(ys, x)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +ih = wk.img_within_append(rest, ys, x)
      K.bool.case(Hp.ImgOK.in(x, c),
        {Bool.and(Hp.ImgOK.in(x, c), Hp.ImgOK.within(List.append(&2, U32, rest, ys), x)) ==
          Bool.and(Bool.and(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x)), Hp.ImgOK.within(ys, x)) : Bool},
        ht => (
          %Equal.sym(Bool, Hp.ImgOK.in(x, c), True{}, ht) :
            {Bool.and(_, Hp.ImgOK.within(List.append(&2, U32, rest, ys), x)) ==
              Bool.and(Bool.and(_, Hp.ImgOK.within(rest, x)), Hp.ImgOK.within(ys, x)) : Bool}
          ih),
        hf => (
          %Equal.sym(Bool, Hp.ImgOK.in(x, c), False{}, hf) :
            {Bool.and(_, Hp.ImgOK.within(List.append(&2, U32, rest, ys), x)) ==
              Bool.and(Bool.and(_, Hp.ImgOK.within(rest, x)), Hp.ImgOK.within(ys, x)) : Bool}
          {==}))

def wk.img_in_le_im(+x: Hp.Cx, +c: U32, +hge: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +h: {Hp.ImgOK.in(x, c) == True{} : Bool}) -> {Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}:
  wk.or_elim(U32.is_le(1, c) && U32.is_le(c, 15), U32.is_le(Mc.I.book(), c) && U32.is_le(c, Hp.Cx.im(x)),
    {Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}, h,
    h1 => (
      +hc1 = wk.u32_le_nat(1, c, K.bool.and_l(U32.is_le(1, c), U32.is_le(c, 15), h1))
      +hc15 = wk.u32_le_nat(c, 15, K.bool.and_r(U32.is_le(1, c), U32.is_le(c, 15), h1))
      +hnz = K.bool.not_f(U32.is_zero(c), Equal.trans(Bool, U32.is_eq(c, 0), U32.is_eq(0, c), False{},
        wk.u32_eq_sym(c, 0), wk.u32_ne_of_lt(0, c, wk.u32_lt_of_nat(0, c, hc1))))
      +hle = wk.u32_le_of_nat(c, Hp.Cx.im(x), N.le_trans(U32.to_nat(c), U32.to_nat(15), U32.to_nat(Hp.Cx.im(x)), hc15,
        N.le_trans(U32.to_nat(15), U32.to_nat(290), U32.to_nat(Hp.Cx.im(x)), wk.u32_le_nat(15, 290, {==}), wk.u32_le_nat(290, Hp.Cx.im(x), hge))))
      K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), hnz, hle)),
    h2 => (
      +hcb = wk.u32_le_nat(Mc.I.book(), c, K.bool.and_l(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), h2))
      +hcim = K.bool.and_r(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), h2)
      +hnz = K.bool.not_f(U32.is_zero(c), Equal.trans(Bool, U32.is_eq(c, 0), U32.is_eq(0, c), False{},
        wk.u32_eq_sym(c, 0), wk.u32_ne_of_lt(0, c, wk.u32_lt_of_nat(0, c,
          N.le_trans(1n, U32.to_nat(Mc.I.book()), U32.to_nat(c), wk.u32_le_nat(1, Mc.I.book(), {==}), hcb)))))
      K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), hnz, hcim)))

def wk.all_static_ptrs(+m: Cr.Cir.Cells, +c: U32, +hfl: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +hst: {Hp.V.st.ok(m, c) == True{} : Bool}) -> {Hp.V.all.static(Hp.Ptrs(m, c), m) == True{} : Bool}:
  +h2 = wk.or_elim(Bool.not(Hp.Fl(m, c, Mc.F.static())),
    Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c)))),
    {Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c)))) == True{} : Bool},
    hst, hn => K.bool.tf2({Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c)))) == True{} : Bool},
      Hp.Fl(m, c, Mc.F.static()), hfl, K.bool.not_t(Hp.Fl(m, c, Mc.F.static()), hn)), h => h)
  K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m, c), m), Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))), h2)

def wk.static_not_poison(+m: Cr.Cir.Cells, +c: U32, +hfl: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +hst: {Hp.V.st.ok(m, c) == True{} : Bool}, +htg: {Hp.Tg(m, c) == 0 : U32}) ->
  {U32.is_zero(Hp.Fv(m, c)) == False{} : Bool}:
  +h2 = wk.or_elim(Bool.not(Hp.Fl(m, c, Mc.F.static())),
    Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c)))),
    {Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c)))) == True{} : Bool},
    hst, hn => K.bool.tf2({Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c)))) == True{} : Bool},
      Hp.Fl(m, c, Mc.F.static()), hfl, K.bool.not_t(Hp.Fl(m, c, Mc.F.static()), hn)), h => h)
  +h3 = K.bool.and_r(Hp.V.all.static(Hp.Ptrs(m, c), m), Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))), h2)
  K.bool.not_t(U32.is_zero(Hp.Fv(m, c)), wk.or_elim(Bool.not(U32.is_zero(Hp.Tg(m, c))), Bool.not(U32.is_zero(Hp.Fv(m, c))),
    {Bool.not(U32.is_zero(Hp.Fv(m, c))) == True{} : Bool}, h3,
    hnt => K.bool.tf2({Bool.not(U32.is_zero(Hp.Fv(m, c))) == True{} : Bool}, U32.is_zero(Hp.Tg(m, c)),
      Equal.cong(U32, Bool, z => U32.is_zero(z), 0, Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), 0, htg)),
      K.bool.not_t(U32.is_zero(Hp.Tg(m, c)), hnt)), h => h))

def wk.all_static_opt_l(+b: U32, +v: U32, +rest: List<&2, U32>, +m: Cr.Cir.Cells,
  +hb: {U32.is_zero(b) == False{} : Bool}, +ha: {Hp.V.all.static(Hp.V.opt(b, v, rest), m) == True{} : Bool}) ->
  {Hp.Fl(m, v, Mc.F.static()) == True{} : Bool}:
  +h1 = Equal.trans(Bool, Hp.V.all.static(Con{v, rest}, m), Hp.V.all.static(Hp.V.opt(b, v, rest), m), True{},
    Equal.cong(Bool, Bool, z => Hp.V.all.static(Bool.pick(List<&2, U32>, z, rest, Con{v, rest}), m),
      False{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), False{}, hb)), ha)
  K.bool.and_l(Hp.Fl(m, v, Mc.F.static()), Hp.V.all.static(rest, m), h1)

def wk.all_static_opt_r(+b: U32, +v: U32, +rest: List<&2, U32>, +m: Cr.Cir.Cells,
  +ha: {Hp.V.all.static(Hp.V.opt(b, v, rest), m) == True{} : Bool}) ->
  {Hp.V.all.static(rest, m) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {Hp.V.all.static(rest, m) == True{} : Bool},
    ht => Equal.trans(Bool, Hp.V.all.static(rest, m), Hp.V.all.static(Hp.V.opt(b, v, rest), m), True{},
      Equal.cong(Bool, Bool, z => Hp.V.all.static(Bool.pick(List<&2, U32>, z, rest, Con{v, rest}), m),
        True{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), True{}, ht)), ha),
    hf => (
      +h1 = Equal.trans(Bool, Hp.V.all.static(Con{v, rest}, m), Hp.V.all.static(Hp.V.opt(b, v, rest), m), True{},
        Equal.cong(Bool, Bool, z => Hp.V.all.static(Bool.pick(List<&2, U32>, z, rest, Con{v, rest}), m),
          False{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), False{}, hf)), ha)
      K.bool.and_r(Hp.Fl(m, v, Mc.F.static()), Hp.V.all.static(rest, m), h1)))

def wk.img_within_app_l(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +x: Hp.Cx,
  +hb: {U32.is_zero(b) == False{} : Bool}, +hw: {Hp.ImgOK.within(Hp.V.app(b, xs, rest), x) == True{} : Bool}) ->
  {Hp.ImgOK.within(xs, x) == True{} : Bool}:
  +h1 = Equal.trans(Bool, Hp.ImgOK.within(List.append(&2, U32, xs, rest), x), Hp.ImgOK.within(Hp.V.app(b, xs, rest), x), True{},
    Equal.cong(Bool, Bool, z => Hp.ImgOK.within(Bool.pick(List<&2, U32>, z, rest, List.append(&2, U32, xs, rest)), x),
      False{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), False{}, hb)), hw)
  K.bool.and_l(Hp.ImgOK.within(xs, x), Hp.ImgOK.within(rest, x),
    Equal.trans(Bool, Bool.and(Hp.ImgOK.within(xs, x), Hp.ImgOK.within(rest, x)), Hp.ImgOK.within(List.append(&2, U32, xs, rest), x), True{},
      Equal.sym(Bool, Hp.ImgOK.within(List.append(&2, U32, xs, rest), x), Bool.and(Hp.ImgOK.within(xs, x), Hp.ImgOK.within(rest, x)),
        wk.img_within_append(xs, rest, x)), h1))

def wk.img_within_app_r(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +x: Hp.Cx,
  +hw: {Hp.ImgOK.within(Hp.V.app(b, xs, rest), x) == True{} : Bool}) ->
  {Hp.ImgOK.within(rest, x) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {Hp.ImgOK.within(rest, x) == True{} : Bool},
    ht => Equal.trans(Bool, Hp.ImgOK.within(rest, x), Hp.ImgOK.within(Hp.V.app(b, xs, rest), x), True{},
      Equal.cong(Bool, Bool, z => Hp.ImgOK.within(Bool.pick(List<&2, U32>, z, rest, List.append(&2, U32, xs, rest)), x),
        True{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), True{}, ht)), hw),
    hf => (
      +h1 = Equal.trans(Bool, Hp.ImgOK.within(List.append(&2, U32, xs, rest), x), Hp.ImgOK.within(Hp.V.app(b, xs, rest), x), True{},
        Equal.cong(Bool, Bool, z => Hp.ImgOK.within(Bool.pick(List<&2, U32>, z, rest, List.append(&2, U32, xs, rest)), x),
          False{}, U32.is_zero(b), Equal.sym(Bool, U32.is_zero(b), False{}, hf)), hw)
      K.bool.and_r(Hp.ImgOK.within(xs, x), Hp.ImgOK.within(rest, x),
        Equal.trans(Bool, Bool.and(Hp.ImgOK.within(xs, x), Hp.ImgOK.within(rest, x)), Hp.ImgOK.within(List.append(&2, U32, xs, rest), x), True{},
          Equal.sym(Bool, Hp.ImgOK.within(List.append(&2, U32, xs, rest), x), Bool.and(Hp.ImgOK.within(xs, x), Hp.ImgOK.within(rest, x)),
            wk.img_within_append(xs, rest, x)), h1))))

def wk.img_child_2(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +tc: U32, +tt: Bk.Term, +child: Bk.Term,
  +hge: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +hi: {Hp.V.img(x, m, tc) == True{} : Bool},
  +et: {Hp.V.tm(g, x, m, tc, 0n) == Some{tt} : Maybe<&2, Bk.Term>},
  +hw: {Hp.ImgOK.within(Hp.V.cells(g, m, tc), x) == True{} : Bool},
  +hm: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, tc)), 1)) == False{} : Bool},
  +hk: {Hp.V.kid(tt, 2n) == Some{child} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.img(x, m, Hp.Fd(2n, m, tc)) == True{} : Bool} &
  {Hp.V.tm(g, x, m, Hp.Fd(2n, m, tc), 0n) == Some{child} : Maybe<&2, Bk.Term>} &
  {Hp.ImgOK.within(Hp.V.cells(g, m, Hp.Fd(2n, m, tc)), x) == True{} : Bool}:
  match g:
    case 0n:
      wk.none_ne_some(Bk.Term,
        {Hp.V.img(x, m, Hp.Fd(2n, m, tc)) == True{} : Bool} &
        {Hp.V.tm(0n, x, m, Hp.Fd(2n, m, tc), 0n) == Some{child} : Maybe<&2, Bk.Term>} &
        {Hp.ImgOK.within(Hp.V.cells(0n, m, Hp.Fd(2n, m, tc)), x) == True{} : Bool}, tt, et)
    case 1n+f:
      +kid = Hp.Fd(2n, m, tc)
      +hfl_tc = K.bool.and_r(Bool.not(U32.is_zero(tc)) && U32.is_le(tc, Hp.Cx.im(x)), Hp.Fl(m, tc, Mc.F.static()), hi)
      +hchk = Hp.view.chk(1n+f, x, m, tc, 0n, tt, et)
      +hnb = wk.v_chk_not_build(x, m, tc, 0n, tt, hchk)
      +emk = wk.v_mask_eq(m, tc, hnb)
      +hm_mk = Equal.trans(Bool, U32.is_zero(U32.and(Hp.V.mask(m, tc), 1)), U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, tc)), 1)), False{},
        Equal.cong(U32, Bool, z => U32.is_zero(U32.and(z, 1)), Hp.V.mask(m, tc), Hs.Tbl.mask(Hp.Tg(m, tc)), emk), hm)
      +hast = wk.all_static_ptrs(m, tc, hfl_tc, wk.v_chk_st_ok(x, m, tc, 0n, tt, hchk))
      +hfl_kid = wk.all_static_opt_l(U32.and(Hp.V.mask(m, tc), 1), kid,
        Hp.V.opt(U32.and(Hp.V.mask(m, tc), 2), Hp.Fd(3n, m, tc), Hp.V.opt(U32.and(Hp.V.mask(m, tc), 4), Hp.Fd(4n, m, tc), [])),
        m, hm_mk, hast)
      +ekid_d = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, kid, Nat.add(0n, Hs.Tbl.bind(Hp.Tg(m, tc), 2n))),
        Hp.V.kid(tt, 2n), Some{child}, Hp.view.kid(f, x, m, tc, 0n, 2n, tt, et, hm), hk)
      +ekid_0f = Hp.view.static(f, x, m, kid, Nat.add(0n, Hs.Tbl.bind(Hp.Tg(m, tc), 2n)), 0n, child, hfl_kid, ekid_d)
      +ekid_0g = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f, x, m, kid, 0n), Hp.V.tm(Nat.add(f, 1n), x, m, kid, 0n), Some{child},
        Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m, kid, 0n), 1n+f, Nat.add(f, 1n), wk.nat_add_comm(1n, f)),
        Hp.view.more(f, 1n, x, m, kid, 0n, child, ekid_0f))
      +hw_rest = K.bool.and_r(Hp.ImgOK.in(x, tc),
        Hp.ImgOK.within(Hp.V.app(U32.and(Hp.V.mask(m, tc), 1), Hp.V.cells(f, m, kid),
          Hp.V.app(U32.and(Hp.V.mask(m, tc), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, tc)),
            Hp.V.app(U32.and(Hp.V.mask(m, tc), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, tc)), []))), x), hw)
      +hw_kid_f = wk.img_within_app_l(U32.and(Hp.V.mask(m, tc), 1), Hp.V.cells(f, m, kid),
        Hp.V.app(U32.and(Hp.V.mask(m, tc), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, tc)),
          Hp.V.app(U32.and(Hp.V.mask(m, tc), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, tc)), [])), x, hm_mk, hw_rest)
      +ecells_kid = Equal.trans(List<&2, U32>, Hp.V.cells(1n+f, m, kid), Hp.V.cells(Nat.add(f, 1n), m, kid), Hp.V.cells(f, m, kid),
        Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, m, kid), 1n+f, Nat.add(f, 1n), wk.nat_add_comm(1n, f)),
        wk.v_cells_more(f, 1n, x, m, kid, 0n, child, ekid_0f))
      +hw_kid_g = Equal.trans(Bool, Hp.ImgOK.within(Hp.V.cells(1n+f, m, kid), x), Hp.ImgOK.within(Hp.V.cells(f, m, kid), x), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.ImgOK.within(z, x), Hp.V.cells(1n+f, m, kid), Hp.V.cells(f, m, kid), ecells_kid), hw_kid_f)
      +hin_kid = K.bool.and_l(Hp.ImgOK.in(x, kid),
        Hp.ImgOK.within(Hp.V.app(U32.and(Hp.V.mask(m, kid), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, kid)),
          Hp.V.app(U32.and(Hp.V.mask(m, kid), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, kid)),
            Hp.V.app(U32.and(Hp.V.mask(m, kid), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, kid)), []))), x), hw_kid_g)
      +hi_kid = K.bool.and_i(Bool.not(U32.is_zero(kid)) && U32.is_le(kid, Hp.Cx.im(x)), Hp.Fl(m, kid, Mc.F.static()),
        wk.img_in_le_im(x, kid, hge, hin_kid), hfl_kid)
      (hi_kid, (ekid_0g, hw_kid_g))

def wk.img_child_3(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +tc: U32, +tt: Bk.Term, +child: Bk.Term,
  +hge: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +hi: {Hp.V.img(x, m, tc) == True{} : Bool},
  +et: {Hp.V.tm(g, x, m, tc, 0n) == Some{tt} : Maybe<&2, Bk.Term>},
  +hw: {Hp.ImgOK.within(Hp.V.cells(g, m, tc), x) == True{} : Bool},
  +hm: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, tc)), 2)) == False{} : Bool},
  +hk: {Hp.V.kid(tt, 3n) == Some{child} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.img(x, m, Hp.Fd(3n, m, tc)) == True{} : Bool} &
  {Hp.V.tm(g, x, m, Hp.Fd(3n, m, tc), 0n) == Some{child} : Maybe<&2, Bk.Term>} &
  {Hp.ImgOK.within(Hp.V.cells(g, m, Hp.Fd(3n, m, tc)), x) == True{} : Bool}:
  match g:
    case 0n:
      wk.none_ne_some(Bk.Term,
        {Hp.V.img(x, m, Hp.Fd(3n, m, tc)) == True{} : Bool} &
        {Hp.V.tm(0n, x, m, Hp.Fd(3n, m, tc), 0n) == Some{child} : Maybe<&2, Bk.Term>} &
        {Hp.ImgOK.within(Hp.V.cells(0n, m, Hp.Fd(3n, m, tc)), x) == True{} : Bool}, tt, et)
    case 1n+f:
      +kid = Hp.Fd(3n, m, tc)
      +hfl_tc = K.bool.and_r(Bool.not(U32.is_zero(tc)) && U32.is_le(tc, Hp.Cx.im(x)), Hp.Fl(m, tc, Mc.F.static()), hi)
      +hchk = Hp.view.chk(1n+f, x, m, tc, 0n, tt, et)
      +hnb = wk.v_chk_not_build(x, m, tc, 0n, tt, hchk)
      +emk = wk.v_mask_eq(m, tc, hnb)
      +hm_mk = Equal.trans(Bool, U32.is_zero(U32.and(Hp.V.mask(m, tc), 2)), U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, tc)), 2)), False{},
        Equal.cong(U32, Bool, z => U32.is_zero(U32.and(z, 2)), Hp.V.mask(m, tc), Hs.Tbl.mask(Hp.Tg(m, tc)), emk), hm)
      +hast = wk.all_static_ptrs(m, tc, hfl_tc, wk.v_chk_st_ok(x, m, tc, 0n, tt, hchk))
      +hast3 = wk.all_static_opt_r(U32.and(Hp.V.mask(m, tc), 1), Hp.Fd(2n, m, tc),
        Hp.V.opt(U32.and(Hp.V.mask(m, tc), 2), kid, Hp.V.opt(U32.and(Hp.V.mask(m, tc), 4), Hp.Fd(4n, m, tc), [])), m, hast)
      +hfl_kid = wk.all_static_opt_l(U32.and(Hp.V.mask(m, tc), 2), kid,
        Hp.V.opt(U32.and(Hp.V.mask(m, tc), 4), Hp.Fd(4n, m, tc), []), m, hm_mk, hast3)
      +ekid_d = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, kid, Nat.add(0n, Hs.Tbl.bind(Hp.Tg(m, tc), 3n))),
        Hp.V.kid(tt, 3n), Some{child}, Hp.view.kid(f, x, m, tc, 0n, 3n, tt, et, hm), hk)
      +ekid_0f = Hp.view.static(f, x, m, kid, Nat.add(0n, Hs.Tbl.bind(Hp.Tg(m, tc), 3n)), 0n, child, hfl_kid, ekid_d)
      +ekid_0g = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f, x, m, kid, 0n), Hp.V.tm(Nat.add(f, 1n), x, m, kid, 0n), Some{child},
        Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m, kid, 0n), 1n+f, Nat.add(f, 1n), wk.nat_add_comm(1n, f)),
        Hp.view.more(f, 1n, x, m, kid, 0n, child, ekid_0f))
      +r4 = Hp.V.app(U32.and(Hp.V.mask(m, tc), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, tc)), [])
      +r3 = Hp.V.app(U32.and(Hp.V.mask(m, tc), 2), Hp.V.cells(f, m, kid), r4)
      +hw_rest = K.bool.and_r(Hp.ImgOK.in(x, tc),
        Hp.ImgOK.within(Hp.V.app(U32.and(Hp.V.mask(m, tc), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, tc)), r3), x), hw)
      +hw_r3 = wk.img_within_app_r(U32.and(Hp.V.mask(m, tc), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, tc)), r3, x, hw_rest)
      +hw_kid_f = wk.img_within_app_l(U32.and(Hp.V.mask(m, tc), 2), Hp.V.cells(f, m, kid), r4, x, hm_mk, hw_r3)
      +ecells_kid = Equal.trans(List<&2, U32>, Hp.V.cells(1n+f, m, kid), Hp.V.cells(Nat.add(f, 1n), m, kid), Hp.V.cells(f, m, kid),
        Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, m, kid), 1n+f, Nat.add(f, 1n), wk.nat_add_comm(1n, f)),
        wk.v_cells_more(f, 1n, x, m, kid, 0n, child, ekid_0f))
      +hw_kid_g = Equal.trans(Bool, Hp.ImgOK.within(Hp.V.cells(1n+f, m, kid), x), Hp.ImgOK.within(Hp.V.cells(f, m, kid), x), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.ImgOK.within(z, x), Hp.V.cells(1n+f, m, kid), Hp.V.cells(f, m, kid), ecells_kid), hw_kid_f)
      +hin_kid = K.bool.and_l(Hp.ImgOK.in(x, kid),
        Hp.ImgOK.within(Hp.V.app(U32.and(Hp.V.mask(m, kid), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, kid)),
          Hp.V.app(U32.and(Hp.V.mask(m, kid), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, kid)),
            Hp.V.app(U32.and(Hp.V.mask(m, kid), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, kid)), []))), x), hw_kid_g)
      +hi_kid = K.bool.and_i(Bool.not(U32.is_zero(kid)) && U32.is_le(kid, Hp.Cx.im(x)), Hp.Fl(m, kid, Mc.F.static()),
        wk.img_in_le_im(x, kid, hge, hin_kid), hfl_kid)
      (hi_kid, (ekid_0g, hw_kid_g))

def wk.img_child_4(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +tc: U32, +tt: Bk.Term, +child: Bk.Term,
  +hge: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +hi: {Hp.V.img(x, m, tc) == True{} : Bool},
  +et: {Hp.V.tm(g, x, m, tc, 0n) == Some{tt} : Maybe<&2, Bk.Term>},
  +hw: {Hp.ImgOK.within(Hp.V.cells(g, m, tc), x) == True{} : Bool},
  +hm: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, tc)), 4)) == False{} : Bool},
  +hk: {Hp.V.kid(tt, 4n) == Some{child} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.img(x, m, Hp.Fd(4n, m, tc)) == True{} : Bool} &
  {Hp.V.tm(g, x, m, Hp.Fd(4n, m, tc), 0n) == Some{child} : Maybe<&2, Bk.Term>} &
  {Hp.ImgOK.within(Hp.V.cells(g, m, Hp.Fd(4n, m, tc)), x) == True{} : Bool}:
  match g:
    case 0n:
      wk.none_ne_some(Bk.Term,
        {Hp.V.img(x, m, Hp.Fd(4n, m, tc)) == True{} : Bool} &
        {Hp.V.tm(0n, x, m, Hp.Fd(4n, m, tc), 0n) == Some{child} : Maybe<&2, Bk.Term>} &
        {Hp.ImgOK.within(Hp.V.cells(0n, m, Hp.Fd(4n, m, tc)), x) == True{} : Bool}, tt, et)
    case 1n+f:
      +kid = Hp.Fd(4n, m, tc)
      +hfl_tc = K.bool.and_r(Bool.not(U32.is_zero(tc)) && U32.is_le(tc, Hp.Cx.im(x)), Hp.Fl(m, tc, Mc.F.static()), hi)
      +hchk = Hp.view.chk(1n+f, x, m, tc, 0n, tt, et)
      +hnb = wk.v_chk_not_build(x, m, tc, 0n, tt, hchk)
      +emk = wk.v_mask_eq(m, tc, hnb)
      +hm_mk = Equal.trans(Bool, U32.is_zero(U32.and(Hp.V.mask(m, tc), 4)), U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, tc)), 4)), False{},
        Equal.cong(U32, Bool, z => U32.is_zero(U32.and(z, 4)), Hp.V.mask(m, tc), Hs.Tbl.mask(Hp.Tg(m, tc)), emk), hm)
      +hast = wk.all_static_ptrs(m, tc, hfl_tc, wk.v_chk_st_ok(x, m, tc, 0n, tt, hchk))
      +hast3 = wk.all_static_opt_r(U32.and(Hp.V.mask(m, tc), 1), Hp.Fd(2n, m, tc),
        Hp.V.opt(U32.and(Hp.V.mask(m, tc), 2), Hp.Fd(3n, m, tc), Hp.V.opt(U32.and(Hp.V.mask(m, tc), 4), kid, [])), m, hast)
      +hast4 = wk.all_static_opt_r(U32.and(Hp.V.mask(m, tc), 2), Hp.Fd(3n, m, tc),
        Hp.V.opt(U32.and(Hp.V.mask(m, tc), 4), kid, []), m, hast3)
      +hfl_kid = wk.all_static_opt_l(U32.and(Hp.V.mask(m, tc), 4), kid, [], m, hm_mk, hast4)
      +ekid_d = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, kid, Nat.add(0n, Hs.Tbl.bind(Hp.Tg(m, tc), 4n))),
        Hp.V.kid(tt, 4n), Some{child}, Hp.view.kid(f, x, m, tc, 0n, 4n, tt, et, hm), hk)
      +ekid_0f = Hp.view.static(f, x, m, kid, Nat.add(0n, Hs.Tbl.bind(Hp.Tg(m, tc), 4n)), 0n, child, hfl_kid, ekid_d)
      +ekid_0g = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f, x, m, kid, 0n), Hp.V.tm(Nat.add(f, 1n), x, m, kid, 0n), Some{child},
        Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m, kid, 0n), 1n+f, Nat.add(f, 1n), wk.nat_add_comm(1n, f)),
        Hp.view.more(f, 1n, x, m, kid, 0n, child, ekid_0f))
      +r4 = Hp.V.app(U32.and(Hp.V.mask(m, tc), 4), Hp.V.cells(f, m, kid), [])
      +r3 = Hp.V.app(U32.and(Hp.V.mask(m, tc), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, tc)), r4)
      +hw_rest = K.bool.and_r(Hp.ImgOK.in(x, tc),
        Hp.ImgOK.within(Hp.V.app(U32.and(Hp.V.mask(m, tc), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, tc)), r3), x), hw)
      +hw_r3 = wk.img_within_app_r(U32.and(Hp.V.mask(m, tc), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, tc)), r3, x, hw_rest)
      +hw_r4 = wk.img_within_app_r(U32.and(Hp.V.mask(m, tc), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, tc)), r4, x, hw_r3)
      +hw_kid_f = wk.img_within_app_l(U32.and(Hp.V.mask(m, tc), 4), Hp.V.cells(f, m, kid), [], x, hm_mk, hw_r4)
      +ecells_kid = Equal.trans(List<&2, U32>, Hp.V.cells(1n+f, m, kid), Hp.V.cells(Nat.add(f, 1n), m, kid), Hp.V.cells(f, m, kid),
        Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, m, kid), 1n+f, Nat.add(f, 1n), wk.nat_add_comm(1n, f)),
        wk.v_cells_more(f, 1n, x, m, kid, 0n, child, ekid_0f))
      +hw_kid_g = Equal.trans(Bool, Hp.ImgOK.within(Hp.V.cells(1n+f, m, kid), x), Hp.ImgOK.within(Hp.V.cells(f, m, kid), x), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.ImgOK.within(z, x), Hp.V.cells(1n+f, m, kid), Hp.V.cells(f, m, kid), ecells_kid), hw_kid_f)
      +hin_kid = K.bool.and_l(Hp.ImgOK.in(x, kid),
        Hp.ImgOK.within(Hp.V.app(U32.and(Hp.V.mask(m, kid), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, kid)),
          Hp.V.app(U32.and(Hp.V.mask(m, kid), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, kid)),
            Hp.V.app(U32.and(Hp.V.mask(m, kid), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, kid)), []))), x), hw_kid_g)
      +hi_kid = K.bool.and_i(Bool.not(U32.is_zero(kid)) && U32.is_le(kid, Hp.Cx.im(x)), Hp.Fl(m, kid, Mc.F.static()),
        wk.img_in_le_im(x, kid, hge, hin_kid), hfl_kid)
      (hi_kid, (ekid_0g, hw_kid_g))

def wk.img_agree_tc_in(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +tc: U32, +tt: Bk.Term,
  +et: {Hp.V.tm(g, x, m, tc, 0n) == Some{tt} : Maybe<&2, Bk.Term>},
  +hw: {Hp.ImgOK.within(Hp.V.cells(g, m, tc), x) == True{} : Bool}) -> {Hp.ImgOK.in(x, tc) == True{} : Bool}:
  match g:
    case 0n:
      wk.none_ne_some(Bk.Term, {Hp.ImgOK.in(x, tc) == True{} : Bool}, tt, et)
    case 1n+f:
      +mk = Hp.V.mask(m, tc)
      K.bool.and_l(Hp.ImgOK.in(x, tc),
        Hp.ImgOK.within(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, tc)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, tc)),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, tc)), []))), x), hw)

def wk.v_tag_lt19(t: Bk.Term) -> {U32.is_lt(Hp.V.tag(t), 19) == True{} : Bool}:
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

def wk.img_keep(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +tc: U32, +tt: Bk.Term,
  +hge: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +hcap: {U32.is_le(Hp.Cx.im(x), 214748364) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st), Lg.St.next(st2)) == True{} : Bool},
  +ha: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
  +hi: {Hp.V.img(x, Lg.St.cells(st), tc) == True{} : Bool},
  +et: {Hp.V.at(x, st, tc, 0n) == Some{tt} : Maybe<&2, Bk.Term>},
  +hw: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), tc), x) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(st2), tc) == True{} : Bool} &
  {Hp.V.at(x, st2, tc, 0n) == Some{tt} : Maybe<&2, Bk.Term>} &
  {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), tc), x) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +g1 = U32.to_nat(Lg.St.next(st))
  +g2 = U32.to_nat(Lg.St.next(st2))
  +hag = wk.img_agree_within(Hp.V.cells(g1, m, tc), x, m, m2, hge, hcap, ha, hw)
  +e1 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g1, x, m2, tc, 0n), Hp.V.tm(g1, x, m, tc, 0n), Some{tt},
    Hp.view.frame(g1, x, m, m2, tc, 0n, hag), et)
  +hle = wk.u32_le_nat(Lg.St.next(st), Lg.St.next(st2), hnx)
  +eg2 = wk.nat_sub_add(g1, g2, hle)
  +e2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g2, x, m2, tc, 0n), Hp.V.tm(Nat.add(g1, Nat.sub(g2, g1)), x, m2, tc, 0n), Some{tt},
    Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m2, tc, 0n), g2, Nat.add(g1, Nat.sub(g2, g1)), Equal.sym(Nat, Nat.add(g1, Nat.sub(g2, g1)), g2, eg2)),
    Hp.view.more(g1, Nat.sub(g2, g1), x, m2, tc, 0n, tt, e1))
  +ec1 = wk.v_cells_agree(g1, m, m2, tc, hag)
  +ec2 = Equal.trans(List<&2, U32>, Hp.V.cells(g2, m2, tc), Hp.V.cells(Nat.add(g1, Nat.sub(g2, g1)), m2, tc), Hp.V.cells(g1, m, tc),
    Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, m2, tc), g2, Nat.add(g1, Nat.sub(g2, g1)), Equal.sym(Nat, Nat.add(g1, Nat.sub(g2, g1)), g2, eg2)),
    Equal.trans(List<&2, U32>, Hp.V.cells(Nat.add(g1, Nat.sub(g2, g1)), m2, tc), Hp.V.cells(g1, m2, tc), Hp.V.cells(g1, m, tc),
      wk.v_cells_more(g1, Nat.sub(g2, g1), x, m2, tc, 0n, tt, e1), ec1))
  +hw2 = Equal.trans(Bool, Hp.ImgOK.within(Hp.V.cells(g2, m2, tc), x), Hp.ImgOK.within(Hp.V.cells(g1, m, tc), x), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.ImgOK.within(z, x), Hp.V.cells(g2, m2, tc), Hp.V.cells(g1, m, tc), ec2), hw)
  +hnz = wk.v_tm_nz(g1, x, m, tc, 0n, tt, et)
  +hs_tc = K.bool.and_l(Hp.V.same(m, m2, tc),
    Hp.Agree(Hp.V.cells(g1, m, tc), m, m2),
    K.bool.and_i(Hp.V.same(m, m2, tc), Hp.Agree(Hp.V.cells(g1, m, tc), m, m2),
      wk.img_agree_at(x, m, m2, tc, hge, hcap, ha,
        wk.img_agree_tc_in(g1, x, m, tc, tt, et, hw)), hag))
  +ef0 = wk.v_same_f0(m, m2, tc, hs_tc)
  +hi2 = Equal.trans(Bool, Hp.V.img(x, m2, tc), Hp.V.img(x, m, tc), True{},
    Equal.cong(U32, Bool, z => Bool.not(U32.is_zero(tc)) && U32.is_le(tc, Hp.Cx.im(x)) && U32.is_ne(U32.and(z, Mc.F.static()), 0),
      Hp.Fd(0n, m2, tc), Hp.Fd(0n, m, tc), ef0), hi)
  (hi2, (e2, hw2))

def wk.nonterm_not_in_cells(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +o: U32,
  +et: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +ho: {U32.is_lt(Hp.Tg(m, o), 19) == False{} : Bool}) ->
  {K.Mem(Hp.V.cells(g, m, c), o) == False{} : Bool}:
  match g:
    case 0n:
      {==}
    case 1n+f:
      +mk = Hp.V.mask(m, c)
      +hnb = wk.v_chk_not_build(x, m, c, d, t, Hp.view.chk(1n+f, x, m, c, d, t, et))
      +emk = wk.v_mask_eq(m, c, hnb)
      +etag = Hp.view.tag(1n+f, x, m, c, d, t, et)
      +htg_lt = Equal.trans(Bool, U32.is_lt(Hp.Tg(m, c), 19), U32.is_lt(Hp.V.tag(t), 19), True{},
        Equal.cong(U32, Bool, z => U32.is_lt(z, 19), Hp.Tg(m, c), Hp.V.tag(t), etag),
        wk.v_tag_lt19(t))
      +hco = K.bool.case(U32.is_eq(c, o), {U32.is_eq(c, o) == False{} : Bool},
        ht => (
          +ec = wk.u32_eq_ok(c, o, ht)
          K.bool.tf2({U32.is_eq(c, o) == False{} : Bool}, U32.is_lt(Hp.Tg(m, o), 19),
            Equal.trans(Bool, U32.is_lt(Hp.Tg(m, o), 19), U32.is_lt(Hp.Tg(m, c), 19), True{},
              Equal.cong(U32, Bool, z => U32.is_lt(Hp.Tg(m, z), 19), o, c, Equal.sym(U32, c, o, ec)), htg_lt), ho)),
        h => h)
      +r4 = Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])
      +r3 = Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4)
      +h4 = K.bool.case(U32.is_zero(U32.and(mk, 4)), {K.Mem(r4, o) == False{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 4)), True{}, ht) :
            {K.Mem(Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), o) == False{} : Bool}
          {==}),
        hf => (
          +hk = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4)), U32.is_zero(U32.and(mk, 4)), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(z, 4)), Hs.Tbl.mask(Hp.Tg(m, c)), mk,
              Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk)), hf)
          +hkt = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 4)), U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4)), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 4)), Hp.V.tag(t), Hp.Tg(m, c),
              Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etag)), hk)
          +ek = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))),
            Hp.V.kid(t, 4n), Some{wk.v_kid_term(t, 4n)}, Hp.view.kid(f, x, m, c, d, 4n, t, et, hk), wk.v_kid_some(t, 4n, hkt))
          +ih4 = wk.nonterm_not_in_cells(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), wk.v_kid_term(t, 4n), o, ek, ho)
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 4)), False{}, hf) :
            {K.Mem(Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), o) == False{} : Bool}
          Equal.trans(Bool, K.Mem(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), o),
            Bool.or(K.Mem(Hp.V.cells(f, m, Hp.Fd(4n, m, c)), o), False{}), False{},
            wk.mem_append(Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], o),
            K.bool.or_f(K.Mem(Hp.V.cells(f, m, Hp.Fd(4n, m, c)), o), False{}, ih4, {==}))))
      +h3 = K.bool.case(U32.is_zero(U32.and(mk, 2)), {K.Mem(r3, o) == False{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, ht) :
            {K.Mem(Bool.pick(List<&2, U32>, _, r4, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4)), o) == False{} : Bool}
          h4),
        hf => (
          +hk = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)), U32.is_zero(U32.and(mk, 2)), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(z, 2)), Hs.Tbl.mask(Hp.Tg(m, c)), mk,
              Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk)), hf)
          +hkt = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 2)), U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 2)), Hp.V.tag(t), Hp.Tg(m, c),
              Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etag)), hk)
          +ek = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
            Hp.V.kid(t, 3n), Some{wk.v_kid_term(t, 3n)}, Hp.view.kid(f, x, m, c, d, 3n, t, et, hk), wk.v_kid_some(t, 3n, hkt))
          +ih3 = wk.nonterm_not_in_cells(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), wk.v_kid_term(t, 3n), o, ek, ho)
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), False{}, hf) :
            {K.Mem(Bool.pick(List<&2, U32>, _, r4, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4)), o) == False{} : Bool}
          Equal.trans(Bool, K.Mem(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4), o),
            Bool.or(K.Mem(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), o), K.Mem(r4, o)), False{},
            wk.mem_append(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4, o),
            K.bool.or_f(K.Mem(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), o), K.Mem(r4, o), ih3, h4))))
      +h2 = K.bool.case(U32.is_zero(U32.and(mk, 1)),
        {K.Mem(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3), o) == False{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), True{}, ht) :
            {K.Mem(Bool.pick(List<&2, U32>, _, r3, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3)), o) == False{} : Bool}
          h3),
        hf => (
          +hk = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)), U32.is_zero(U32.and(mk, 1)), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(z, 1)), Hs.Tbl.mask(Hp.Tg(m, c)), mk,
              Equal.sym(U32, mk, Hs.Tbl.mask(Hp.Tg(m, c)), emk)), hf)
          +hkt = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 1)), U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 1)), Hp.V.tag(t), Hp.Tg(m, c),
              Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etag)), hk)
          +ek = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
            Hp.V.kid(t, 2n), Some{wk.v_kid_term(t, 2n)}, Hp.view.kid(f, x, m, c, d, 2n, t, et, hk), wk.v_kid_some(t, 2n, hkt))
          +ih2 = wk.nonterm_not_in_cells(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), wk.v_kid_term(t, 2n), o, ek, ho)
          %Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), False{}, hf) :
            {K.Mem(Bool.pick(List<&2, U32>, _, r3, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3)), o) == False{} : Bool}
          Equal.trans(Bool, K.Mem(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3), o),
            Bool.or(K.Mem(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), o), K.Mem(r3, o)), False{},
            wk.mem_append(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3, o),
            K.bool.or_f(K.Mem(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), o), K.Mem(r3, o), ih2, h3))))
      K.bool.or_f(U32.is_eq(c, o), K.Mem(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3), o), hco, h2)

def wk.v_keep_some(z: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {Hp.V.keep(z, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {r == Some{t} : Maybe<&2, Bk.Term>}:
  match z r:
    case False{} Some{+u}:
      K.bool.case(Hp.V.chk(x, m, c, d, u), {Some{u} == Some{t} : Maybe<&2, Bk.Term>},
        ht => Equal.trans(Maybe<&2, Bk.Term>, Some{u}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.chk(x, m, c, d, u), Some{u}, None{}), Some{t},
          Equal.cong(Bool, Maybe<&2, Bk.Term>, w => Bool.pick(Maybe<&2, Bk.Term>, w, Some{u}, None{}), True{}, Hp.V.chk(x, m, c, d, u),
            Equal.sym(Bool, Hp.V.chk(x, m, c, d, u), True{}, ht)), e),
        hf => (
          +en = Equal.trans(Maybe<&2, Bk.Term>, None{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.chk(x, m, c, d, u), Some{u}, None{}), Some{t},
            Equal.cong(Bool, Maybe<&2, Bk.Term>, w => Bool.pick(Maybe<&2, Bk.Term>, w, Some{u}, None{}), False{}, Hp.V.chk(x, m, c, d, u),
              Equal.sym(Bool, Hp.V.chk(x, m, c, d, u), False{}, hf)), e)
          wk.none_ne_some(Bk.Term, {Some{u} == Some{t} : Maybe<&2, Bk.Term>}, t, en)))
    case True{} _:
      wk.none_ne_some(Bk.Term, {r == Some{t} : Maybe<&2, Bk.Term>}, t, e)
    case False{} None{}:
      wk.none_ne_some(Bk.Term, {None{} == Some{t} : Maybe<&2, Bk.Term>}, t, e)

def wk.v_lab_inv(r: Maybe<&2, List<&2, Word(8n)>>, +j: List<&2, Word(8n)>,
  +e: {Hp.V.lab(r) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>}) -> {r == Some{j} : Maybe<&2, List<&2, Word(8n)>>}:
  match r:
    case Some{+k}:
      +et = wk.some_eq(Bk.Term, Bk.Term.Lab{k}, Bk.Term.Lab{j}, e)
      +ek = Equal.cong(Bk.Term, List<&2, Word(8n)>, z => match z:
        case Bk.Term.Lab{n}:
          n
        case _:
          j, Bk.Term.Lab{k}, Bk.Term.Lab{j}, et)
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, z => Some{z}, k, j, ek)
    case None{}:
      wk.none_ne_some(Bk.Term, {None{} == Some{j} : Maybe<&2, List<&2, Word(8n)>>}, Bk.Term.Lab{j}, e)

def wk.v_mat_inv(r: Maybe<&2, List<&2, Word(8n)>>, a: Maybe<&2, Bk.Term>, b: Maybe<&2, Bk.Term>,
  +k: List<&2, Word(8n)>, +h: Bk.Term, +m0: Bk.Term,
  +e: {Hp.V.mat(r, a, b) == Some{Bk.Term.Mat{k, h, m0}} : Maybe<&2, Bk.Term>}) -> {r == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match r a b:
    case Some{+n} Some{_} Some{_}:
      +et = wk.some_eq(Bk.Term, Bk.Term.Mat{n, Maybe.default(&2, Bk.Term, a, h), Maybe.default(&2, Bk.Term, b, m0)},
        Bk.Term.Mat{k, h, m0}, e)
      +ek = Equal.cong(Bk.Term, List<&2, Word(8n)>, z => match z:
        case Bk.Term.Mat{nm, _, _}:
          nm
        case _:
          k, Bk.Term.Mat{n, Maybe.default(&2, Bk.Term, a, h), Maybe.default(&2, Bk.Term, b, m0)}, Bk.Term.Mat{k, h, m0}, et)
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, z => Some{z}, n, k, ek)
    case None{} _ _:
      wk.none_ne_some(Bk.Term, {None{} == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, Bk.Term.Mat{k, h, m0}, e)
    case Some{_} None{} _:
      wk.none_ne_some(Bk.Term, {r == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, Bk.Term.Mat{k, h, m0}, e)
    case Some{_} Some{_} None{}:
      wk.none_ne_some(Bk.Term, {r == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, Bk.Term.Mat{k, h, m0}, e)

def wk.v_lab_name(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +j: List<&2, Word(8n)>,
  +et: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{j} : Maybe<&2, List<&2, Word(8n)>>}:
  match g:
    case 0n:
      wk.none_ne_some(Bk.Term, {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{j} : Maybe<&2, List<&2, Word(8n)>>}, Bk.Term.Lab{j}, et)
    case 1n+f:
      +eb = wk.v_keep_some(U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
          q => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), q), q => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), q),
          q => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), q)), x, m, c, 0n, Bk.Term.Lab{j}, et)
      +etag = Equal.cong(U32, Nat, z => U32.to_nat(z), Hp.Tg(m, c), 13, Hp.view.tag(1n+f, x, m, c, 0n, Bk.Term.Lab{j}, et))
      +eb13 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.lab(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c))),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
          q => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), q), q => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), q),
          q => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), q)),
        Some{Bk.Term.Lab{j}},
        Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.build(z, x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
          q => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), q), q => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), q),
          q => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), q)), 13n, U32.to_nat(Hp.Tg(m, c)), Equal.sym(Nat, U32.to_nat(Hp.Tg(m, c)), 13n, etag)), eb)
      wk.v_lab_inv(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), j, eb13)

def wk.v_mat_name(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +m0: Bk.Term,
  +et: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Mat{k, h, m0}} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match g:
    case 0n:
      wk.none_ne_some(Bk.Term, {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, Bk.Term.Mat{k, h, m0}, et)
    case 1n+f:
      +eb = wk.v_keep_some(U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
          q => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), q), q => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), q),
          q => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), q)), x, m, c, 0n, Bk.Term.Mat{k, h, m0}, et)
      +etag = Equal.cong(U32, Nat, z => U32.to_nat(z), Hp.Tg(m, c), 14, Hp.view.tag(1n+f, x, m, c, 0n, Bk.Term.Mat{k, h, m0}, et))
      +eb14 = Equal.trans(Maybe<&2, Bk.Term>,
        Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 0n), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), 0n)),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
          q => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), q), q => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), q),
          q => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), q)),
        Some{Bk.Term.Mat{k, h, m0}},
        Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.build(z, x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
          q => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), q), q => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), q),
          q => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), q)), 14n, U32.to_nat(Hp.Tg(m, c)), Equal.sym(Nat, U32.to_nat(Hp.Tg(m, c)), 14n, etag)), eb)
      wk.v_mat_inv(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 0n), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), 0n),
        k, h, m0, eb14)

def wk.name_eq_iff(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c1: U32, +c2: U32, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>,
  +h: Bk.Term, +m0: Bk.Term,
  +e1: {Hp.V.tm(g, x, m, c1, 0n) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>},
  +e2: {Hp.V.tm(g, x, m, c2, 0n) == Some{Bk.Term.Mat{k, h, m0}} : Maybe<&2, Bk.Term>}) ->
  {U32.is_eq(Hp.Fd(2n, m, c1), Hp.Fd(2n, m, c2)) == Sd.Name.is_eq(j, k) : Bool}:
  +n1 = wk.v_lab_name(g, x, m, c1, j, e1)
  +n2 = wk.v_mat_name(g, x, m, c2, k, e2)
  +id1 = wk.u32_eq_ok(Hp.Fd(2n, m, c1), Mc.Img.id(Hp.Cx.ks(x), j, 0), wk.v_chk_leaf(x, m, c1, 0n, Bk.Term.Lab{j}, Hp.view.chk(g, x, m, c1, 0n, Bk.Term.Lab{j}, e1)))
  +id2 = wk.u32_eq_ok(Hp.Fd(2n, m, c2), Mc.Img.id(Hp.Cx.ks(x), k, 0), wk.v_chk_leaf(x, m, c2, 0n, Bk.Term.Mat{k, h, m0}, Hp.view.chk(g, x, m, c2, 0n, Bk.Term.Mat{k, h, m0}, e2)))
  K.bool.case(U32.is_eq(Hp.Fd(2n, m, c1), Hp.Fd(2n, m, c2)),
    {U32.is_eq(Hp.Fd(2n, m, c1), Hp.Fd(2n, m, c2)) == Sd.Name.is_eq(j, k) : Bool},
    ht => (
      +ef = wk.u32_eq_ok(Hp.Fd(2n, m, c1), Hp.Fd(2n, m, c2), ht)
      +ejk = wk.some_eq(List<&2, Word(8n)>, j, k,
        Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Some{j}, Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c1)), Some{k},
          Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c1)), Some{j}, n1),
          Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c1)), Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c2)), Some{k},
            Equal.cong(U32, Maybe<&2, List<&2, Word(8n)>>, z => Hp.V.name(Hp.Cx.ks(x), z), Hp.Fd(2n, m, c1), Hp.Fd(2n, m, c2), ef), n2)))
      Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m, c1), Hp.Fd(2n, m, c2)), True{}, Sd.Name.is_eq(j, k), ht,
        Equal.sym(Bool, Sd.Name.is_eq(j, k), True{},
          (%ejk : {Sd.Name.is_eq(j, _) == True{} : Bool}; wk.name_eq_refl(j))))),
    hf => K.bool.case(Sd.Name.is_eq(j, k), {U32.is_eq(Hp.Fd(2n, m, c1), Hp.Fd(2n, m, c2)) == Sd.Name.is_eq(j, k) : Bool},
      ht2 => (
        +ejk = wk.name_eq_ok(j, k, ht2)
        +ef = Equal.trans(U32, Hp.Fd(2n, m, c1), Mc.Img.id(Hp.Cx.ks(x), j, 0), Hp.Fd(2n, m, c2), id1,
          Equal.trans(U32, Mc.Img.id(Hp.Cx.ks(x), j, 0), Mc.Img.id(Hp.Cx.ks(x), k, 0), Hp.Fd(2n, m, c2),
            Equal.cong(List<&2, Word(8n)>, U32, z => Mc.Img.id(Hp.Cx.ks(x), z, 0), j, k, ejk),
            Equal.sym(U32, Hp.Fd(2n, m, c2), Mc.Img.id(Hp.Cx.ks(x), k, 0), id2)))
        K.bool.tf2({U32.is_eq(Hp.Fd(2n, m, c1), Hp.Fd(2n, m, c2)) == Sd.Name.is_eq(j, k) : Bool},
          U32.is_eq(Hp.Fd(2n, m, c1), Hp.Fd(2n, m, c2)),
          Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m, c1), Hp.Fd(2n, m, c2)), U32.is_eq(Hp.Fd(2n, m, c2), Hp.Fd(2n, m, c2)), True{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(2n, m, c2)), Hp.Fd(2n, m, c1), Hp.Fd(2n, m, c2), ef),
            wk.u32_eq_refl(Hp.Fd(2n, m, c2))), hf)),
      hf2 => Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m, c1), Hp.Fd(2n, m, c2)), False{}, Sd.Name.is_eq(j, k), hf,
        Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, hf2))))

def R.walk.spec(x, st, L, rs, fs, chs, tc, tt, ca, xs, hs, hw, hb):
  ?TODO
