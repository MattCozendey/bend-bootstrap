# compiler: layer B4, the proof of unpack.spec
# ============================================
#
# FN.unpack_pair: one switch on the source's tag (T.tup, T.word, T.u32, T.nat,
# T.con, or no pair), run in its own frame. Sections 1 to 3 are the frame,
# switch, make, inc and node lemmas of routines/walk.bend (prefix up.).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../../Cir/simulation_numbers.bend as Z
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
import ../../Codegen/sem_prims.bend as SP

def up.pair_elim(-A: Data, -B: Data, -R: Type, p: A & B, k: @+a: A -> @+b: B -> R) -> R:
  match p:
    case Tuple{+a, +b}:
      k(a, b)

def up.pair_t_elim(-A: Data, -B: Type, -R: Type, p: A & B, k: @+a: A -> B -> R) -> R:
  match p:
    case Tuple{+a, b}:
      k(a, b)

def up.pair_tt_elim(-A: Type, -B: Type, -R: Type, p: A & B, k: A -> B -> R) -> R:
  match p:
    case Tuple{a, b}:
      k(a, b)

def up.sig_data_elim(-A: Data, -P: @-x:A -> Data, -R: Type, p: &x:A -> P(x),
  k: @+a: A -> @+b: P(a) -> R) -> R:
  match p:
    case Tuple{+a, b}:
      +b2 = {b : P(a)}
      k(a, b2)

# =============================================================================
# Section 1: Basic Bool, Nat, U32, List, with_regs, Tot/WP, Switch, Call
# =============================================================================

def up.fromT(b: Bool, h: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, h)

def up.or_elim(a: Bool, b: Bool, -G: Type, +h: {Bool.or(a, b) == True{} : Bool},
  fa: @+ha: {a == True{} : Bool} -> G, fb: @+hb: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      fa({==})
    case False{}:
      fb(h)

def up.or_fl(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      h

def up.or_fr(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.bool.tf({b == False{} : Bool}, h)

def up.not_f_inv(a: Bool, +h: {Bool.not(a) == False{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.bool.tf({False{} == True{} : Bool}, h)

def up.beq_ok(a: Bool, b: Bool, +h: {Hp.V.beq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.bool.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)

def up.beq_refl(a: Bool) -> {Hp.V.beq(a, a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def up.some_eq(-A: Data, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, a), Some{a}, Some{b}, e)

def up.none_ne_some(-A: Data, -G: Type, +a: A, +e: {None{} == Some{a} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%e : K.maybe.T(A, _); Unit{}))

def up.and_r_true(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def up.or_r_false(b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# Nat helpers
# -----------

def up.nat_le_refl(+a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  up.fromT(Nat.is_le(a, a), N.le_refl(a))

def up.nat_le_trans(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool},
  +h2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  up.fromT(Nat.is_le(a, c), N.le_trans(a, b, c, N.toLe(a, b, h1), N.toLe(b, c, h2)))

def up.nat_add_1(+a: Nat) -> {Nat.add(a, 1n) == 1n+a : Nat}:
  Equal.trans(Nat, Nat.add(a, 1n), 1n+Nat.add(a, 0n), 1n+a, N.add_succ_r(a, 0n),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(a, 0n), a, N.add_zero(a)))

def up.nat_add_2(+a: Nat) -> {Nat.add(a, 2n) == 2n+a : Nat}:
  Equal.trans(Nat, Nat.add(a, 2n), 1n+Nat.add(a, 1n), 2n+a, N.add_succ_r(a, 1n),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(a, 1n), 1n+a, up.nat_add_1(a)))

def up.nat_add_le_l(+a: Nat, +b: Nat, +c: Nat, h: N.Le(a, b)) -> N.Le(Nat.add(a, c), Nat.add(b, c)):
  N.add_mono(a, b, c, c, h, N.le_refl(c))

def up.nat_add_le_r(+a: Nat, +b: Nat, +c: Nat, h: N.Le(b, c)) -> N.Le(Nat.add(a, b), Nat.add(a, c)):
  N.add_mono(a, a, b, c, N.le_refl(a), h)

def up.nat_mul2_add(+a: Nat, +b: Nat) -> {Nat.mul(2n, Nat.add(a, b)) == Nat.add(Nat.mul(2n, a), Nat.mul(2n, b)) : Nat}:
  +ea = Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(a, 0n), a, N.add_zero(a))
  +eb = Equal.cong(Nat, Nat, z => Nat.add(b, z), Nat.add(b, 0n), b, N.add_zero(b))
  +eab = Equal.cong(Nat, Nat, z => Nat.add(Nat.add(a, b), z), Nat.add(Nat.add(a, b), 0n), Nat.add(a, b), N.add_zero(Nat.add(a, b)))
  +s1 = Z.add.assoc(a, b, Nat.add(a, b))
  +s2 = Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(b, Nat.add(a, b)), Nat.add(Nat.add(b, a), b),
    Equal.sym(Nat, Nat.add(Nat.add(b, a), b), Nat.add(b, Nat.add(a, b)), Z.add.assoc(b, a, b)))
  +s3 = Equal.cong(Nat, Nat, z => Nat.add(a, Nat.add(z, b)), Nat.add(b, a), Nat.add(a, b), Z.add.comm(b, a))
  +s4 = Equal.cong(Nat, Nat, z => Nat.add(a, z), Nat.add(Nat.add(a, b), b), Nat.add(a, Nat.add(b, b)), Z.add.assoc(a, b, b))
  +s5 = Equal.sym(Nat, Nat.add(Nat.add(a, a), Nat.add(b, b)), Nat.add(a, Nat.add(a, Nat.add(b, b))), Z.add.assoc(a, a, Nat.add(b, b)))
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

def up.nat_mul_le_r.go(+k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> N.Le(Nat.mul(k, a), Nat.mul(k, b)):
  match k:
    case 0n:
      Unit{}
    case 1n+p:
      N.add_mono(a, b, Nat.mul(p, a), Nat.mul(p, b), N.toLe(a, b, h), up.nat_mul_le_r.go(p, a, b, h))

def up.nat_mul_le_r(+k: Nat, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(Nat.mul(k, a), Nat.mul(k, b)):
  up.nat_mul_le_r.go(k, a, b, up.fromT(Nat.is_le(a, b), h))

def up.nat_max_l(+a: Nat, +b: Nat) -> N.Le(a, Nat.max(a, b)):
  match a b:
    case 0n _:
      N.le_zero(b)
    case 1n+p 0n:
      N.le_refl(p)
    case 1n+p 1n+q:
      up.nat_max_l(p, q)

def up.nat_max_r(+a: Nat, +b: Nat) -> N.Le(b, Nat.max(a, b)):
  match a b:
    case 0n _:
      N.le_refl(b)
    case 1n+p 0n:
      Unit{}
    case 1n+p 1n+q:
      up.nat_max_r(p, q)

def up.nat_max_lub.go(+a: Nat, +b: Nat, +c: Nat, +ha: {Nat.is_le(a, c) == True{} : Bool},
  +hb: {Nat.is_le(b, c) == True{} : Bool}) -> N.Le(Nat.max(a, b), c):
  match a b:
    case 0n _:
      N.toLe(b, c, hb)
    case 1n+p 0n:
      N.toLe(1n+p, c, ha)
    case 1n+p 1n+q:
      match c:
        case 0n:
          K.bool.ff(N.Le(1n+Nat.max(p, q), 0n), ha)
        case 1n+r:
          up.nat_max_lub.go(p, q, r, ha, hb)

def up.nat_max_lub(+a: Nat, +b: Nat, +c: Nat, ha: N.Le(a, c), hb: N.Le(b, c)) -> N.Le(Nat.max(a, b), c):
  up.nat_max_lub.go(a, b, c, up.fromT(Nat.is_le(a, c), ha), up.fromT(Nat.is_le(b, c), hb))

def up.nat_sub_zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def up.nat_sub_self(a: Nat) -> {Nat.sub(a, a) == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      up.nat_sub_self(p)

def up.nat_sub_le(+a: Nat, +b: Nat) -> N.Le(Nat.sub(a, b), a):
  match a b:
    case 0n _:
      Unit{}
    case 1n+p 0n:
      N.le_refl(p)
    case 1n+p 1n+q:
      N.le_succ(Nat.sub(p, q), p, up.nat_sub_le(p, q))

def up.nat_sub_succ_l(+a: Nat, +b: Nat, h: N.Le(a, b)) -> {Nat.sub(1n+b, a) == 1n+Nat.sub(b, a) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({Nat.sub(0n, p) == 1n+0n : Nat}, h)
    case 1n+p 1n+q:
      up.nat_sub_succ_l(p, q, h)

def up.nat_lt_of_le_succ(a: Nat, b: Nat, h: N.Le(1n+a, b)) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 1n+p 1n+q:
      up.nat_lt_of_le_succ(p, q, h)

def up.nat_le_succ_of_lt(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      K.bool.ff(N.Le(1n, 0n), h)
    case 0n 1n+q:
      N.le_zero(q)
    case 1n+p 0n:
      K.bool.ff(N.Le(2n+p, 0n), h)
    case 1n+p 1n+q:
      up.nat_le_succ_of_lt(p, q, h)

def up.nat_lt_f_le(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == False{} : Bool}) -> N.Le(b, a):
  match a b:
    case 0n 0n:
      Unit{}
    case 0n 1n+q:
      K.bool.tf(N.Le(1n+q, 0n), h)
    case 1n+p 0n:
      Unit{}
    case 1n+p 1n+q:
      up.nat_lt_f_le(p, q, h)

def up.nat_lt_0_f(k: Nat) -> {Nat.is_lt(k, 0n) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def up.nat_is_eq_sym_f(a: Nat, b: Nat, +h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      up.nat_is_eq_sym_f(p, q, h)

def up.nat_lt_of_le_ne(a: Nat, b: Nat, +hle: {Nat.is_le(a, b) == True{} : Bool}, +hne: {Nat.is_eq(a, b) == False{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.bool.tf({False{} == True{} : Bool}, hne)
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      K.bool.ff({False{} == True{} : Bool}, hle)
    case 1n+p 1n+q:
      up.nat_lt_of_le_ne(p, q, hle, hne)

def up.nat_sub_succ_pred(r: Nat, i: Nat, +hlt: {Nat.is_lt(i, r) == True{} : Bool}) ->
  {Nat.sub(r, i) == 1n+Nat.sub(r, 1n+i) : Nat}:
  match r i:
    case 0n _:
      K.bool.ff({0n == 1n : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(i, 0n), True{}, Equal.sym(Bool, Nat.is_lt(i, 0n), False{}, up.nat_lt_0_f(i)), hlt))
    case 1n+p 0n:
      Equal.cong(Nat, Nat, z => 1n+z, p, Nat.sub(p, 0n), Equal.sym(Nat, Nat.sub(p, 0n), p, up.nat_sub_zero(p)))
    case 1n+p 1n+q:
      up.nat_sub_succ_pred(p, q, hlt)

# U32 helpers
# -----------

def up.rel_eq(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), +e: {Cmp.is_eq(c) == True{} : Bool}) -> {x == y : Nat}:
  match c:
    case LT{}:
      K.bool.ff({x == y : Nat}, e)
    case EQ{}:
      h
    case GT{}:
      K.bool.ff({x == y : Nat}, e)

def up.rel_of_eq(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), +e: {x == y : Nat}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, e), h)))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_rw_r(1n+y, x, y, e, h)))

def up.u32_eq_ok(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  +en = up.rel_eq(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)
  Equal.trans(U32, a, U32.from_nat(U32.to_nat(a)), b,
    Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, Z.from.to(a)),
    Equal.trans(U32, U32.from_nat(U32.to_nat(a)), U32.from_nat(U32.to_nat(b)), b,
      Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(a), U32.to_nat(b), en), Z.from.to(b)))

def up.u32_eq_of_nat_eq(+a: U32, +b: U32, +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  up.u32_eq_ok(a, b, up.rel_of_eq(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e))

def up.u32_eq_refl(+a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  up.rel_of_eq(U32.cmp(a, a), U32.to_nat(a), U32.to_nat(a), N.U32.rel(a, a), {==})

def up.u32_eq_sym(+a: U32, +b: U32) -> {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool}:
  K.bool.case(U32.is_eq(a, b), {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool},
    ht => (
      +e = up.u32_eq_ok(a, b, ht)
      %e : {U32.is_eq(a, _) == U32.is_eq(_, a) : Bool}
      {==}),
    hf => K.bool.case(U32.is_eq(b, a), {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool},
      ht2 => (
        +e = up.u32_eq_ok(b, a, ht2)
        K.bool.tf2({U32.is_eq(a, b) == U32.is_eq(b, a) : Bool}, U32.is_eq(a, b),
          Equal.trans(Bool, U32.is_eq(a, b), U32.is_eq(b, b), True{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, b), a, b, Equal.sym(U32, b, a, e)), up.u32_eq_refl(b)), hf)),
      hf2 => Equal.trans(Bool, U32.is_eq(a, b), False{}, U32.is_eq(b, a), hf, Equal.sym(Bool, U32.is_eq(b, a), False{}, hf2))))

def up.u32_ne_sym(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(b, a), U32.is_eq(a, b), False{}, Equal.sym(Bool, U32.is_eq(a, b), U32.is_eq(b, a), up.u32_eq_sym(a, b)), h)

def up.u32_le_refl(+a: U32) -> {U32.is_le(a, a) == True{} : Bool}:
  Z.le.to(a, a, N.le_refl(U32.to_nat(a)))

def up.u32_ne_of_lt(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  K.bool.case(U32.is_eq(a, b), {U32.is_eq(a, b) == False{} : Bool},
    ht => (
      +e = up.u32_eq_ok(a, b, ht)
      +h1 = Z.lt.of(a, b, h)
      Empty.absurd({U32.is_eq(a, b) == False{} : Bool},
        N.not_succ_le(U32.to_nat(a), N.le_rw_r(1n+U32.to_nat(a), U32.to_nat(b), U32.to_nat(a),
          Equal.cong(U32, Nat, z => U32.to_nat(z), b, a, Equal.sym(U32, a, b, e)), h1)))),
    hf => hf)

def up.cmp_lt_f_nat(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), +e: {Cmp.is_lt(c) == False{} : Bool}) -> N.Le(y, x):
  match c:
    case LT{}:
      K.bool.tf(N.Le(y, x), e)
    case EQ{}:
      N.le_rw_r(y, y, x, Equal.sym(Nat, x, y, r), N.le_refl(y))
    case GT{}:
      N.weaken(y, x, r)

def up.u32_lt_f_nat(+a: U32, +b: U32, +e: {U32.is_lt(a, b) == False{} : Bool}) -> N.Le(U32.to_nat(b), U32.to_nat(a)):
  up.cmp_lt_f_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

def up.word_has_zero(+n: Nat, w: Word(n)) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      match w:
        case WCon{False{}, _}:
          True{}
        case WCon{True{}, wt}:
          up.word_has_zero(p, wt)

def up.word_inc_nat_hz(+n: Nat, w: Word(n), +hz: {up.word_has_zero(n, w) == True{} : Bool}) ->
  {Word.to_nat(n, Word.inc(n, w)) == 1n+Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      K.bool.ff({Word.to_nat(0n, Word.inc(0n, w)) == 1n+Word.to_nat(0n, w) : Nat}, hz)
    case 1n+p:
      match w:
        case WCon{False{}, _}:
          {==}
        case WCon{True{}, +wt}:
          %Equal.sym(Nat, Word.to_nat(p, Word.inc(p, wt)), 1n+Word.to_nat(p, wt), up.word_inc_nat_hz(p, wt, hz)) :
            {Nat.double(_) == 2n+Nat.double(Word.to_nat(p, wt)) : Nat}
          {==}

def up.cmp_fin_lt_true(ub: Bool, c: Cmp, +h: {Cmp.is_lt(Word.cmp.fin(True{}, ub, c)) == True{} : Bool}) ->
  {Cmp.is_lt(c) == True{} : Bool}:
  match ub c:
    case _ LT{}:
      {==}
    case False{} EQ{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case True{} EQ{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case _ GT{}:
      K.bool.ff({False{} == True{} : Bool}, h)

def up.word_lt_hz(+n: Nat, w: Word(n), u: Word(n), +h: {Cmp.is_lt(Word.cmp(n, w, u)) == True{} : Bool}) ->
  {up.word_has_zero(n, w) == True{} : Bool}:
  match n:
    case 0n:
      match w u:
        case WNil{} WNil{}:
          K.bool.ff({False{} == True{} : Bool}, h)
    case 1n+p:
      match w u:
        case WCon{False{}, _} _:
          {==}
        case WCon{True{}, +wt} WCon{ub, +ut}:
          up.word_lt_hz(p, wt, ut, up.cmp_fin_lt_true(ub, Word.cmp(p, wt, ut), h))

def up.cmp_fin_le_true(ub: Bool, c: Cmp, -G: Type, +h: {Cmp.is_le(Word.cmp.fin(True{}, ub, c)) == True{} : Bool},
  flt: @+hlt: {Cmp.is_lt(c) == True{} : Bool} -> G,
  feq: @+heq: {Cmp.is_eq(c) == True{} : Bool} -> @+hub: {ub == True{} : Bool} -> G) -> G:
  match ub c:
    case _ LT{}:
      flt({==})
    case True{} EQ{}:
      feq({==}, {==})
    case False{} EQ{}:
      K.bool.ff(G, h)
    case _ GT{}:
      K.bool.ff(G, h)

def up.word_eq_of_cmp(+n: Nat, +w: Word(n), +u: Word(n), +h: {Cmp.is_eq(Word.cmp(n, w, u)) == True{} : Bool}) ->
  {w == u : Word(n)}:
  +en = up.rel_eq(Word.cmp(n, w, u), Word.to_nat(n, w), Word.to_nat(n, u), N.Word.rel(n, w, u), h)
  Equal.trans(Word(n), w, Z.W.fromn(n, Word.to_nat(n, w)), u,
    Equal.sym(Word(n), Z.W.fromn(n, Word.to_nat(n, w)), w, Z.fromn.to(n, w)),
    Equal.trans(Word(n), Z.W.fromn(n, Word.to_nat(n, w)), Z.W.fromn(n, Word.to_nat(n, u)), u,
      Equal.cong(Nat, Word(n), z => Z.W.fromn(n, z), Word.to_nat(n, w), Word.to_nat(n, u), en), Z.fromn.to(n, u)))

def up.word_le_hz(+n: Nat, w: Word(n), u: Word(n), +hle: {Cmp.is_le(Word.cmp(n, w, u)) == True{} : Bool},
  +hu: {up.word_has_zero(n, u) == True{} : Bool}) -> {up.word_has_zero(n, w) == True{} : Bool}:
  match n:
    case 0n:
      K.bool.ff({up.word_has_zero(0n, w) == True{} : Bool}, hu)
    case 1n+p:
      match w u:
        case WCon{False{}, _} _:
          {==}
        case WCon{True{}, +wt} WCon{ub, +ut}:
          up.cmp_fin_le_true(ub, Word.cmp(p, wt, ut), {up.word_has_zero(p, wt) == True{} : Bool}, hle,
            hlt => up.word_lt_hz(p, wt, ut, hlt),
            heq => hub => (
              +eq = up.word_eq_of_cmp(p, wt, ut, heq)
              +hut = Equal.trans(Bool, up.word_has_zero(p, ut), up.word_has_zero(1n+p, WCon{ub, ut}), True{},
                Equal.cong(Bool, Bool, z => up.word_has_zero(1n+p, WCon{z, ut}), True{}, ub, Equal.sym(Bool, ub, True{}, hub)), hu)
              Equal.trans(Bool, up.word_has_zero(p, wt), up.word_has_zero(p, ut), True{},
                Equal.cong(Word(p), Bool, z => up.word_has_zero(p, z), wt, ut, eq), hut)))

def up.u32_bits(x: U32) -> Word(32n):
  match x:
    case U32{w}:
      w

def up.u32_inc_nat_lt.go(a: U32, b: U32, +hlt: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a b:
    case U32{+wa} U32{+wb}:
      up.word_inc_nat_hz(32n, wa, up.word_lt_hz(32n, wa, wb, hlt))

def up.u32_inc_nat_lt(+a: U32, +b: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  up.u32_inc_nat_lt.go(a, b, Z.lt.to(a, b, h))

def up.u32_add_one(+a: U32) -> {U32.add(a, 1) == U32.inc(a) : U32}:
  Equal.trans(U32, U32.add(a, 1), U32.add(1, a), U32.inc(a), U32.add_comm(a, 1),
    Equal.trans(U32, U32.add(U32.inc(0), a), U32.inc(U32.add(0, a)), U32.inc(a),
      Z.inc.add(0, a), Equal.cong(U32, U32, z => U32.inc(z), U32.add(0, a), a, Z.zero.add(a))))

def up.u32_inc_nat_cap(a: U32, +hcap: {U32.is_le(a, 268435456) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a:
    case U32{+w}:
      up.word_inc_nat_hz(32n, w, up.word_le_hz(32n, w, up.u32_bits(268435456), hcap, {==}))

def up.u32_inc_nat_hz(a: U32, +hz: {up.word_has_zero(32n, up.u32_bits(a)) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a:
    case U32{+w}:
      up.word_inc_nat_hz(32n, w, hz)

def up.from_nat_to_nat(+n: Nat, +b: U32, +h: N.Le(n, U32.to_nat(b))) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +ep = up.from_nat_to_nat(p, b, N.weaken(p, U32.to_nat(b), h))
      +hp = N.le_rw_l(1n+p, 1n+U32.to_nat(U32.from_nat(p)), U32.to_nat(b),
        Equal.cong(Nat, Nat, z => 1n+z, p, U32.to_nat(U32.from_nat(p)), Equal.sym(Nat, U32.to_nat(U32.from_nat(p)), p, ep)), h)
      Equal.trans(Nat, U32.to_nat(U32.inc(U32.from_nat(p))), 1n+U32.to_nat(U32.from_nat(p)), 1n+p,
        up.u32_inc_nat_lt(U32.from_nat(p), b, hp), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(U32.from_nat(p)), p, ep))

def up.u32_zero_to_u32(b: Bool) -> {U32.is_zero(Bool.to_u32(b)) == Bool.not(b) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def up.word_all_ones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, up.word_all_ones(p)}

def up.word_and_ones(+n: Nat, w: Word(n)) -> {Word.and(n, w, up.word_all_ones(n)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, +wt}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, up.word_all_ones(p)), wt, up.word_and_ones(p, wt))
        case WCon{True{}, +wt}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.and(p, wt, up.word_all_ones(p)), wt, up.word_and_ones(p, wt))

def up.u32_and_ones(a: U32) -> {U32.and(a, 4294967295) == a : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, up.word_all_ones(32n)), w, up.word_and_ones(32n, w))

def up.pick_val(b: Bool, +va: U32, +vb: U32) ->
  {U32.or(U32.and(va, U32.sub(0, Bool.to_u32(b))), U32.and(vb, U32.sub(Bool.to_u32(b), 1))) == Bool.pick(U32, b, va, vb) : U32}:
  match b:
    case True{}:
      Equal.trans(U32, U32.or(U32.and(va, 4294967295), U32.and(vb, 0)), U32.or(va, 0), va,
        Equal.trans(U32, U32.or(U32.and(va, 4294967295), U32.and(vb, 0)), U32.or(va, U32.and(vb, 0)), U32.or(va, 0),
          Equal.cong(U32, U32, z => U32.or(z, U32.and(vb, 0)), U32.and(va, 4294967295), va, up.u32_and_ones(va)),
          Equal.cong(U32, U32, z => U32.or(va, z), U32.and(vb, 0), 0, Hs.mask.and_zero(vb))),
        Hs.mask.or_zero(va))
    case False{}:
      Equal.trans(U32, U32.or(U32.and(va, 0), U32.and(vb, 4294967295)), U32.or(0, vb), vb,
        Equal.trans(U32, U32.or(U32.and(va, 0), U32.and(vb, 4294967295)), U32.or(0, U32.and(vb, 4294967295)), U32.or(0, vb),
          Equal.cong(U32, U32, z => U32.or(z, U32.and(vb, 4294967295)), U32.and(va, 0), 0, Hs.mask.and_zero(va)),
          Equal.cong(U32, U32, z => U32.or(0, z), U32.and(vb, 4294967295), vb, up.u32_and_ones(vb))),
        Hs.mask.zero_or(vb))

def up.mb_is_some(m: Maybe<&2, U32>, +v: U32, +h: {I.Mb.is(m, v) == True{} : Bool}) -> {m == Some{v} : Maybe<&2, U32>}:
  match m:
    case Some{+u}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, u, v, up.u32_eq_ok(u, v, h))
    case None{}:
      K.bool.ff({None{} == Some{v} : Maybe<&2, U32>}, h)

def up.mb_is_of(+m: Maybe<&2, U32>, +v: U32, +e: {m == Some{v} : Maybe<&2, U32>}) -> {I.Mb.is(m, v) == True{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, m, Some{v}, e) : {I.Mb.is(_, v) == True{} : Bool}
  up.u32_eq_refl(v)

def up.st_reg_of(+st: Cr.Cir.State, +r: Nat, +v: U32, +e: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {Lg.St.reg(st, r) == v : U32}:
  Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Lg.Reg(st, r), Some{v}, e)

def up.v_is_some(r: Maybe<&2, Bk.Term>, +t: Bk.Term, +h: {Hp.V.is(r, t) == True{} : Bool}) -> {r == Some{t} : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+u}:
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h))
    case None{}:
      K.bool.ff({None{} == Some{t} : Maybe<&2, Bk.Term>}, h)

def up.v_is_of(+r: Maybe<&2, Bk.Term>, +t: Bk.Term, +e: {r == Some{t} : Maybe<&2, Bk.Term>}) -> {Hp.V.is(r, t) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Bk.Term>, r, Some{t}, e) : {Hp.V.is(_, t) == True{} : Bool}
  C.term.is_eq_refl(t)

def up.byte_eq_refl(+b: Word(8n)) -> {Sd.Byte.is_eq(b, b) == True{} : Bool}:
  up.rel_of_eq(Word.cmp(8n, b, b), Word.to_nat(8n, b), Word.to_nat(8n, b), N.Word.rel(8n, b, b), {==})

def up.byte_eq_ok(+a: Word(8n), +b: Word(8n), +h: {Sd.Byte.is_eq(a, b) == True{} : Bool}) -> {a == b : Word(8n)}:
  +en = up.rel_eq(Word.cmp(8n, a, b), Word.to_nat(8n, a), Word.to_nat(8n, b), N.Word.rel(8n, a, b), h)
  Equal.trans(Word(8n), a, Z.W.fromn(8n, Word.to_nat(8n, a)), b,
    Equal.sym(Word(8n), Z.W.fromn(8n, Word.to_nat(8n, a)), a, Z.fromn.to(8n, a)),
    Equal.trans(Word(8n), Z.W.fromn(8n, Word.to_nat(8n, a)), Z.W.fromn(8n, Word.to_nat(8n, b)), b,
      Equal.cong(Nat, Word(8n), z => Z.W.fromn(8n, z), Word.to_nat(8n, a), Word.to_nat(8n, b), en), Z.fromn.to(8n, b)))

def up.name_eq_ok(xs: List<&2, Word(8n)>, ys: List<&2, Word(8n)>, +h: {Sd.Name.is_eq(xs, ys) == True{} : Bool}) ->
  {xs == ys : List<&2, Word(8n)>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Con{+a, +ar} Con{+b, +br}:
      +e1 = up.byte_eq_ok(a, b, K.bool.and_l(Sd.Byte.is_eq(a, b), Sd.Name.is_eq(ar, br), h))
      +e2 = up.name_eq_ok(ar, br, K.bool.and_r(Sd.Byte.is_eq(a, b), Sd.Name.is_eq(ar, br), h))
      %e1 : {Con{a, ar} == Con{_, br} : List<&2, Word(8n)>}
      %e2 : {Con{a, ar} == Con{a, _} : List<&2, Word(8n)>}
      {==}
    case Nil{} Con{_, _}:
      K.bool.ff({Nil{} == ys : List<&2, Word(8n)>}, h)
    case Con{_, _} Nil{}:
      K.bool.ff({xs == Nil{} : List<&2, Word(8n)>}, h)

def up.name_eq_refl(bs: List<&2, Word(8n)>) -> {Sd.Name.is_eq(bs, bs) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      K.bool.and_i(Sd.Byte.is_eq(b, b), Sd.Name.is_eq(rest, rest), up.byte_eq_refl(b), up.name_eq_refl(rest))

def up.quan_eq_refl(q: Bk.Quan) -> {C.Quan.is_eq(q, q) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def up.ag_eq_refl(a: A.Ag) -> {R.Ag.is_eq(a, a) == True{} : Bool}:
  match a:
    case A.Ag{+q, +k, +t}:
      K.bool.and_i(C.Quan.is_eq(q, q) && Hp.V.beq(k, k), C.Term.is_eq(t, t),
        K.bool.and_i(C.Quan.is_eq(q, q), Hp.V.beq(k, k), up.quan_eq_refl(q), up.beq_refl(k)),
        C.term.is_eq_refl(t))

def up.ags_eq_refl(as: List<&2, A.Ag>) -> {R.Ags.is_eq(as, as) == True{} : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.and_i(R.Ag.is_eq(a, a), R.Ags.is_eq(rest, rest), up.ag_eq_refl(a), up.ags_eq_refl(rest))

# List, Mem, Cells, and with_regs helpers
# ---------------------------------------

def up.append_nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z}, List.append(&2, A, rest, Nil{}), rest, up.append_nil(A, rest))

def up.append_assoc(-A: Data, xs: List<&2, A>, ys: List<&2, A>, zs: List<&2, A>) ->
  {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z},
        List.append(&2, A, List.append(&2, A, rest, ys), zs), List.append(&2, A, rest, List.append(&2, A, ys, zs)),
        up.append_assoc(A, rest, ys, zs))

def up.len_append(-A: Data, xs: List<&2, A>, ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.append(&2, A, rest, ys)),
        Nat.add(List.length(&2, A, rest), List.length(&2, A, ys)), up.len_append(A, rest, ys))

def up.mem_append(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32) ->
  {K.Mem(List.append(&2, U32, xs, ys), c) == Bool.or(K.Mem(xs, c), K.Mem(ys, c)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      +ih = up.mem_append(rest, ys, c)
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

def up.mem_append_l(+xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32, +h: {K.Mem(xs, c) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, xs, ys), c) == True{} : Bool}:
  Equal.trans(Bool, K.Mem(List.append(&2, U32, xs, ys), c), Bool.or(K.Mem(xs, c), K.Mem(ys, c)), True{},
    up.mem_append(xs, ys, c), K.bool.or_l(K.Mem(xs, c), K.Mem(ys, c), h))

def up.mem_append_r(+xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32, +h: {K.Mem(ys, c) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, xs, ys), c) == True{} : Bool}:
  Equal.trans(Bool, K.Mem(List.append(&2, U32, xs, ys), c), Bool.or(K.Mem(xs, c), K.Mem(ys, c)), True{},
    up.mem_append(xs, ys, c), K.bool.or_r(K.Mem(xs, c), K.Mem(ys, c), h))

def up.cells_get_set_same(+m: Cr.Cir.Cells, +c: U32, +v: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), c) == v : Cr.Cir.Cell}:
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), c),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(c, c), v, Cr.Cir.Cells.get(m, c)), v,
    Lg.cells.get_set(m, c, v, c),
    Equal.cong(Bool, Cr.Cir.Cell, z => Bool.pick(Cr.Cir.Cell, z, v, Cr.Cir.Cells.get(m, c)), U32.is_eq(c, c), True{}, up.u32_eq_refl(c)))

def up.cells_get_set_ne(+m: Cr.Cir.Cells, +c: U32, +v: Cr.Cir.Cell, +j: U32, +hn: {U32.is_eq(c, j) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), j) == Cr.Cir.Cells.get(m, j) : Cr.Cir.Cell}:
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), j),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(c, j), v, Cr.Cir.Cells.get(m, j)), Cr.Cir.Cells.get(m, j),
    Lg.cells.get_set(m, c, v, j),
    Equal.cong(Bool, Cr.Cir.Cell, z => Bool.pick(Cr.Cir.Cell, z, v, Cr.Cir.Cells.get(m, j)), U32.is_eq(c, j), False{}, hn))

def up.fd_store_same(+m: Cr.Cir.Cells, +k: Nat, +c: U32, +v: U32, +j: Nat,
  +hk: {Nat.is_le(k, 3n) == True{} : Bool}, +hj: {Nat.is_le(j, 3n) == True{} : Bool}) ->
  {Hp.Fd(j, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), c) ==
    Bool.pick(U32, Nat.is_eq(k, j), v, Hp.Fd(j, m, c)) : U32}:
  Equal.trans(U32, Hp.Fd(j, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), c),
    Cr.Cir.Cell.get(j, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)),
    Bool.pick(U32, Nat.is_eq(k, j), v, Hp.Fd(j, m, c)),
    Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(j, z),
      Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), c),
      Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v),
      up.cells_get_set_same(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v))),
    Lg.cell.get_set(k, Cr.Cir.Cells.get(m, c), v, j, hk, hj))

def up.fd_store_ne(+m: Cr.Cir.Cells, +k: Nat, +c: U32, +v: U32, +j: Nat, +o: U32, +hn: {U32.is_eq(c, o) == False{} : Bool}) ->
  {Hp.Fd(j, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), o) == Hp.Fd(j, m, o) : U32}:
  Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(j, z),
    Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), o),
    Cr.Cir.Cells.get(m, o),
    up.cells_get_set_ne(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v), o, hn))

def up.fd_store_other_field(+m: Cr.Cir.Cells, +k: Nat, +c: U32, +v: U32, +j: Nat, +o: U32,
  +hk: {Nat.is_le(k, 3n) == True{} : Bool}, +hj: {Nat.is_le(j, 3n) == True{} : Bool},
  +hne: {Nat.is_eq(k, j) == False{} : Bool}) ->
  {Hp.Fd(j, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), o) == Hp.Fd(j, m, o) : U32}:
  K.bool.case(U32.is_eq(c, o),
    {Hp.Fd(j, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), o) == Hp.Fd(j, m, o) : U32},
    ht => (
      +ec = up.u32_eq_ok(c, o, ht)
      %ec : {Hp.Fd(j, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), _) == Hp.Fd(j, m, _) : U32}
      Equal.trans(U32, Hp.Fd(j, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), c),
        Bool.pick(U32, Nat.is_eq(k, j), v, Hp.Fd(j, m, c)), Hp.Fd(j, m, c),
        up.fd_store_same(m, k, c, v, j, hk, hj),
        Equal.cong(Bool, U32, z => Bool.pick(U32, z, v, Hp.Fd(j, m, c)), Nat.is_eq(k, j), False{}, hne))),
    hf => up.fd_store_ne(m, k, c, v, j, o, hf))

# with_regs and register/state helpers
# ------------------------------------


def up.with_regs_self(st: Cr.Cir.State) -> {R.Regs.with(st, Lg.St.regs(st)) == st : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.with_regs_idem(st: Cr.Cir.State, +r1: List<&2, U32>, +r2: List<&2, U32>) ->
  {R.Regs.with(R.Regs.with(st, r1), r2) == R.Regs.with(st, r2) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.with_regs_set(st: Cr.Cir.State, +r: Nat, +v: U32, +regs: List<&2, U32>) ->
  {R.Regs.with(Lg.St.set(st, r, v), regs) == R.Regs.with(st, regs) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.with_regs_store(st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32, +regs: List<&2, U32>) ->
  {R.Regs.with(Lg.St.store(st, k, c, v), regs) == Lg.St.store(R.Regs.with(st, regs), k, c, v) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.with_regs_release(st: Cr.Cir.State, +c: U32, +regs: List<&2, U32>) ->
  {R.Regs.with(Lg.St.release(st, c), regs) == Lg.St.release(R.Regs.with(st, regs), c) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.with_regs_make_bump(st: Cr.Cir.State, +r1: Nat, +r2: Nat, +cell: Cr.Cir.Cell, +p: U32, +regs: List<&2, U32>) ->
  {R.Regs.with(Lg.St.make.bump(st, r1, cell, p), regs) ==
    R.Regs.with(Lg.St.make.bump(R.Regs.with(st, regs), r2, cell, p), regs) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.with_regs_make_pop(st: Cr.Cir.State, +r1: Nat, +r2: Nat, +cell: Cr.Cir.Cell, +regs: List<&2, U32>) ->
  {R.Regs.with(Lg.St.make.pop(st, r1, cell), regs) ==
    R.Regs.with(Lg.St.make.pop(R.Regs.with(st, regs), r2, cell), regs) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.with_regs_cells(st: Cr.Cir.State, +regs: List<&2, U32>) -> {Lg.St.cells(R.Regs.with(st, regs)) == Lg.St.cells(st) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.with_regs_free(st: Cr.Cir.State, +regs: List<&2, U32>) -> {Lg.St.free(R.Regs.with(st, regs)) == Lg.St.free(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.with_regs_next(st: Cr.Cir.State, +regs: List<&2, U32>) -> {Lg.St.next(R.Regs.with(st, regs)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.with_regs_is_cell(st: Cr.Cir.State, +c: U32, +regs: List<&2, U32>) ->
  {Lg.St.is_cell(R.Regs.with(st, regs), c) == Lg.St.is_cell(st, c) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.with_regs_lim(st: Cr.Cir.State, +regs: List<&2, U32>) -> {Lg.Lim(R.Regs.with(st, regs)) == Lg.Lim(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.with_regs_stat(st: Cr.Cir.State, +regs: List<&2, U32>) -> {R.Stat(R.Regs.with(st, regs)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.with_regs_fixed(st: Cr.Cir.State, +regs: List<&2, U32>) -> {Lg.St.fixed(R.Regs.with(st, regs)) == Lg.St.fixed(st) : Lg.St.Fixed}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.with_regs_out(st: Cr.Cir.State, +regs: List<&2, U32>) -> {Lg.St.out(R.Regs.with(st, regs)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.with_regs_outn(st: Cr.Cir.State, +regs: List<&2, U32>) -> {Lg.St.outn(R.Regs.with(st, regs)) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.reg_set_same(+st: Cr.Cir.State, +r: Nat, +v: U32, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), r) == Some{v} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, v), r),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, r), Some{v}, Lg.Reg(st, r)), Some{v},
    Lg.reg.set(st, r, v, r, hr),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{v}, Lg.Reg(st, r)), Nat.is_eq(r, r), True{}, K.nat.is_eq_refl(r)))

def up.reg_set_ne(+st: Cr.Cir.State, +r: Nat, +v: U32, +q: Nat, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hne: {Nat.is_eq(r, q) == False{} : Bool}) -> {Lg.Reg(Lg.St.set(st, r, v), q) == Lg.Reg(st, q) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, v), q),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{v}, Lg.Reg(st, q)), Lg.Reg(st, q),
    Lg.reg.set(st, r, v, q, hr),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{v}, Lg.Reg(st, q)), Nat.is_eq(r, q), False{}, hne))

def up.reg_make_same(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.Reg(R.Make.st(st, r, v), r) == Some{R.Alloc.cell(st)} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(st, r, v), r),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, r), Some{R.Alloc.cell(st)}, Lg.Reg(st, r)), Some{R.Alloc.cell(st)},
    R.make.regs(st, r, v, r, hr),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{R.Alloc.cell(st)}, Lg.Reg(st, r)), Nat.is_eq(r, r), True{}, K.nat.is_eq_refl(r)))

def up.reg_make_ne(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell, +q: Nat, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hne: {Nat.is_eq(r, q) == False{} : Bool}) -> {Lg.Reg(R.Make.st(st, r, v), q) == Lg.Reg(st, q) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(st, r, v), q),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{R.Alloc.cell(st)}, Lg.Reg(st, q)), Lg.Reg(st, q),
    R.make.regs(st, r, v, q, hr),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{R.Alloc.cell(st)}, Lg.Reg(st, q)), Nat.is_eq(r, q), False{}, hne))

def up.nregs_make(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) -> {Lg.St.nregs(R.Make.st(st, r, v)) == Lg.St.nregs(st) : Nat}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free), {Lg.St.nregs(R.Make.st.of(U32.is_zero(free), s, r, v)) == List.length(&2, U32, regs) : Nat},
        ht => (%Equal.sym(Bool, U32.is_zero(free), True{}, ht) : {Lg.St.nregs(R.Make.st.of(_, s, r, v)) == List.length(&2, U32, regs) : Nat};
          K.list.length_set(U32, regs, r, next)),
        hf => (%Equal.sym(Bool, U32.is_zero(free), False{}, hf) : {Lg.St.nregs(R.Make.st.of(_, s, r, v)) == List.length(&2, U32, regs) : Nat};
          K.list.length_set(U32, regs, r, free)))

def up.fixed_make(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) -> {Lg.St.fixed(R.Make.st(st, r, v)) == Lg.St.fixed(st) : Lg.St.Fixed}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free), {Lg.St.fixed(R.Make.st.of(U32.is_zero(free), s, r, v)) == Lg.St.Fixed{limit, input, first, image} : Lg.St.Fixed},
        ht => (%Equal.sym(Bool, U32.is_zero(free), True{}, ht) : {Lg.St.fixed(R.Make.st.of(_, s, r, v)) == Lg.St.Fixed{limit, input, first, image} : Lg.St.Fixed}; {==}),
        hf => (%Equal.sym(Bool, U32.is_zero(free), False{}, hf) : {Lg.St.fixed(R.Make.st.of(_, s, r, v)) == Lg.St.Fixed{limit, input, first, image} : Lg.St.Fixed}; {==}))

def up.out_make(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) -> {Lg.St.out(R.Make.st(st, r, v)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free), {Lg.St.out(R.Make.st.of(U32.is_zero(free), s, r, v)) == out : List<&2, Word(8n)>},
        ht => (%Equal.sym(Bool, U32.is_zero(free), True{}, ht) : {Lg.St.out(R.Make.st.of(_, s, r, v)) == out : List<&2, Word(8n)>}; {==}),
        hf => (%Equal.sym(Bool, U32.is_zero(free), False{}, hf) : {Lg.St.out(R.Make.st.of(_, s, r, v)) == out : List<&2, Word(8n)>}; {==}))

def up.outn_make(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) -> {Lg.St.outn(R.Make.st(st, r, v)) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free), {Lg.St.outn(R.Make.st.of(U32.is_zero(free), s, r, v)) == outn : U32},
        ht => (%Equal.sym(Bool, U32.is_zero(free), True{}, ht) : {Lg.St.outn(R.Make.st.of(_, s, r, v)) == outn : U32}; {==}),
        hf => (%Equal.sym(Bool, U32.is_zero(free), False{}, hf) : {Lg.St.outn(R.Make.st.of(_, s, r, v)) == outn : U32}; {==}))

def up.cells_make(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.cells(R.Make.st(st, r, v)) == Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free),
        {Lg.St.cells(R.Make.st.of(U32.is_zero(free), s, r, v)) == Cr.Cir.Cells.set(cells, Bool.pick(U32, U32.is_zero(free), next, free), v) : Cr.Cir.Cells},
        ht => (%Equal.sym(Bool, U32.is_zero(free), True{}, ht) :
          {Lg.St.cells(R.Make.st.of(_, s, r, v)) == Cr.Cir.Cells.set(cells, Bool.pick(U32, _, next, free), v) : Cr.Cir.Cells}; {==}),
        hf => (%Equal.sym(Bool, U32.is_zero(free), False{}, hf) :
          {Lg.St.cells(R.Make.st.of(_, s, r, v)) == Cr.Cir.Cells.set(cells, Bool.pick(U32, _, next, free), v) : Cr.Cir.Cells}; {==}))

# Same, Hw, Stat helpers
# ----------------------

def up.regs_kept_refl(rs: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat) -> {Lg.Regs.kept(rs, rs, ws, i) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{+x, +xr}:
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(x, x), Lg.Regs.kept(xr, xr, ws, 1n+i),
        K.bool.or_r(K.Has(ws, i), U32.is_eq(x, x), up.u32_eq_refl(x)), up.regs_kept_refl(xr, ws, 1n+i))

def up.regs_kept_set(rs: List<&2, U32>, +r: Nat, +v: U32, +ws: List<&2, Nat>, +i: Nat,
  +hw: {K.Has(ws, Nat.add(i, r)) == True{} : Bool}) ->
  {Lg.Regs.kept(rs, List.set(&2, U32, rs, r, v), ws, i) == True{} : Bool}:
  match rs r:
    case Nil{} _:
      {==}
    case Con{x, xr} 0n:
      +hw0 = {(%N.add_zero(i) : {K.Has(ws, _) == True{} : Bool}; hw) : {K.Has(ws, i) == True{} : Bool}}
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(x, v), Lg.Regs.kept(xr, xr, ws, 1n+i),
        K.bool.or_l(K.Has(ws, i), U32.is_eq(x, v), hw0), up.regs_kept_refl(xr, ws, 1n+i))
    case Con{+x, +xr} 1n+p:
      +hw1 = {(%N.add_succ_r(i, p) : {K.Has(ws, _) == True{} : Bool}; hw) : {K.Has(ws, 1n+Nat.add(i, p)) == True{} : Bool}}
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(x, x), Lg.Regs.kept(xr, List.set(&2, U32, xr, p, v), ws, 1n+i),
        K.bool.or_r(K.Has(ws, i), U32.is_eq(x, x), up.u32_eq_refl(x)), up.regs_kept_set(xr, p, v, ws, 1n+i, hw1))

def up.regs_kept_trans(r1: List<&2, U32>, r2: List<&2, U32>, r3: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat,
  +h1: {Lg.Regs.kept(r1, r2, ws, i) == True{} : Bool}, +h2: {Lg.Regs.kept(r2, r3, ws, i) == True{} : Bool}) ->
  {Lg.Regs.kept(r1, r3, ws, i) == True{} : Bool}:
  match r1 r2 r3:
    case Nil{} Nil{} Nil{}:
      {==}
    case Con{+x, +xr} Con{+y, +yr} Con{+z, +zr}:
      +a1 = K.bool.and_l(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), h1)
      +b1 = K.bool.and_r(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), h1)
      +a2 = K.bool.and_l(K.Has(ws, i) || U32.is_eq(y, z), Lg.Regs.kept(yr, zr, ws, 1n+i), h2)
      +b2 = K.bool.and_r(K.Has(ws, i) || U32.is_eq(y, z), Lg.Regs.kept(yr, zr, ws, 1n+i), h2)
      +hd = up.or_elim(K.Has(ws, i), U32.is_eq(x, y), {K.Has(ws, i) || U32.is_eq(x, z) == True{} : Bool}, a1,
        hh => K.bool.or_l(K.Has(ws, i), U32.is_eq(x, z), hh),
        exy => up.or_elim(K.Has(ws, i), U32.is_eq(y, z), {K.Has(ws, i) || U32.is_eq(x, z) == True{} : Bool}, a2,
          hh => K.bool.or_l(K.Has(ws, i), U32.is_eq(x, z), hh),
          eyz => (
            +e1 = up.u32_eq_ok(x, y, exy)
            +e2 = up.u32_eq_ok(y, z, eyz)
            +e3 = Equal.trans(U32, x, y, z, e1, e2)
            K.bool.or_r(K.Has(ws, i), U32.is_eq(x, z),
              (%Equal.sym(U32, x, z, e3) : {U32.is_eq(_, z) == True{} : Bool}; up.u32_eq_refl(z))))))
      K.bool.and_i(K.Has(ws, i) || U32.is_eq(x, z), Lg.Regs.kept(xr, zr, ws, 1n+i), hd, up.regs_kept_trans(xr, yr, zr, ws, 1n+i, b1, b2))
    case Nil{} Con{_, _} _:
      K.bool.ff({Lg.Regs.kept(Nil{}, r3, ws, i) == True{} : Bool}, h1)
    case Con{_, _} Nil{} _:
      K.bool.ff({Lg.Regs.kept(r1, r3, ws, i) == True{} : Bool}, h1)
    case Nil{} Nil{} Con{_, _}:
      K.bool.ff({Lg.Regs.kept(Nil{}, r3, ws, i) == True{} : Bool}, h2)
    case Con{_, _} Con{_, _} Nil{}:
      K.bool.ff({Lg.Regs.kept(r1, Nil{}, ws, i) == True{} : Bool}, h2)

def up.fixed_lim(f: Lg.St.Fixed) -> U32:
  match f:
    case Lg.St.Fixed{lim, _, _, _}:
      lim

def up.fixed_in(f: Lg.St.Fixed) -> List<&2, Word(8n)>:
  match f:
    case Lg.St.Fixed{_, inp, _, _}:
      inp

def up.fixed_fi(f: Lg.St.Fixed) -> U32:
  match f:
    case Lg.St.Fixed{_, _, fi, _}:
      fi

def up.fixed_im(f: Lg.St.Fixed) -> U32:
  match f:
    case Lg.St.Fixed{_, _, _, im}:
      im

def up.same_of_regs_fixed(st1: Cr.Cir.State, st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +hk: {Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n) == True{} : Bool},
  +hfix: {Lg.St.fixed(st2) == Lg.St.fixed(st1) : Lg.St.Fixed},
  +hout: {Lg.St.out(st2) == Lg.St.out(st1) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(st2) == Lg.St.outn(st1) : U32}) ->
  {R.Same(st1, st2, ws) == True{} : Bool}:
  match st1 st2:
    case Cr.Cir.State{+r1, _, _, _, +fi1, +im1, _, +lim1, +in1, +out1, +outn1}
         Cr.Cir.State{+r2, _, _, _, +fi2, +im2, _, +lim2, +in2, +out2, +outn2}:
      +elim = Equal.cong(Lg.St.Fixed, U32, f => up.fixed_lim(f), Lg.St.Fixed{lim2, in2, fi2, im2}, Lg.St.Fixed{lim1, in1, fi1, im1}, hfix)
      +ein = Equal.cong(Lg.St.Fixed, List<&2, Word(8n)>, f => up.fixed_in(f), Lg.St.Fixed{lim2, in2, fi2, im2}, Lg.St.Fixed{lim1, in1, fi1, im1}, hfix)
      +efi = Equal.cong(Lg.St.Fixed, U32, f => up.fixed_fi(f), Lg.St.Fixed{lim2, in2, fi2, im2}, Lg.St.Fixed{lim1, in1, fi1, im1}, hfix)
      +eim = Equal.cong(Lg.St.Fixed, U32, f => up.fixed_im(f), Lg.St.Fixed{lim2, in2, fi2, im2}, Lg.St.Fixed{lim1, in1, fi1, im1}, hfix)
      %Equal.sym(U32, lim2, lim1, elim) : {Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(_, lim1) && Sd.Name.is_eq(in2, in1) && U32.is_eq(fi2, fi1) && U32.is_eq(im2, im1) && U32.is_eq(outn2, outn1) && Sd.Name.is_eq(out2, out1) == True{} : Bool}
      %Equal.sym(List<&2, Word(8n)>, in2, in1, ein) : {Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(lim1, lim1) && Sd.Name.is_eq(_, in1) && U32.is_eq(fi2, fi1) && U32.is_eq(im2, im1) && U32.is_eq(outn2, outn1) && Sd.Name.is_eq(out2, out1) == True{} : Bool}
      %Equal.sym(U32, fi2, fi1, efi) : {Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(lim1, lim1) && Sd.Name.is_eq(in1, in1) && U32.is_eq(_, fi1) && U32.is_eq(im2, im1) && U32.is_eq(outn2, outn1) && Sd.Name.is_eq(out2, out1) == True{} : Bool}
      %Equal.sym(U32, im2, im1, eim) : {Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(lim1, lim1) && Sd.Name.is_eq(in1, in1) && U32.is_eq(fi1, fi1) && U32.is_eq(_, im1) && U32.is_eq(outn2, outn1) && Sd.Name.is_eq(out2, out1) == True{} : Bool}
      %Equal.sym(U32, outn2, outn1, houtn) : {Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(lim1, lim1) && Sd.Name.is_eq(in1, in1) && U32.is_eq(fi1, fi1) && U32.is_eq(im1, im1) && U32.is_eq(_, outn1) && Sd.Name.is_eq(out2, out1) == True{} : Bool}
      %Equal.sym(List<&2, Word(8n)>, out2, out1, hout) : {Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(lim1, lim1) && Sd.Name.is_eq(in1, in1) && U32.is_eq(fi1, fi1) && U32.is_eq(im1, im1) && U32.is_eq(outn1, outn1) && Sd.Name.is_eq(_, out1) == True{} : Bool}
      K.bool.and_i(Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(lim1, lim1) && Sd.Name.is_eq(in1, in1) && U32.is_eq(fi1, fi1) && U32.is_eq(im1, im1) && U32.is_eq(outn1, outn1), Sd.Name.is_eq(out1, out1),
        K.bool.and_i(Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(lim1, lim1) && Sd.Name.is_eq(in1, in1) && U32.is_eq(fi1, fi1) && U32.is_eq(im1, im1), U32.is_eq(outn1, outn1),
          K.bool.and_i(Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(lim1, lim1) && Sd.Name.is_eq(in1, in1) && U32.is_eq(fi1, fi1), U32.is_eq(im1, im1),
            K.bool.and_i(Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(lim1, lim1) && Sd.Name.is_eq(in1, in1), U32.is_eq(fi1, fi1),
              K.bool.and_i(Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(lim1, lim1), Sd.Name.is_eq(in1, in1),
                K.bool.and_i(Lg.Regs.kept(r1, r2, ws, 0n), U32.is_eq(lim1, lim1), hk, up.u32_eq_refl(lim1)),
                up.name_eq_refl(in1)), up.u32_eq_refl(fi1)), up.u32_eq_refl(im1)), up.u32_eq_refl(outn1)), up.name_eq_refl(out1))

def up.same_fixed(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +ws: List<&2, Nat>, +h: {R.Same(s1, s2, ws) == True{} : Bool}) ->
  {Lg.St.fixed(s2) == Lg.St.fixed(s1) : Lg.St.Fixed}:
  match s1 s2:
    case Cr.Cir.State{+r1, _, _, _, +fi1, +im1, _, +lim1, +in1, +out1, +outn1}
         Cr.Cir.State{+r2, _, _, _, +fi2, +im2, _, +lim2, +in2, +out2, +outn2}:
      +p6 = K.bool.and_l(Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(lim2, lim1) && Sd.Name.is_eq(in2, in1) && U32.is_eq(fi2, fi1) && U32.is_eq(im2, im1) && U32.is_eq(outn2, outn1), Sd.Name.is_eq(out2, out1), h)
      +p5 = K.bool.and_l(Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(lim2, lim1) && Sd.Name.is_eq(in2, in1) && U32.is_eq(fi2, fi1) && U32.is_eq(im2, im1), U32.is_eq(outn2, outn1), p6)
      +p4 = K.bool.and_l(Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(lim2, lim1) && Sd.Name.is_eq(in2, in1) && U32.is_eq(fi2, fi1), U32.is_eq(im2, im1), p5)
      +him = up.u32_eq_ok(im2, im1, K.bool.and_r(Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(lim2, lim1) && Sd.Name.is_eq(in2, in1) && U32.is_eq(fi2, fi1), U32.is_eq(im2, im1), p5))
      +p3 = K.bool.and_l(Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(lim2, lim1) && Sd.Name.is_eq(in2, in1), U32.is_eq(fi2, fi1), p4)
      +hfi = up.u32_eq_ok(fi2, fi1, K.bool.and_r(Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(lim2, lim1) && Sd.Name.is_eq(in2, in1), U32.is_eq(fi2, fi1), p4))
      +p2 = K.bool.and_l(Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(lim2, lim1), Sd.Name.is_eq(in2, in1), p3)
      +hin = up.name_eq_ok(in2, in1, K.bool.and_r(Lg.Regs.kept(r1, r2, ws, 0n) && U32.is_eq(lim2, lim1), Sd.Name.is_eq(in2, in1), p3))
      +hlim = up.u32_eq_ok(lim2, lim1, K.bool.and_r(Lg.Regs.kept(r1, r2, ws, 0n), U32.is_eq(lim2, lim1), p2))
      %hlim : {Lg.St.Fixed{lim2, in2, fi2, im2} == Lg.St.Fixed{_, in1, fi1, im1} : Lg.St.Fixed}
      %hin : {Lg.St.Fixed{lim2, in2, fi2, im2} == Lg.St.Fixed{lim2, _, fi1, im1} : Lg.St.Fixed}
      %hfi : {Lg.St.Fixed{lim2, in2, fi2, im2} == Lg.St.Fixed{lim2, in2, _, im1} : Lg.St.Fixed}
      %him : {Lg.St.Fixed{lim2, in2, fi2, im2} == Lg.St.Fixed{lim2, in2, fi2, _} : Lg.St.Fixed}
      {==}

def up.same_out(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +ws: List<&2, Nat>, +h: {R.Same(s1, s2, ws) == True{} : Bool}) ->
  {Lg.St.out(s2) == Lg.St.out(s1) : List<&2, Word(8n)>}:
  up.name_eq_ok(Lg.St.out(s2), Lg.St.out(s1),
    K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
      Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) &&
      U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)) && U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)),
      Sd.Name.is_eq(Lg.St.out(s2), Lg.St.out(s1)), h))

def up.same_outn(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +ws: List<&2, Nat>, +h: {R.Same(s1, s2, ws) == True{} : Bool}) ->
  {Lg.St.outn(s2) == Lg.St.outn(s1) : U32}:
  +p6 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) &&
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)) && U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)),
    Sd.Name.is_eq(Lg.St.out(s2), Lg.St.out(s1)), h)
  up.u32_eq_ok(Lg.St.outn(s2), Lg.St.outn(s1),
    K.bool.and_r(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
      Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) &&
      U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), p6))

def up.same_regs(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +ws: List<&2, Nat>, +h: {R.Same(s1, s2, ws) == True{} : Bool}) ->
  {Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) == True{} : Bool}:
  +p6 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) &&
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)) && U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), Sd.Name.is_eq(Lg.St.out(s2), Lg.St.out(s1)), h)
  +p5 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)) &&
    U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), U32.is_eq(Lg.St.outn(s2), Lg.St.outn(s1)), p6)
  +p4 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)) && U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)), U32.is_eq(Lg.St.image(s2), Lg.St.image(s1)), p5)
  +p3 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)) &&
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), U32.is_eq(Lg.St.first(s2), Lg.St.first(s1)), p4)
  +p2 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n) && U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)),
    Sd.Name.is_eq(Lg.St.input(s2), Lg.St.input(s1)), p3)
  K.bool.and_l(Lg.Regs.kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n), U32.is_eq(Lg.St.limit(s2), Lg.St.limit(s1)), p2)

def up.same_refl(+st: Cr.Cir.State, +ws: List<&2, Nat>) -> {R.Same(st, st, ws) == True{} : Bool}:
  up.same_of_regs_fixed(st, st, ws, up.regs_kept_refl(Lg.St.regs(st), ws, 0n), {==}, {==}, {==})

def up.same_store(st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32, +ws: List<&2, Nat>) ->
  {R.Same(st, Lg.St.store(st, k, c, v), ws) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      up.same_of_regs_fixed(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn},
        Lg.St.store(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, k, c, v),
        ws, up.regs_kept_refl(regs, ws, 0n), {==}, {==}, {==})

def up.same_trans(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +s3: Cr.Cir.State, +ws: List<&2, Nat>,
  +h12: {R.Same(s1, s2, ws) == True{} : Bool}, +h23: {R.Same(s2, s3, ws) == True{} : Bool}) ->
  {R.Same(s1, s3, ws) == True{} : Bool}:
  up.same_of_regs_fixed(s1, s3, ws,
    up.regs_kept_trans(Lg.St.regs(s1), Lg.St.regs(s2), Lg.St.regs(s3), ws, 0n,
      up.same_regs(s1, s2, ws, h12), up.same_regs(s2, s3, ws, h23)),
    Equal.trans(Lg.St.Fixed, Lg.St.fixed(s3), Lg.St.fixed(s2), Lg.St.fixed(s1),
      up.same_fixed(s2, s3, ws, h23), up.same_fixed(s1, s2, ws, h12)),
    Equal.trans(List<&2, Word(8n)>, Lg.St.out(s3), Lg.St.out(s2), Lg.St.out(s1),
      up.same_out(s2, s3, ws, h23), up.same_out(s1, s2, ws, h12)),
    Equal.trans(U32, Lg.St.outn(s3), Lg.St.outn(s2), Lg.St.outn(s1),
      up.same_outn(s2, s3, ws, h23), up.same_outn(s1, s2, ws, h12)))

def up.reg_list_get(st: Cr.Cir.State, +r: Nat) -> {Lg.Reg(st, r) == List.get(&2, U32, Lg.St.regs(st), r) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.agree_mem(cs: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +hag: {Hp.Agree(cs, m1, m2) == True{} : Bool}, +hm: {K.Mem(cs, c) == True{} : Bool}) ->
  {Hp.V.same(m1, m2, c) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.V.same(m1, m2, c) == True{} : Bool}, hm)
    case Con{+x, +rest}:
      +h1 = K.bool.and_l(Hp.V.same(m1, m2, x), Hp.Agree(rest, m1, m2), hag)
      +hr = K.bool.and_r(Hp.V.same(m1, m2, x), Hp.Agree(rest, m1, m2), hag)
      up.or_elim(U32.is_eq(x, c), K.Mem(rest, c), {Hp.V.same(m1, m2, c) == True{} : Bool}, hm,
        heq => (%up.u32_eq_ok(x, c, heq) : {Hp.V.same(m1, m2, _) == True{} : Bool}; h1),
        hmr => up.agree_mem(rest, m1, m2, c, hr, hmr))

def up.v_same_trans(+m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells, +c: U32,
  +h12: {Hp.V.same(m1, m2, c) == True{} : Bool}, +h23: {Hp.V.same(m2, m3, c) == True{} : Bool}) ->
  {Hp.V.same(m1, m3, c) == True{} : Bool}:
  +e0_12 = up.u32_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c),
    K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
      K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
        U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), h12)))
  +e2_12 = up.u32_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
      K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
        U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), h12)))
  +e3_12 = up.u32_eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), h12))
  +e0_23 = up.u32_eq_ok(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c),
    K.bool.and_l(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
      K.bool.and_l(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
        U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), h23)))
  +e2_23 = up.u32_eq_ok(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
      K.bool.and_l(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
        U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), h23)))
  +e3_23 = up.u32_eq_ok(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
      U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), h23))
  +e0 = Equal.trans(U32, Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), e0_23, e0_12)
  +e2 = Equal.trans(U32, Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c), e2_23, e2_12)
  +e3 = Equal.trans(U32, Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c), e3_23, e3_12)
  K.bool.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)),
    U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)),
    K.bool.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)),
      (%Equal.sym(U32, Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c), e0) : {U32.is_eq(_, Hp.Fd(0n, m1, c)) == True{} : Bool}; up.u32_eq_refl(Hp.Fd(0n, m1, c))),
      (%Equal.sym(U32, Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c), e2) : {U32.is_eq(_, Hp.Fd(2n, m1, c)) == True{} : Bool}; up.u32_eq_refl(Hp.Fd(2n, m1, c)))),
    (%Equal.sym(U32, Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c), e3) : {U32.is_eq(_, Hp.Fd(3n, m1, c)) == True{} : Bool}; up.u32_eq_refl(Hp.Fd(3n, m1, c))))

def up.imgok_agree_go_trans(n: Nat, +c: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h12: {I.ImgOK.agree.go(n, c, m1, m2) == True{} : Bool}, +h23: {I.ImgOK.agree.go(n, c, m2, m3) == True{} : Bool}) ->
  {I.ImgOK.agree.go(n, c, m1, m3) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      K.bool.and_i(Hp.V.same(m1, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m3),
        up.v_same_trans(m1, m2, m3, c,
          K.bool.and_l(Hp.V.same(m1, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m2), h12),
          K.bool.and_l(Hp.V.same(m2, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m2, m3), h23)),
        up.imgok_agree_go_trans(j, U32.inc(c), m1, m2, m3,
          K.bool.and_r(Hp.V.same(m1, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m2), h12),
          K.bool.and_r(Hp.V.same(m2, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m2, m3), h23)))

def up.imgok_agree_tbl_trans(n: Nat, +c: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h12: {I.ImgOK.agree.tbl(n, c, m1, m2) == True{} : Bool}, +h23: {I.ImgOK.agree.tbl(n, c, m2, m3) == True{} : Bool}) ->
  {I.ImgOK.agree.tbl(n, c, m1, m3) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      +a12 = K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)) && U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)),
        I.ImgOK.agree.tbl(j, U32.inc(c), m1, m2), h12)
      +r12 = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)) && U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)),
        I.ImgOK.agree.tbl(j, U32.inc(c), m1, m2), h12)
      +a23 = K.bool.and_l(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)) && U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)),
        I.ImgOK.agree.tbl(j, U32.inc(c), m2, m3), h23)
      +r23 = K.bool.and_r(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)) && U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)),
        I.ImgOK.agree.tbl(j, U32.inc(c), m2, m3), h23)
      +e1 = Equal.trans(U32, Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c),
        up.u32_eq_ok(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c), K.bool.and_l(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
          K.bool.and_l(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)), U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), a23))),
        up.u32_eq_ok(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c), K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
          K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), a12))))
      +e2 = Equal.trans(U32, Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c),
        up.u32_eq_ok(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c), K.bool.and_r(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)),
          K.bool.and_l(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)), U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), a23))),
        up.u32_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c), K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
          K.bool.and_l(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), a12))))
      +e3 = Equal.trans(U32, Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c),
        up.u32_eq_ok(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c), K.bool.and_r(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m2, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c)), U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c)), a23)),
        up.u32_eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c), K.bool.and_r(U32.is_eq(Hp.Fd(1n, m2, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), a12)))
      K.bool.and_i(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)) && U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)),
        I.ImgOK.agree.tbl(j, U32.inc(c), m1, m3),
        K.bool.and_i(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)), U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)),
          K.bool.and_i(U32.is_eq(Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)),
            (%Equal.sym(U32, Hp.Fd(1n, m3, c), Hp.Fd(1n, m1, c), e1) : {U32.is_eq(_, Hp.Fd(1n, m1, c)) == True{} : Bool}; up.u32_eq_refl(Hp.Fd(1n, m1, c))),
            (%Equal.sym(U32, Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c), e2) : {U32.is_eq(_, Hp.Fd(2n, m1, c)) == True{} : Bool}; up.u32_eq_refl(Hp.Fd(2n, m1, c)))),
          (%Equal.sym(U32, Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c), e3) : {U32.is_eq(_, Hp.Fd(3n, m1, c)) == True{} : Bool}; up.u32_eq_refl(Hp.Fd(3n, m1, c)))),
        up.imgok_agree_tbl_trans(j, U32.inc(c), m1, m2, m3, r12, r23))

def up.imgok_agree_trans(+x: Hp.Cx, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h12: {I.ImgOK.agree(x, m1, m2) == True{} : Bool}, +h23: {I.ImgOK.agree(x, m2, m3) == True{} : Bool}) ->
  {I.ImgOK.agree(x, m1, m3) == True{} : Bool}:
  +n = Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)
  up.or_elim(U32.is_lt(Hp.Cx.im(x), 307), I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2) && I.ImgOK.agree.go(n, Mc.I.book(), m1, m2),
    {I.ImgOK.agree(x, m1, m3) == True{} : Bool}, h12,
    hlt => K.bool.or_l(U32.is_lt(Hp.Cx.im(x), 307), I.ImgOK.agree.go(282n, 1, m1, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3) && I.ImgOK.agree.go(n, Mc.I.book(), m1, m3), hlt),
    ha12 => up.or_elim(U32.is_lt(Hp.Cx.im(x), 307), I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3) && I.ImgOK.agree.go(n, Mc.I.book(), m2, m3),
      {I.ImgOK.agree(x, m1, m3) == True{} : Bool}, h23,
      hlt => K.bool.or_l(U32.is_lt(Hp.Cx.im(x), 307), I.ImgOK.agree.go(282n, 1, m1, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3) && I.ImgOK.agree.go(n, Mc.I.book(), m1, m3), hlt),
      ha23 => K.bool.or_r(U32.is_lt(Hp.Cx.im(x), 307), I.ImgOK.agree.go(282n, 1, m1, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3) && I.ImgOK.agree.go(n, Mc.I.book(), m1, m3),
        K.bool.and_i(I.ImgOK.agree.go(282n, 1, m1, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3), I.ImgOK.agree.go(n, Mc.I.book(), m1, m3),
          K.bool.and_i(I.ImgOK.agree.go(282n, 1, m1, m3), I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m3),
            up.imgok_agree_go_trans(282n, 1, m1, m2, m3,
              K.bool.and_l(I.ImgOK.agree.go(282n, 1, m1, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2), K.bool.and_l(I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2), I.ImgOK.agree.go(n, Mc.I.book(), m1, m2), ha12)),
              K.bool.and_l(I.ImgOK.agree.go(282n, 1, m2, m3), I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3), K.bool.and_l(I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3), I.ImgOK.agree.go(n, Mc.I.book(), m2, m3), ha23))),
            up.imgok_agree_tbl_trans(25n, Mc.I.table(), m1, m2, m3,
              K.bool.and_r(I.ImgOK.agree.go(282n, 1, m1, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2), K.bool.and_l(I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2), I.ImgOK.agree.go(n, Mc.I.book(), m1, m2), ha12)),
              K.bool.and_r(I.ImgOK.agree.go(282n, 1, m2, m3), I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3), K.bool.and_l(I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3), I.ImgOK.agree.go(n, Mc.I.book(), m2, m3), ha23)))),
          up.imgok_agree_go_trans(n, Mc.I.book(), m1, m2, m3,
            K.bool.and_r(I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2), I.ImgOK.agree.go(n, Mc.I.book(), m1, m2), ha12),
            K.bool.and_r(I.ImgOK.agree.go(282n, 1, m2, m3) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m2, m3), I.ImgOK.agree.go(n, Mc.I.book(), m2, m3), ha23))))))

def up.nat_add_assoc(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), up.nat_add_assoc(p, b, c))

def up.nat_add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  Z.add.comm(a, b)

def up.nat_sub_0(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def up.nat_sub_0_l(b: Nat) -> {Nat.sub(0n, b) == 0n : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def up.nat_pred_succ(n: Nat, h: N.Le(1n, n)) -> {1n+Nat.sub(n, 1n) == n : Nat}:
  match n:
    case 0n:
      Empty.absurd({1n == 0n : Nat}, h)
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(p, 0n), p, up.nat_sub_0(p))

def up.nat_sub_le_mono_l(a: Nat, b: Nat, k: Nat, hab: N.Le(a, b)) -> N.Le(Nat.sub(a, k), Nat.sub(b, k)):
  match a b k:
    case _ _ 0n:
      N.le_rw_l(a, Nat.sub(a, 0n), Nat.sub(b, 0n), Equal.sym(Nat, Nat.sub(a, 0n), a, up.nat_sub_0(a)),
        N.le_rw_r(a, b, Nat.sub(b, 0n), Equal.sym(Nat, Nat.sub(b, 0n), b, up.nat_sub_0(b)), hab))
    case 0n _ 1n+kp:
      N.le_zero(Nat.sub(b, 1n+kp))
    case 1n+ap 0n 1n+kp:
      Empty.absurd(N.Le(Nat.sub(ap, kp), 0n), hab)
    case 1n+ap 1n+bp 1n+kp:
      up.nat_sub_le_mono_l(ap, bp, kp, hab)

def up.nat_sub_sub(a: Nat, b: Nat, +c: Nat) -> {Nat.sub(Nat.sub(a, b), c) == Nat.sub(a, Nat.add(b, c)) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      up.nat_sub_0_l(c)
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      up.nat_sub_sub(ap, bp, c)

def up.hw_refl(+st: Cr.Cir.State, +fi: U32, +n: Nat) -> {R.Hw(st, st, fi, n) == True{} : Bool}:
  up.fromT(R.Hw(st, st, fi, n), up.nat_max_l(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), n)))

def up.hw_same_next(+st: Cr.Cir.State, +st2: Cr.Cir.State, +fi: U32, +n: Nat,
  +e: {Lg.St.next(st2) == Lg.St.next(st) : U32}) -> {R.Hw(st, st2, fi, n) == True{} : Bool}:
  %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), e) :
    {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), n))) == True{} : Bool}
  up.hw_refl(st, fi, n)

def up.hw_trans(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +s3: Cr.Cir.State, +fi: U32, +n1: Nat, +n2: Nat, +n: Nat,
  +h1: {R.Hw(s1, s2, fi, n1) == True{} : Bool}, +h2: {R.Hw(s2, s3, fi, n2) == True{} : Bool},
  hn1: N.Le(n1, n), hn2: N.Le(n2, n)) -> {R.Hw(s1, s3, fi, n) == True{} : Bool}:
  +f = U32.to_nat(fi)
  +x1 = U32.to_nat(Lg.St.next(s1))
  +x2 = U32.to_nat(Lg.St.next(s2))
  +x3 = U32.to_nat(Lg.St.next(s3))
  +m = Nat.max(x1, Nat.add(f, n))
  +hx2 = N.le_trans(x2, Nat.max(x1, Nat.add(f, n1)), m, N.toLe(x2, Nat.max(x1, Nat.add(f, n1)), h1),
    up.nat_max_lub(x1, Nat.add(f, n1), m, up.nat_max_l(x1, Nat.add(f, n)),
      N.le_trans(Nat.add(f, n1), Nat.add(f, n), m, up.nat_add_le_r(f, n1, n, hn1), up.nat_max_r(x1, Nat.add(f, n)))))
  +hfn2 = N.le_trans(Nat.add(f, n2), Nat.add(f, n), m, up.nat_add_le_r(f, n2, n, hn2), up.nat_max_r(x1, Nat.add(f, n)))
  up.fromT(Nat.is_le(x3, m), N.le_trans(x3, Nat.max(x2, Nat.add(f, n2)), m, N.toLe(x3, Nat.max(x2, Nat.add(f, n2)), h2),
    up.nat_max_lub(x2, Nat.add(f, n2), m, hx2, hfn2)))

def up.stat_go_store_non0(n: Nat, +m: Cr.Cir.Cells, +k: Nat, +o: U32, +v: U32, +c: U32,
  +hk: {Nat.is_le(k, 3n) == True{} : Bool}, +hne: {Nat.is_eq(k, 0n) == False{} : Bool}) ->
  {R.Stat.go(n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v)), c) == R.Stat.go(n, m, c) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
      +ef0 = up.fd_store_other_field(m, k, o, v, 0n, c, hk, {==}, hne)
      +eb = Equal.cong(U32, Nat, z => Bool.pick(Nat, U32.is_ne(U32.and(z, Mc.F.static()), 0), 1n, 0n), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0)
      +ih = up.stat_go_store_non0(p, m, k, o, v, U32.inc(c), hk, hne)
      Equal.trans(Nat, Nat.add(Bool.pick(Nat, Hp.Fl(m2, c, Mc.F.static()), 1n, 0n), R.Stat.go(p, m2, U32.inc(c))),
        Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), R.Stat.go(p, m2, U32.inc(c))),
        Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), R.Stat.go(p, m, U32.inc(c))),
        Equal.cong(Nat, Nat, z => Nat.add(z, R.Stat.go(p, m2, U32.inc(c))),
          Bool.pick(Nat, Hp.Fl(m2, c, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), eb),
        Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z),
          R.Stat.go(p, m2, U32.inc(c)), R.Stat.go(p, m, U32.inc(c)), ih))

def up.stat_go_set_nonstatic(+n: Nat, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, +c: U32,
  +hns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0) == False{} : Bool}) ->
  N.Le(R.Stat.go(n, Cr.Cir.Cells.set(m, o, v), c), R.Stat.go(n, m, c)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      +m2 = Cr.Cir.Cells.set(m, o, v)
      +ih = up.stat_go_set_nonstatic(p, m, o, v, U32.inc(c), hns)
      +hbit = K.bool.case(U32.is_eq(o, c),
        N.Le(Bool.pick(Nat, Hp.Fl(m2, c, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)),
        heq => (
          +ec = up.u32_eq_ok(o, c, heq)
          +ef = Equal.trans(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m2, o), Cr.Cir.Cell.get(0n, v),
            Equal.cong(U32, U32, z => Hp.Fd(0n, m2, z), c, o, Equal.sym(U32, o, c, ec)),
            Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, o), v, up.cells_get_set_same(m, o, v)))
          +efl = Equal.trans(Bool, Hp.Fl(m2, c, Mc.F.static()), U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0), False{},
            Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, c), Cr.Cir.Cell.get(0n, v), ef), hns)
          %Equal.sym(Bool, Hp.Fl(m2, c, Mc.F.static()), False{}, efl) :
            N.Le(Bool.pick(Nat, _, 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n))
          N.le_zero(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n))),
        hne => (
          +ef = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c),
            up.cells_get_set_ne(m, o, v, c, hne))
          %Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef) :
            N.Le(Bool.pick(Nat, U32.is_ne(U32.and(_, Mc.F.static()), 0), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n))
          N.le_refl(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n))))
      N.add_mono(Bool.pick(Nat, Hp.Fl(m2, c, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n),
        R.Stat.go(p, m2, U32.inc(c)), R.Stat.go(p, m, U32.inc(c)), hbit, ih)

def up.stat_go_succ_r(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +b: U32, +hbound: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(b))) ->
  {R.Stat.go(1n+n, m, c) == Nat.add(R.Stat.go(n, m, c), Bool.pick(Nat, Hp.Fl(m, U32.add(c, U32.from_nat(n)), Mc.F.static()), 1n, 0n)) : Nat}:
  match n:
    case 0n:
      +e1 = Equal.trans(U32, U32.add(c, 0), U32.add(0, c), c, U32.add_comm(c, 0), Z.zero.add(c))
      %Equal.sym(U32, U32.add(c, 0), c, e1) :
        {Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), 0n) == Bool.pick(Nat, Hp.Fl(m, _, Mc.F.static()), 1n, 0n) : Nat}
      N.add_zero(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n))
    case 1n+p:
      +h1 = N.le_trans(1n+U32.to_nat(c), Nat.add(U32.to_nat(c), 1n+p), U32.to_nat(b),
        N.le_rw_r(1n+U32.to_nat(c), 1n+Nat.add(U32.to_nat(c), p), Nat.add(U32.to_nat(c), 1n+p),
          Equal.sym(Nat, Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p), N.add_succ_r(U32.to_nat(c), p)),
          N.le_add_r(U32.to_nat(c), p)), hbound)
      +einc = up.u32_inc_nat_lt(c, b, h1)
      +hbp = N.le_rw_l(Nat.add(1n+U32.to_nat(c), p), Nat.add(U32.to_nat(U32.inc(c)), p), U32.to_nat(b),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), 1n+U32.to_nat(c), U32.to_nat(U32.inc(c)), Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc)),
        N.le_rw_l(Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p), U32.to_nat(b), N.add_succ_r(U32.to_nat(c), p), hbound))
      +ih = up.stat_go_succ_r(p, m, U32.inc(c), b, hbp)
      +eaddr = Equal.trans(U32, U32.add(U32.inc(c), U32.from_nat(p)), U32.inc(U32.add(c, U32.from_nat(p))), U32.add(c, U32.inc(U32.from_nat(p))),
        Z.inc.add(c, U32.from_nat(p)), Equal.sym(U32, U32.add(c, U32.inc(U32.from_nat(p))), U32.inc(U32.add(c, U32.from_nat(p))), Z.add.inc(c, U32.from_nat(p))))
      +bitc = Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)
      Equal.trans(Nat, Nat.add(bitc, R.Stat.go(1n+p, m, U32.inc(c))),
        Nat.add(bitc, Nat.add(R.Stat.go(p, m, U32.inc(c)), Bool.pick(Nat, Hp.Fl(m, U32.add(U32.inc(c), U32.from_nat(p)), Mc.F.static()), 1n, 0n))),
        Nat.add(Nat.add(bitc, R.Stat.go(p, m, U32.inc(c))), Bool.pick(Nat, Hp.Fl(m, U32.add(c, U32.from_nat(1n+p)), Mc.F.static()), 1n, 0n)),
        Equal.cong(Nat, Nat, z => Nat.add(bitc, z), R.Stat.go(1n+p, m, U32.inc(c)),
          Nat.add(R.Stat.go(p, m, U32.inc(c)), Bool.pick(Nat, Hp.Fl(m, U32.add(U32.inc(c), U32.from_nat(p)), Mc.F.static()), 1n, 0n)), ih),
        Equal.trans(Nat,
          Nat.add(bitc, Nat.add(R.Stat.go(p, m, U32.inc(c)), Bool.pick(Nat, Hp.Fl(m, U32.add(U32.inc(c), U32.from_nat(p)), Mc.F.static()), 1n, 0n))),
          Nat.add(Nat.add(bitc, R.Stat.go(p, m, U32.inc(c))), Bool.pick(Nat, Hp.Fl(m, U32.add(U32.inc(c), U32.from_nat(p)), Mc.F.static()), 1n, 0n)),
          Nat.add(Nat.add(bitc, R.Stat.go(p, m, U32.inc(c))), Bool.pick(Nat, Hp.Fl(m, U32.add(c, U32.from_nat(1n+p)), Mc.F.static()), 1n, 0n)),
          Equal.sym(Nat,
            Nat.add(Nat.add(bitc, R.Stat.go(p, m, U32.inc(c))), Bool.pick(Nat, Hp.Fl(m, U32.add(U32.inc(c), U32.from_nat(p)), Mc.F.static()), 1n, 0n)),
            Nat.add(bitc, Nat.add(R.Stat.go(p, m, U32.inc(c)), Bool.pick(Nat, Hp.Fl(m, U32.add(U32.inc(c), U32.from_nat(p)), Mc.F.static()), 1n, 0n))),
            Z.add.assoc(bitc, R.Stat.go(p, m, U32.inc(c)), Bool.pick(Nat, Hp.Fl(m, U32.add(U32.inc(c), U32.from_nat(p)), Mc.F.static()), 1n, 0n))),
          Equal.cong(U32, Nat, z => Nat.add(Nat.add(bitc, R.Stat.go(p, m, U32.inc(c))), Bool.pick(Nat, Hp.Fl(m, z, Mc.F.static()), 1n, 0n)),
            U32.add(U32.inc(c), U32.from_nat(p)), U32.add(c, U32.from_nat(1n+p)), eaddr)))

def up.stat_store_non0(st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32,
  +hk: {Nat.is_le(k, 3n) == True{} : Bool}, +hne: {Nat.is_eq(k, 0n) == False{} : Bool}) ->
  {R.Stat(Lg.St.store(st, k, c, v)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, +cells, _, +next, +first, _, _, _, _, _, _}:
      up.stat_go_store_non0(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, k, c, v, first, hk, hne)

def up.stat_make_nonstatic(st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell,
  +hfi: {U32.is_le(Lg.St.first(st), Lg.St.next(st)) == True{} : Bool},
  +hcap: {U32.is_le(Lg.St.next(st), 268435456) == True{} : Bool},
  +hns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0) == False{} : Bool}) ->
  {Nat.is_le(R.Stat(R.Make.st(st, r, v)), R.Stat(st)) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free),
        {Nat.is_le(R.Stat(R.Make.st.of(U32.is_zero(free), s, r, v)), R.Stat(s)) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_zero(free), True{}, ht) :
            {Nat.is_le(R.Stat(R.Make.st.of(_, s, r, v)), R.Stat(s)) == True{} : Bool}
          +m2 = Cr.Cir.Cells.set(cells, next, v)
          +d = Nat.sub(U32.to_nat(next), U32.to_nat(first))
          +hfn = Z.le.of(first, next, hfi)
          +einc = up.u32_inc_nat_cap(next, hcap)
          +ed = Equal.trans(Nat, Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)),
            Nat.sub(1n+U32.to_nat(next), U32.to_nat(first)), 1n+d,
            Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(first)), U32.to_nat(U32.inc(next)), 1n+U32.to_nat(next), einc),
            up.nat_sub_succ_l(U32.to_nat(first), U32.to_nat(next), hfn))
          +eadd_fn = Equal.trans(Nat, Nat.add(U32.to_nat(first), d), Nat.add(d, U32.to_nat(first)), U32.to_nat(next),
            Z.add.comm(U32.to_nat(first), d), Z.sub.add(U32.to_nat(next), U32.to_nat(first), hfn))
          +hbound = N.le_rw_l(U32.to_nat(next), Nat.add(U32.to_nat(first), d), U32.to_nat(next),
            Equal.sym(Nat, Nat.add(U32.to_nat(first), d), U32.to_nat(next), eadd_fn), N.le_refl(U32.to_nat(next)))
          +esucc = up.stat_go_succ_r(d, m2, first, next, hbound)
          +eaddr = Equal.trans(U32, U32.add(first, U32.from_nat(d)), U32.add(U32.from_nat(d), first), next,
            U32.add_comm(first, U32.from_nat(d)),
            Equal.trans(U32, U32.add(U32.from_nat(d), first), Z.incn(d, first), next,
              Equal.sym(U32, Z.incn(d, first), U32.add(U32.from_nat(d), first), Z.incn.add(d, first)),
              Z.incn.sub(next, first, hfn)))
          +ef0 = Equal.trans(U32, Hp.Fd(0n, m2, U32.add(first, U32.from_nat(d))), Hp.Fd(0n, m2, next), Cr.Cir.Cell.get(0n, v),
            Equal.cong(U32, U32, z => Hp.Fd(0n, m2, z), U32.add(first, U32.from_nat(d)), next, eaddr),
            Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, next), v, up.cells_get_set_same(cells, next, v)))
          +efl = Equal.trans(Bool, Hp.Fl(m2, U32.add(first, U32.from_nat(d)), Mc.F.static()),
            U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0), False{},
            Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, U32.add(first, U32.from_nat(d))), Cr.Cir.Cell.get(0n, v), ef0), hns)
          +eb0 = Equal.cong(Bool, Nat, z => Bool.pick(Nat, z, 1n, 0n), Hp.Fl(m2, U32.add(first, U32.from_nat(d)), Mc.F.static()), False{}, efl)
          +es2 = Equal.trans(Nat, R.Stat.go(Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)), m2, first),
            R.Stat.go(1n+d, m2, first), R.Stat.go(d, m2, first),
            Equal.cong(Nat, Nat, z => R.Stat.go(z, m2, first), Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)), 1n+d, ed),
            Equal.trans(Nat, R.Stat.go(1n+d, m2, first),
              Nat.add(R.Stat.go(d, m2, first), Bool.pick(Nat, Hp.Fl(m2, U32.add(first, U32.from_nat(d)), Mc.F.static()), 1n, 0n)),
              R.Stat.go(d, m2, first), esucc,
              Equal.trans(Nat, Nat.add(R.Stat.go(d, m2, first), Bool.pick(Nat, Hp.Fl(m2, U32.add(first, U32.from_nat(d)), Mc.F.static()), 1n, 0n)),
                Nat.add(R.Stat.go(d, m2, first), 0n), R.Stat.go(d, m2, first),
                Equal.cong(Nat, Nat, z => Nat.add(R.Stat.go(d, m2, first), z),
                  Bool.pick(Nat, Hp.Fl(m2, U32.add(first, U32.from_nat(d)), Mc.F.static()), 1n, 0n), 0n, eb0),
                N.add_zero(R.Stat.go(d, m2, first)))))
          up.fromT(Nat.is_le(R.Stat.go(Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)), m2, first), R.Stat.go(d, cells, first)),
            N.le_rw_l(R.Stat.go(d, m2, first), R.Stat.go(Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)), m2, first), R.Stat.go(d, cells, first),
              Equal.sym(Nat, R.Stat.go(Nat.sub(U32.to_nat(U32.inc(next)), U32.to_nat(first)), m2, first), R.Stat.go(d, m2, first), es2),
              up.stat_go_set_nonstatic(d, cells, next, v, first, hns)))),
        hf => (
          %Equal.sym(Bool, U32.is_zero(free), False{}, hf) :
            {Nat.is_le(R.Stat(R.Make.st.of(_, s, r, v)), R.Stat(s)) == True{} : Bool}
          up.fromT(Nat.is_le(R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), Cr.Cir.Cells.set(cells, free, v), first),
            R.Stat.go(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, first)),
            up.stat_go_set_nonstatic(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, free, v, first, hns))))

# Expression evaluation helpers for in_func
# -----------------------------------------

def up.eval_op(+in_func: Bool, +o: Cr.Cir.Op, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32, +vb: U32,
  +ha: {Cr.Cir.eval.in(in_func, a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval.in(in_func, b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(in_func, Cr.Cir.Expr.op{o, a, b}, st) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, a, st), Some{va}, ha) :
    {Cr.Cir.eval.op(o, _, Cr.Cir.eval.in(in_func, b, st)) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, b, st), Some{vb}, hb) :
    {Cr.Cir.eval.op(o, Some{va}, _) == Some{Cr.Cir.op.eval(o, va, vb)} : Maybe<&2, U32>}
  {==}

def up.eval_eqz(+in_func: Bool, +a: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32,
  +ha: {Cr.Cir.eval.in(in_func, a, st) == Some{va} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(in_func, Cr.Cir.Expr.eqz{a}, st) == Some{Bool.to_u32(U32.is_zero(va))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, a, st), Some{va}, ha) :
    {Cr.Cir.eval.eqz(_) == Some{Bool.to_u32(U32.is_zero(va))} : Maybe<&2, U32>}
  {==}

def up.eval_field(+in_func: Bool, +k: Nat, +ec: Cr.Cir.Expr, st: Cr.Cir.State, +c: U32,
  +hc: {Cr.Cir.eval.in(in_func, ec, st) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(in_func, Cr.Cir.Expr.field{k, ec}, st) == Some{Hp.Fd(k, Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, ec, s), Some{c}, hc) :
        {Cr.Cir.eval.field(k, _, s) == Some{Hp.Fd(k, cells, c)} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(c, image, first, next), True{}, hi) :
        {Cr.Cir.eval.field.if(_, k, cells, c) == Some{Hp.Fd(k, cells, c)} : Maybe<&2, U32>}
      {==}

def up.eval_tag(+in_func: Bool, +ec: Cr.Cir.Expr, +st: Cr.Cir.State, +c: U32,
  +hc: {Cr.Cir.eval.in(in_func, ec, st) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(in_func, Mc.M.tag(ec), st) == Some{Hp.Tg(Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  up.eval_op(in_func, Cr.Cir.Op.and{}, Mc.M.f(0n, ec), Mc.M.c(63), st, Hp.Fd(0n, Lg.St.cells(st), c), 63,
    up.eval_field(in_func, 0n, ec, st, c, hc, hi), {==})

def up.eval_q(+in_func: Bool, +ec: Cr.Cir.Expr, +st: Cr.Cir.State, +c: U32,
  +hc: {Cr.Cir.eval.in(in_func, ec, st) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(in_func, Mc.M.q(ec), st) == Some{Hp.Qn(Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  +e0 = up.eval_field(in_func, 0n, ec, st, c, hc, hi)
  +e1 = up.eval_op(in_func, Cr.Cir.Op.shr_u{}, Mc.M.f(0n, ec), Mc.M.c(6), st, Hp.Fd(0n, Lg.St.cells(st), c), 6, e0, {==})
  up.eval_op(in_func, Cr.Cir.Op.and{}, Mc.M.shr(Mc.M.f(0n, ec), Mc.M.c(6)), Mc.M.c(3), st,
    U32.shrn(Hp.Fd(0n, Lg.St.cells(st), c), 6n), 3, e1, {==})

def up.eval_flag(+in_func: Bool, +ec: Cr.Cir.Expr, +fl: U32, +st: Cr.Cir.State, +c: U32,
  +hc: {Cr.Cir.eval.in(in_func, ec, st) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(in_func, Mc.M.flag(ec, fl), st) == Some{Bool.to_u32(Hp.Fl(Lg.St.cells(st), c, fl))} : Maybe<&2, U32>}:
  +e0 = up.eval_field(in_func, 0n, ec, st, c, hc, hi)
  +e1 = up.eval_op(in_func, Cr.Cir.Op.and{}, Mc.M.f(0n, ec), Mc.M.c(fl), st, Hp.Fd(0n, Lg.St.cells(st), c), fl, e0, {==})
  up.eval_op(in_func, Cr.Cir.Op.ne{}, Mc.M.and(Mc.M.f(0n, ec), Mc.M.c(fl)), Mc.M.c(0), st,
    U32.and(Hp.Fd(0n, Lg.St.cells(st), c), fl), 0, e1, {==})

def up.eval_fv(+in_func: Bool, +ec: Cr.Cir.Expr, +st: Cr.Cir.State, +c: U32,
  +hc: {Cr.Cir.eval.in(in_func, ec, st) == Some{c} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(in_func, Mc.M.fv(ec), st) == Some{Hp.Fv(Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  up.eval_op(in_func, Cr.Cir.Op.shr_u{}, Mc.M.f(0n, ec), Mc.M.c(13), st, Hp.Fd(0n, Lg.St.cells(st), c), 13,
    up.eval_field(in_func, 0n, ec, st, c, hc, hi), {==})

def up.eval_pick(+in_func: Bool, +c: Cr.Cir.Expr, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +bc: Bool, +va: U32, +vb: U32,
  +hc: {Cr.Cir.eval.in(in_func, c, st) == Some{Bool.to_u32(bc)} : Maybe<&2, U32>},
  +ha: {Cr.Cir.eval.in(in_func, a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval.in(in_func, b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(in_func, Mc.M.pick(c, a, b), st) == Some{Bool.pick(U32, bc, va, vb)} : Maybe<&2, U32>}:
  +vc = Bool.to_u32(bc)
  +e1 = up.eval_op(in_func, Cr.Cir.Op.sub{}, Mc.M.c(0), c, st, 0, vc, {==}, hc)
  +e2 = up.eval_op(in_func, Cr.Cir.Op.and{}, a, Mc.M.sub(Mc.M.c(0), c), st, va, U32.sub(0, vc), ha, e1)
  +e3 = up.eval_op(in_func, Cr.Cir.Op.sub{}, c, Mc.M.c(1), st, vc, 1, hc, {==})
  +e4 = up.eval_op(in_func, Cr.Cir.Op.and{}, b, Mc.M.sub(c, Mc.M.c(1)), st, vb, U32.sub(vc, 1), hb, e3)
  +e5 = up.eval_op(in_func, Cr.Cir.Op.or{}, Mc.M.and(a, Mc.M.sub(Mc.M.c(0), c)), Mc.M.and(b, Mc.M.sub(c, Mc.M.c(1))),
    st, U32.and(va, U32.sub(0, vc)), U32.and(vb, U32.sub(vc, 1)), e2, e4)
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, Mc.M.pick(c, a, b), st),
    Some{U32.or(U32.and(va, U32.sub(0, vc)), U32.and(vb, U32.sub(vc, 1)))}, Some{Bool.pick(U32, bc, va, vb)},
    e5, Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
      U32.or(U32.and(va, U32.sub(0, vc)), U32.and(vb, U32.sub(vc, 1))), Bool.pick(U32, bc, va, vb), up.pick_val(bc, va, vb)))

# WP.go and Tot.go steppers
# -------------------------

def up.tot_nop(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, q: Q(st)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.nop{}, st, b, Q, H):
  (0n, q)

def up.wp_set(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +r: Nat, +e: Cr.Cir.Expr, st: Cr.Cir.State, +b: Nat,
  -K0: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H0: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval.in(in_func, e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}, q: K0(H0, Lg.St.set(st, r, v))) ->
  Lg.WP.go(funcs, in_func, Cr.Cir.Stmt.set{r, e}, b, K0, H0, st):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, e, s), Some{v}, he) :
        Lg.WP.ok(Cr.Cir.exec.set(r, _, s), Lg.Lim(s), b, K0, H0)
      %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hr) :
        Lg.WP.ok(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, v), s), Lg.Lim(s), b, K0, H0)
      q

def up.wp_store(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +k: Nat, +ec: Cr.Cir.Expr, +ev: Cr.Cir.Expr, st: Cr.Cir.State, +b: Nat,
  -K0: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H0: U32 -> Cr.Cir.State -> Type,
  +c: U32, +v: U32,
  +hc: {Cr.Cir.eval.in(in_func, ec, st) == Some{c} : Maybe<&2, U32>},
  +hv: {Cr.Cir.eval.in(in_func, ev, st) == Some{v} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c) == True{} : Bool}, q: K0(H0, Lg.St.store(st, k, c, v))) ->
  Lg.WP.go(funcs, in_func, Cr.Cir.Stmt.store{k, ec, ev}, b, K0, H0, st):
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, ec, s), Some{c}, hc) :
        Lg.WP.ok(Cr.Cir.exec.store(k, _, Cr.Cir.eval.in(in_func, ev, s), s), Lg.Lim(s), b, K0, H0)
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, ev, s), Some{v}, hv) :
        Lg.WP.ok(Cr.Cir.exec.store(k, Some{c}, _, s), Lg.Lim(s), b, K0, H0)
      %Equal.sym(Bool, Cr.Cir.is_cell(c, image, first, next), True{}, hi) :
        Lg.WP.ok(Cr.Cir.exec.store.if(_, k, c, v, s), Lg.Lim(s), b, K0, H0)
      q

def up.tot_set(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval.in(in_func, e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}, q: Q(Lg.St.set(st, r, v))) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.set{r, e}, st, b, Q, H):
  Lg.tot.of_wp.go(funcs, in_func, Cr.Cir.Stmt.set{r, e}, st, b, _ => x => Q(x), H,
    up.wp_set(funcs, in_func, r, e, st, b, _ => x => Q(x), H, v, he, hr, q))

def up.tot_set_seq(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +r: Nat, +e: Cr.Cir.Expr, +rest: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval.in(in_func, e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  t: Lg.Tot.go(funcs, in_func, rest, Lg.St.set(st, r, v), b, Q, H)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{r, e}, rest}, st, b, Q, H):
  Lg.tot.seq.go(funcs, in_func, Cr.Cir.Stmt.set{r, e}, rest, st, b, Q, H,
    up.tot_set(funcs, in_func, r, e, st, b, x => Lg.Tot.go(funcs, in_func, rest, x, b, Q, H), H, v, he, hr, t))

def up.tot_store(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +k: Nat, +ec: Cr.Cir.Expr, +ev: Cr.Cir.Expr,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +c: U32, +v: U32, +hc: {Cr.Cir.eval.in(in_func, ec, st) == Some{c} : Maybe<&2, U32>},
  +hv: {Cr.Cir.eval.in(in_func, ev, st) == Some{v} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c) == True{} : Bool}, q: Q(Lg.St.store(st, k, c, v))) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.store{k, ec, ev}, st, b, Q, H):
  Lg.tot.of_wp.go(funcs, in_func, Cr.Cir.Stmt.store{k, ec, ev}, st, b, _ => x => Q(x), H,
    up.wp_store(funcs, in_func, k, ec, ev, st, b, _ => x => Q(x), H, c, v, hc, hv, hi, q))

def up.tot_store_seq(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +k: Nat, +ec: Cr.Cir.Expr, +ev: Cr.Cir.Expr,
  +rest: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +c: U32, +v: U32, +hc: {Cr.Cir.eval.in(in_func, ec, st) == Some{c} : Maybe<&2, U32>},
  +hv: {Cr.Cir.eval.in(in_func, ev, st) == Some{v} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, c) == True{} : Bool},
  t: Lg.Tot.go(funcs, in_func, rest, Lg.St.store(st, k, c, v), b, Q, H)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.store{k, ec, ev}, rest}, st, b, Q, H):
  Lg.tot.seq.go(funcs, in_func, Cr.Cir.Stmt.store{k, ec, ev}, rest, st, b, Q, H,
    up.tot_store(funcs, in_func, k, ec, ev, st, b, x => Lg.Tot.go(funcs, in_func, rest, x, b, Q, H), H, c, v, hc, hv, hi, t))

def up.tot_if_t(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval.in(in_func, c, st) == Some{v} : Maybe<&2, U32>},
  +hnz: {U32.is_zero(v) == False{} : Bool}, t: Lg.Tot.go(funcs, in_func, y, st, b, Q, H)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.if{c, y, n}, st, b, Q, H):
  Lg.tot.if.go(funcs, in_func, c, y, n, st, b, Q, H, v, he,
    (%Equal.sym(Bool, U32.is_zero(v), False{}, hnz) : Lg.Tot.go(funcs, in_func, Bool.pick(Cr.Cir.Stmt, _, n, y), st, b, Q, H); t))

def up.tot_if_f(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval.in(in_func, c, st) == Some{v} : Maybe<&2, U32>},
  +hz: {U32.is_zero(v) == True{} : Bool}, t: Lg.Tot.go(funcs, in_func, n, st, b, Q, H)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.if{c, y, n}, st, b, Q, H):
  Lg.tot.if.go(funcs, in_func, c, y, n, st, b, Q, H, v, he,
    (%Equal.sym(Bool, U32.is_zero(v), True{}, hz) : Lg.Tot.go(funcs, in_func, Bool.pick(Cr.Cir.Stmt, _, n, y), st, b, Q, H); t))

def up.tot_seq_assoc(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +d: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  t: Lg.Tot.go(funcs, in_func, a, st, b, x => Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.seq{c, d}, x, b, Q, Lg.No), Lg.No)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.seq{a, Cr.Cir.Stmt.seq{c, d}}, st, b, Q, Lg.No):
  Lg.tot.seq.go(funcs, in_func, a, Cr.Cir.Stmt.seq{c, d}, st, b, Q, Lg.No, t)

# Generic M.switch (br_table) rule for Lg.Tot.go
# ----------------------------------------------

def up.switch_pick(cases: List<&2, Cr.Cir.Stmt>, other: Cr.Cir.Stmt, idx: Nat) -> Cr.Cir.Stmt:
  match cases idx:
    case Nil{} _:
      other
    case Con{s, _} 0n:
      s
    case Con{_, rest} 1n+p:
      up.switch_pick(rest, other, p)

def up.exec_go_br_table(f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +e: Cr.Cir.Expr, +n: Nat, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.br_table{e, n}, st) == Cr.Cir.exec.br_table(Cr.Cir.eval.in(in_func, e, st), n, st) : Cr.Cir.Out}:
  match f:
    case 0n:
      {==}
    case 1n+_:
      {==}

def up.exec_go_arm(f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +inner: Cr.Cir.Stmt, +body: Cr.Cir.Stmt, +rem: Nat, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.arm{inner, body, rem}, st) ==
   Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, in_func, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, in_func, body, t)) : Cr.Cir.Out}:
  match f:
    case 0n:
      {==}
    case 1n+_:
      {==}

def up.exec_go_switch_end(f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +inner: Cr.Cir.Stmt, +other: Cr.Cir.Stmt, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.switch_end{inner, other}, st) ==
   Cr.Cir.exec.switch_end(Cr.Cir.exec.go(f, funcs, in_func, inner, st), t => Cr.Cir.exec.go(f, funcs, in_func, other, t)) : Cr.Cir.Out}:
  match f:
    case 0n:
      {==}
    case 1n+_:
      {==}

def up.wrap_br_done(cases: List<&2, Cr.Cir.Stmt>, +f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool,
  +inner: Cr.Cir.Stmt, +st: Cr.Cir.State, +st2: Cr.Cir.State, +rem: Nat,
  +hrem: {rem == List.length(&2, Cr.Cir.Stmt, cases) : Nat},
  +he: {Cr.Cir.exec.go(f, funcs, in_func, inner, st) == Cr.Cir.Out.br{rem, st2} : Cr.Cir.Out}) ->
  {Cr.Cir.exec.go(f, funcs, in_func, Mc.M.switch.wrap(cases, inner, rem), st) == Cr.Cir.Out.br{0n, st2} : Cr.Cir.Out}:
  match cases:
    case Nil{}:
      Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, in_func, inner, st), Cr.Cir.Out.br{rem, st2}, Cr.Cir.Out.br{0n, st2},
        he, Equal.cong(Nat, Cr.Cir.Out, z => Cr.Cir.Out.br{z, st2}, rem, 0n, hrem))
    case Con{+s, +rest}:
      +p = List.length(&2, Cr.Cir.Stmt, rest)
      +erem = Equal.trans(Nat, Nat.sub(rem, 1n), Nat.sub(1n+p, 1n), p,
        Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), rem, 1n+p, hrem), up.nat_sub_zero(p))
      +he1 = Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, in_func, inner, st), Cr.Cir.Out.br{rem, st2}, Cr.Cir.Out.br{1n+p, st2},
        he, Equal.cong(Nat, Cr.Cir.Out, z => Cr.Cir.Out.br{z, st2}, rem, 1n+p, hrem))
      +harm = Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.arm{inner, s, rem}, st),
        Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, in_func, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, in_func, s, t)),
        Cr.Cir.Out.br{Nat.sub(rem, 1n), st2},
        up.exec_go_arm(f, funcs, in_func, inner, s, rem, st),
        Equal.trans(Cr.Cir.Out,
          Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, in_func, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, in_func, s, t)),
          Cr.Cir.exec.arm(Cr.Cir.Out.br{1n+p, st2}, rem, t => Cr.Cir.exec.go(f, funcs, in_func, s, t)),
          Cr.Cir.Out.br{Nat.sub(rem, 1n), st2},
          Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.arm(z, rem, t => Cr.Cir.exec.go(f, funcs, in_func, s, t)),
            Cr.Cir.exec.go(f, funcs, in_func, inner, st), Cr.Cir.Out.br{1n+p, st2}, he1),
          Equal.cong(Nat, Cr.Cir.Out, z => Cr.Cir.Out.br{z, st2}, p, Nat.sub(rem, 1n), Equal.sym(Nat, Nat.sub(rem, 1n), p, erem))))
      up.wrap_br_done(rest, f, funcs, in_func, Cr.Cir.Stmt.arm{inner, s, rem}, st, st2, Nat.sub(rem, 1n), erem, harm)

def up.wrap_oom(cases: List<&2, Cr.Cir.Stmt>, +f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool,
  +inner: Cr.Cir.Stmt, +st: Cr.Cir.State, +rem: Nat,
  +he: {Cr.Cir.exec.go(f, funcs, in_func, inner, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}) ->
  {Cr.Cir.exec.go(f, funcs, in_func, Mc.M.switch.wrap(cases, inner, rem), st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}:
  match cases:
    case Nil{}:
      he
    case Con{+s, +rest}:
      +harm = Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.arm{inner, s, rem}, st),
        Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, in_func, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, in_func, s, t)),
        Cr.Cir.Out.out_of_memory{},
        up.exec_go_arm(f, funcs, in_func, inner, s, rem, st),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.arm(z, rem, t => Cr.Cir.exec.go(f, funcs, in_func, s, t)),
          Cr.Cir.exec.go(f, funcs, in_func, inner, st), Cr.Cir.Out.out_of_memory{}, he))
      up.wrap_oom(rest, f, funcs, in_func, Cr.Cir.Stmt.arm{inner, s, rem}, st, Nat.sub(rem, 1n), harm)

def up.arm_after_ok(r: Cr.Cir.Out, +lim: Nat, +b: Nat, -Q: Cr.Cir.State -> Type, +k: Nat,
  +f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +rest: List<&2, Cr.Cir.Stmt>,
  +inner: Cr.Cir.Stmt, +s: Cr.Cir.Stmt, +st: Cr.Cir.State,
  +hk: {k == List.length(&2, Cr.Cir.Stmt, rest) : Nat},
  +he: {Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.arm{inner, s, 1n+k}, st) == Cr.Cir.exec.arm.after(r, 1n+k) : Cr.Cir.Out},
  +other: Cr.Cir.Stmt,
  hok: Lg.Ok(r, lim, b, Q, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+k}, k), other}, st), lim, b, Q, Lg.No):
  match r:
    case Cr.Cir.Out.next{+st2}:
      +he2 = up.wrap_br_done(rest, f, funcs, in_func, Cr.Cir.Stmt.arm{inner, s, 1n+k}, st, st2, k, hk, he)
      +ese = Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+k}, k), other}, st),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(f, funcs, in_func, Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+k}, k), st), t => Cr.Cir.exec.go(f, funcs, in_func, other, t)),
        Cr.Cir.Out.next{st2},
        up.exec_go_switch_end(f, funcs, in_func, Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+k}, k), other, st),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.switch_end(z, t => Cr.Cir.exec.go(f, funcs, in_func, other, t)),
          Cr.Cir.exec.go(f, funcs, in_func, Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+k}, k), st), Cr.Cir.Out.br{0n, st2}, he2))
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+k}, k), other}, st), Cr.Cir.Out.next{st2}, ese) :
        Lg.Ok(_, lim, b, Q, Lg.No)
      hok
    case Cr.Cir.Out.out_of_memory{}:
      +he2 = up.wrap_oom(rest, f, funcs, in_func, Cr.Cir.Stmt.arm{inner, s, 1n+k}, st, k, he)
      +ese = Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+k}, k), other}, st),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(f, funcs, in_func, Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+k}, k), st), t => Cr.Cir.exec.go(f, funcs, in_func, other, t)),
        Cr.Cir.Out.out_of_memory{},
        up.exec_go_switch_end(f, funcs, in_func, Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+k}, k), other, st),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.switch_end(z, t => Cr.Cir.exec.go(f, funcs, in_func, other, t)),
          Cr.Cir.exec.go(f, funcs, in_func, Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+k}, k), st), Cr.Cir.Out.out_of_memory{}, he2))
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+k}, k), other}, st), Cr.Cir.Out.out_of_memory{}, ese) :
        Lg.Ok(_, lim, b, Q, Lg.No)
      hok
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+k}, k), other}, st), lim, b, Q, Lg.No), hok)
    case Cr.Cir.Out.halt{_, _}:
      Empty.absurd(Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+k}, k), other}, st), lim, b, Q, Lg.No), hok)
    case Cr.Cir.Out.trap{}:
      Empty.absurd(Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+k}, k), other}, st), lim, b, Q, Lg.No), hok)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+k}, k), other}, st), lim, b, Q, Lg.No), hok)

def up.exit_block_ok(r: Cr.Cir.Out, +lim: Nat, +b: Nat, -Q: Cr.Cir.State -> Type, hok: Lg.Ok(r, lim, b, Q, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.exit_block(r), lim, b, Q, Lg.No):
  match r:
    case Cr.Cir.Out.next{_}:
      hok
    case Cr.Cir.Out.out_of_memory{}:
      hok
    case Cr.Cir.Out.br{+d, +s}:
      Empty.absurd(Lg.Ok(Cr.Cir.exec.exit_block(Cr.Cir.Out.br{d, s}), lim, b, Q, Lg.No), hok)
    case Cr.Cir.Out.halt{+k, +s}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.halt{k, s}, lim, b, Q, Lg.No), hok)
    case Cr.Cir.Out.trap{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.trap{}, lim, b, Q, Lg.No), hok)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.not_done{}, lim, b, Q, Lg.No), hok)

def up.br_target_le(+n: Nat, +v: U32, +acc: Nat) -> N.Le(Cr.Cir.br_table.target(n, v, acc), Nat.add(acc, n)):
  match n:
    case 0n:
      N.le_rw_r(acc, acc, Nat.add(acc, 0n), Equal.sym(Nat, Nat.add(acc, 0n), acc, N.add_zero(acc)), N.le_refl(acc))
    case 1n+p:
      K.bool.case(U32.is_zero(v), N.Le(Bool.pick(Nat, U32.is_zero(v), acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)), Nat.add(acc, 1n+p)),
        ht => (
          %Equal.sym(Bool, U32.is_zero(v), True{}, ht) : N.Le(Bool.pick(Nat, _, acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)), Nat.add(acc, 1n+p))
          N.le_add_r(acc, 1n+p)),
        hf => (
          %Equal.sym(Bool, U32.is_zero(v), False{}, hf) : N.Le(Bool.pick(Nat, _, acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)), Nat.add(acc, 1n+p))
          N.le_rw_r(Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc), 1n+Nat.add(acc, p), Nat.add(acc, 1n+p),
            Equal.sym(Nat, Nat.add(acc, 1n+p), 1n+Nat.add(acc, p), N.add_succ_r(acc, p)),
            up.br_target_le(p, U32.sub(v, 1), 1n+acc))))

def up.arm_br_step(p: Nat, +st: Cr.Cir.State, +rem: Nat, rb: Cr.Cir.State -> Cr.Cir.Out) ->
  {Cr.Cir.exec.arm(Cr.Cir.Out.br{p, st}, rem, rb) == Cr.Cir.exec.br_depth(p, st) : Cr.Cir.Out}:
  match p:
    case 0n:
      {==}
    case 1n+_:
      {==}

def up.switch_go_le(cases: List<&2, Cr.Cir.Stmt>, +other: Cr.Cir.Stmt, +idx: Nat,
  +f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +inner: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, +rem: Nat,
  +hrem: {rem == List.length(&2, Cr.Cir.Stmt, cases) : Nat},
  +hle: N.Le(idx, List.length(&2, Cr.Cir.Stmt, cases)),
  +he: {Cr.Cir.exec.go(f, funcs, in_func, inner, st) == Cr.Cir.exec.br_depth(idx, st) : Cr.Cir.Out},
  hok: Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, up.switch_pick(cases, other, idx), st), Lg.Lim(st), b, Q, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(cases, inner, rem), other}, st), Lg.Lim(st), b, Q, Lg.No):
  match cases idx:
    case Nil{} 0n:
      +ese = Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.switch_end{inner, other}, st),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(f, funcs, in_func, inner, st), t => Cr.Cir.exec.go(f, funcs, in_func, other, t)),
        Cr.Cir.exec.exit_block(Cr.Cir.exec.go(f, funcs, in_func, other, st)),
        up.exec_go_switch_end(f, funcs, in_func, inner, other, st),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.switch_end(z, t => Cr.Cir.exec.go(f, funcs, in_func, other, t)),
          Cr.Cir.exec.go(f, funcs, in_func, inner, st), Cr.Cir.Out.next{st}, he))
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.switch_end{inner, other}, st),
        Cr.Cir.exec.exit_block(Cr.Cir.exec.go(f, funcs, in_func, other, st)), ese) : Lg.Ok(_, Lg.Lim(st), b, Q, Lg.No)
      up.exit_block_ok(Cr.Cir.exec.go(f, funcs, in_func, other, st), Lg.Lim(st), b, Q, hok)
    case Nil{} 1n+_:
      Empty.absurd(Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.switch_end{inner, other}, st), Lg.Lim(st), b, Q, Lg.No), hle)
    case Con{+s, +rest} 0n:
      +k = List.length(&2, Cr.Cir.Stmt, rest)
      %Equal.sym(Nat, rem, 1n+k, hrem) :
        Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, _}, Nat.sub(_, 1n)), other}, st), Lg.Lim(st), b, Q, Lg.No)
      %Equal.sym(Nat, Nat.sub(k, 0n), k, up.nat_sub_zero(k)) :
        Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+k}, _), other}, st), Lg.Lim(st), b, Q, Lg.No)
      +harm = Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.arm{inner, s, 1n+k}, st),
        Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, in_func, inner, st), 1n+k, t => Cr.Cir.exec.go(f, funcs, in_func, s, t)),
        Cr.Cir.exec.arm.after(Cr.Cir.exec.go(f, funcs, in_func, s, st), 1n+k),
        up.exec_go_arm(f, funcs, in_func, inner, s, 1n+k, st),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.arm(z, 1n+k, t => Cr.Cir.exec.go(f, funcs, in_func, s, t)),
          Cr.Cir.exec.go(f, funcs, in_func, inner, st), Cr.Cir.Out.next{st}, he))
      up.arm_after_ok(Cr.Cir.exec.go(f, funcs, in_func, s, st), Lg.Lim(st), b, Q, k, f, funcs, in_func, rest, inner, s, st, {==}, harm, other, hok)
    case Con{+s, +rest} 1n+p:
      +k = List.length(&2, Cr.Cir.Stmt, rest)
      +erem = Equal.trans(Nat, Nat.sub(rem, 1n), Nat.sub(1n+k, 1n), k,
        Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), rem, 1n+k, hrem), up.nat_sub_zero(k))
      +harm = Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.arm{inner, s, rem}, st),
        Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, in_func, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, in_func, s, t)),
        Cr.Cir.exec.br_depth(p, st),
        up.exec_go_arm(f, funcs, in_func, inner, s, rem, st),
        Equal.trans(Cr.Cir.Out,
          Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, in_func, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, in_func, s, t)),
          Cr.Cir.exec.arm(Cr.Cir.Out.br{p, st}, rem, t => Cr.Cir.exec.go(f, funcs, in_func, s, t)),
          Cr.Cir.exec.br_depth(p, st),
          Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.arm(z, rem, t => Cr.Cir.exec.go(f, funcs, in_func, s, t)),
            Cr.Cir.exec.go(f, funcs, in_func, inner, st), Cr.Cir.Out.br{p, st}, he),
          up.arm_br_step(p, st, rem, t => Cr.Cir.exec.go(f, funcs, in_func, s, t))))
      up.switch_go_le(rest, other, p, f, funcs, in_func, Cr.Cir.Stmt.arm{inner, s, rem}, st, b, Q, Nat.sub(rem, 1n), erem, hle, harm, hok)

def up.tot_switch(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +e: Cr.Cir.Expr, +cases: List<&2, Cr.Cir.Stmt>,
  +other: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval.in(in_func, e, st) == Some{v} : Maybe<&2, U32>},
  t: Lg.Tot.go(funcs, in_func, up.switch_pick(cases, other, Cr.Cir.br_table.target(List.length(&2, Cr.Cir.Stmt, cases), v, 0n)), st, b, Q, Lg.No)) ->
  Lg.Tot.go(funcs, in_func, Mc.M.switch(e, cases, other), st, b, Q, Lg.No):
  match t:
    case Tuple{+f, hok}:
      +n = List.length(&2, Cr.Cir.Stmt, cases)
      +idx = Cr.Cir.br_table.target(n, v, 0n)
      +hbr = Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.br_table{e, n}, st),
        Cr.Cir.exec.br_table(Cr.Cir.eval.in(in_func, e, st), n, st), Cr.Cir.exec.br_depth(idx, st),
        up.exec_go_br_table(f, funcs, in_func, e, n, st),
        Equal.cong(Maybe<&2, U32>, Cr.Cir.Out, z => Cr.Cir.exec.br_table(z, n, st), Cr.Cir.eval.in(in_func, e, st), Some{v}, he))
      (f, up.switch_go_le(cases, other, idx, f, funcs, in_func, Cr.Cir.Stmt.br_table{e, n}, st, b, Q, n, {==},
        up.br_target_le(n, v, 0n), hbr, hok))

# Generic Cir.Stmt.call rule for Lg.Tot.go
# ----------------------------------------

def up.tot_call_ret_step(st2: Cr.Cir.State, +ret: List<&2, Cr.Cir.Expr>, +caller_regs: List<&2, U32>,
  +dsts: List<&2, Nat>, +oom_zero: Bool, +lim: Nat, +b: Nat, -Q: Cr.Cir.State -> Type,
  p: &vs:List<&2, U32> -> &regs2:List<&2, U32> ->
    {Cr.Cir.eval.many(True{}, ret, st2) == Some{vs} : Maybe<&2, List<&2, U32>>} &
    ({Cr.Cir.regs.set_many(caller_regs, dsts, vs) == Some{regs2} : Maybe<&2, List<&2, U32>>} &
     ({Cr.Cir.call.is_oom_vals(oom_zero, vs) == False{} : Bool} & Q(R.Regs.with(st2, regs2))))) ->
  Lg.Ok(Cr.Cir.exec.call.ret(Cr.Cir.eval.many(True{}, ret, st2), caller_regs, dsts, oom_zero, st2), lim, b, Q, Lg.No):
  match st2 p:
    case Cr.Cir.State{_, +cells2, +free2, +next2, +first2, +image2, +pages2, +limit2, +input2, +out2, +outn2}
         Tuple{+vs, Tuple{+regs2, Tuple{ev, Tuple{eset, Tuple{enoom, hq}}}}}:
      %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.eval.many(True{}, ret, st2), Some{vs}, ev) :
        Lg.Ok(Cr.Cir.exec.call.ret(_, caller_regs, dsts, oom_zero, st2), lim, b, Q, Lg.No)
      %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.regs.set_many(caller_regs, dsts, vs), Some{regs2}, eset) :
        Lg.Ok(Cr.Cir.exec.call.store(_, oom_zero, vs, st2), lim, b, Q, Lg.No)
      %Equal.sym(Bool, Cr.Cir.call.is_oom_vals(oom_zero, vs), False{}, enoom) :
        Lg.Ok(Cr.Cir.exec.call.oom_check(_, Cr.Cir.State{regs2, cells2, free2, next2, first2, image2, pages2, limit2, input2, out2, outn2}), lim, b, Q, Lg.No)
      hq

def up.tot_call_out(r: Cr.Cir.Out, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>,
  +caller_regs: List<&2, U32>, +dsts: List<&2, Nat>, +oom_zero: Bool, +lim: Nat, +b: Nat,
  -Q_body: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type,
  +hoom_ok: {oom_zero && Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, dsts)) &&
    Cr.Cir.call.is_oom_vals(True{}, oom) && Cr.Cir.regs.all_in(List.length(&2, U32, caller_regs), dsts) == True{} : Bool},
  hret: @+st2: Cr.Cir.State -> Q_body(st2) ->
    &vs:List<&2, U32> -> &regs2:List<&2, U32> ->
      {Cr.Cir.eval.many(True{}, ret, st2) == Some{vs} : Maybe<&2, List<&2, U32>>} &
      ({Cr.Cir.regs.set_many(caller_regs, dsts, vs) == Some{regs2} : Maybe<&2, List<&2, U32>>} &
       ({Cr.Cir.call.is_oom_vals(oom_zero, vs) == False{} : Bool} & Q(R.Regs.with(st2, regs2)))),
  hok: Lg.Ok(r, lim, b, Q_body, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.call.done(r, ret, oom, caller_regs, dsts, oom_zero), lim, b, Q, Lg.No):
  match r:
    case Cr.Cir.Out.next{+st2}:
      up.tot_call_ret_step(st2, ret, caller_regs, dsts, oom_zero, lim, b, Q, hret(st2, hok))
    case Cr.Cir.Out.out_of_memory{}:
      %Equal.sym(Bool, oom_zero && Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, dsts)) &&
        Cr.Cir.call.is_oom_vals(True{}, oom) && Cr.Cir.regs.all_in(List.length(&2, U32, caller_regs), dsts), True{}, hoom_ok) :
        Lg.Ok(Cr.Cir.exec.call.oom_ok(_), lim, b, Q, Lg.No)
      hok
    case Cr.Cir.Out.halt{_, _}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.trap{}, lim, b, Q, Lg.No), hok)
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.trap{}, lim, b, Q, Lg.No), hok)
    case Cr.Cir.Out.trap{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.trap{}, lim, b, Q, Lg.No), hok)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.not_done{}, lim, b, Q, Lg.No), hok)

def up.tot_call(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +fn: U32, +args: List<&2, Cr.Cir.Expr>,
  +dsts: List<&2, Nat>, +oom_zero: Bool, st: Cr.Cir.State, +b: Nat,
  +p: Nat, +regs: Nat, +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>, +vals: List<&2, U32>,
  -Q_body: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type,
  +hfn: {List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)) == Some{Cr.Cir.Func{p, regs, body, ret, oom}} : Maybe<&2, Cr.Cir.Func>},
  +heval: {Cr.Cir.eval.many(in_func, args, st) == Some{vals} : Maybe<&2, List<&2, U32>>},
  +hok_sig: {Nat.is_eq(List.length(&2, U32, vals), p) && Nat.is_le(p, regs) &&
    Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), List.length(&2, Nat, dsts)) == True{} : Bool},
  +hoom_ok: {oom_zero && Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, dsts)) &&
    Cr.Cir.call.is_oom_vals(True{}, oom) && Cr.Cir.regs.all_in(Lg.St.nregs(st), dsts) == True{} : Bool},
  tbody: Lg.Tot.go(funcs, True{}, body, R.Regs.with(st, List.append(&2, U32, vals, List.replicate(U32, Nat.sub(regs, p), 0))), b, Q_body, Lg.No),
  hret: @+st2: Cr.Cir.State -> Q_body(st2) ->
    &vs:List<&2, U32> -> &regs2:List<&2, U32> ->
      {Cr.Cir.eval.many(True{}, ret, st2) == Some{vs} : Maybe<&2, List<&2, U32>>} &
      ({Cr.Cir.regs.set_many(Lg.St.regs(st), dsts, vs) == Some{regs2} : Maybe<&2, List<&2, U32>>} &
       ({Cr.Cir.call.is_oom_vals(oom_zero, vs) == False{} : Bool} & Q(R.Regs.with(st2, regs2))))) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.call{fn, args, dsts, oom_zero}, st, b, Q, Lg.No):
  match st tbody:
    case Cr.Cir.State{+caller_regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn} Tuple{+fb, hokb}:
      +s0 = {Cr.Cir.State{caller_regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +callee_regs = List.append(&2, U32, vals, List.replicate(U32, Nat.sub(regs, p), 0))
      +callee_st = {Cr.Cir.State{callee_regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      res = {(%Equal.sym(Maybe<&2, Cr.Cir.Func>, List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)), Some{Cr.Cir.Func{p, regs, body, ret, oom}}, hfn) :
        Lg.Ok(Cr.Cir.exec.call.of(_, Cr.Cir.eval.many(in_func, args, s0), dsts, oom_zero, s0, bd => cst => Cr.Cir.exec.go(fb, funcs, True{}, bd, cst)), Lg.Lim(s0), b, Q, Lg.No);
        %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.eval.many(in_func, args, s0), Some{vals}, heval) :
        Lg.Ok(Cr.Cir.exec.call.of(Some{Cr.Cir.Func{p, regs, body, ret, oom}}, _, dsts, oom_zero, s0, bd => cst => Cr.Cir.exec.go(fb, funcs, True{}, bd, cst)), Lg.Lim(s0), b, Q, Lg.No);
        %Equal.sym(Bool, Nat.is_eq(List.length(&2, U32, vals), p) && Nat.is_le(p, regs) && Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), List.length(&2, Nat, dsts)), True{}, hok_sig) :
        Lg.Ok(Cr.Cir.exec.call.run(_, p, regs, body, ret, oom, vals, dsts, oom_zero, s0, bd => cst => Cr.Cir.exec.go(fb, funcs, True{}, bd, cst)), Lg.Lim(s0), b, Q, Lg.No);
        up.tot_call_out(Cr.Cir.exec.go(fb, funcs, True{}, body, callee_st), ret, oom, caller_regs, dsts, oom_zero, Lg.Lim(s0), b, Q_body, Q, hoom_ok, hret, hokb)) :
        Lg.Ok(Cr.Cir.exec.go(1n+fb, funcs, in_func, Cr.Cir.Stmt.call{fn, args, dsts, oom_zero}, s0), Lg.Lim(s0), b, Q, Lg.No)}
      (1n+fb, res)

# =============================================================================
# Section 2: Heap/Fix/ImgOK Unpacking & Lifted in_func Primitives
# =============================================================================

# Unpacking Hp.H and Hp.Fix
# -------------------------

def up.h_cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool}:
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h)

def up.h_p6(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st) == True{} : Bool}:
  K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h)

def up.h_chs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Chs(chs, x, st) == True{} : Bool}:
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), up.h_p6(x, st, L, rs, fs, chs, h))

def up.h_p5(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) == True{} : Bool}:
  K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), up.h_p6(x, st, L, rs, fs, chs, h))

def up.h_frs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Frs(fs, x, st) == True{} : Bool}:
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st), Hp.Frs(fs, x, st), up.h_p5(x, st, L, rs, fs, chs, h))

def up.h_p4(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) == True{} : Bool}:
  K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st), Hp.Frs(fs, x, st), up.h_p5(x, st, L, rs, fs, chs, h))

def up.h_rts(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Rts(rs, x, st) == True{} : Bool}:
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L),
    Hp.Rts(rs, x, st), up.h_p4(x, st, L, rs, fs, chs, h))

def up.h_p3(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) == True{} : Bool}:
  K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L),
    Hp.Rts(rs, x, st), up.h_p4(x, st, L, rs, fs, chs, h))

def up.h_clo(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Clo(x, st, L) == True{} : Bool}:
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), up.h_p3(x, st, L, rs, fs, chs, h))

def up.h_p2(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool}:
  K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), up.h_p3(x, st, L, rs, fs, chs, h))

def up.h_cnt(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool}:
  K.bool.and_r(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), up.h_p2(x, st, L, rs, fs, chs, h))

def up.h_room(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Room(x, st, L) == True{} : Bool}:
  K.bool.and_l(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), up.h_p2(x, st, L, rs, fs, chs, h))

def up.h_part(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Part(x, st, L) == True{} : Bool}:
  K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), up.h_room(x, st, L, rs, fs, chs, h))

def up.h_fix(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Fix(x, st) == True{} : Bool}:
  K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), up.h_room(x, st, L, rs, fs, chs, h))

def up.h_mk(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h1: {Hp.Room(x, st, L) == True{} : Bool}, +h2: {Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool},
  +h3: {Hp.Clo(x, st, L) == True{} : Bool}, +h4: {Hp.Rts(rs, x, st) == True{} : Bool},
  +h5: {Hp.Frs(fs, x, st) == True{} : Bool}, +h6: {Hp.Chs(chs, x, st) == True{} : Bool},
  +h7: {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}:
  K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs),
    K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
      Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st), Hp.Chs(chs, x, st),
      K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
        Hp.Rts(rs, x, st), Hp.Frs(fs, x, st),
        K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L),
          Hp.Rts(rs, x, st),
          K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L),
            K.bool.and_i(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), h1, h2), h3), h4), h5), h6), h7)

def up.fix_free(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_zero(Lg.St.free(st)) || Lg.St.is_cell(st, Lg.St.free(st)) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.free(st)) || Lg.St.is_cell(st, Lg.St.free(st)), hf)

def up.fix_9(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.free(st)) || Lg.St.is_cell(st, Lg.St.free(st)), hf)

def up.fix_8(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)),
    Hp.V.no_out(Lg.St.out(st)), up.fix_9(x, st, hf))

def up.fix_7(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), up.fix_8(x, st, hf))

def up.fix_outn(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) -> {Lg.St.outn(st) == 0 : U32}:
  K.u32.is_zero_t(Lg.St.outn(st),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
      U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
      U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
      Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), up.fix_8(x, st, hf)))

def up.fix_nregs(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) -> {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}:
  K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
      U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
      U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456),
      Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), up.fix_7(x, st, hf)))

def up.fix_6(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), up.fix_7(x, st, hf))

def up.fix_cap(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) -> {U32.is_le(Lg.St.next(st), 268435456) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 268435456), up.fix_6(x, st, hf))

def up.fix_5(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 268435456), up.fix_6(x, st, hf))

def up.fix_fi_le_nx(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) -> {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)),
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), up.fix_5(x, st, hf))

def up.fix_4(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)),
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), up.fix_5(x, st, hf))

def up.fix_im_lt_fi(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) -> {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), up.fix_4(x, st, hf))

def up.fix_3(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), up.fix_4(x, st, hf))

def up.fix_fi_eq(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) -> {Hp.Cx.fi(x) == Lg.St.first(st) : U32}:
  up.u32_eq_ok(Hp.Cx.fi(x), Lg.St.first(st),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)),
      U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), up.fix_3(x, st, hf)))

def up.fix_2(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)),
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), up.fix_3(x, st, hf))

def up.fix_im_eq(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) -> {Hp.Cx.im(x) == Lg.St.image(st) : U32}:
  up.u32_eq_ok(Hp.Cx.im(x), Lg.St.image(st),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), up.fix_2(x, st, hf)))

def up.fix_imgok(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) -> {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), up.fix_2(x, st, hf))

def up.fix_first_le_next(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_le(Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}:
  %up.fix_fi_eq(x, st, hf) : {U32.is_le(_, Lg.St.next(st)) == True{} : Bool}
  up.fix_fi_le_nx(x, st, hf)

def up.fix_next_nz(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_zero(Lg.St.next(st)) == False{} : Bool}:
  +hpos = N.le_trans(1n, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st)),
    N.le_zero(U32.to_nat(Hp.Cx.im(x))),
    N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)),
      Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), up.fix_im_lt_fi(x, st, hf)),
      Z.le.of(Hp.Cx.fi(x), Lg.St.next(st), up.fix_fi_le_nx(x, st, hf))))
  K.bool.case(U32.is_zero(Lg.St.next(st)), {U32.is_zero(Lg.St.next(st)) == False{} : Bool},
    hz => (
      +ez = K.u32.is_zero_t(Lg.St.next(st), hz)
      Empty.absurd({U32.is_zero(Lg.St.next(st)) == False{} : Bool},
        N.le_rw_r(1n, U32.to_nat(Lg.St.next(st)), 0n, Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(st), 0, ez), hpos))),
    hf0 => hf0)

def up.fix_is_cell_img(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +himg: {Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  +h1 = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), himg)
  +h2 = {(%up.fix_im_eq(x, st, hf) : {Bool.not(U32.is_zero(c)) && U32.is_le(c, _) == True{} : Bool}; h1) :
    {Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)) == True{} : Bool}}
  K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
    U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)), h2)

def up.fix_is_cell_own(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +hown: {Hp.V.own(x, st, c) == True{} : Bool}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  +h2 = {(%up.fix_fi_eq(x, st, hf) : {U32.is_le(_, c) && U32.is_lt(c, Lg.St.next(st)) == True{} : Bool}; hown) :
    {U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)) == True{} : Bool}}
  K.bool.or_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
    U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)), h2)

def up.own_nz(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +hown: {Hp.V.own(x, st, c) == True{} : Bool}) ->
  {U32.is_zero(c) == False{} : Bool}:
  +h1 = Z.le.of(Hp.Cx.fi(x), c, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown))
  +h2 = Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), up.fix_im_lt_fi(x, st, hf))
  +hpos = N.le_trans(1n, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(c), N.le_zero(U32.to_nat(Hp.Cx.im(x))),
    N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(c), h2, h1))
  K.bool.case(U32.is_zero(c), {U32.is_zero(c) == False{} : Bool},
    hz => (
      +ez = K.u32.is_zero_t(c, hz)
      Empty.absurd({U32.is_zero(c) == False{} : Bool},
        N.le_rw_r(1n, U32.to_nat(c), 0n, Equal.cong(U32, Nat, z => U32.to_nat(z), c, 0, ez), hpos))),
    hf0 => hf0)

def up.h_img(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool}:
  RP.pr.fix_img(x, st, up.h_fix(x, st, L, rs, fs, chs, hs))

def up.h_next_pos(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> N.Le(1n, U32.to_nat(Lg.St.next(st))):
  +hf = up.h_fix(x, st, L, rs, fs, chs, hs)
  N.le_trans(1n, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st)), N.le_zero(U32.to_nat(Hp.Cx.im(x))),
    N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)),
      Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), up.fix_im_lt_fi(x, st, hf)),
      Z.le.of(Hp.Cx.fi(x), Lg.St.next(st), up.fix_fi_le_nx(x, st, hf))))

def up.imgok_im_ge(+x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK(x, m) == True{} : Bool}) ->
  {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool}:
  +p4 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) &&
    Hp.ImgOK.bytes(256n, 0, m) && Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book()), h)
  +p3 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) &&
    Hp.ImgOK.bytes(256n, 0, m), Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), p4)
  +p2 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m),
    Hp.ImgOK.bytes(256n, 0, m), p3)
  K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)), Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m), p2)

def up.imgok_fixed(+x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK(x, m) == True{} : Bool}) ->
  {Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) == True{} : Bool}:
  +p4 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) &&
    Hp.ImgOK.bytes(256n, 0, m) && Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book()), h)
  +p3 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) &&
    Hp.ImgOK.bytes(256n, 0, m), Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), p4)
  +p2 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m),
    Hp.ImgOK.bytes(256n, 0, m), p3)
  K.bool.and_r(U32.is_le(307, Hp.Cx.im(x)), Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m), p2)

def up.imgok_bytes(+x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK(x, m) == True{} : Bool}) ->
  {Hp.ImgOK.bytes(256n, 0, m) == True{} : Bool}:
  +p4 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) &&
    Hp.ImgOK.bytes(256n, 0, m) && Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book()), h)
  +p3 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) &&
    Hp.ImgOK.bytes(256n, 0, m), Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), p4)
  K.bool.and_r(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m),
    Hp.ImgOK.bytes(256n, 0, m), p3)

# Lifted in_func = True primitives on with_regs(cst, cregs)
# ---------------------------------------------------------

def up.exec_go_make(f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +r: Nat,
  +f0: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, st) ==
   Cr.Cir.exec.make(r, Cr.Cir.eval.in(in_func, f0, st), Cr.Cir.eval.in(in_func, f1, st),
     Cr.Cir.eval.in(in_func, f2, st), Cr.Cir.eval.in(in_func, f3, st), st) : Cr.Cir.Out}:
  match f:
    case 0n: {==}
    case 1n+_: {==}

def up.make4_in.room(rm: Maybe<&2, U32>, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool,
  +regs: List<&2, U32>, +cregs: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32,
  +first: U32, +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>,
  +out: List<&2, Word(8n)>, +outn: U32, +b: Nat, +r: Nat,
  +f0: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, -Q: Cr.Cir.State -> Type,
  +erm: {Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), pages, limit) == rm : Maybe<&2, U32>},
  +ez: {U32.is_zero(free) == True{} : Bool},
  +hbump_ok: {U32.is_zero(outn) && Bool.not(U32.is_zero(next)) == True{} : Bool},
  +hfit: {U32.is_lt(next, 268435456) == True{} : Bool},
  +hdx_lt: {Nat.is_lt(Mc.R.dx(), List.length(&2, U32, cregs)) == True{} : Bool},
  +hr: {Nat.is_lt(r, List.length(&2, U32, regs)) == True{} : Bool},
  +h0: {Cr.Cir.eval.in(in_func, f0, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Some{v0} : Maybe<&2, U32>},
  +h1: {Cr.Cir.eval.in(in_func, f1, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Some{v1} : Maybe<&2, U32>},
  +h2: {Cr.Cir.eval.in(in_func, f2, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Some{v2} : Maybe<&2, U32>},
  +h3: {Cr.Cir.eval.in(in_func, f3, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Some{v3} : Maybe<&2, U32>},
  hokm: Lg.Ok(Cr.Cir.exec.take(U32.is_zero(free), Mc.R.dx(), Cr.Cir.Cell{v0, v1, v2, v3}, Some{Cr.Cir.Cell{v0, v1, v2, v3}},
    Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn}),
    Lg.Lim(Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn}), b,
    st2 => {st2 == R.Make.st(Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn}, Mc.R.dx(), Cr.Cir.Cell{v0, v1, v2, v3}) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No),
  hq: @+hcap: {U32.is_le(Lg.St.next(R.Make.st(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, r, Cr.Cir.Cell{v0, v1, v2, v3})), 268435456) == True{} : Bool} ->
    Q(R.Make.st(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, r, Cr.Cir.Cell{v0, v1, v2, v3}))) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3},
    Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, b, Q, Lg.No):
  match rm:
    case Some{+p}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +sw = {Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +cell = {Cr.Cir.Cell{v0, v1, v2, v3} : Cr.Cir.Cell}
      hok2 = {(%hdx_lt :
        Lg.Ok(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, cregs, Mc.R.dx(), next),
          Cr.Cir.State{cregs, Cr.Cir.Cells.set(cells, next, cell), 0, U32.inc(next), first, image, p, limit, input, out, outn}), Lg.Lim(sw), b,
          st2 => {st2 == R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No);
        %erm :
        Lg.Ok(Cr.Cir.exec.bump.of(Mc.R.dx(), cell, next, sw, _), Lg.Lim(sw), b,
          st2 => {st2 == R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No);
        %hfit :
        Lg.Ok(Cr.Cir.exec.bump.if(_, Mc.R.dx(), cell, next, pages, limit, sw), Lg.Lim(sw), b,
          st2 => {st2 == R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No);
        %hbump_ok :
        Lg.Ok(Cr.Cir.exec.bump(_, Mc.R.dx(), cell, sw), Lg.Lim(sw), b,
          st2 => {st2 == R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No);
        %ez :
        Lg.Ok(Cr.Cir.exec.take(_, Mc.R.dx(), cell, Some{cell}, sw), Lg.Lim(sw), b,
          st2 => {st2 == R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No);
        hokm) :
        {Lg.St.make.bump(sw, Mc.R.dx(), cell, p) == R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State} &
        {U32.is_le(U32.inc(next), 268435456) == True{} : Bool}}
      up.pair_elim({Lg.St.make.bump(sw, Mc.R.dx(), cell, p) == R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State},
        {U32.is_le(U32.inc(next), 268435456) == True{} : Bool},
        Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, s, b, Q, Lg.No), hok2,
        _ => hcap_inc => (
          +hcap = {(%Equal.sym(Bool, U32.is_zero(free), True{}, ez) :
            {U32.is_le(Lg.St.next(R.Make.st.of(_, s, r, cell)), 268435456) == True{} : Bool}; hcap_inc) :
            {U32.is_le(Lg.St.next(R.Make.st(s, r, cell)), 268435456) == True{} : Bool}}
          qs = hq(hcap)
          qs2 = {(%erm : Q(Lg.St.make.bump(s, r, cell, R.Alloc.or(_, pages)));
            %ez : Q(R.Make.st.of(_, s, r, cell)); qs) : Q(Lg.St.make.bump(s, r, cell, p))}
          (0n, {(%Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f0, s), Some{v0}, h0) :
            Lg.Ok(Cr.Cir.exec.make(r, _, Cr.Cir.eval.in(in_func, f1, s), Cr.Cir.eval.in(in_func, f2, s), Cr.Cir.eval.in(in_func, f3, s), s), Lg.Lim(s), b, Q, Lg.No);
            %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f1, s), Some{v1}, h1) :
            Lg.Ok(Cr.Cir.exec.make(r, Some{v0}, _, Cr.Cir.eval.in(in_func, f2, s), Cr.Cir.eval.in(in_func, f3, s), s), Lg.Lim(s), b, Q, Lg.No);
            %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f2, s), Some{v2}, h2) :
            Lg.Ok(Cr.Cir.exec.make(r, Some{v0}, Some{v1}, _, Cr.Cir.eval.in(in_func, f3, s), s), Lg.Lim(s), b, Q, Lg.No);
            %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f3, s), Some{v3}, h3) :
            Lg.Ok(Cr.Cir.exec.make(r, Some{v0}, Some{v1}, Some{v2}, _, s), Lg.Lim(s), b, Q, Lg.No);
            %Equal.sym(Bool, U32.is_zero(free), True{}, ez) :
            Lg.Ok(Cr.Cir.exec.take(_, r, cell, Some{cell}, s), Lg.Lim(s), b, Q, Lg.No);
            %Equal.sym(Bool, U32.is_zero(outn) && Bool.not(U32.is_zero(next)), True{}, hbump_ok) :
            Lg.Ok(Cr.Cir.exec.bump(_, r, cell, s), Lg.Lim(s), b, Q, Lg.No);
            %Equal.sym(Bool, U32.is_lt(next, 268435456), True{}, hfit) :
            Lg.Ok(Cr.Cir.exec.bump.if(_, r, cell, next, pages, limit, s), Lg.Lim(s), b, Q, Lg.No);
            %Equal.sym(Maybe<&2, U32>, Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), pages, limit), Some{p}, erm) :
            Lg.Ok(Cr.Cir.exec.bump.of(r, cell, next, s, _), Lg.Lim(s), b, Q, Lg.No);
            %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hr) :
            Lg.Ok(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, next),
              Cr.Cir.State{regs, Cr.Cir.Cells.set(cells, next, cell), 0, U32.inc(next), first, image, p, limit, input, out, outn}), Lg.Lim(s), b, Q, Lg.No);
            qs2) : Lg.Ok(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, s), Lg.Lim(s), b, Q, Lg.No)})))
    case None{}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +sw = {Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +cell = {Cr.Cir.Cell{v0, v1, v2, v3} : Cr.Cir.Cell}
      +hoom = {(%erm :
        Lg.Ok(Cr.Cir.exec.bump.of(Mc.R.dx(), cell, next, sw, _), Lg.Lim(sw), b,
          st2 => {st2 == R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No);
        %hfit :
        Lg.Ok(Cr.Cir.exec.bump.if(_, Mc.R.dx(), cell, next, pages, limit, sw), Lg.Lim(sw), b,
          st2 => {st2 == R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No);
        %hbump_ok :
        Lg.Ok(Cr.Cir.exec.bump(_, Mc.R.dx(), cell, sw), Lg.Lim(sw), b,
          st2 => {st2 == R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No);
        %ez :
        Lg.Ok(Cr.Cir.exec.take(_, Mc.R.dx(), cell, Some{cell}, sw), Lg.Lim(sw), b,
          st2 => {st2 == R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No);
        hokm) : {Nat.is_lt(Lg.Lim(s), b) == True{} : Bool}}
      (0n, {(%Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f0, s), Some{v0}, h0) :
        Lg.Ok(Cr.Cir.exec.make(r, _, Cr.Cir.eval.in(in_func, f1, s), Cr.Cir.eval.in(in_func, f2, s), Cr.Cir.eval.in(in_func, f3, s), s), Lg.Lim(s), b, Q, Lg.No);
        %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f1, s), Some{v1}, h1) :
        Lg.Ok(Cr.Cir.exec.make(r, Some{v0}, _, Cr.Cir.eval.in(in_func, f2, s), Cr.Cir.eval.in(in_func, f3, s), s), Lg.Lim(s), b, Q, Lg.No);
        %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f2, s), Some{v2}, h2) :
        Lg.Ok(Cr.Cir.exec.make(r, Some{v0}, Some{v1}, _, Cr.Cir.eval.in(in_func, f3, s), s), Lg.Lim(s), b, Q, Lg.No);
        %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f3, s), Some{v3}, h3) :
        Lg.Ok(Cr.Cir.exec.make(r, Some{v0}, Some{v1}, Some{v2}, _, s), Lg.Lim(s), b, Q, Lg.No);
        %Equal.sym(Bool, U32.is_zero(free), True{}, ez) :
        Lg.Ok(Cr.Cir.exec.take(_, r, cell, Some{cell}, s), Lg.Lim(s), b, Q, Lg.No);
        %Equal.sym(Bool, U32.is_zero(outn) && Bool.not(U32.is_zero(next)), True{}, hbump_ok) :
        Lg.Ok(Cr.Cir.exec.bump(_, r, cell, s), Lg.Lim(s), b, Q, Lg.No);
        %Equal.sym(Bool, U32.is_lt(next, 268435456), True{}, hfit) :
        Lg.Ok(Cr.Cir.exec.bump.if(_, r, cell, next, pages, limit, s), Lg.Lim(s), b, Q, Lg.No);
        %Equal.sym(Maybe<&2, U32>, Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), pages, limit), None{}, erm) :
        Lg.Ok(Cr.Cir.exec.bump.of(r, cell, next, s, _), Lg.Lim(s), b, Q, Lg.No);
        hoom) : Lg.Ok(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, s), Lg.Lim(s), b, Q, Lg.No)})

def up.make4_in.bump.fit(fit: Bool, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool,
  +regs: List<&2, U32>, +cregs: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32,
  +first: U32, +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>,
  +out: List<&2, Word(8n)>, +outn: U32, +b: Nat, +r: Nat,
  +f0: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, -Q: Cr.Cir.State -> Type,
  +efit: {U32.is_lt(next, 268435456) == fit : Bool},
  +ez: {U32.is_zero(free) == True{} : Bool},
  +hbump_ok: {U32.is_zero(outn) && Bool.not(U32.is_zero(next)) == True{} : Bool},
  +hdx_lt: {Nat.is_lt(Mc.R.dx(), List.length(&2, U32, cregs)) == True{} : Bool},
  +hr: {Nat.is_lt(r, List.length(&2, U32, regs)) == True{} : Bool},
  +h0: {Cr.Cir.eval.in(in_func, f0, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Some{v0} : Maybe<&2, U32>},
  +h1: {Cr.Cir.eval.in(in_func, f1, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Some{v1} : Maybe<&2, U32>},
  +h2: {Cr.Cir.eval.in(in_func, f2, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Some{v2} : Maybe<&2, U32>},
  +h3: {Cr.Cir.eval.in(in_func, f3, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Some{v3} : Maybe<&2, U32>},
  hq: @+hcap: {U32.is_le(Lg.St.next(R.Make.st(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, r, Cr.Cir.Cell{v0, v1, v2, v3})), 268435456) == True{} : Bool} ->
    Q(R.Make.st(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, r, Cr.Cir.Cell{v0, v1, v2, v3})),
  hokm: Lg.Ok(Cr.Cir.exec.take(U32.is_zero(free), Mc.R.dx(), Cr.Cir.Cell{v0, v1, v2, v3}, Some{Cr.Cir.Cell{v0, v1, v2, v3}},
    Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn}),
    Lg.Lim(Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn}), b,
    st2 => {st2 == R.Make.st(Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn}, Mc.R.dx(), Cr.Cir.Cell{v0, v1, v2, v3}) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3},
    Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, b, Q, Lg.No):
  match fit:
    case True{}:
      up.make4_in.room(Cr.Cir.room(U32.add(Cr.Cir.at(next), 15), pages, limit),
        funcs, in_func, regs, cregs, cells, free, next, first, image, pages, limit, input, out, outn, b, r,
        f0, f1, f2, f3, v0, v1, v2, v3, Q, {==}, ez, hbump_ok, efit, hdx_lt, hr, h0, h1, h2, h3, hokm, hq)
    case False{}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +sw = {Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +cell = {Cr.Cir.Cell{v0, v1, v2, v3} : Cr.Cir.Cell}
      +hoom = {(%efit :
        Lg.Ok(Cr.Cir.exec.bump.if(_, Mc.R.dx(), cell, next, pages, limit, sw), Lg.Lim(sw), b,
          st2 => {st2 == R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No);
        %hbump_ok :
        Lg.Ok(Cr.Cir.exec.bump(_, Mc.R.dx(), cell, sw), Lg.Lim(sw), b,
          st2 => {st2 == R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No);
        %ez :
        Lg.Ok(Cr.Cir.exec.take(_, Mc.R.dx(), cell, Some{cell}, sw), Lg.Lim(sw), b,
          st2 => {st2 == R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No);
        hokm) : {Nat.is_lt(Lg.Lim(s), b) == True{} : Bool}}
      (0n, {(%Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f0, s), Some{v0}, h0) :
        Lg.Ok(Cr.Cir.exec.make(r, _, Cr.Cir.eval.in(in_func, f1, s), Cr.Cir.eval.in(in_func, f2, s), Cr.Cir.eval.in(in_func, f3, s), s), Lg.Lim(s), b, Q, Lg.No);
        %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f1, s), Some{v1}, h1) :
        Lg.Ok(Cr.Cir.exec.make(r, Some{v0}, _, Cr.Cir.eval.in(in_func, f2, s), Cr.Cir.eval.in(in_func, f3, s), s), Lg.Lim(s), b, Q, Lg.No);
        %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f2, s), Some{v2}, h2) :
        Lg.Ok(Cr.Cir.exec.make(r, Some{v0}, Some{v1}, _, Cr.Cir.eval.in(in_func, f3, s), s), Lg.Lim(s), b, Q, Lg.No);
        %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, f3, s), Some{v3}, h3) :
        Lg.Ok(Cr.Cir.exec.make(r, Some{v0}, Some{v1}, Some{v2}, _, s), Lg.Lim(s), b, Q, Lg.No);
        %Equal.sym(Bool, U32.is_zero(free), True{}, ez) :
        Lg.Ok(Cr.Cir.exec.take(_, r, cell, Some{cell}, s), Lg.Lim(s), b, Q, Lg.No);
        %Equal.sym(Bool, U32.is_zero(outn) && Bool.not(U32.is_zero(next)), True{}, hbump_ok) :
        Lg.Ok(Cr.Cir.exec.bump(_, r, cell, s), Lg.Lim(s), b, Q, Lg.No);
        %Equal.sym(Bool, U32.is_lt(next, 268435456), False{}, efit) :
        Lg.Ok(Cr.Cir.exec.bump.if(_, r, cell, next, pages, limit, s), Lg.Lim(s), b, Q, Lg.No);
        hoom) : Lg.Ok(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, s), Lg.Lim(s), b, Q, Lg.No)})

def up.make4_in.bump(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool,
  +regs: List<&2, U32>, +cregs: List<&2, U32>, +cells: Cr.Cir.Cells, +free: U32, +next: U32,
  +first: U32, +image: U32, +pages: U32, +limit: U32, +input: List<&2, Word(8n)>,
  +out: List<&2, Word(8n)>, +outn: U32, +b: Nat, +r: Nat,
  +f0: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, -Q: Cr.Cir.State -> Type,
  +ez: {U32.is_zero(free) == True{} : Bool},
  +hbump_ok: {U32.is_zero(outn) && Bool.not(U32.is_zero(next)) == True{} : Bool},
  +hdx_lt: {Nat.is_lt(Mc.R.dx(), List.length(&2, U32, cregs)) == True{} : Bool},
  +hr: {Nat.is_lt(r, List.length(&2, U32, regs)) == True{} : Bool},
  +h0: {Cr.Cir.eval.in(in_func, f0, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Some{v0} : Maybe<&2, U32>},
  +h1: {Cr.Cir.eval.in(in_func, f1, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Some{v1} : Maybe<&2, U32>},
  +h2: {Cr.Cir.eval.in(in_func, f2, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Some{v2} : Maybe<&2, U32>},
  +h3: {Cr.Cir.eval.in(in_func, f3, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Some{v3} : Maybe<&2, U32>},
  hq: @+hcap: {U32.is_le(Lg.St.next(R.Make.st(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, r, Cr.Cir.Cell{v0, v1, v2, v3})), 268435456) == True{} : Bool} ->
    Q(R.Make.st(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, r, Cr.Cir.Cell{v0, v1, v2, v3})),
  tm: Lg.Tot.go([], False{}, Cr.Cir.Stmt.make{Mc.R.dx(), Mc.M.c(v0), Mc.M.c(v1), Mc.M.c(v2), Mc.M.c(v3)},
    Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn}, b,
    st2 => {st2 == R.Make.st(Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn}, Mc.R.dx(), Cr.Cir.Cell{v0, v1, v2, v3}) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3},
    Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}, b, Q, Lg.No):
  match tm:
    case Tuple{+fm, hokm0}:
      +sw = {Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +cell = {Cr.Cir.Cell{v0, v1, v2, v3} : Cr.Cir.Cell}
      hokm = {(%up.exec_go_make(fm, [], False{}, Mc.R.dx(), Mc.M.c(v0), Mc.M.c(v1), Mc.M.c(v2), Mc.M.c(v3), sw) :
        Lg.Ok(_, Lg.Lim(sw), b,
          st2 => {st2 == R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No); hokm0) :
        Lg.Ok(Cr.Cir.exec.take(U32.is_zero(free), Mc.R.dx(), cell, Some{cell}, sw), Lg.Lim(sw), b,
          st2 => {st2 == R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)}
      up.make4_in.bump.fit(U32.is_lt(next, 268435456), funcs, in_func, regs, cregs, cells, free, next, first, image, pages, limit,
        input, out, outn, b, r, f0, f1, f2, f3, v0, v1, v2, v3, Q, {==}, ez, hbump_ok, hdx_lt, hr, h0, h1, h2, h3, hq, hokm)

def up.make4_in.of(z: Bool, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +x: Hp.Cx,
  cst: Cr.Cir.State, +cregs: List<&2, U32>, +L: List<&2, U32>, +r: Nat,
  +f0: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, -Q: Cr.Cir.State -> Type,
  +ez: {U32.is_zero(Lg.St.free(cst)) == z : Bool},
  +hroom: {Hp.Room(x, R.Regs.with(cst, cregs), L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Lg.St.nregs(cst)) == True{} : Bool},
  +h0: {Cr.Cir.eval.in(in_func, f0, cst) == Some{v0} : Maybe<&2, U32>},
  +h1: {Cr.Cir.eval.in(in_func, f1, cst) == Some{v1} : Maybe<&2, U32>},
  +h2: {Cr.Cir.eval.in(in_func, f2, cst) == Some{v2} : Maybe<&2, U32>},
  +h3: {Cr.Cir.eval.in(in_func, f3, cst) == Some{v3} : Maybe<&2, U32>},
  hq: @+hcap: {U32.is_le(Lg.St.next(R.Make.st(cst, r, Cr.Cir.Cell{v0, v1, v2, v3})), 268435456) == True{} : Bool} ->
    Q(R.Make.st(cst, r, Cr.Cir.Cell{v0, v1, v2, v3}))) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, cst, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), Q, Lg.No):
  match z cst:
    case True{} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +sw = {Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +b = I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
      +hfix = K.bool.and_r(Hp.Part(x, sw, L), Hp.Fix(x, sw), hroom)
      +hnz = up.fix_next_nz(x, sw, hfix)
      +ho = up.fix_outn(x, sw, hfix)
      +hnr_w = up.fix_nregs(x, sw, hfix)
      +hdx_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.dx(), Lg.St.nregs(sw)), Nat.is_lt(Mc.R.dx(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, u => Nat.is_lt(Mc.R.dx(), u), Lg.St.nregs(sw), Mc.Mach.regs(), hnr_w), {==})
      +hbump_ok = K.bool.and_i(U32.is_zero(outn), Bool.not(U32.is_zero(next)),
        (%Equal.sym(U32, outn, 0, ho) : {U32.is_zero(_) == True{} : Bool}; {==}),
        K.bool.not_f(U32.is_zero(next), hnz))
      up.make4_in.bump(funcs, in_func, regs, cregs, cells, free, next, first, image, pages, limit, input, out, outn, b, r,
        f0, f1, f2, f3, v0, v1, v2, v3, Q, ez, hbump_ok, hdx_lt, hr, h0, h1, h2, h3, hq,
        R.make4.spec([], x, sw, L, Mc.R.dx(), Mc.M.c(v0), Mc.M.c(v1), Mc.M.c(v2), Mc.M.c(v3), v0, v1, v2, v3, hroom, {==}, {==}))
    case False{} Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +sw = {Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +cell = {Cr.Cir.Cell{v0, v1, v2, v3} : Cr.Cir.Cell}
      +b = I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
      +hfix = K.bool.and_r(Hp.Part(x, sw, L), Hp.Fix(x, sw), hroom)
      +hfc = up.or_elim(U32.is_zero(free), Lg.St.is_cell(sw, free), {Lg.St.is_cell(s, free) == True{} : Bool},
        up.fix_free(x, sw, hfix), hzt => K.bool.tf2({Lg.St.is_cell(s, free) == True{} : Bool}, U32.is_zero(free), hzt, ez), h => h)
      +hcap_s = up.fix_cap(x, sw, hfix)
      +hcap = {(%Equal.sym(Bool, U32.is_zero(free), False{}, ez) :
        {U32.is_le(Lg.St.next(R.Make.st.of(_, s, r, cell)), 268435456) == True{} : Bool}; hcap_s) :
        {U32.is_le(Lg.St.next(R.Make.st(s, r, cell)), 268435456) == True{} : Bool}}
      qs = hq(hcap)
      qs2 = {(%ez : Q(R.Make.st.of(_, s, r, cell)); qs) : Q(Lg.St.make.pop(s, r, cell))}
      Lg.tot.of_wp.go(funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, s, b, _ => u => Q(u), Lg.No,
        Lg.wp.make.pop(funcs, in_func, r, f0, f1, f2, f3, s, b, _ => u => Q(u), Lg.No, v0, v1, v2, v3,
          h0, h1, h2, h3, hr, ez, hfc, qs2))

def up.make4_in(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +x: Hp.Cx,
  +cst: Cr.Cir.State, +cregs: List<&2, U32>, +L: List<&2, U32>, +r: Nat,
  +f0: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, -Q: Cr.Cir.State -> Type,
  +hroom: {Hp.Room(x, R.Regs.with(cst, cregs), L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Lg.St.nregs(cst)) == True{} : Bool},
  +h0: {Cr.Cir.eval.in(in_func, f0, cst) == Some{v0} : Maybe<&2, U32>},
  +h1: {Cr.Cir.eval.in(in_func, f1, cst) == Some{v1} : Maybe<&2, U32>},
  +h2: {Cr.Cir.eval.in(in_func, f2, cst) == Some{v2} : Maybe<&2, U32>},
  +h3: {Cr.Cir.eval.in(in_func, f3, cst) == Some{v3} : Maybe<&2, U32>},
  hq: @+hcap: {U32.is_le(Lg.St.next(R.Make.st(cst, r, Cr.Cir.Cell{v0, v1, v2, v3})), 268435456) == True{} : Bool} ->
    Q(R.Make.st(cst, r, Cr.Cir.Cell{v0, v1, v2, v3}))) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, cst, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), Q, Lg.No):
  up.make4_in.of(U32.is_zero(Lg.St.free(cst)), funcs, in_func, x, cst, cregs, L, r, f0, f1, f2, f3, v0, v1, v2, v3, Q,
    {==}, hroom, hr, h0, h1, h2, h3, hq)

def up.with_regs_make_st(cst: Cr.Cir.State, +cregs: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +old_dx: U32, +hdx: {List.get(&2, U32, cregs, Mc.R.dx()) == Some{old_dx} : Maybe<&2, U32>}) ->
  {R.Regs.with(R.Make.st(cst, r, v), cregs) == Lg.St.set(R.Make.st(R.Regs.with(cst, cregs), Mc.R.dx(), v), Mc.R.dx(), old_dx) : Cr.Cir.State}:
  match cst:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +sw = {Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free),
        {R.Regs.with(R.Make.st.of(U32.is_zero(free), s, r, v), cregs) ==
          Lg.St.set(R.Make.st.of(U32.is_zero(free), sw, Mc.R.dx(), v), Mc.R.dx(), old_dx) : Cr.Cir.State},
        ht => (
          %Equal.sym(Bool, U32.is_zero(free), True{}, ht) :
            {R.Regs.with(R.Make.st.of(_, s, r, v), cregs) == Lg.St.set(R.Make.st.of(_, sw, Mc.R.dx(), v), Mc.R.dx(), old_dx) : Cr.Cir.State}
          +e1 = Equal.trans(List<&2, U32>, List.set(&2, U32, List.set(&2, U32, cregs, Mc.R.dx(), next), Mc.R.dx(), old_dx),
            List.set(&2, U32, cregs, Mc.R.dx(), old_dx), cregs,
            RN.nth.list_set_set(U32, cregs, Mc.R.dx(), next, old_dx),
            RN.nth.list_set_same(U32, cregs, Mc.R.dx(), old_dx, hdx))
          Equal.cong(List<&2, U32>, Cr.Cir.State, z => Cr.Cir.State{z, Cr.Cir.Cells.set(cells, next, v), 0, U32.inc(next), first, image, R.Alloc.pages(s), limit, input, out, outn},
            cregs, List.set(&2, U32, List.set(&2, U32, cregs, Mc.R.dx(), next), Mc.R.dx(), old_dx),
            Equal.sym(List<&2, U32>, List.set(&2, U32, List.set(&2, U32, cregs, Mc.R.dx(), next), Mc.R.dx(), old_dx), cregs, e1))),
        hf => (
          %Equal.sym(Bool, U32.is_zero(free), False{}, hf) :
            {R.Regs.with(R.Make.st.of(_, s, r, v), cregs) == Lg.St.set(R.Make.st.of(_, sw, Mc.R.dx(), v), Mc.R.dx(), old_dx) : Cr.Cir.State}
          +nf = Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cells, free))
          +e1 = Equal.trans(List<&2, U32>, List.set(&2, U32, List.set(&2, U32, cregs, Mc.R.dx(), free), Mc.R.dx(), old_dx),
            List.set(&2, U32, cregs, Mc.R.dx(), old_dx), cregs,
            RN.nth.list_set_set(U32, cregs, Mc.R.dx(), free, old_dx),
            RN.nth.list_set_same(U32, cregs, Mc.R.dx(), old_dx, hdx))
          Equal.cong(List<&2, U32>, Cr.Cir.State, z => Cr.Cir.State{z, Cr.Cir.Cells.set(cells, free, v), nf, next, first, image, pages, limit, input, out, outn},
            cregs, List.set(&2, U32, List.set(&2, U32, cregs, Mc.R.dx(), free), Mc.R.dx(), old_dx),
            Equal.sym(List<&2, U32>, List.set(&2, U32, List.set(&2, U32, cregs, Mc.R.dx(), free), Mc.R.dx(), old_dx), cregs, e1))))

def up.free_list_zero_eq(n: Nat, +m: Cr.Cir.Cells) -> {Hp.Free.list(n, m, 0) == Some{[]} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def up.hw_make_in(+x: Hp.Cx, cst: Cr.Cir.State, +cregs: List<&2, U32>, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hroom: {Hp.Room(x, R.Regs.with(cst, cregs), L) == True{} : Bool}) ->
  {R.Hw(cst, R.Make.st(cst, r, v), Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool}:
  match cst:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +sw = {Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +hpart = K.bool.and_l(Hp.Part(x, sw, L), Hp.Fix(x, sw), hroom)
      +hfix = K.bool.and_r(Hp.Part(x, sw, L), Hp.Fix(x, sw), hroom)
      K.bool.case(U32.is_zero(free),
        {R.Hw(s, R.Make.st.of(U32.is_zero(free), s, r, v), Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_zero(free), True{}, ht) :
            {R.Hw(s, R.Make.st.of(_, s, r, v), Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool}
          +ez = K.u32.is_zero_t(free, ht)
          +efree = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(sw), Hp.Free.list(U32.to_nat(next), cells, 0), Some{[]},
            Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(next), cells, z), free, 0, ez),
            up.free_list_zero_eq(U32.to_nat(next), cells))
          +hp2 = {(%efree : {Hp.Part.of(_, x, sw, L) == True{} : Bool}; hpart) : {Hp.Part.of(Some{[]}, x, sw, L) == True{} : Bool}}
          +heq = K.nat.is_eq_ok(List.length(&2, U32, List.append(&2, U32, L, [])), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))),
            K.bool.and_r(Hp.V.nodup(List.append(&2, U32, L, [])) && Hp.V.all.own(List.append(&2, U32, L, []), x, sw),
              Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, [])), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))), hp2))
          +hlen = Equal.trans(Nat, List.length(&2, U32, L), List.length(&2, U32, List.append(&2, U32, L, [])),
            Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))),
            Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), L, List.append(&2, U32, L, []),
              Equal.sym(List<&2, U32>, List.append(&2, U32, L, []), L, up.append_nil(U32, L))), heq)
          +esum = Equal.trans(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
            Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))), U32.to_nat(next),
            Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(Hp.Cx.fi(x)), z), List.length(&2, U32, L),
              Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), hlen),
            Equal.trans(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))),
              Nat.add(Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), U32.to_nat(Hp.Cx.fi(x))), U32.to_nat(next),
              Z.add.comm(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))),
              Z.sub.add(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)), Z.le.of(Hp.Cx.fi(x), next, up.fix_fi_le_nx(x, sw, hfix)))))
          +einc = Equal.trans(Nat, U32.to_nat(U32.inc(next)), 1n+U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
            up.u32_inc_nat_cap(next, up.fix_cap(x, sw, hfix)),
            Equal.trans(Nat, 1n+U32.to_nat(next), 1n+Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
              Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
              Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
                Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)), U32.to_nat(next), esum)),
              Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
                1n+Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
                N.add_succ_r(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)))))
          up.fromT(Nat.is_le(U32.to_nat(U32.inc(next)), Nat.max(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))),
            N.le_rw_l(Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)), U32.to_nat(U32.inc(next)),
              Nat.max(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L))),
              Equal.sym(Nat, U32.to_nat(U32.inc(next)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)), einc),
              up.nat_max_r(U32.to_nat(next), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))))),
        hf => (
          %Equal.sym(Bool, U32.is_zero(free), False{}, hf) :
            {R.Hw(s, R.Make.st.of(_, s, r, v), Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool}
          up.hw_refl(s, Hp.Cx.fi(x), 1n+List.length(&2, U32, L))))

def up.with_regs_set_eq(st: Cr.Cir.State, +rs: List<&2, U32>, +r: Nat, +v: U32) ->
  {Lg.St.set(R.Regs.with(st, rs), r, v) == R.Regs.with(st, List.set(&2, U32, rs, r, v)) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.with_regs_regs(st: Cr.Cir.State, +rs: List<&2, U32>) -> {Lg.St.regs(R.Regs.with(st, rs)) == rs : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.dec_in_out(r: Cr.Cir.Out, +regs_c: List<&2, U32>, +regs_cal: List<&2, U32>, +cregs: List<&2, U32>,
  +old_dx: U32, +hdx: {List.get(&2, U32, cregs, Mc.R.dx()) == Some{old_dx} : Maybe<&2, U32>},
  +ereg_c: {regs_c == List.set(&2, U32, cregs, Mc.R.dx(), Maybe.default(&2, U32, List.get(&2, U32, regs_c, Mc.R.dx()), 0)) : List<&2, U32>},
  +x: Hp.Cx, +st_c: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +lim: Nat, +b: Nat,
  hok: Lg.Ok(Cr.Cir.exec.call.done(r, [], [], regs_c, [], False{}), lim, 0n,
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(st_c, st2, L2, []) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st_c)) && Nat.is_le(R.Stat(st2), R.Stat(st_c)) &&
      I.ImgOK.agree(x, Lg.St.cells(st_c), Lg.St.cells(st2)) == True{} : Bool}, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.call.done(r, [], [], regs_cal, [], False{}), lim, b,
    st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
      {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, chs) && Hp.Agree(L2, Lg.St.cells(st_c), Lg.St.cells(st2)) &&
       R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), Lg.St.next(st_c)) && Nat.is_le(R.Stat(st2), R.Stat(st_c)) &&
       I.ImgOK.agree(x, Lg.St.cells(st_c), Lg.St.cells(st2)) == True{} : Bool} &
      ({Lg.St.fixed(st2) == Lg.St.fixed(st_c) : Lg.St.Fixed} &
       ({Lg.St.out(st2) == Lg.St.out(st_c) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st_c) : U32})), Lg.No):
  match r:
    case Cr.Cir.Out.next{Cr.Cir.State{+r_d, +cells_d, +free_d, +next_d, +first_d, +image_d, +pages_d, +limit_d, +input_d, +out_d, +outn_d}}:
      +st_d = {Cr.Cir.State{r_d, cells_d, free_d, next_d, first_d, image_d, pages_d, limit_d, input_d, out_d, outn_d} : Cr.Cir.State}
      +sd_c = R.Regs.with(st_d, regs_c)
      +sd_cal = R.Regs.with(st_d, regs_cal)
      up.sig_data_elim(List<&2, U32>,
        L2 => {Hp.H(x, sd_c, L2, rs, fs, chs) && R.Kept(st_c, sd_c, L2, []) && R.Shrunk(L2, L) &&
          U32.is_eq(Lg.St.next(sd_c), Lg.St.next(st_c)) && Nat.is_le(R.Stat(sd_c), R.Stat(st_c)) &&
          I.ImgOK.agree(x, Lg.St.cells(st_c), Lg.St.cells(sd_c)) == True{} : Bool},
        &L2:List<&2, U32> -> {Lg.St.regs(sd_cal) == regs_cal : List<&2, U32>} &
          {Hp.H(x, R.Regs.with(sd_cal, cregs), L2, rs, fs, chs) && Hp.Agree(L2, Lg.St.cells(st_c), Lg.St.cells(sd_cal)) &&
           R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(sd_cal), Lg.St.next(st_c)) && Nat.is_le(R.Stat(sd_cal), R.Stat(st_c)) &&
           I.ImgOK.agree(x, Lg.St.cells(st_c), Lg.St.cells(sd_cal)) == True{} : Bool} &
          ({Lg.St.fixed(sd_cal) == Lg.St.fixed(st_c) : Lg.St.Fixed} &
           ({Lg.St.out(sd_cal) == Lg.St.out(st_c) : List<&2, Word(8n)>} & {Lg.St.outn(sd_cal) == Lg.St.outn(st_c) : U32})),
        hok, L2 => hpost => (
          +p5 = K.bool.and_l(Hp.H(x, sd_c, L2, rs, fs, chs) && R.Kept(st_c, sd_c, L2, []) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(sd_c), Lg.St.next(st_c)) && Nat.is_le(R.Stat(sd_c), R.Stat(st_c)),
            I.ImgOK.agree(x, Lg.St.cells(st_c), Lg.St.cells(sd_c)), hpost)
          +himg_ag = K.bool.and_r(Hp.H(x, sd_c, L2, rs, fs, chs) && R.Kept(st_c, sd_c, L2, []) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(sd_c), Lg.St.next(st_c)) && Nat.is_le(R.Stat(sd_c), R.Stat(st_c)),
            I.ImgOK.agree(x, Lg.St.cells(st_c), Lg.St.cells(sd_c)), hpost)
          +p4 = K.bool.and_l(Hp.H(x, sd_c, L2, rs, fs, chs) && R.Kept(st_c, sd_c, L2, []) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(sd_c), Lg.St.next(st_c)), Nat.is_le(R.Stat(sd_c), R.Stat(st_c)), p5)
          +hstat = K.bool.and_r(Hp.H(x, sd_c, L2, rs, fs, chs) && R.Kept(st_c, sd_c, L2, []) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(sd_c), Lg.St.next(st_c)), Nat.is_le(R.Stat(sd_c), R.Stat(st_c)), p5)
          +p3 = K.bool.and_l(Hp.H(x, sd_c, L2, rs, fs, chs) && R.Kept(st_c, sd_c, L2, []) && R.Shrunk(L2, L),
            U32.is_eq(Lg.St.next(sd_c), Lg.St.next(st_c)), p4)
          +hnx = K.bool.and_r(Hp.H(x, sd_c, L2, rs, fs, chs) && R.Kept(st_c, sd_c, L2, []) && R.Shrunk(L2, L),
            U32.is_eq(Lg.St.next(sd_c), Lg.St.next(st_c)), p4)
          +p2 = K.bool.and_l(Hp.H(x, sd_c, L2, rs, fs, chs) && R.Kept(st_c, sd_c, L2, []), R.Shrunk(L2, L), p3)
          +hshr = K.bool.and_r(Hp.H(x, sd_c, L2, rs, fs, chs) && R.Kept(st_c, sd_c, L2, []), R.Shrunk(L2, L), p3)
          +hh_c = K.bool.and_l(Hp.H(x, sd_c, L2, rs, fs, chs), R.Kept(st_c, sd_c, L2, []), p2)
          +hkept = K.bool.and_r(Hp.H(x, sd_c, L2, rs, fs, chs), R.Kept(st_c, sd_c, L2, []), p2)
          +hagr = K.bool.and_l(Hp.Agree(L2, Lg.St.cells(st_c), Lg.St.cells(sd_c)), R.Same(st_c, sd_c, []), hkept)
          +hsame = K.bool.and_r(Hp.Agree(L2, Lg.St.cells(st_c), Lg.St.cells(sd_c)), R.Same(st_c, sd_c, []), hkept)
          +hh_set = Hp.h.set(x, sd_c, L2, rs, fs, chs, Mc.R.dx(), old_dx, hh_c, {==})
          +er_back = Equal.trans(List<&2, U32>, List.set(&2, U32, regs_c, Mc.R.dx(), old_dx),
            List.set(&2, U32, List.set(&2, U32, cregs, Mc.R.dx(), Maybe.default(&2, U32, List.get(&2, U32, regs_c, Mc.R.dx()), 0)), Mc.R.dx(), old_dx), cregs,
            Equal.cong(List<&2, U32>, List<&2, U32>, z => List.set(&2, U32, z, Mc.R.dx(), old_dx),
              regs_c, List.set(&2, U32, cregs, Mc.R.dx(), Maybe.default(&2, U32, List.get(&2, U32, regs_c, Mc.R.dx()), 0)), ereg_c),
            Equal.trans(List<&2, U32>,
              List.set(&2, U32, List.set(&2, U32, cregs, Mc.R.dx(), Maybe.default(&2, U32, List.get(&2, U32, regs_c, Mc.R.dx()), 0)), Mc.R.dx(), old_dx),
              List.set(&2, U32, cregs, Mc.R.dx(), old_dx), cregs,
              RN.nth.list_set_set(U32, cregs, Mc.R.dx(), Maybe.default(&2, U32, List.get(&2, U32, regs_c, Mc.R.dx()), 0), old_dx),
              RN.nth.list_set_same(U32, cregs, Mc.R.dx(), old_dx, hdx)))
          +est_back = Equal.trans(Cr.Cir.State, Lg.St.set(sd_c, Mc.R.dx(), old_dx), R.Regs.with(st_d, cregs), R.Regs.with(sd_cal, cregs),
            Equal.trans(Cr.Cir.State, Lg.St.set(sd_c, Mc.R.dx(), old_dx), R.Regs.with(st_d, List.set(&2, U32, regs_c, Mc.R.dx(), old_dx)), R.Regs.with(st_d, cregs),
              up.with_regs_set_eq(st_d, regs_c, Mc.R.dx(), old_dx),
              Equal.cong(List<&2, U32>, Cr.Cir.State, z => R.Regs.with(st_d, z), List.set(&2, U32, regs_c, Mc.R.dx(), old_dx), cregs, er_back)),
            Equal.sym(Cr.Cir.State, R.Regs.with(sd_cal, cregs), R.Regs.with(st_d, cregs), up.with_regs_idem(st_d, regs_cal, cregs)))
          +hh_cal = {(%est_back : {Hp.H(x, _, L2, rs, fs, chs) == True{} : Bool}; hh_set) :
            {Hp.H(x, R.Regs.with(sd_cal, cregs), L2, rs, fs, chs) == True{} : Bool}}
          +ecells = Equal.trans(Cr.Cir.Cells, Lg.St.cells(sd_c), Lg.St.cells(st_d), Lg.St.cells(sd_cal),
            up.with_regs_cells(st_d, regs_c), Equal.sym(Cr.Cir.Cells, Lg.St.cells(sd_cal), Lg.St.cells(st_d), up.with_regs_cells(st_d, regs_cal)))
          +enx = Equal.trans(U32, Lg.St.next(sd_c), Lg.St.next(st_d), Lg.St.next(sd_cal),
            up.with_regs_next(st_d, regs_c), Equal.sym(U32, Lg.St.next(sd_cal), Lg.St.next(st_d), up.with_regs_next(st_d, regs_cal)))
          +estat = Equal.trans(Nat, R.Stat(sd_c), R.Stat(st_d), R.Stat(sd_cal),
            up.with_regs_stat(st_d, regs_c), Equal.sym(Nat, R.Stat(sd_cal), R.Stat(st_d), up.with_regs_stat(st_d, regs_cal)))
          +efix = Equal.trans(Lg.St.Fixed, Lg.St.fixed(sd_cal), Lg.St.fixed(sd_c), Lg.St.fixed(st_c),
            Equal.trans(Lg.St.Fixed, Lg.St.fixed(sd_cal), Lg.St.fixed(st_d), Lg.St.fixed(sd_c),
              up.with_regs_fixed(st_d, regs_cal), Equal.sym(Lg.St.Fixed, Lg.St.fixed(sd_c), Lg.St.fixed(st_d), up.with_regs_fixed(st_d, regs_c))),
            up.same_fixed(st_c, sd_c, [], hsame))
          +eout = Equal.trans(List<&2, Word(8n)>, Lg.St.out(sd_cal), Lg.St.out(sd_c), Lg.St.out(st_c),
            Equal.trans(List<&2, Word(8n)>, Lg.St.out(sd_cal), Lg.St.out(st_d), Lg.St.out(sd_c),
              up.with_regs_out(st_d, regs_cal), Equal.sym(List<&2, Word(8n)>, Lg.St.out(sd_c), Lg.St.out(st_d), up.with_regs_out(st_d, regs_c))),
            up.same_out(st_c, sd_c, [], hsame))
          +eoutn = Equal.trans(U32, Lg.St.outn(sd_cal), Lg.St.outn(sd_c), Lg.St.outn(st_c),
            Equal.trans(U32, Lg.St.outn(sd_cal), Lg.St.outn(st_d), Lg.St.outn(sd_c),
              up.with_regs_outn(st_d, regs_cal), Equal.sym(U32, Lg.St.outn(sd_c), Lg.St.outn(st_d), up.with_regs_outn(st_d, regs_c))),
            up.same_outn(st_c, sd_c, [], hsame))
          +hagr2 = {(%ecells : {Hp.Agree(L2, Lg.St.cells(st_c), _) == True{} : Bool}; hagr) : {Hp.Agree(L2, Lg.St.cells(st_c), Lg.St.cells(sd_cal)) == True{} : Bool}}
          +hnx2 = {(%enx : {U32.is_eq(_, Lg.St.next(st_c)) == True{} : Bool}; hnx) : {U32.is_eq(Lg.St.next(sd_cal), Lg.St.next(st_c)) == True{} : Bool}}
          +hstat2 = {(%estat : {Nat.is_le(_, R.Stat(st_c)) == True{} : Bool}; hstat) : {Nat.is_le(R.Stat(sd_cal), R.Stat(st_c)) == True{} : Bool}}
          +himg2 = {(%ecells : {I.ImgOK.agree(x, Lg.St.cells(st_c), _) == True{} : Bool}; himg_ag) : {I.ImgOK.agree(x, Lg.St.cells(st_c), Lg.St.cells(sd_cal)) == True{} : Bool}}
          +hball = K.bool.and_i(Hp.H(x, R.Regs.with(sd_cal, cregs), L2, rs, fs, chs) && Hp.Agree(L2, Lg.St.cells(st_c), Lg.St.cells(sd_cal)) &&
            R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(sd_cal), Lg.St.next(st_c)) && Nat.is_le(R.Stat(sd_cal), R.Stat(st_c)),
            I.ImgOK.agree(x, Lg.St.cells(st_c), Lg.St.cells(sd_cal)),
            K.bool.and_i(Hp.H(x, R.Regs.with(sd_cal, cregs), L2, rs, fs, chs) && Hp.Agree(L2, Lg.St.cells(st_c), Lg.St.cells(sd_cal)) &&
              R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(sd_cal), Lg.St.next(st_c)), Nat.is_le(R.Stat(sd_cal), R.Stat(st_c)),
              K.bool.and_i(Hp.H(x, R.Regs.with(sd_cal, cregs), L2, rs, fs, chs) && Hp.Agree(L2, Lg.St.cells(st_c), Lg.St.cells(sd_cal)) &&
                R.Shrunk(L2, L), U32.is_eq(Lg.St.next(sd_cal), Lg.St.next(st_c)),
                K.bool.and_i(Hp.H(x, R.Regs.with(sd_cal, cregs), L2, rs, fs, chs) && Hp.Agree(L2, Lg.St.cells(st_c), Lg.St.cells(sd_cal)),
                  R.Shrunk(L2, L),
                  K.bool.and_i(Hp.H(x, R.Regs.with(sd_cal, cregs), L2, rs, fs, chs), Hp.Agree(L2, Lg.St.cells(st_c), Lg.St.cells(sd_cal)),
                    hh_cal, hagr2), hshr), hnx2), hstat2), himg2)
          +eregs_cal = up.with_regs_regs(st_d, regs_cal)
          (L2, (eregs_cal, (hball, (efix, (eout, eoutn)))))))
    case Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.trap{}, lim, b,
        st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
          {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, chs) && Hp.Agree(L2, Lg.St.cells(st_c), Lg.St.cells(st2)) &&
           R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), Lg.St.next(st_c)) && Nat.is_le(R.Stat(st2), R.Stat(st_c)) &&
           I.ImgOK.agree(x, Lg.St.cells(st_c), Lg.St.cells(st2)) == True{} : Bool} &
          ({Lg.St.fixed(st2) == Lg.St.fixed(st_c) : Lg.St.Fixed} &
           ({Lg.St.out(st2) == Lg.St.out(st_c) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st_c) : U32})), Lg.No), hok)
    case Cr.Cir.Out.halt{_, _}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.trap{}, lim, b,
        st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
          {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, chs) && Hp.Agree(L2, Lg.St.cells(st_c), Lg.St.cells(st2)) &&
           R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), Lg.St.next(st_c)) && Nat.is_le(R.Stat(st2), R.Stat(st_c)) &&
           I.ImgOK.agree(x, Lg.St.cells(st_c), Lg.St.cells(st2)) == True{} : Bool} &
          ({Lg.St.fixed(st2) == Lg.St.fixed(st_c) : Lg.St.Fixed} &
           ({Lg.St.out(st2) == Lg.St.out(st_c) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st_c) : U32})), Lg.No), hok)
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.trap{}, lim, b,
        st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
          {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, chs) && Hp.Agree(L2, Lg.St.cells(st_c), Lg.St.cells(st2)) &&
           R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), Lg.St.next(st_c)) && Nat.is_le(R.Stat(st2), R.Stat(st_c)) &&
           I.ImgOK.agree(x, Lg.St.cells(st_c), Lg.St.cells(st2)) == True{} : Bool} &
          ({Lg.St.fixed(st2) == Lg.St.fixed(st_c) : Lg.St.Fixed} &
           ({Lg.St.out(st2) == Lg.St.out(st_c) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st_c) : U32})), Lg.No), hok)
    case Cr.Cir.Out.trap{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.trap{}, lim, b,
        st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
          {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, chs) && Hp.Agree(L2, Lg.St.cells(st_c), Lg.St.cells(st2)) &&
           R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), Lg.St.next(st_c)) && Nat.is_le(R.Stat(st2), R.Stat(st_c)) &&
           I.ImgOK.agree(x, Lg.St.cells(st_c), Lg.St.cells(st2)) == True{} : Bool} &
          ({Lg.St.fixed(st2) == Lg.St.fixed(st_c) : Lg.St.Fixed} &
           ({Lg.St.out(st2) == Lg.St.out(st_c) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st_c) : U32})), Lg.No), hok)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.not_done{}, lim, b,
        st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
          {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, chs) && Hp.Agree(L2, Lg.St.cells(st_c), Lg.St.cells(st2)) &&
           R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), Lg.St.next(st_c)) && Nat.is_le(R.Stat(st2), R.Stat(st_c)) &&
           I.ImgOK.agree(x, Lg.St.cells(st_c), Lg.St.cells(st2)) == True{} : Bool} &
          ({Lg.St.fixed(st2) == Lg.St.fixed(st_c) : Lg.St.Fixed} &
           ({Lg.St.out(st2) == Lg.St.out(st_c) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st_c) : U32})), Lg.No), hok)

def up.func_body(fn: Cr.Cir.Func) -> Cr.Cir.Stmt:
  match fn:
    case Cr.Cir.Func{_, _, body, _, _}:
      body

def up.dec_in.step(+fd: Nat,
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +regs_cal: List<&2, U32>, +cregs: List<&2, U32>,
  +cells: Cr.Cir.Cells, +free: U32, +next: U32, +first: U32, +image: U32, +pages: U32,
  +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +c: U32, +b: Nat, +old_dx: U32,
  +hdx_some: {List.get(&2, U32, cregs, Mc.R.dx()) == Some{old_dx} : Maybe<&2, U32>},
  +hr: {List.get(&2, U32, regs_cal, r) == Some{c} : Maybe<&2, U32>},
  +hr_c: {List.get(&2, U32, List.set(&2, U32, cregs, Mc.R.dx(), c), Mc.R.dx()) == Some{c} : Maybe<&2, U32>},
  +ereg_c: {List.set(&2, U32, cregs, Mc.R.dx(), c) == List.set(&2, U32, cregs, Mc.R.dx(), Maybe.default(&2, U32, List.get(&2, U32, List.set(&2, U32, cregs, Mc.R.dx(), c), Mc.R.dx()), 0)) : List<&2, U32>},
  hokd: Lg.Ok(Cr.Cir.exec.go(fd, R.Funcs(extra), False{}, Mc.M.dec(Mc.R.dx()),
    Cr.Cir.State{List.set(&2, U32, cregs, Mc.R.dx(), c), cells, free, next, first, image, pages, limit, input, out, outn}),
    Lg.Lim(Cr.Cir.State{List.set(&2, U32, cregs, Mc.R.dx(), c), cells, free, next, first, image, pages, limit, input, out, outn}), 0n,
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(Cr.Cir.State{List.set(&2, U32, cregs, Mc.R.dx(), c), cells, free, next, first, image, pages, limit, input, out, outn}, st2, L2, []) &&
      R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(Cr.Cir.State{List.set(&2, U32, cregs, Mc.R.dx(), c), cells, free, next, first, image, pages, limit, input, out, outn})) &&
      I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(r),
    Cr.Cir.State{regs_cal, cells, free, next, first, image, pages, limit, input, out, outn}, b,
    st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
      {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, chs) && Hp.Agree(L2, cells, Lg.St.cells(st2)) &&
       R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(Cr.Cir.State{regs_cal, cells, free, next, first, image, pages, limit, input, out, outn})) &&
       I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool} &
      ({Lg.St.fixed(st2) == Lg.St.fixed(Cr.Cir.State{regs_cal, cells, free, next, first, image, pages, limit, input, out, outn}) : Lg.St.Fixed} &
       ({Lg.St.out(st2) == out : List<&2, Word(8n)>} & {Lg.St.outn(st2) == outn : U32})), Lg.No):
  match fd hokd:
    case 0n hok0:
      +s = {Cr.Cir.State{regs_cal, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      Empty.absurd(Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(r), s, b,
        st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
          {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, chs) && Hp.Agree(L2, cells, Lg.St.cells(st2)) &&
           R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(s)) &&
           I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool} &
          ({Lg.St.fixed(st2) == Lg.St.fixed(s) : Lg.St.Fixed} &
           ({Lg.St.out(st2) == out : List<&2, Word(8n)>} & {Lg.St.outn(st2) == outn : U32})), Lg.No), hok0)
    case 1n+fb hok1:
      +s = {Cr.Cir.State{regs_cal, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +regs_c = List.set(&2, U32, cregs, Mc.R.dx(), c)
      +st_c = {Cr.Cir.State{regs_c, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +dec_st = {Cr.Cir.State{[c, 0], cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      hok_d = {(%hr_c :
        Lg.Ok(Cr.Cir.exec.call.of(Some{Mc.Fn.dec()}, Cr.Cir.eval.many.cons(_, Some{Nil{}}), [], False{}, st_c,
          bd => cst0 => Cr.Cir.exec.go(fb, R.Funcs(extra), True{}, bd, cst0)), Lg.Lim(st_c), 0n,
          st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(st_c, st2, L2, []) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(st_c)) &&
            I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No); hok1) :
        Lg.Ok(Cr.Cir.exec.call.done(Cr.Cir.exec.go(fb, R.Funcs(extra), True{}, up.func_body(Mc.Fn.dec()), dec_st), [], [], regs_c, [], False{}), Lg.Lim(s), 0n,
          st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(st_c, st2, L2, []) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(st_c)) &&
            I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)}
      res = up.dec_in_out(Cr.Cir.exec.go(fb, R.Funcs(extra), True{}, up.func_body(Mc.Fn.dec()), dec_st),
        regs_c, regs_cal, cregs, old_dx, hdx_some, ereg_c, x, st_c, L, rs, fs, chs, Lg.Lim(s), b, hok_d)
      (1n+fb, {(%Equal.sym(Maybe<&2, U32>, List.get(&2, U32, regs_cal, r), Some{c}, hr) :
        Lg.Ok(Cr.Cir.exec.call.of(Some{Mc.Fn.dec()}, Cr.Cir.eval.many.cons(_, Some{Nil{}}), [], False{}, s,
          bd => cst0 => Cr.Cir.exec.go(fb, R.Funcs(extra), True{}, bd, cst0)), Lg.Lim(s), b,
          st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
            {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, chs) && Hp.Agree(L2, cells, Lg.St.cells(st2)) &&
             R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(s)) &&
             I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool} &
            ({Lg.St.fixed(st2) == Lg.St.fixed(s) : Lg.St.Fixed} &
             ({Lg.St.out(st2) == out : List<&2, Word(8n)>} & {Lg.St.outn(st2) == outn : U32})), Lg.No); res) :
        Lg.Ok(Cr.Cir.exec.go(1n+fb, R.Funcs(extra), True{}, Mc.M.dec(r), s), Lg.Lim(s), b,
          st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
            {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, chs) && Hp.Agree(L2, cells, Lg.St.cells(st2)) &&
             R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(s)) &&
             I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool} &
            ({Lg.St.fixed(st2) == Lg.St.fixed(s) : Lg.St.Fixed} &
             ({Lg.St.out(st2) == out : List<&2, Word(8n)>} & {Lg.St.outn(st2) == outn : U32})), Lg.No)})

def up.dec_in.go(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +regs_cal: List<&2, U32>, +cregs: List<&2, U32>,
  +cells: Cr.Cir.Cells, +free: U32, +next: U32, +first: U32, +image: U32, +pages: U32,
  +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +c: U32, +b: Nat, +old_dx: U32,
  +hdx_some: {List.get(&2, U32, cregs, Mc.R.dx()) == Some{old_dx} : Maybe<&2, U32>},
  +hr: {List.get(&2, U32, regs_cal, r) == Some{c} : Maybe<&2, U32>},
  +hr_c: {List.get(&2, U32, List.set(&2, U32, cregs, Mc.R.dx(), c), Mc.R.dx()) == Some{c} : Maybe<&2, U32>},
  +ereg_c: {List.set(&2, U32, cregs, Mc.R.dx(), c) == List.set(&2, U32, cregs, Mc.R.dx(), Maybe.default(&2, U32, List.get(&2, U32, List.set(&2, U32, cregs, Mc.R.dx(), c), Mc.R.dx()), 0)) : List<&2, U32>},
  td: Lg.Tot.go(R.Funcs(extra), False{}, Mc.M.dec(Mc.R.dx()),
    Cr.Cir.State{List.set(&2, U32, cregs, Mc.R.dx(), c), cells, free, next, first, image, pages, limit, input, out, outn}, 0n,
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(Cr.Cir.State{List.set(&2, U32, cregs, Mc.R.dx(), c), cells, free, next, first, image, pages, limit, input, out, outn}, st2, L2, []) &&
      R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(Cr.Cir.State{List.set(&2, U32, cregs, Mc.R.dx(), c), cells, free, next, first, image, pages, limit, input, out, outn})) &&
      I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(r),
    Cr.Cir.State{regs_cal, cells, free, next, first, image, pages, limit, input, out, outn}, b,
    st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
      {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, chs) && Hp.Agree(L2, cells, Lg.St.cells(st2)) &&
       R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(Cr.Cir.State{regs_cal, cells, free, next, first, image, pages, limit, input, out, outn})) &&
       I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool} &
      ({Lg.St.fixed(st2) == Lg.St.fixed(Cr.Cir.State{regs_cal, cells, free, next, first, image, pages, limit, input, out, outn}) : Lg.St.Fixed} &
       ({Lg.St.out(st2) == out : List<&2, Word(8n)>} & {Lg.St.outn(st2) == outn : U32})), Lg.No):
  match td:
    case Tuple{+fd, hokd}:
      up.dec_in.step(fd, extra, x, regs_cal, cregs, cells, free, next, first, image, pages, limit, input, out, outn,
        L, rs, fs, chs, r, c, b, old_dx, hdx_some, hr, hr_c, ereg_c, hokd)

def up.DecSpec() -> Type:
  @+extra: List<&2, Cr.Cir.Func> -> @+x: Hp.Cx -> @+st: Cr.Cir.State -> @+L: List<&2, U32> ->
  @+rs: List<&2, Hp.Rt> -> @+fs: List<&2, A.AF> -> @+chs: List<&2, Hp.Ch> -> @+r: Nat ->
  @+c: U32 -> @+d: Nat -> @+t: Bk.Term ->
  @+hs: {Hp.H(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool} ->
  @+hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>} ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.dec(r), st, 0n,
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(st, st2, L2, []) &&
      R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) &&
      Nat.is_le(R.Stat(st2), R.Stat(st)) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
    Lg.No)

def up.dec_in(dec_fn: up.DecSpec(), +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, cst: Cr.Cir.State, +cregs: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +c: U32, +d: Nat, +t: Bk.Term, +b: Nat,
  +hs: {Hp.H(x, R.Regs.with(cst, cregs), L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool},
  +hr: {Lg.Reg(cst, r) == Some{c} : Maybe<&2, U32>}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(r), cst, b,
    st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == Lg.St.regs(cst) : List<&2, U32>} &
      {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, chs) && Hp.Agree(L2, Lg.St.cells(cst), Lg.St.cells(st2)) &&
       R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), Lg.St.next(cst)) && Nat.is_le(R.Stat(st2), R.Stat(cst)) &&
       I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} &
      ({Lg.St.fixed(st2) == Lg.St.fixed(cst) : Lg.St.Fixed} &
       ({Lg.St.out(st2) == Lg.St.out(cst) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(cst) : U32})), Lg.No):
  match cst:
    case Cr.Cir.State{+regs_cal, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +sw = {Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +hfix = up.h_fix(x, sw, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hs)
      +hnr = up.fix_nregs(x, sw, hfix)
      +hdx_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.dx(), Lg.St.nregs(sw)), Nat.is_lt(Mc.R.dx(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dx(), z), Lg.St.nregs(sw), Mc.Mach.regs(), hnr), {==})
      +hdx_some = Lg.reg.some(sw, Mc.R.dx(), hdx_lt)
      +old_dx = Lg.St.reg(sw, Mc.R.dx())
      +st_c = Lg.St.set(sw, Mc.R.dx(), c)
      +hs_c = Hp.h.set(x, sw, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, Mc.R.dx(), c, hs, {==})
      +hr_c = up.reg_set_same(sw, Mc.R.dx(), c, hdx_lt)
      +regs_c = List.set(&2, U32, cregs, Mc.R.dx(), c)
      +edef_c = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), List.get(&2, U32, regs_c, Mc.R.dx()), Some{c}, hr_c)
      +ereg_c = Equal.cong(U32, List<&2, U32>, z => List.set(&2, U32, cregs, Mc.R.dx(), z), c, Maybe.default(&2, U32, List.get(&2, U32, regs_c, Mc.R.dx()), 0),
        Equal.sym(U32, Maybe.default(&2, U32, List.get(&2, U32, regs_c, Mc.R.dx()), 0), c, edef_c))
      up.dec_in.go(extra, x, regs_cal, cregs, cells, free, next, first, image, pages, limit, input, out, outn,
        L, rs, fs, chs, r, c, b, old_dx, hdx_some, hr, hr_c, ereg_c,
        dec_fn(extra, x, st_c, L, rs, fs, chs, Mc.R.dx(), c, d, t, hs_c, hr_c))

def up.make_st_next_with_regs(cst: Cr.Cir.State, +cregs: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.next(R.Make.st(R.Regs.with(cst, cregs), Mc.R.dx(), v)) == Lg.St.next(R.Make.st(cst, r, v)) : U32}:
  match cst:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +sw = {Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free),
        {Lg.St.next(R.Make.st.of(U32.is_zero(free), sw, Mc.R.dx(), v)) == Lg.St.next(R.Make.st.of(U32.is_zero(free), s, r, v)) : U32},
        ht => (%Equal.sym(Bool, U32.is_zero(free), True{}, ht) :
          {Lg.St.next(R.Make.st.of(_, sw, Mc.R.dx(), v)) == Lg.St.next(R.Make.st.of(_, s, r, v)) : U32}; {==}),
        hf => (%Equal.sym(Bool, U32.is_zero(free), False{}, hf) :
          {Lg.St.next(R.Make.st.of(_, sw, Mc.R.dx(), v)) == Lg.St.next(R.Make.st.of(_, s, r, v)) : U32}; {==}))

def up.with_regs_get(cst: Cr.Cir.State, +cregs: List<&2, U32>, +r: Nat) ->
  {Lg.Reg(R.Regs.with(cst, cregs), r) == List.get(&2, U32, cregs, r) : Maybe<&2, U32>}:
  match cst:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.h_node_in(+x: Hp.Cx, +cst: Cr.Cir.State, +cregs: List<&2, U32>,
  +L: List<&2, U32>, +ps: List<&2, Hp.Rt>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +v: Cr.Cir.Cell, +t: Bk.Term,
  +hs: {Hp.H(x, R.Regs.with(cst, cregs), L, List.append(&2, Hp.Rt, ps, rs), fs, chs) == True{} : Bool},
  +hcap: {U32.is_le(Lg.St.next(R.Make.st(cst, r, v)), 268435456) == True{} : Bool},
  +hc: {U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) && Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(cst), R.Alloc.cell(cst), v), R.Alloc.cell(cst)) &&
    R.Node.ok(x, R.Make.st(R.Regs.with(cst, cregs), Mc.R.dx(), v), R.Alloc.cell(cst), ps, t) == True{} : Bool}) ->
  {Hp.H(x, R.Regs.with(R.Make.st(cst, r, v), cregs), Con{R.Alloc.cell(cst), L}, Con{Hp.Rt{R.Alloc.cell(cst), 0n, t}, rs}, fs, chs) == True{} : Bool}:
  +sw = R.Regs.with(cst, cregs)
  +hfix = up.h_fix(x, sw, L, List.append(&2, Hp.Rt, ps, rs), fs, chs, hs)
  +hnr = up.fix_nregs(x, sw, hfix)
  +hdx_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.dx(), Lg.St.nregs(sw)), Nat.is_lt(Mc.R.dx(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dx(), z), Lg.St.nregs(sw), Mc.Mach.regs(), hnr), {==})
  +hdx_some = Lg.reg.some(sw, Mc.R.dx(), hdx_lt)
  +old_dx = Lg.St.reg(sw, Mc.R.dx())
  +ecells = up.with_regs_cells(cst, cregs)
  +efree = up.with_regs_free(cst, cregs)
  +enext = up.with_regs_next(cst, cregs)
  +eac = Equal.trans(U32, R.Alloc.cell(sw), R.Alloc.cell(cst), R.Alloc.cell(cst),
    Equal.trans(U32, Bool.pick(U32, U32.is_zero(Lg.St.free(sw)), Lg.St.next(sw), Lg.St.free(sw)),
      Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), Lg.St.next(sw), Lg.St.free(cst)),
      Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), Lg.St.next(cst), Lg.St.free(cst)),
      Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_zero(z), Lg.St.next(sw), z), Lg.St.free(sw), Lg.St.free(cst), efree),
      Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), z, Lg.St.free(cst)), Lg.St.next(sw), Lg.St.next(cst), enext)),
    {==})
  +enx_m = up.make_st_next_with_regs(cst, cregs, r, v)
  +hcap_sw = {(%Equal.sym(U32, Lg.St.next(R.Make.st(sw, Mc.R.dx(), v)), Lg.St.next(R.Make.st(cst, r, v)), enx_m) :
    {U32.is_le(_, 268435456) == True{} : Bool}; hcap) : {U32.is_le(Lg.St.next(R.Make.st(sw, Mc.R.dx(), v)), 268435456) == True{} : Bool}}
  +hc_sw = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(sw), Lg.St.cells(cst), ecells) :
    {U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) && Hp.V.counted(Cr.Cir.Cells.set(_, R.Alloc.cell(sw), v), R.Alloc.cell(sw)) &&
      R.Node.ok(x, R.Make.st(sw, Mc.R.dx(), v), R.Alloc.cell(sw), ps, t) == True{} : Bool};
    %Equal.sym(U32, R.Alloc.cell(sw), R.Alloc.cell(cst), eac) :
    {U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) && Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(cst), _, v), _) &&
      R.Node.ok(x, R.Make.st(sw, Mc.R.dx(), v), _, ps, t) == True{} : Bool}; hc) :
    {U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) && Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(sw), R.Alloc.cell(sw), v), R.Alloc.cell(sw)) &&
      R.Node.ok(x, R.Make.st(sw, Mc.R.dx(), v), R.Alloc.cell(sw), ps, t) == True{} : Bool}}
  +hh1 = R.h.node(x, sw, L, rs, fs, chs, Mc.R.dx(), v, ps, t, hs, {==}, hcap_sw, hc_sw)
  +hh2 = Hp.h.set(x, R.Make.st(sw, Mc.R.dx(), v), Con{R.Alloc.cell(sw), L}, Con{Hp.Rt{R.Alloc.cell(sw), 0n, t}, rs}, fs, chs, Mc.R.dx(), old_dx, hh1, {==})
  +hh3 = {(%Equal.sym(Cr.Cir.State, R.Regs.with(R.Make.st(cst, r, v), cregs), Lg.St.set(R.Make.st(sw, Mc.R.dx(), v), Mc.R.dx(), old_dx),
    up.with_regs_make_st(cst, cregs, r, v, old_dx, {(%up.with_regs_get(cst, cregs, Mc.R.dx()) : {_ == Some{old_dx} : Maybe<&2, U32>}; hdx_some) : {List.get(&2, U32, cregs, Mc.R.dx()) == Some{old_dx} : Maybe<&2, U32>}})) :
    {Hp.H(x, _, Con{R.Alloc.cell(sw), L}, Con{Hp.Rt{R.Alloc.cell(sw), 0n, t}, rs}, fs, chs) == True{} : Bool}; hh2) :
    {Hp.H(x, R.Regs.with(R.Make.st(cst, r, v), cregs), Con{R.Alloc.cell(sw), L}, Con{Hp.Rt{R.Alloc.cell(sw), 0n, t}, rs}, fs, chs) == True{} : Bool}}
  %eac : {Hp.H(x, R.Regs.with(R.Make.st(cst, r, v), cregs), Con{_, L}, Con{Hp.Rt{_, 0n, t}, rs}, fs, chs) == True{} : Bool}
  hh3

def up.h_arg_in(+x: Hp.Cx, +cst: Cr.Cir.State, +cregs: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +ag: A.Ag, +c: U32, +ln: U32, +as: List<&2, A.Ag>,
  +hs: {Hp.H(x, R.Regs.with(cst, cregs), L, Con{Hp.Rt{c, 0n, R.Arg.t(ag)}, rs}, fs, Con{Hp.Ch{ln, as}, chs}) == True{} : Bool},
  +hcap: {U32.is_le(Lg.St.next(R.Make.st(cst, r, Cr.Cir.Cell{R.Arg.header(ag), ln, c, 0})), 268435456) == True{} : Bool}) ->
  {Hp.H(x, R.Regs.with(R.Make.st(cst, r, Cr.Cir.Cell{R.Arg.header(ag), ln, c, 0}), cregs),
    Con{R.Alloc.cell(cst), L}, rs, fs, Con{Hp.Ch{R.Alloc.cell(cst), Con{ag, as}}, chs}) == True{} : Bool}:
  +v = {Cr.Cir.Cell{R.Arg.header(ag), ln, c, 0} : Cr.Cir.Cell}
  +sw = R.Regs.with(cst, cregs)
  +hfix = up.h_fix(x, sw, L, Con{Hp.Rt{c, 0n, R.Arg.t(ag)}, rs}, fs, Con{Hp.Ch{ln, as}, chs}, hs)
  +hnr = up.fix_nregs(x, sw, hfix)
  +hdx_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.dx(), Lg.St.nregs(sw)), Nat.is_lt(Mc.R.dx(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dx(), z), Lg.St.nregs(sw), Mc.Mach.regs(), hnr), {==})
  +hdx_some = Lg.reg.some(sw, Mc.R.dx(), hdx_lt)
  +old_dx = Lg.St.reg(sw, Mc.R.dx())
  +efree = up.with_regs_free(cst, cregs)
  +enext = up.with_regs_next(cst, cregs)
  +eac = Equal.trans(U32, Bool.pick(U32, U32.is_zero(Lg.St.free(sw)), Lg.St.next(sw), Lg.St.free(sw)),
    Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), Lg.St.next(sw), Lg.St.free(cst)),
    Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), Lg.St.next(cst), Lg.St.free(cst)),
    Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_zero(z), Lg.St.next(sw), z), Lg.St.free(sw), Lg.St.free(cst), efree),
    Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), z, Lg.St.free(cst)), Lg.St.next(sw), Lg.St.next(cst), enext))
  +enx_m = up.make_st_next_with_regs(cst, cregs, r, v)
  +hcap_sw = {(%Equal.sym(U32, Lg.St.next(R.Make.st(sw, Mc.R.dx(), v)), Lg.St.next(R.Make.st(cst, r, v)), enx_m) :
    {U32.is_le(_, 268435456) == True{} : Bool}; hcap) : {U32.is_le(Lg.St.next(R.Make.st(sw, Mc.R.dx(), v)), 268435456) == True{} : Bool}}
  +hh1 = R.h.arg(x, sw, L, rs, fs, chs, Mc.R.dx(), ag, c, ln, as, hs, {==}, hcap_sw)
  +hh2 = Hp.h.set(x, R.Make.st(sw, Mc.R.dx(), v), Con{R.Alloc.cell(sw), L}, rs, fs, Con{Hp.Ch{R.Alloc.cell(sw), Con{ag, as}}, chs}, Mc.R.dx(), old_dx, hh1, {==})
  +hh3 = {(%Equal.sym(Cr.Cir.State, R.Regs.with(R.Make.st(cst, r, v), cregs), Lg.St.set(R.Make.st(sw, Mc.R.dx(), v), Mc.R.dx(), old_dx),
    up.with_regs_make_st(cst, cregs, r, v, old_dx, {(%up.with_regs_get(cst, cregs, Mc.R.dx()) : {_ == Some{old_dx} : Maybe<&2, U32>}; hdx_some) : {List.get(&2, U32, cregs, Mc.R.dx()) == Some{old_dx} : Maybe<&2, U32>}})) :
    {Hp.H(x, _, Con{R.Alloc.cell(sw), L}, rs, fs, Con{Hp.Ch{R.Alloc.cell(sw), Con{ag, as}}, chs}) == True{} : Bool}; hh2) :
    {Hp.H(x, R.Regs.with(R.Make.st(cst, r, v), cregs), Con{R.Alloc.cell(sw), L}, rs, fs, Con{Hp.Ch{R.Alloc.cell(sw), Con{ag, as}}, chs}) == True{} : Bool}}
  %eac : {Hp.H(x, R.Regs.with(R.Make.st(cst, r, v), cregs), Con{_, L}, rs, fs, Con{Hp.Ch{_, Con{ag, as}}, chs}) == True{} : Bool}
  hh3

def up.nodup_append_not_mem(L: List<&2, U32>, +c: U32, +F: List<&2, U32>,
  +hnd: {Hp.V.nodup(List.append(&2, U32, L, Con{c, F})) == True{} : Bool}) -> {K.Mem(L, c) == False{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +h1 = K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, Con{c, F}), a)),
        Hp.V.nodup(List.append(&2, U32, rest, Con{c, F})), hnd)
      +h2 = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, Con{c, F}), a)),
        Hp.V.nodup(List.append(&2, U32, rest, Con{c, F})), hnd)
      +hnm = K.bool.not_t(K.Mem(List.append(&2, U32, rest, Con{c, F}), a), h1)
      +hneq = K.bool.case(U32.is_eq(a, c), {U32.is_eq(a, c) == False{} : Bool},
        heq => (
          +ea = up.u32_eq_ok(a, c, heq)
          +hmem = up.mem_append_r(rest, Con{c, F}, c, K.bool.or_l(U32.is_eq(c, c), K.Mem(F, c), up.u32_eq_refl(c)))
          +hmem_a = {(%Equal.sym(U32, a, c, ea) : {K.Mem(List.append(&2, U32, rest, Con{c, F}), _) == True{} : Bool}; hmem) :
            {K.Mem(List.append(&2, U32, rest, Con{c, F}), a) == True{} : Bool}}
          K.bool.tf2({U32.is_eq(a, c) == False{} : Bool}, K.Mem(List.append(&2, U32, rest, Con{c, F}), a), hmem_a, hnm)),
        hf => hf)
      %Equal.sym(Bool, U32.is_eq(a, c), False{}, hneq) : {Bool.or(_, K.Mem(rest, c)) == False{} : Bool}
      up.nodup_append_not_mem(rest, c, F, h2)

def up.all_own_mem(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hall: {Hp.V.all.own(cs, x, st) == True{} : Bool}, +hm: {K.Mem(cs, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.V.own(x, st, c) == True{} : Bool}, hm)
    case Con{+a, +rest}:
      +ha = K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), hall)
      +hr = K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), hall)
      up.or_elim(U32.is_eq(a, c), K.Mem(rest, c), {Hp.V.own(x, st, c) == True{} : Bool}, hm,
        heq => (
          %up.u32_eq_ok(a, c, heq) : {Hp.V.own(x, st, _) == True{} : Bool}
          ha),
        hmr => up.all_own_mem(rest, x, st, c, hr, hmr))

def up.none_some(-A: Data, +x: A, +e: {None{} == Some{x} : Maybe<&2, A>}) -> Empty:
  K.bool.tf(Empty, Equal.cong(Maybe<&2, A>, Bool, m => Maybe.is_none(&2, A, m), None{}, Some{x}, e))

def up.list_len_set(-A: Data, xs: List<&2, A>, r: Nat, +v: A) ->
  {List.length(&2, A, List.set(&2, A, xs, r, v)) == List.length(&2, A, xs) : Nat}:
  match xs r:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, +rest} 1n++p:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.set(&2, A, rest, p, v)), List.length(&2, A, rest),
        up.list_len_set(A, rest, p, v))

def up.list_get_set_same(-A: Data, xs: List<&2, A>, r: Nat, +v: A, +h: {Nat.is_lt(r, List.length(&2, A, xs)) == True{} : Bool}) ->
  {List.get(&2, A, List.set(&2, A, xs, r, v), r) == Some{v} : Maybe<&2, A>}:
  match xs r:
    case Nil{} _:
      K.bool.ff({None{} == Some{v} : Maybe<&2, A>},
        Equal.trans(Bool, False{}, Nat.is_lt(r, 0n), True{}, Equal.sym(Bool, Nat.is_lt(r, 0n), False{}, up.nat_lt_0_f(r)), h))
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      up.list_get_set_same(A, rest, p, v, h)

def up.list_get_set_other(-A: Data, xs: List<&2, A>, r: Nat, q: Nat, +v: A, +hn: {Nat.is_eq(r, q) == False{} : Bool}) ->
  {List.get(&2, A, List.set(&2, A, xs, r, v), q) == List.get(&2, A, xs, q) : Maybe<&2, A>}:
  match xs r q:
    case Nil{} _ _:
      {==}
    case Con{a, _} 0n 0n:
      K.bool.tf({Some{v} == Some{a} : Maybe<&2, A>}, hn)
    case Con{_, _} 0n 1n+_:
      {==}
    case Con{_, _} 1n+_ 0n:
      {==}
    case Con{_, rest} 1n+p 1n+j:
      up.list_get_set_other(A, rest, p, j, v, hn)

def up.free_list_cons_step(r: Maybe<&2, List<&2, U32>>, +c: U32, +F: List<&2, U32>,
  +ef: {Hp.V.cons(c, r) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  (&rest:List<&2, U32> -> {F == Con{c, rest} : List<&2, U32>}):
  match r:
    case Some{+rest}:
      (rest, Equal.sym(List<&2, U32>, Con{c, rest}, F, RN.nth.some_eq(List<&2, U32>, Con{c, rest}, F, ef)))
    case None{}:
      Empty.absurd(&rest:List<&2, U32> -> {F == Con{c, rest} : List<&2, U32>}, up.none_some(List<&2, U32>, F, ef))

def up.free_list_cons_of(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>,
  +hz: {U32.is_zero(c) == False{} : Bool}, +ef: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  (&rest:List<&2, U32> -> {F == Con{c, rest} : List<&2, U32>}):
  match n:
    case 0n:
      +ef2 = {(%hz :
        {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; ef) :
        {None{} == Some{F} : Maybe<&2, List<&2, U32>>}}
      Empty.absurd(&rest:List<&2, U32> -> {F == Con{c, rest} : List<&2, U32>}, up.none_some(List<&2, U32>, F, ef2))
    case 1n+k:
      K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()), &rest:List<&2, U32> -> {F == Con{c, rest} : List<&2, U32>},
        htg => (
          +ef1 = {(%hz :
            {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; ef) :
            {Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
          +ef2 = {(%htg :
            {Hp.V.free.step(False{}, _, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; ef1) :
            {Hp.V.cons(c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
          up.free_list_cons_step(Hp.Free.list(k, m, Hp.Fd(1n, m, c)), c, F, ef2)),
        hntg => (
          +ef1 = {(%hz :
            {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; ef) :
            {Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
          +ef2 = {(%hntg :
            {Hp.V.free.step(False{}, _, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; ef1) :
            {None{} == Some{F} : Maybe<&2, List<&2, U32>>}}
          Empty.absurd(&rest:List<&2, U32> -> {F == Con{c, rest} : List<&2, U32>}, up.none_some(List<&2, U32>, F, ef2))))

def up.part_of_some(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {Hp.Part.of(r, x, st, L) == True{} : Bool}) ->
  (&F:List<&2, U32> -> {r == Some{F} : Maybe<&2, List<&2, U32>>} &
    {Hp.V.nodup(List.append(&2, U32, L, F)) && Hp.V.all.own(List.append(&2, U32, L, F), x, st) == True{} : Bool}):
  match r:
    case Some{+F}:
      (F, ({==}, K.bool.and_l(Hp.V.nodup(List.append(&2, U32, L, F)) && Hp.V.all.own(List.append(&2, U32, L, F), x, st),
        Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)))
    case None{}:
      K.bool.ff(&F:List<&2, U32> -> {None{} == Some{F} : Maybe<&2, List<&2, U32>>} &
        {Hp.V.nodup(List.append(&2, U32, L, F)) && Hp.V.all.own(List.append(&2, U32, L, F), x, st) == True{} : Bool}, hp)

def up.alloc_not_in_L.pop(+x: Hp.Cx, +sw: Cr.Cir.State, +L: List<&2, U32>, +F: List<&2, U32>,
  +hfix: {Hp.Fix(x, sw) == True{} : Bool},
  +hnd: {Hp.V.nodup(List.append(&2, U32, L, F)) == True{} : Bool},
  +hown: {Hp.V.all.own(List.append(&2, U32, L, F), x, sw) == True{} : Bool},
  p: &rest:List<&2, U32> -> {F == Con{Lg.St.free(sw), rest} : List<&2, U32>}) ->
  {K.Mem(L, Lg.St.free(sw)) == False{} : Bool} & {U32.is_lt(Hp.Cx.im(x), Lg.St.free(sw)) == True{} : Bool}:
  up.sig_data_elim(List<&2, U32>, rest => {F == Con{Lg.St.free(sw), rest} : List<&2, U32>},
    {K.Mem(L, Lg.St.free(sw)) == False{} : Bool} & {U32.is_lt(Hp.Cx.im(x), Lg.St.free(sw)) == True{} : Bool},
    p, rest => ef => (
      +hnd2 = {(%ef : {Hp.V.nodup(List.append(&2, U32, L, _)) == True{} : Bool}; hnd) :
        {Hp.V.nodup(List.append(&2, U32, L, Con{Lg.St.free(sw), rest})) == True{} : Bool}}
      +hown2 = {(%ef : {Hp.V.all.own(List.append(&2, U32, L, _), x, sw) == True{} : Bool}; hown) :
        {Hp.V.all.own(List.append(&2, U32, L, Con{Lg.St.free(sw), rest}), x, sw) == True{} : Bool}}
      +hnm = up.nodup_append_not_mem(L, Lg.St.free(sw), rest, hnd2)
      +ho = up.all_own_mem(List.append(&2, U32, L, Con{Lg.St.free(sw), rest}), x, sw, Lg.St.free(sw), hown2,
        up.mem_append_r(L, Con{Lg.St.free(sw), rest}, Lg.St.free(sw), K.bool.or_l(U32.is_eq(Lg.St.free(sw), Lg.St.free(sw)), K.Mem(rest, Lg.St.free(sw)), up.u32_eq_refl(Lg.St.free(sw)))))
      +hgt = Z.lt.to(Hp.Cx.im(x), Lg.St.free(sw),
        N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.free(sw)),
          Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), up.fix_im_lt_fi(x, sw, hfix)),
          Z.le.of(Hp.Cx.fi(x), Lg.St.free(sw), K.bool.and_l(U32.is_le(Hp.Cx.fi(x), Lg.St.free(sw)), U32.is_lt(Lg.St.free(sw), Lg.St.next(sw)), ho))))
      (hnm, hgt)))

def up.alloc_not_in_L.go(+x: Hp.Cx, +sw: Cr.Cir.State, +L: List<&2, U32>,
  +hfix: {Hp.Fix(x, sw) == True{} : Bool},
  p: &F:List<&2, U32> -> {Hp.V.free(sw) == Some{F} : Maybe<&2, List<&2, U32>>} &
    {Hp.V.nodup(List.append(&2, U32, L, F)) && Hp.V.all.own(List.append(&2, U32, L, F), x, sw) == True{} : Bool}) ->
  {K.Mem(L, R.Alloc.cell(sw)) == False{} : Bool} & {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(sw)) == True{} : Bool}:
  match p:
    case Tuple{+F, p2}:
      up.pair_elim({Hp.V.free(sw) == Some{F} : Maybe<&2, List<&2, U32>>},
        {Hp.V.nodup(List.append(&2, U32, L, F)) && Hp.V.all.own(List.append(&2, U32, L, F), x, sw) == True{} : Bool},
        {K.Mem(L, R.Alloc.cell(sw)) == False{} : Bool} & {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(sw)) == True{} : Bool}, p2,
        ef => hno => (
          +hnd = K.bool.and_l(Hp.V.nodup(List.append(&2, U32, L, F)), Hp.V.all.own(List.append(&2, U32, L, F), x, sw), hno)
          +hown = K.bool.and_r(Hp.V.nodup(List.append(&2, U32, L, F)), Hp.V.all.own(List.append(&2, U32, L, F), x, sw), hno)
          K.bool.case(U32.is_zero(Lg.St.free(sw)),
            {K.Mem(L, R.Alloc.cell(sw)) == False{} : Bool} & {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(sw)) == True{} : Bool},
            hz => (
              %Equal.sym(Bool, U32.is_zero(Lg.St.free(sw)), True{}, hz) :
                {K.Mem(L, Bool.pick(U32, _, Lg.St.next(sw), Lg.St.free(sw))) == False{} : Bool} &
                {U32.is_lt(Hp.Cx.im(x), Bool.pick(U32, _, Lg.St.next(sw), Lg.St.free(sw))) == True{} : Bool}
              +hnm = K.bool.case(K.Mem(L, Lg.St.next(sw)), {K.Mem(L, Lg.St.next(sw)) == False{} : Bool},
                hm => (
                  +ho = up.all_own_mem(List.append(&2, U32, L, F), x, sw, Lg.St.next(sw), hown, up.mem_append_l(L, F, Lg.St.next(sw), hm))
                  +hlt = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), Lg.St.next(sw)), U32.is_lt(Lg.St.next(sw), Lg.St.next(sw)), ho)
                  Empty.absurd({K.Mem(L, Lg.St.next(sw)) == False{} : Bool},
                    N.not_succ_le(U32.to_nat(Lg.St.next(sw)), Z.lt.of(Lg.St.next(sw), Lg.St.next(sw), hlt)))),
                hf => hf)
              +hgt = Z.lt.to(Hp.Cx.im(x), Lg.St.next(sw),
                N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(sw)),
                  Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), up.fix_im_lt_fi(x, sw, hfix)),
                  Z.le.of(Hp.Cx.fi(x), Lg.St.next(sw), up.fix_fi_le_nx(x, sw, hfix))))
              (hnm, hgt)),
            hnz => (
              %Equal.sym(Bool, U32.is_zero(Lg.St.free(sw)), False{}, hnz) :
                {K.Mem(L, Bool.pick(U32, _, Lg.St.next(sw), Lg.St.free(sw))) == False{} : Bool} &
                {U32.is_lt(Hp.Cx.im(x), Bool.pick(U32, _, Lg.St.next(sw), Lg.St.free(sw))) == True{} : Bool}
              up.alloc_not_in_L.pop(x, sw, L, F, hfix, hnd, hown,
                up.free_list_cons_of(U32.to_nat(Lg.St.next(sw)), Lg.St.cells(sw), Lg.St.free(sw), F, hnz, ef))))))

def up.alloc_not_in_L(+x: Hp.Cx, +sw: Cr.Cir.State, +L: List<&2, U32>,
  +hroom: {Hp.Room(x, sw, L) == True{} : Bool}) ->
  {K.Mem(L, R.Alloc.cell(sw)) == False{} : Bool} & {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(sw)) == True{} : Bool}:
  +hp = K.bool.and_l(Hp.Part(x, sw, L), Hp.Fix(x, sw), hroom)
  +hf = K.bool.and_r(Hp.Part(x, sw, L), Hp.Fix(x, sw), hroom)
  up.alloc_not_in_L.go(x, sw, L, hf, up.part_of_some(Hp.V.free(sw), x, sw, L, hp))

def up.make_st_cells(cst: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.cells(R.Make.st(cst, r, v)) == Cr.Cir.Cells.set(Lg.St.cells(cst), R.Alloc.cell(cst), v) : Cr.Cir.Cells}:
  match cst:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free),
        {Lg.St.cells(R.Make.st.of(U32.is_zero(free), s, r, v)) == Cr.Cir.Cells.set(cells, Bool.pick(U32, U32.is_zero(free), next, free), v) : Cr.Cir.Cells},
        ht => (
          %Equal.sym(Bool, U32.is_zero(free), True{}, ht) :
            {Lg.St.cells(R.Make.st.of(_, s, r, v)) == Cr.Cir.Cells.set(cells, Bool.pick(U32, _, next, free), v) : Cr.Cir.Cells}
          {==}),
        hf => (
          %Equal.sym(Bool, U32.is_zero(free), False{}, hf) :
            {Lg.St.cells(R.Make.st.of(_, s, r, v)) == Cr.Cir.Cells.set(cells, Bool.pick(U32, _, next, free), v) : Cr.Cir.Cells}
          {==}))

def up.make_st_fixed(cst: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.fixed(R.Make.st(cst, r, v)) == Lg.St.fixed(cst) : Lg.St.Fixed}:
  match cst:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free),
        {Lg.St.fixed(R.Make.st.of(U32.is_zero(free), s, r, v)) == Lg.St.fixed(s) : Lg.St.Fixed},
        ht => (
          %Equal.sym(Bool, U32.is_zero(free), True{}, ht) : {Lg.St.fixed(R.Make.st.of(_, s, r, v)) == Lg.St.fixed(s) : Lg.St.Fixed}
          {==}),
        hf => (
          %Equal.sym(Bool, U32.is_zero(free), False{}, hf) : {Lg.St.fixed(R.Make.st.of(_, s, r, v)) == Lg.St.fixed(s) : Lg.St.Fixed}
          {==}))

def up.make_st_out(cst: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.out(R.Make.st(cst, r, v)) == Lg.St.out(cst) : List<&2, Word(8n)>}:
  match cst:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free),
        {Lg.St.out(R.Make.st.of(U32.is_zero(free), s, r, v)) == out : List<&2, Word(8n)>},
        ht => (
          %Equal.sym(Bool, U32.is_zero(free), True{}, ht) : {Lg.St.out(R.Make.st.of(_, s, r, v)) == out : List<&2, Word(8n)>}
          {==}),
        hf => (
          %Equal.sym(Bool, U32.is_zero(free), False{}, hf) : {Lg.St.out(R.Make.st.of(_, s, r, v)) == out : List<&2, Word(8n)>}
          {==}))

def up.make_st_outn(cst: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.outn(R.Make.st(cst, r, v)) == Lg.St.outn(cst) : U32}:
  match cst:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free),
        {Lg.St.outn(R.Make.st.of(U32.is_zero(free), s, r, v)) == outn : U32},
        ht => (
          %Equal.sym(Bool, U32.is_zero(free), True{}, ht) : {Lg.St.outn(R.Make.st.of(_, s, r, v)) == outn : U32}
          {==}),
        hf => (
          %Equal.sym(Bool, U32.is_zero(free), False{}, hf) : {Lg.St.outn(R.Make.st.of(_, s, r, v)) == outn : U32}
          {==}))

def up.make_st_nregs(cst: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.nregs(R.Make.st(cst, r, v)) == Lg.St.nregs(cst) : Nat}:
  match cst:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free),
        {Lg.St.nregs(R.Make.st.of(U32.is_zero(free), s, r, v)) == List.length(&2, U32, regs) : Nat},
        ht => (
          %Equal.sym(Bool, U32.is_zero(free), True{}, ht) : {Lg.St.nregs(R.Make.st.of(_, s, r, v)) == List.length(&2, U32, regs) : Nat}
          up.list_len_set(U32, regs, r, next)),
        hf => (
          %Equal.sym(Bool, U32.is_zero(free), False{}, hf) : {Lg.St.nregs(R.Make.st.of(_, s, r, v)) == List.length(&2, U32, regs) : Nat}
          up.list_len_set(U32, regs, r, free)))

def up.make_st_next_le(+x: Hp.Cx, cst: Cr.Cir.State, +cregs: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hfix: {Hp.Fix(x, R.Regs.with(cst, cregs)) == True{} : Bool}) ->
  {U32.is_le(Lg.St.next(cst), Lg.St.next(R.Make.st(cst, r, v))) == True{} : Bool}:
  match cst:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +sw = {Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free),
        {U32.is_le(next, Lg.St.next(R.Make.st.of(U32.is_zero(free), s, r, v))) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_zero(free), True{}, ht) : {U32.is_le(next, Lg.St.next(R.Make.st.of(_, s, r, v))) == True{} : Bool}
          +einc = up.u32_inc_nat_cap(next, up.fix_cap(x, sw, hfix))
          Z.le.to(next, U32.inc(next), N.le_rw_r(U32.to_nat(next), 1n+U32.to_nat(next), U32.to_nat(U32.inc(next)),
            Equal.sym(Nat, U32.to_nat(U32.inc(next)), 1n+U32.to_nat(next), einc), N.le_succ(U32.to_nat(next), U32.to_nat(next), N.le_refl(U32.to_nat(next)))))),
        hf => (
          %Equal.sym(Bool, U32.is_zero(free), False{}, hf) : {U32.is_le(next, Lg.St.next(R.Make.st.of(_, s, r, v))) == True{} : Bool}
          Z.le.to(next, next, N.le_refl(U32.to_nat(next)))))

def up.agree_make_in(+x: Hp.Cx, +cst: Cr.Cir.State, +cregs: List<&2, U32>, +L: List<&2, U32>,
  +r: Nat, +v: Cr.Cir.Cell, +hroom: {Hp.Room(x, R.Regs.with(cst, cregs), L) == True{} : Bool}) ->
  {Hp.Agree(L, Lg.St.cells(cst), Lg.St.cells(R.Make.st(cst, r, v))) == True{} : Bool} &
  {I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(R.Make.st(cst, r, v))) == True{} : Bool}:
  +sw = R.Regs.with(cst, cregs)
  up.pair_elim({K.Mem(L, R.Alloc.cell(sw)) == False{} : Bool}, {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(sw)) == True{} : Bool},
    {Hp.Agree(L, Lg.St.cells(cst), Lg.St.cells(R.Make.st(cst, r, v))) == True{} : Bool} &
    {I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(R.Make.st(cst, r, v))) == True{} : Bool},
    up.alloc_not_in_L(x, sw, L, hroom),
    hnm0 => hgt0 => (
      +efree = up.with_regs_free(cst, cregs)
      +enext = up.with_regs_next(cst, cregs)
      +eac = Equal.trans(U32, Bool.pick(U32, U32.is_zero(Lg.St.free(sw)), Lg.St.next(sw), Lg.St.free(sw)),
        Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), Lg.St.next(sw), Lg.St.free(cst)),
        Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), Lg.St.next(cst), Lg.St.free(cst)),
        Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_zero(z), Lg.St.next(sw), z), Lg.St.free(sw), Lg.St.free(cst), efree),
        Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), z, Lg.St.free(cst)), Lg.St.next(sw), Lg.St.next(cst), enext))
      +hnm = {(%eac : {K.Mem(L, _) == False{} : Bool}; hnm0) :
        {K.Mem(L, R.Alloc.cell(cst)) == False{} : Bool}}
      +hgt = {(%eac : {U32.is_lt(Hp.Cx.im(x), _) == True{} : Bool}; hgt0) :
        {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(cst)) == True{} : Bool}}
      +ec = Equal.sym(Cr.Cir.Cells, Lg.St.cells(R.Make.st(cst, r, v)), Cr.Cir.Cells.set(Lg.St.cells(cst), R.Alloc.cell(cst), v), up.make_st_cells(cst, r, v))
      +hag = {(%ec : {Hp.Agree(L, Lg.St.cells(cst), _) == True{} : Bool}; Hp.agree.put(L, Lg.St.cells(cst), R.Alloc.cell(cst), v, hnm)) :
        {Hp.Agree(L, Lg.St.cells(cst), Lg.St.cells(R.Make.st(cst, r, v))) == True{} : Bool}}
      +hiag = {(%ec : {I.ImgOK.agree(x, Lg.St.cells(cst), _) == True{} : Bool}; I.img.put(x, Lg.St.cells(cst), R.Alloc.cell(cst), v, hgt)) :
        {I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(R.Make.st(cst, r, v))) == True{} : Bool}}
      (hag, hiag)))

def up.stat_make_in(+x: Hp.Cx, cst: Cr.Cir.State, +cregs: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hfix: {Hp.Fix(x, R.Regs.with(cst, cregs)) == True{} : Bool},
  +hns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0) == False{} : Bool}) ->
  {Nat.is_le(R.Stat(R.Make.st(cst, r, v)), R.Stat(cst)) == True{} : Bool}:
  match cst:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +sw = {Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      up.stat_make_nonstatic(s, r, v, up.fix_first_le_next(x, sw, hfix), up.fix_cap(x, sw, hfix), hns)

# Lifted M.dec(r_val); M.release(r_arg) inside in_func = True (from R.release_arg.spec)

def up.exec_then_nop_out(o: Cr.Cir.Out) -> {Cr.Cir.exec.then(o, u => Cr.Cir.Out.next{u}) == o : Cr.Cir.Out}:
  match o:
    case Cr.Cir.Out.next{_}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.br{_, _}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}

def up.exec_then_release_nop(a: Cr.Cir.Out, +g: Cr.Cir.Expr) ->
  {Cr.Cir.exec.then(a, t => Cr.Cir.exec.then(Cr.Cir.exec.release(Cr.Cir.eval.in(False{}, g, t), t), u => Cr.Cir.Out.next{u})) ==
    Cr.Cir.exec.then(a, t => Cr.Cir.exec.release(Cr.Cir.eval.in(False{}, g, t), t)) : Cr.Cir.Out}:
  match a:
    case Cr.Cir.Out.next{+t}:
      up.exec_then_nop_out(Cr.Cir.exec.release(Cr.Cir.eval.in(False{}, g, t), t))
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.br{_, _}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}

def up.release_arg_in_rel_ok(
  +regs_dx: List<&2, U32>, +regs_cal: List<&2, U32>, +cregs: List<&2, U32>,
  +cells_d: Cr.Cir.Cells, +free_d: U32, +next_d: U32, +first_d: U32, +image_d: U32, +pages_d: U32,
  +limit_d: U32, +input_d: List<&2, Word(8n)>, +out_d: List<&2, Word(8n)>, +outn_d: U32,
  +c: U32, +old_wa: U32, +old_dx: U32,
  +er_back: {List.set(&2, U32, List.set(&2, U32, regs_dx, Mc.R.dx(), old_dx), Mc.R.wa(), old_wa) == cregs : List<&2, U32>},
  +x: Hp.Cx, +st_wa: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +as: List<&2, A.Ag>, +chs: List<&2, Hp.Ch>,
  hok_r: &L2:List<&2, U32> -> {Hp.H(x, Lg.St.release(Cr.Cir.State{regs_dx, cells_d, free_d, next_d, first_d, image_d, pages_d, limit_d, input_d, out_d, outn_d}, c),
      L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
    R.Kept(st_wa, Lg.St.release(Cr.Cir.State{regs_dx, cells_d, free_d, next_d, first_d, image_d, pages_d, limit_d, input_d, out_d, outn_d}, c), L2, R.Release_arg.scr()) &&
    R.Shrunk(L2, L) && U32.is_eq(next_d, Lg.St.next(st_wa)) &&
    Nat.is_le(R.Stat(Lg.St.release(Cr.Cir.State{regs_dx, cells_d, free_d, next_d, first_d, image_d, pages_d, limit_d, input_d, out_d, outn_d}, c)), R.Stat(st_wa)) &&
    I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(Lg.St.release(Cr.Cir.State{regs_dx, cells_d, free_d, next_d, first_d, image_d, pages_d, limit_d, input_d, out_d, outn_d}, c))) == True{} : Bool}) ->
  &L2:List<&2, U32> -> {regs_cal == regs_cal : List<&2, U32>} &
    {Hp.H(x, R.Regs.with(Lg.St.release(Cr.Cir.State{regs_cal, cells_d, free_d, next_d, first_d, image_d, pages_d, limit_d, input_d, out_d, outn_d}, c), cregs),
      L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
     Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(Lg.St.release(Cr.Cir.State{regs_cal, cells_d, free_d, next_d, first_d, image_d, pages_d, limit_d, input_d, out_d, outn_d}, c))) &&
     R.Shrunk(L2, L) && U32.is_eq(next_d, Lg.St.next(st_wa)) &&
     Nat.is_le(R.Stat(Lg.St.release(Cr.Cir.State{regs_cal, cells_d, free_d, next_d, first_d, image_d, pages_d, limit_d, input_d, out_d, outn_d}, c)), R.Stat(st_wa)) &&
     I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(Lg.St.release(Cr.Cir.State{regs_cal, cells_d, free_d, next_d, first_d, image_d, pages_d, limit_d, input_d, out_d, outn_d}, c))) == True{} : Bool} &
    ({Lg.St.fixed(Lg.St.release(Cr.Cir.State{regs_cal, cells_d, free_d, next_d, first_d, image_d, pages_d, limit_d, input_d, out_d, outn_d}, c)) == Lg.St.fixed(st_wa) : Lg.St.Fixed} &
     ({out_d == Lg.St.out(st_wa) : List<&2, Word(8n)>} & {outn_d == Lg.St.outn(st_wa) : U32})):
  +rd = Lg.St.release(Cr.Cir.State{regs_dx, cells_d, free_d, next_d, first_d, image_d, pages_d, limit_d, input_d, out_d, outn_d}, c)
  +rc = Lg.St.release(Cr.Cir.State{regs_cal, cells_d, free_d, next_d, first_d, image_d, pages_d, limit_d, input_d, out_d, outn_d}, c)
  +ch = {Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs} : List<&2, Hp.Ch>}
  up.sig_data_elim(List<&2, U32>,
    L2 => {Hp.H(x, rd, L2, rs, fs, ch) && R.Kept(st_wa, rd, L2, R.Release_arg.scr()) &&
      R.Shrunk(L2, L) && U32.is_eq(next_d, Lg.St.next(st_wa)) &&
      Nat.is_le(R.Stat(rd), R.Stat(st_wa)) && I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(rd)) == True{} : Bool},
    &L2:List<&2, U32> -> {regs_cal == regs_cal : List<&2, U32>} &
      {Hp.H(x, R.Regs.with(rc, cregs), L2, rs, fs, ch) && Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(rc)) &&
       R.Shrunk(L2, L) && U32.is_eq(next_d, Lg.St.next(st_wa)) && Nat.is_le(R.Stat(rc), R.Stat(st_wa)) &&
       I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(rc)) == True{} : Bool} &
      ({Lg.St.fixed(rc) == Lg.St.fixed(st_wa) : Lg.St.Fixed} & ({out_d == Lg.St.out(st_wa) : List<&2, Word(8n)>} & {outn_d == Lg.St.outn(st_wa) : U32})),
    hok_r, L2 => hpost => (
      +p5 = K.bool.and_l(Hp.H(x, rd, L2, rs, fs, ch) && R.Kept(st_wa, rd, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) &&
        U32.is_eq(next_d, Lg.St.next(st_wa)) && Nat.is_le(R.Stat(rd), R.Stat(st_wa)),
        I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(rd)), hpost)
      +himg = K.bool.and_r(Hp.H(x, rd, L2, rs, fs, ch) && R.Kept(st_wa, rd, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) &&
        U32.is_eq(next_d, Lg.St.next(st_wa)) && Nat.is_le(R.Stat(rd), R.Stat(st_wa)),
        I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(rd)), hpost)
      +p4 = K.bool.and_l(Hp.H(x, rd, L2, rs, fs, ch) && R.Kept(st_wa, rd, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) &&
        U32.is_eq(next_d, Lg.St.next(st_wa)), Nat.is_le(R.Stat(rd), R.Stat(st_wa)), p5)
      +hstat = K.bool.and_r(Hp.H(x, rd, L2, rs, fs, ch) && R.Kept(st_wa, rd, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) &&
        U32.is_eq(next_d, Lg.St.next(st_wa)), Nat.is_le(R.Stat(rd), R.Stat(st_wa)), p5)
      +p3 = K.bool.and_l(Hp.H(x, rd, L2, rs, fs, ch) && R.Kept(st_wa, rd, L2, R.Release_arg.scr()) && R.Shrunk(L2, L),
        U32.is_eq(next_d, Lg.St.next(st_wa)), p4)
      +hnx = K.bool.and_r(Hp.H(x, rd, L2, rs, fs, ch) && R.Kept(st_wa, rd, L2, R.Release_arg.scr()) && R.Shrunk(L2, L),
        U32.is_eq(next_d, Lg.St.next(st_wa)), p4)
      +p2 = K.bool.and_l(Hp.H(x, rd, L2, rs, fs, ch) && R.Kept(st_wa, rd, L2, R.Release_arg.scr()), R.Shrunk(L2, L), p3)
      +hshr = K.bool.and_r(Hp.H(x, rd, L2, rs, fs, ch) && R.Kept(st_wa, rd, L2, R.Release_arg.scr()), R.Shrunk(L2, L), p3)
      +hh_d = K.bool.and_l(Hp.H(x, rd, L2, rs, fs, ch), R.Kept(st_wa, rd, L2, R.Release_arg.scr()), p2)
      +hkept = K.bool.and_r(Hp.H(x, rd, L2, rs, fs, ch), R.Kept(st_wa, rd, L2, R.Release_arg.scr()), p2)
      +hagr = K.bool.and_l(Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(rd)), R.Same(st_wa, rd, R.Release_arg.scr()), hkept)
      +hsame = K.bool.and_r(Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(rd)), R.Same(st_wa, rd, R.Release_arg.scr()), hkept)
      +hh1 = Hp.h.set(x, rd, L2, rs, fs, ch, Mc.R.dx(), old_dx, hh_d, {==})
      +hh2 = Hp.h.set(x, Lg.St.set(rd, Mc.R.dx(), old_dx), L2, rs, fs, ch, Mc.R.wa(), old_wa, hh1, {==})
      +est = Equal.cong(List<&2, U32>, Cr.Cir.State, z => R.Regs.with(rc, z),
        List.set(&2, U32, List.set(&2, U32, regs_dx, Mc.R.dx(), old_dx), Mc.R.wa(), old_wa), cregs, er_back)
      +hh_c = {(%est : {Hp.H(x, _, L2, rs, fs, ch) == True{} : Bool}; hh2) : {Hp.H(x, R.Regs.with(rc, cregs), L2, rs, fs, ch) == True{} : Bool}}
      +efix = up.same_fixed(st_wa, rd, R.Release_arg.scr(), hsame)
      +eout = up.same_out(st_wa, rd, R.Release_arg.scr(), hsame)
      +eoutn = up.same_outn(st_wa, rd, R.Release_arg.scr(), hsame)
      +hball = K.bool.and_i(Hp.H(x, R.Regs.with(rc, cregs), L2, rs, fs, ch) && Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(rc)) &&
        R.Shrunk(L2, L) && U32.is_eq(next_d, Lg.St.next(st_wa)) && Nat.is_le(R.Stat(rc), R.Stat(st_wa)),
        I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(rc)),
        K.bool.and_i(Hp.H(x, R.Regs.with(rc, cregs), L2, rs, fs, ch) && Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(rc)) &&
          R.Shrunk(L2, L) && U32.is_eq(next_d, Lg.St.next(st_wa)), Nat.is_le(R.Stat(rc), R.Stat(st_wa)),
          K.bool.and_i(Hp.H(x, R.Regs.with(rc, cregs), L2, rs, fs, ch) && Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(rc)) &&
            R.Shrunk(L2, L), U32.is_eq(next_d, Lg.St.next(st_wa)),
            K.bool.and_i(Hp.H(x, R.Regs.with(rc, cregs), L2, rs, fs, ch) && Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(rc)),
              R.Shrunk(L2, L),
              K.bool.and_i(Hp.H(x, R.Regs.with(rc, cregs), L2, rs, fs, ch), Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(rc)),
                hh_c, hagr), hshr), hnx), hstat), himg)
      (L2, ({==}, (hball, (efix, (eout, eoutn)))))))

def up.release_arg_in_rel(ok: Bool, st_d: Cr.Cir.State, +regs_dx: List<&2, U32>, +regs_cal: List<&2, U32>, +cregs: List<&2, U32>,
  +c: U32, +old_wa: U32, +old_dx: U32,
  +er_back: {List.set(&2, U32, List.set(&2, U32, regs_dx, Mc.R.dx(), old_dx), Mc.R.wa(), old_wa) == cregs : List<&2, U32>},
  +x: Hp.Cx, +st_wa: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +as: List<&2, A.Ag>, +chs: List<&2, Hp.Ch>, +lim: Nat, +b: Nat,
  +eok: {Bool.not(U32.is_zero(c)) && Lg.St.is_cell(st_d, c) == ok : Bool},
  hok: Lg.Ok(Cr.Cir.exec.release(Some{c}, R.Regs.with(st_d, regs_dx)), lim, 0n,
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
      R.Kept(st_wa, st2, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st_wa)) && Nat.is_le(R.Stat(st2), R.Stat(st_wa)) &&
      I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(st2)) == True{} : Bool}, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.release(Some{c}, R.Regs.with(st_d, regs_cal)), lim, b,
    st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
      {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
       Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(st2)) && R.Shrunk(L2, L) &&
       U32.is_eq(Lg.St.next(st2), Lg.St.next(st_wa)) && Nat.is_le(R.Stat(st2), R.Stat(st_wa)) &&
       I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(st2)) == True{} : Bool} &
      ({Lg.St.fixed(st2) == Lg.St.fixed(st_wa) : Lg.St.Fixed} &
       ({Lg.St.out(st2) == Lg.St.out(st_wa) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st_wa) : U32})), Lg.No):
  match ok st_d:
    case True{} Cr.Cir.State{_, +cells_d, +free_d, +next_d, +first_d, +image_d, +pages_d, +limit_d, +input_d, +out_d, +outn_d}:
      +sd = {Cr.Cir.State{regs_dx, cells_d, free_d, next_d, first_d, image_d, pages_d, limit_d, input_d, out_d, outn_d} : Cr.Cir.State}
      +sc = {Cr.Cir.State{regs_cal, cells_d, free_d, next_d, first_d, image_d, pages_d, limit_d, input_d, out_d, outn_d} : Cr.Cir.State}
      hok_r = {(%eok :
        Lg.Ok(Cr.Cir.exec.release.if(_, c, sd), lim, 0n,
          st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
            R.Kept(st_wa, st2, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), Lg.St.next(st_wa)) && Nat.is_le(R.Stat(st2), R.Stat(st_wa)) &&
            I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(st2)) == True{} : Bool}, Lg.No); hok) :
        &L2:List<&2, U32> -> {Hp.H(x, Lg.St.release(sd, c), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
          R.Kept(st_wa, Lg.St.release(sd, c), L2, R.Release_arg.scr()) && R.Shrunk(L2, L) &&
          U32.is_eq(Lg.St.next(Lg.St.release(sd, c)), Lg.St.next(st_wa)) && Nat.is_le(R.Stat(Lg.St.release(sd, c)), R.Stat(st_wa)) &&
          I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(Lg.St.release(sd, c))) == True{} : Bool}}
      %Equal.sym(Bool, Bool.not(U32.is_zero(c)) && Cr.Cir.is_cell(c, image_d, first_d, next_d), True{}, eok) :
        Lg.Ok(Cr.Cir.exec.release.if(_, c, sc), lim, b,
          st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
            {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
             Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(st2)) && R.Shrunk(L2, L) &&
             U32.is_eq(Lg.St.next(st2), Lg.St.next(st_wa)) && Nat.is_le(R.Stat(st2), R.Stat(st_wa)) &&
             I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(st2)) == True{} : Bool} &
            ({Lg.St.fixed(st2) == Lg.St.fixed(st_wa) : Lg.St.Fixed} &
             ({Lg.St.out(st2) == Lg.St.out(st_wa) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st_wa) : U32})), Lg.No)
      up.release_arg_in_rel_ok(regs_dx, regs_cal, cregs, cells_d, free_d, next_d, first_d, image_d, pages_d, limit_d, input_d, out_d, outn_d,
        c, old_wa, old_dx, er_back, x, st_wa, L, rs, fs, as, chs, hok_r)
    case False{} Cr.Cir.State{_, +cells_d, +free_d, +next_d, +first_d, +image_d, +pages_d, +limit_d, +input_d, +out_d, +outn_d}:
      +sd = {Cr.Cir.State{regs_dx, cells_d, free_d, next_d, first_d, image_d, pages_d, limit_d, input_d, out_d, outn_d} : Cr.Cir.State}
      +sc = {Cr.Cir.State{regs_cal, cells_d, free_d, next_d, first_d, image_d, pages_d, limit_d, input_d, out_d, outn_d} : Cr.Cir.State}
      htrap = {(%eok :
        Lg.Ok(Cr.Cir.exec.release.if(_, c, sd), lim, 0n,
          st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
            R.Kept(st_wa, st2, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), Lg.St.next(st_wa)) && Nat.is_le(R.Stat(st2), R.Stat(st_wa)) &&
            I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(st2)) == True{} : Bool}, Lg.No); hok) : Empty}
      Empty.absurd(Lg.Ok(Cr.Cir.exec.release(Some{c}, sc), lim, b,
        st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
          {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
           Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(st2)) && R.Shrunk(L2, L) &&
           U32.is_eq(Lg.St.next(st2), Lg.St.next(st_wa)) && Nat.is_le(R.Stat(st2), R.Stat(st_wa)) &&
           I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(st2)) == True{} : Bool} &
          ({Lg.St.fixed(st2) == Lg.St.fixed(st_wa) : Lg.St.Fixed} &
           ({Lg.St.out(st2) == Lg.St.out(st_wa) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st_wa) : U32})), Lg.No), htrap)

def up.release_arg_in_out(r: Cr.Cir.Out, +regs_dx: List<&2, U32>, +regs_cal: List<&2, U32>, +cregs: List<&2, U32>,
  +c: U32, +old_wa: U32, +old_dx: U32, +r_arg: Nat,
  +hr_arg: {List.get(&2, U32, regs_cal, r_arg) == Some{c} : Maybe<&2, U32>},
  +hr_wa: {List.get(&2, U32, regs_dx, Mc.R.wa()) == Some{c} : Maybe<&2, U32>},
  +er_back: {List.set(&2, U32, List.set(&2, U32, regs_dx, Mc.R.dx(), old_dx), Mc.R.wa(), old_wa) == cregs : List<&2, U32>},
  +x: Hp.Cx, +st_wa: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +as: List<&2, A.Ag>, +chs: List<&2, Hp.Ch>, +lim: Nat, +b: Nat,
  hok: Lg.Ok(Cr.Cir.exec.then(Cr.Cir.exec.call.done(r, [], [], regs_dx, [], False{}),
    t => Cr.Cir.exec.release(Cr.Cir.eval.in(False{}, Mc.M.g(Mc.R.wa()), t), t)), lim, 0n,
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
      R.Kept(st_wa, st2, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st_wa)) && Nat.is_le(R.Stat(st2), R.Stat(st_wa)) &&
      I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(st2)) == True{} : Bool}, Lg.No)) ->
  Lg.Ok(Cr.Cir.exec.then(Cr.Cir.exec.call.done(r, [], [], regs_cal, [], False{}),
    t => Cr.Cir.exec.release(Cr.Cir.eval.in(True{}, Mc.M.g(r_arg), t), t)), lim, b,
    st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
      {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
       Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(st2)) && R.Shrunk(L2, L) &&
       U32.is_eq(Lg.St.next(st2), Lg.St.next(st_wa)) && Nat.is_le(R.Stat(st2), R.Stat(st_wa)) &&
       I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(st2)) == True{} : Bool} &
      ({Lg.St.fixed(st2) == Lg.St.fixed(st_wa) : Lg.St.Fixed} &
       ({Lg.St.out(st2) == Lg.St.out(st_wa) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st_wa) : U32})), Lg.No):
  match r:
    case Cr.Cir.Out.next{Cr.Cir.State{+r_d, +cells_d, +free_d, +next_d, +first_d, +image_d, +pages_d, +limit_d, +input_d, +out_d, +outn_d}}:
      +st_d = {Cr.Cir.State{r_d, cells_d, free_d, next_d, first_d, image_d, pages_d, limit_d, input_d, out_d, outn_d} : Cr.Cir.State}
      +sd_dx = R.Regs.with(st_d, regs_dx)
      +sd_cal = R.Regs.with(st_d, regs_cal)
      hok1 = {(%hr_wa :
        Lg.Ok(Cr.Cir.exec.release(_, sd_dx), lim, 0n,
          st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
            R.Kept(st_wa, st2, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), Lg.St.next(st_wa)) && Nat.is_le(R.Stat(st2), R.Stat(st_wa)) &&
            I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(st2)) == True{} : Bool}, Lg.No); hok) :
        Lg.Ok(Cr.Cir.exec.release(Some{c}, sd_dx), lim, 0n,
          st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
            R.Kept(st_wa, st2, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) &&
            U32.is_eq(Lg.St.next(st2), Lg.St.next(st_wa)) && Nat.is_le(R.Stat(st2), R.Stat(st_wa)) &&
            I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(st2)) == True{} : Bool}, Lg.No)}
      %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, regs_cal, r_arg), Some{c}, hr_arg) :
        Lg.Ok(Cr.Cir.exec.release(_, sd_cal), lim, b,
          st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
            {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
             Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(st2)) && R.Shrunk(L2, L) &&
             U32.is_eq(Lg.St.next(st2), Lg.St.next(st_wa)) && Nat.is_le(R.Stat(st2), R.Stat(st_wa)) &&
             I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(st2)) == True{} : Bool} &
            ({Lg.St.fixed(st2) == Lg.St.fixed(st_wa) : Lg.St.Fixed} &
             ({Lg.St.out(st2) == Lg.St.out(st_wa) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st_wa) : U32})), Lg.No)
      up.release_arg_in_rel(Bool.not(U32.is_zero(c)) && Lg.St.is_cell(st_d, c), st_d,
        regs_dx, regs_cal, cregs, c, old_wa, old_dx, er_back, x, st_wa, L, rs, fs, as, chs, lim, b, {==}, hok1)
    case Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.trap{}, lim, b,
        st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
          {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
           Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(st2)) && R.Shrunk(L2, L) &&
           U32.is_eq(Lg.St.next(st2), Lg.St.next(st_wa)) && Nat.is_le(R.Stat(st2), R.Stat(st_wa)) &&
           I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(st2)) == True{} : Bool} &
          ({Lg.St.fixed(st2) == Lg.St.fixed(st_wa) : Lg.St.Fixed} &
           ({Lg.St.out(st2) == Lg.St.out(st_wa) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st_wa) : U32})), Lg.No), hok)
    case Cr.Cir.Out.halt{_, _}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.trap{}, lim, b,
        st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
          {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
           Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(st2)) && R.Shrunk(L2, L) &&
           U32.is_eq(Lg.St.next(st2), Lg.St.next(st_wa)) && Nat.is_le(R.Stat(st2), R.Stat(st_wa)) &&
           I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(st2)) == True{} : Bool} &
          ({Lg.St.fixed(st2) == Lg.St.fixed(st_wa) : Lg.St.Fixed} &
           ({Lg.St.out(st2) == Lg.St.out(st_wa) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st_wa) : U32})), Lg.No), hok)
    case Cr.Cir.Out.br{_, _}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.trap{}, lim, b,
        st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
          {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
           Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(st2)) && R.Shrunk(L2, L) &&
           U32.is_eq(Lg.St.next(st2), Lg.St.next(st_wa)) && Nat.is_le(R.Stat(st2), R.Stat(st_wa)) &&
           I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(st2)) == True{} : Bool} &
          ({Lg.St.fixed(st2) == Lg.St.fixed(st_wa) : Lg.St.Fixed} &
           ({Lg.St.out(st2) == Lg.St.out(st_wa) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st_wa) : U32})), Lg.No), hok)
    case Cr.Cir.Out.trap{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.trap{}, lim, b,
        st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
          {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
           Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(st2)) && R.Shrunk(L2, L) &&
           U32.is_eq(Lg.St.next(st2), Lg.St.next(st_wa)) && Nat.is_le(R.Stat(st2), R.Stat(st_wa)) &&
           I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(st2)) == True{} : Bool} &
          ({Lg.St.fixed(st2) == Lg.St.fixed(st_wa) : Lg.St.Fixed} &
           ({Lg.St.out(st2) == Lg.St.out(st_wa) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st_wa) : U32})), Lg.No), hok)
    case Cr.Cir.Out.not_done{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.not_done{}, lim, b,
        st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
          {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st_wa), c), as}, chs}) &&
           Hp.Agree(L2, Lg.St.cells(st_wa), Lg.St.cells(st2)) && R.Shrunk(L2, L) &&
           U32.is_eq(Lg.St.next(st2), Lg.St.next(st_wa)) && Nat.is_le(R.Stat(st2), R.Stat(st_wa)) &&
           I.ImgOK.agree(x, Lg.St.cells(st_wa), Lg.St.cells(st2)) == True{} : Bool} &
          ({Lg.St.fixed(st2) == Lg.St.fixed(st_wa) : Lg.St.Fixed} &
           ({Lg.St.out(st2) == Lg.St.out(st_wa) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(st_wa) : U32})), Lg.No), hok)

def up.release_arg_in.step(+fd: Nat,
  +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +regs_cal: List<&2, U32>, +cregs: List<&2, U32>,
  +cells: Cr.Cir.Cells, +free: U32, +next: U32, +first: U32, +image: U32, +pages: U32,
  +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +as: List<&2, A.Ag>, +chs: List<&2, Hp.Ch>,
  +r_arg: Nat, +r_val: Nat, +c: U32, +b: Nat, +old_wa: U32, +old_dx: U32,
  +hdx_lt: {Nat.is_lt(Mc.R.dx(), List.length(&2, U32, List.set(&2, U32, cregs, Mc.R.wa(), c))) == True{} : Bool},
  +hc_cell: {Cr.Cir.is_cell(c, image, first, next) == True{} : Bool},
  +hr_arg: {List.get(&2, U32, regs_cal, r_arg) == Some{c} : Maybe<&2, U32>},
  +hr_val: {List.get(&2, U32, regs_cal, r_val) == Some{Hp.Fd(2n, cells, c)} : Maybe<&2, U32>},
  +hr_wa: {List.get(&2, U32, List.set(&2, U32, cregs, Mc.R.wa(), c), Mc.R.wa()) == Some{c} : Maybe<&2, U32>},
  +hr_wa2: {List.get(&2, U32, List.set(&2, U32, List.set(&2, U32, cregs, Mc.R.wa(), c), Mc.R.dx(), Hp.Fd(2n, cells, c)), Mc.R.wa()) == Some{c} : Maybe<&2, U32>},
  +hr_dx: {List.get(&2, U32, List.set(&2, U32, List.set(&2, U32, cregs, Mc.R.wa(), c), Mc.R.dx(), Hp.Fd(2n, cells, c)), Mc.R.dx()) == Some{Hp.Fd(2n, cells, c)} : Maybe<&2, U32>},
  +er_back: {List.set(&2, U32, List.set(&2, U32, List.set(&2, U32, List.set(&2, U32, cregs, Mc.R.wa(), c), Mc.R.dx(), Hp.Fd(2n, cells, c)), Mc.R.dx(), old_dx), Mc.R.wa(), old_wa) == cregs : List<&2, U32>},
  hokd: Lg.Ok(Cr.Cir.exec.go(fd, R.Funcs(extra), False{}, Mc.M.release.arg(Mc.R.wa()),
    Cr.Cir.State{List.set(&2, U32, cregs, Mc.R.wa(), c), cells, free, next, first, image, pages, limit, input, out, outn}),
    Lg.Lim(Cr.Cir.State{List.set(&2, U32, cregs, Mc.R.wa(), c), cells, free, next, first, image, pages, limit, input, out, outn}), 0n,
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, cells, c), as}, chs}) &&
      R.Kept(Cr.Cir.State{List.set(&2, U32, cregs, Mc.R.wa(), c), cells, free, next, first, image, pages, limit, input, out, outn}, st2, L2, R.Release_arg.scr()) &&
      R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) &&
      Nat.is_le(R.Stat(st2), R.Stat(Cr.Cir.State{List.set(&2, U32, cregs, Mc.R.wa(), c), cells, free, next, first, image, pages, limit, input, out, outn})) &&
      I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.dec(r_val), Mc.M.release(r_arg)},
    Cr.Cir.State{regs_cal, cells, free, next, first, image, pages, limit, input, out, outn}, b,
    st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
      {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, cells, c), as}, chs}) &&
       Hp.Agree(L2, cells, Lg.St.cells(st2)) && R.Shrunk(L2, L) &&
       U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(Cr.Cir.State{regs_cal, cells, free, next, first, image, pages, limit, input, out, outn})) &&
       I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool} &
      ({Lg.St.fixed(st2) == Lg.St.fixed(Cr.Cir.State{regs_cal, cells, free, next, first, image, pages, limit, input, out, outn}) : Lg.St.Fixed} &
       ({Lg.St.out(st2) == out : List<&2, Word(8n)>} & {Lg.St.outn(st2) == outn : U32})), Lg.No):
  match fd hokd:
    case 0n hok0:
      +s = {Cr.Cir.State{regs_cal, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +regs_wa = List.set(&2, U32, cregs, Mc.R.wa(), c)
      +st_wa = {Cr.Cir.State{regs_wa, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      hnd = {(%hdx_lt :
        Lg.Ok(Cr.Cir.exec.then(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs_wa, Mc.R.dx(), Hp.Fd(2n, cells, c)), st_wa),
          t => Cr.Cir.exec.go(0n, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.dx()), Cr.Cir.Stmt.seq{Mc.M.release(Mc.R.wa()), Cr.Cir.Stmt.nop{}}}, t)),
          Lg.Lim(st_wa), 0n,
          st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, cells, c), as}, chs}) &&
            R.Kept(st_wa, st2, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) &&
            Nat.is_le(R.Stat(st2), R.Stat(st_wa)) && I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No);
        %hc_cell :
        Lg.Ok(Cr.Cir.exec.then(Cr.Cir.exec.set(Mc.R.dx(), Cr.Cir.eval.field.if(_, 2n, cells, c), st_wa),
          t => Cr.Cir.exec.go(0n, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.dx()), Cr.Cir.Stmt.seq{Mc.M.release(Mc.R.wa()), Cr.Cir.Stmt.nop{}}}, t)),
          Lg.Lim(st_wa), 0n,
          st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, cells, c), as}, chs}) &&
            R.Kept(st_wa, st2, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) &&
            Nat.is_le(R.Stat(st2), R.Stat(st_wa)) && I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No);
        %hr_wa :
        Lg.Ok(Cr.Cir.exec.then(Cr.Cir.exec.set(Mc.R.dx(), Cr.Cir.eval.field(2n, _, st_wa), st_wa),
          t => Cr.Cir.exec.go(0n, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.dx()), Cr.Cir.Stmt.seq{Mc.M.release(Mc.R.wa()), Cr.Cir.Stmt.nop{}}}, t)),
          Lg.Lim(st_wa), 0n,
          st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, cells, c), as}, chs}) &&
            R.Kept(st_wa, st2, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) &&
            Nat.is_le(R.Stat(st2), R.Stat(st_wa)) && I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No);
        hok0) : Empty}
      Empty.absurd(Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.dec(r_val), Mc.M.release(r_arg)}, s, b,
        st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
          {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, cells, c), as}, chs}) &&
           Hp.Agree(L2, cells, Lg.St.cells(st2)) && R.Shrunk(L2, L) &&
           U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(s)) &&
           I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool} &
          ({Lg.St.fixed(st2) == Lg.St.fixed(s) : Lg.St.Fixed} &
           ({Lg.St.out(st2) == out : List<&2, Word(8n)>} & {Lg.St.outn(st2) == outn : U32})), Lg.No), hnd)
    case 1n+fb hok1:
      +s = {Cr.Cir.State{regs_cal, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +regs_wa = List.set(&2, U32, cregs, Mc.R.wa(), c)
      +st_wa = {Cr.Cir.State{regs_wa, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +regs_dx = List.set(&2, U32, regs_wa, Mc.R.dx(), Hp.Fd(2n, cells, c))
      +st_dx = {Cr.Cir.State{regs_dx, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +dec_st = {Cr.Cir.State{[Hp.Fd(2n, cells, c), 0], cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +r = Cr.Cir.exec.go(fb, R.Funcs(extra), True{}, up.func_body(Mc.Fn.dec()), dec_st)
      hok_w = {(%hr_dx :
        Lg.Ok(Cr.Cir.exec.then(Cr.Cir.exec.call.of(Some{Mc.Fn.dec()}, Cr.Cir.eval.many.cons(_, Some{Nil{}}), [], False{}, st_dx,
          bd => cst0 => Cr.Cir.exec.go(fb, R.Funcs(extra), True{}, bd, cst0)),
          t => Cr.Cir.exec.then(Cr.Cir.exec.release(Cr.Cir.eval.in(False{}, Mc.M.g(Mc.R.wa()), t), t), u => Cr.Cir.Out.next{u})),
          Lg.Lim(st_wa), 0n,
          st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, cells, c), as}, chs}) &&
            R.Kept(st_wa, st2, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) &&
            Nat.is_le(R.Stat(st2), R.Stat(st_wa)) && I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No);
        %hdx_lt :
        Lg.Ok(Cr.Cir.exec.then(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs_wa, Mc.R.dx(), Hp.Fd(2n, cells, c)), st_wa),
          t => Cr.Cir.exec.go(1n+fb, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.dx()), Cr.Cir.Stmt.seq{Mc.M.release(Mc.R.wa()), Cr.Cir.Stmt.nop{}}}, t)),
          Lg.Lim(st_wa), 0n,
          st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, cells, c), as}, chs}) &&
            R.Kept(st_wa, st2, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) &&
            Nat.is_le(R.Stat(st2), R.Stat(st_wa)) && I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No);
        %hc_cell :
        Lg.Ok(Cr.Cir.exec.then(Cr.Cir.exec.set(Mc.R.dx(), Cr.Cir.eval.field.if(_, 2n, cells, c), st_wa),
          t => Cr.Cir.exec.go(1n+fb, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.dx()), Cr.Cir.Stmt.seq{Mc.M.release(Mc.R.wa()), Cr.Cir.Stmt.nop{}}}, t)),
          Lg.Lim(st_wa), 0n,
          st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, cells, c), as}, chs}) &&
            R.Kept(st_wa, st2, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) &&
            Nat.is_le(R.Stat(st2), R.Stat(st_wa)) && I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No);
        %hr_wa :
        Lg.Ok(Cr.Cir.exec.then(Cr.Cir.exec.set(Mc.R.dx(), Cr.Cir.eval.field(2n, _, st_wa), st_wa),
          t => Cr.Cir.exec.go(1n+fb, R.Funcs(extra), False{}, Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.dx()), Cr.Cir.Stmt.seq{Mc.M.release(Mc.R.wa()), Cr.Cir.Stmt.nop{}}}, t)),
          Lg.Lim(st_wa), 0n,
          st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, cells, c), as}, chs}) &&
            R.Kept(st_wa, st2, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) &&
            Nat.is_le(R.Stat(st2), R.Stat(st_wa)) && I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No);
        hok1) :
        Lg.Ok(Cr.Cir.exec.then(Cr.Cir.exec.call.done(r, [], [], regs_dx, [], False{}),
          t => Cr.Cir.exec.then(Cr.Cir.exec.release(Cr.Cir.eval.in(False{}, Mc.M.g(Mc.R.wa()), t), t), u => Cr.Cir.Out.next{u})),
          Lg.Lim(s), 0n,
          st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, cells, c), as}, chs}) &&
            R.Kept(st_wa, st2, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) &&
            Nat.is_le(R.Stat(st2), R.Stat(st_wa)) && I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)}
      hok_w2 = {(%up.exec_then_release_nop(Cr.Cir.exec.call.done(r, [], [], regs_dx, [], False{}), Mc.M.g(Mc.R.wa())) :
        Lg.Ok(_, Lg.Lim(s), 0n,
          st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, cells, c), as}, chs}) &&
            R.Kept(st_wa, st2, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) &&
            Nat.is_le(R.Stat(st2), R.Stat(st_wa)) && I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No); hok_w) :
        Lg.Ok(Cr.Cir.exec.then(Cr.Cir.exec.call.done(r, [], [], regs_dx, [], False{}),
          t => Cr.Cir.exec.release(Cr.Cir.eval.in(False{}, Mc.M.g(Mc.R.wa()), t), t)), Lg.Lim(s), 0n,
          st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, cells, c), as}, chs}) &&
            R.Kept(st_wa, st2, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) &&
            Nat.is_le(R.Stat(st2), R.Stat(st_wa)) && I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)}
      res = up.release_arg_in_out(r, regs_dx, regs_cal, cregs, c, old_wa, old_dx, r_arg, hr_arg, hr_wa2, er_back,
        x, st_wa, L, rs, fs, as, chs, Lg.Lim(s), b, hok_w2)
      (1n+fb, {(%Equal.sym(Maybe<&2, U32>, List.get(&2, U32, regs_cal, r_val), Some{Hp.Fd(2n, cells, c)}, hr_val) :
        Lg.Ok(Cr.Cir.exec.then(Cr.Cir.exec.call.of(Some{Mc.Fn.dec()}, Cr.Cir.eval.many.cons(_, Some{Nil{}}), [], False{}, s,
          bd => cst0 => Cr.Cir.exec.go(fb, R.Funcs(extra), True{}, bd, cst0)),
          t => Cr.Cir.exec.release(Cr.Cir.eval.in(True{}, Mc.M.g(r_arg), t), t)), Lg.Lim(s), b,
          st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
            {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, cells, c), as}, chs}) &&
             Hp.Agree(L2, cells, Lg.St.cells(st2)) && R.Shrunk(L2, L) &&
             U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(s)) &&
             I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool} &
            ({Lg.St.fixed(st2) == Lg.St.fixed(s) : Lg.St.Fixed} &
             ({Lg.St.out(st2) == out : List<&2, Word(8n)>} & {Lg.St.outn(st2) == outn : U32})), Lg.No); res) :
        Lg.Ok(Cr.Cir.exec.go(1n+fb, R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.dec(r_val), Mc.M.release(r_arg)}, s), Lg.Lim(s), b,
          st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
            {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, cells, c), as}, chs}) &&
             Hp.Agree(L2, cells, Lg.St.cells(st2)) && R.Shrunk(L2, L) &&
             U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(s)) &&
             I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool} &
            ({Lg.St.fixed(st2) == Lg.St.fixed(s) : Lg.St.Fixed} &
             ({Lg.St.out(st2) == out : List<&2, Word(8n)>} & {Lg.St.outn(st2) == outn : U32})), Lg.No)})

def up.release_arg_in.go(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +regs_cal: List<&2, U32>, +cregs: List<&2, U32>,
  +cells: Cr.Cir.Cells, +free: U32, +next: U32, +first: U32, +image: U32, +pages: U32,
  +limit: U32, +input: List<&2, Word(8n)>, +out: List<&2, Word(8n)>, +outn: U32,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +as: List<&2, A.Ag>, +chs: List<&2, Hp.Ch>,
  +r_arg: Nat, +r_val: Nat, +c: U32, +b: Nat, +old_wa: U32, +old_dx: U32,
  +hdx_lt: {Nat.is_lt(Mc.R.dx(), List.length(&2, U32, List.set(&2, U32, cregs, Mc.R.wa(), c))) == True{} : Bool},
  +hc_cell: {Cr.Cir.is_cell(c, image, first, next) == True{} : Bool},
  +hr_arg: {List.get(&2, U32, regs_cal, r_arg) == Some{c} : Maybe<&2, U32>},
  +hr_val: {List.get(&2, U32, regs_cal, r_val) == Some{Hp.Fd(2n, cells, c)} : Maybe<&2, U32>},
  +hr_wa: {List.get(&2, U32, List.set(&2, U32, cregs, Mc.R.wa(), c), Mc.R.wa()) == Some{c} : Maybe<&2, U32>},
  +hr_wa2: {List.get(&2, U32, List.set(&2, U32, List.set(&2, U32, cregs, Mc.R.wa(), c), Mc.R.dx(), Hp.Fd(2n, cells, c)), Mc.R.wa()) == Some{c} : Maybe<&2, U32>},
  +hr_dx: {List.get(&2, U32, List.set(&2, U32, List.set(&2, U32, cregs, Mc.R.wa(), c), Mc.R.dx(), Hp.Fd(2n, cells, c)), Mc.R.dx()) == Some{Hp.Fd(2n, cells, c)} : Maybe<&2, U32>},
  +er_back: {List.set(&2, U32, List.set(&2, U32, List.set(&2, U32, List.set(&2, U32, cregs, Mc.R.wa(), c), Mc.R.dx(), Hp.Fd(2n, cells, c)), Mc.R.dx(), old_dx), Mc.R.wa(), old_wa) == cregs : List<&2, U32>},
  td: Lg.Tot.go(R.Funcs(extra), False{}, Mc.M.release.arg(Mc.R.wa()),
    Cr.Cir.State{List.set(&2, U32, cregs, Mc.R.wa(), c), cells, free, next, first, image, pages, limit, input, out, outn}, 0n,
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, cells, c), as}, chs}) &&
      R.Kept(Cr.Cir.State{List.set(&2, U32, cregs, Mc.R.wa(), c), cells, free, next, first, image, pages, limit, input, out, outn}, st2, L2, R.Release_arg.scr()) &&
      R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st2), next) &&
      Nat.is_le(R.Stat(st2), R.Stat(Cr.Cir.State{List.set(&2, U32, cregs, Mc.R.wa(), c), cells, free, next, first, image, pages, limit, input, out, outn})) &&
      I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool}, Lg.No)) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.dec(r_val), Mc.M.release(r_arg)},
    Cr.Cir.State{regs_cal, cells, free, next, first, image, pages, limit, input, out, outn}, b,
    st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == regs_cal : List<&2, U32>} &
      {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, cells, c), as}, chs}) &&
       Hp.Agree(L2, cells, Lg.St.cells(st2)) && R.Shrunk(L2, L) &&
       U32.is_eq(Lg.St.next(st2), next) && Nat.is_le(R.Stat(st2), R.Stat(Cr.Cir.State{regs_cal, cells, free, next, first, image, pages, limit, input, out, outn})) &&
       I.ImgOK.agree(x, cells, Lg.St.cells(st2)) == True{} : Bool} &
      ({Lg.St.fixed(st2) == Lg.St.fixed(Cr.Cir.State{regs_cal, cells, free, next, first, image, pages, limit, input, out, outn}) : Lg.St.Fixed} &
       ({Lg.St.out(st2) == out : List<&2, Word(8n)>} & {Lg.St.outn(st2) == outn : U32})), Lg.No):
  match td:
    case Tuple{+fd, hokd}:
      up.release_arg_in.step(fd, extra, x, regs_cal, cregs, cells, free, next, first, image, pages, limit, input, out, outn,
        L, rs, fs, as, chs, r_arg, r_val, c, b, old_wa, old_dx, hdx_lt, hc_cell, hr_arg, hr_val, hr_wa, hr_wa2, hr_dx, er_back, hokd)

def up.RelSpec() -> Type:
  @+extra: List<&2, Cr.Cir.Func> -> @+x: Hp.Cx -> @+st: Cr.Cir.State -> @+L: List<&2, U32> ->
  @+rs: List<&2, Hp.Rt> -> @+fs: List<&2, A.AF> -> @+chs: List<&2, Hp.Ch> -> @+r: Nat ->
  @+c: U32 -> @+ag: A.Ag -> @+as: List<&2, A.Ag> ->
  @+hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{c, Con{ag, as}}, chs}) == True{} : Bool} ->
  @+hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>} ->
  @+hns: {Nat.is_eq(r, Mc.R.dx()) == False{} : Bool} ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.release.arg(r), st, 0n,
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st), c), as}, chs}) &&
      R.Kept(st, st2, L2, R.Release_arg.scr()) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
    Lg.No)

def up.release_arg_in(rel_fn: up.RelSpec(), +extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, cst: Cr.Cir.State, +cregs: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r_arg: Nat, +r_val: Nat, +c: U32, +ag: A.Ag, +as: List<&2, A.Ag>, +b: Nat,
  +hs: {Hp.H(x, R.Regs.with(cst, cregs), L, rs, fs, Con{Hp.Ch{c, Con{ag, as}}, chs}) == True{} : Bool},
  +hr_arg: {Lg.Reg(cst, r_arg) == Some{c} : Maybe<&2, U32>},
  +hr_val: {Lg.Reg(cst, r_val) == Some{Hp.Fd(2n, Lg.St.cells(cst), c)} : Maybe<&2, U32>}) ->
  Lg.Tot.go(R.Funcs(extra), True{}, Cr.Cir.Stmt.seq{Mc.M.dec(r_val), Mc.M.release(r_arg)}, cst, b,
    st2 => &L2:List<&2, U32> -> {Lg.St.regs(st2) == Lg.St.regs(cst) : List<&2, U32>} &
      {Hp.H(x, R.Regs.with(st2, cregs), L2, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(cst), c), as}, chs}) &&
       Hp.Agree(L2, Lg.St.cells(cst), Lg.St.cells(st2)) && R.Shrunk(L2, L) &&
       U32.is_eq(Lg.St.next(st2), Lg.St.next(cst)) && Nat.is_le(R.Stat(st2), R.Stat(cst)) &&
       I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} &
      ({Lg.St.fixed(st2) == Lg.St.fixed(cst) : Lg.St.Fixed} &
       ({Lg.St.out(st2) == Lg.St.out(cst) : List<&2, Word(8n)>} & {Lg.St.outn(st2) == Lg.St.outn(cst) : U32})), Lg.No):
  match cst:
    case Cr.Cir.State{+regs_cal, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +sw = {Cr.Cir.State{cregs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +hfix = up.h_fix(x, sw, L, rs, fs, Con{Hp.Ch{c, Con{ag, as}}, chs}, hs)
      +hchs = up.h_chs(x, sw, L, rs, fs, Con{Hp.Ch{c, Con{ag, as}}, chs}, hs)
      +hc_all = K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{c, Con{ag, as}}, chs}, x, sw), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{c, Con{ag, as}}, chs}, cells)), hchs)
      +hc_go = K.bool.and_l(Hp.Chs.go(Con{ag, as}, x, sw, c), Hp.Chs.all(chs, x, sw), hc_all)
      +hc_p1 = K.bool.and_l(Hp.V.own(x, sw, c) && Cr.Cir.is_cell(c, image, first, next) && Bool.not(Hp.Fl(cells, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(cells, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(cells, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(cells, c, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, sw, Hp.Fd(2n, cells, c), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(as, x, sw, Hp.Fd(1n, cells, c)), hc_go)
      +hc_p2 = K.bool.and_l(Hp.V.own(x, sw, c) && Cr.Cir.is_cell(c, image, first, next) && Bool.not(Hp.Fl(cells, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(cells, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(cells, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(cells, c, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, sw, Hp.Fd(2n, cells, c), 0n, Hp.V.ag.t(ag)), hc_p1)
      +hc_p3 = K.bool.and_l(Hp.V.own(x, sw, c) && Cr.Cir.is_cell(c, image, first, next) && Bool.not(Hp.Fl(cells, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(cells, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(cells, c), Mc.Img.quan(Hp.V.ag.q(ag))),
        Hp.V.beq(Hp.Fl(cells, c, Mc.F.known()), Hp.V.ag.k(ag)), hc_p2)
      +hc_p4 = K.bool.and_l(Hp.V.own(x, sw, c) && Cr.Cir.is_cell(c, image, first, next) && Bool.not(Hp.Fl(cells, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(cells, c), Mc.K.arg()), U32.is_eq(Hp.Qn(cells, c), Mc.Img.quan(Hp.V.ag.q(ag))), hc_p3)
      +hc_p5 = K.bool.and_l(Hp.V.own(x, sw, c) && Cr.Cir.is_cell(c, image, first, next) && Bool.not(Hp.Fl(cells, c, Mc.F.static())),
        U32.is_eq(Hp.Tg(cells, c), Mc.K.arg()), hc_p4)
      +hc_p6 = K.bool.and_l(Hp.V.own(x, sw, c) && Cr.Cir.is_cell(c, image, first, next), Bool.not(Hp.Fl(cells, c, Mc.F.static())), hc_p5)
      +hc_cell = K.bool.and_r(Hp.V.own(x, sw, c), Cr.Cir.is_cell(c, image, first, next), hc_p6)
      +hnr = up.fix_nregs(x, sw, hfix)
      +hwa_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.wa(), List.length(&2, U32, cregs)), Nat.is_lt(Mc.R.wa(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wa(), z), List.length(&2, U32, cregs), Mc.Mach.regs(), hnr), {==})
      +hdx_lt0 = Equal.trans(Bool, Nat.is_lt(Mc.R.dx(), List.length(&2, U32, cregs)), Nat.is_lt(Mc.R.dx(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dx(), z), List.length(&2, U32, cregs), Mc.Mach.regs(), hnr), {==})
      +hwa_some = Lg.reg.some(sw, Mc.R.wa(), hwa_lt)
      +hdx_some = Lg.reg.some(sw, Mc.R.dx(), hdx_lt0)
      +old_wa = Lg.St.reg(sw, Mc.R.wa())
      +old_dx = Lg.St.reg(sw, Mc.R.dx())
      +regs_wa = List.set(&2, U32, cregs, Mc.R.wa(), c)
      +st_wa = Lg.St.set(sw, Mc.R.wa(), c)
      +hs_wa = Hp.h.set(x, sw, L, rs, fs, Con{Hp.Ch{c, Con{ag, as}}, chs}, Mc.R.wa(), c, hs, {==})
      +hr_wa = up.reg_set_same(sw, Mc.R.wa(), c, hwa_lt)
      +hdx_lt = Equal.trans(Bool, Nat.is_lt(Mc.R.dx(), List.length(&2, U32, regs_wa)), Nat.is_lt(Mc.R.dx(), List.length(&2, U32, cregs)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.dx(), z), List.length(&2, U32, regs_wa), List.length(&2, U32, cregs),
          up.list_len_set(U32, cregs, Mc.R.wa(), c)), hdx_lt0)
      +hr_wa2 = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, List.set(&2, U32, regs_wa, Mc.R.dx(), Hp.Fd(2n, cells, c)), Mc.R.wa()),
        List.get(&2, U32, regs_wa, Mc.R.wa()), Some{c},
        up.list_get_set_other(U32, regs_wa, Mc.R.dx(), Mc.R.wa(), Hp.Fd(2n, cells, c), {==}), hr_wa)
      +hr_dx = up.list_get_set_same(U32, regs_wa, Mc.R.dx(), Hp.Fd(2n, cells, c), hdx_lt)
      +hdx_wa = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, regs_wa, Mc.R.dx()), List.get(&2, U32, cregs, Mc.R.dx()), Some{old_dx},
        up.list_get_set_other(U32, cregs, Mc.R.wa(), Mc.R.dx(), c, {==}), hdx_some)
      +er_dx = Equal.trans(List<&2, U32>,
        List.set(&2, U32, List.set(&2, U32, regs_wa, Mc.R.dx(), Hp.Fd(2n, cells, c)), Mc.R.dx(), old_dx),
        List.set(&2, U32, regs_wa, Mc.R.dx(), old_dx), regs_wa,
        RN.nth.list_set_set(U32, regs_wa, Mc.R.dx(), Hp.Fd(2n, cells, c), old_dx),
        RN.nth.list_set_same(U32, regs_wa, Mc.R.dx(), old_dx, hdx_wa))
      +er_back = Equal.trans(List<&2, U32>,
        List.set(&2, U32, List.set(&2, U32, List.set(&2, U32, regs_wa, Mc.R.dx(), Hp.Fd(2n, cells, c)), Mc.R.dx(), old_dx), Mc.R.wa(), old_wa),
        List.set(&2, U32, regs_wa, Mc.R.wa(), old_wa), cregs,
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.set(&2, U32, z, Mc.R.wa(), old_wa),
          List.set(&2, U32, List.set(&2, U32, regs_wa, Mc.R.dx(), Hp.Fd(2n, cells, c)), Mc.R.dx(), old_dx), regs_wa, er_dx),
        Equal.trans(List<&2, U32>, List.set(&2, U32, regs_wa, Mc.R.wa(), old_wa), List.set(&2, U32, cregs, Mc.R.wa(), old_wa), cregs,
          RN.nth.list_set_set(U32, cregs, Mc.R.wa(), c, old_wa), RN.nth.list_set_same(U32, cregs, Mc.R.wa(), old_wa, hwa_some)))
      up.release_arg_in.go(extra, x, regs_cal, cregs, cells, free, next, first, image, pages, limit, input, out, outn,
        L, rs, fs, as, chs, r_arg, r_val, c, b, old_wa, old_dx, hdx_lt, hc_cell, hr_arg, hr_val, hr_wa, hr_wa2, hr_dx, er_back,
        rel_fn(extra, x, st_wa, L, rs, fs, chs, Mc.R.wa(), c, ag, as, hs_wa, hr_wa, {==}))

# =============================================================================
# Section 2B.2: Image, View, Name, Static Root, and Compact Node Helpers
# =============================================================================

# V.chk unpackers
# ---------------

def up.chk_st(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.V.st.ok(m, c) == True{} : Bool}:
  K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) && Hp.V.fv.ok(m, c),
    Hp.V.st.ok(m, c), h)

def up.chk_7(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) && Hp.V.fv.ok(m, c) == True{} : Bool}:
  K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) && Hp.V.fv.ok(m, c),
    Hp.V.st.ok(m, c), h)

def up.chk_fv(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.V.fv.ok(m, c) == True{} : Bool}:
  K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
    Hp.V.fv.ok(m, c), up.chk_7(x, m, c, d, t, h))

def up.chk_6(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) == True{} : Bool}:
  K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
    Hp.V.fv.ok(m, c), up.chk_7(x, m, c, d, t, h))

def up.chk_leaf(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) == True{} : Bool}:
  K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t), up.chk_6(x, m, c, d, t, h))

def up.chk_5(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool}:
  K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t), up.chk_6(x, m, c, d, t, h))

def up.chk_q(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool}:
  K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())),
    Hp.V.q.ok(Hp.Qn(m, c), t), up.chk_5(x, m, c, d, t, h))

def up.chk_4(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) == True{} : Bool}:
  K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())),
    Hp.V.q.ok(Hp.Qn(m, c), t), up.chk_5(x, m, c, d, t, h))

def up.chk_con_val(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}, +ht: {Hp.Tg(m, c) == Mc.T.con() : U32}) ->
  {Hp.Fl(m, c, Mc.F.value()) == True{} : Bool}:
  +h0 = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
    Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()), up.chk_4(x, m, c, d, t, h))
  %ht : {Bool.or(Bool.not(U32.is_eq(_, Mc.T.con())), Hp.Fl(m, c, Mc.F.value())) == True{} : Bool}
  h0

def up.chk_3(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) == True{} : Bool}:
  K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
    Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()), up.chk_4(x, m, c, d, t, h))

def up.chk_val(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}, +hv: {Hp.Fl(m, c, Mc.F.value()) == True{} : Bool}) ->
  {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool}:
  +h0 = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
    Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), up.chk_3(x, m, c, d, t, h))
  {(%hv : {Bool.or(Bool.not(_), El.Eval.vals(Hp.Cx.ds(x), t, False{})) == True{} : Bool}; h0) :
    {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool}}

def up.chk_data(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.Fl(m, c, Mc.F.data()) == El.Term.is_data(t) : Bool}:
  +h2 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
    Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), up.chk_3(x, m, c, d, t, h))
  up.beq_ok(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t),
    K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)), h2))

def up.chk_nbuild(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  +h2 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
    Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), up.chk_3(x, m, c, d, t, h))
  K.bool.not_t(Hp.Fl(m, c, Mc.F.build()),
    K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)), h2))

def up.v_mask_nbuild(+m: Cr.Cir.Cells, +c: U32, +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}) ->
  {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}:
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hnb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}
  {==}

# Image agreement & preservation (up.img_keep)
# --------------------------------------------

def up.imgok_agree_go_at(+n: Nat, +start: U32, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {I.ImgOK.agree.go(n, start, m, m2) == True{} : Bool},
  +hle: N.Le(U32.to_nat(start), U32.to_nat(c)),
  +hlt: N.Le(1n+U32.to_nat(c), Nat.add(U32.to_nat(start), n))) ->
  {Hp.V.same(m, m2, c) == True{} : Bool}:
  match n:
    case 0n:
      +h1 = N.le_trans(1n+U32.to_nat(c), Nat.add(U32.to_nat(start), 0n), U32.to_nat(c), hlt,
        N.le_rw_l(U32.to_nat(start), Nat.add(U32.to_nat(start), 0n), U32.to_nat(c),
          Equal.sym(Nat, Nat.add(U32.to_nat(start), 0n), U32.to_nat(start), N.add_zero(U32.to_nat(start))), hle))
      Empty.absurd({Hp.V.same(m, m2, c) == True{} : Bool}, N.not_succ_le(U32.to_nat(c), h1))
    case 1n+j:
      +hs = K.bool.and_l(Hp.V.same(m, m2, start), I.ImgOK.agree.go(j, U32.inc(start), m, m2), ha)
      +hr = K.bool.and_r(Hp.V.same(m, m2, start), I.ImgOK.agree.go(j, U32.inc(start), m, m2), ha)
      K.bool.case(U32.is_eq(start, c), {Hp.V.same(m, m2, c) == True{} : Bool},
        heq => (
          %up.u32_eq_ok(start, c, heq) : {Hp.V.same(m, m2, _) == True{} : Bool}
          hs),
        hne => (
          +hne_n = K.bool.case(Nat.is_eq(U32.to_nat(start), U32.to_nat(c)), {Nat.is_eq(U32.to_nat(start), U32.to_nat(c)) == False{} : Bool},
            ht => (
              +eu = up.u32_eq_of_nat_eq(start, c, K.nat.is_eq_ok(U32.to_nat(start), U32.to_nat(c), ht))
              K.bool.tf2({Nat.is_eq(U32.to_nat(start), U32.to_nat(c)) == False{} : Bool}, U32.is_eq(start, c),
                (%eu : {U32.is_eq(start, _) == True{} : Bool}; up.u32_eq_refl(start)), hne)),
            hf => hf)
          +hst_lt = up.nat_le_succ_of_lt(U32.to_nat(start), U32.to_nat(c),
            up.nat_lt_of_le_ne(U32.to_nat(start), U32.to_nat(c), up.fromT(Nat.is_le(U32.to_nat(start), U32.to_nat(c)), hle), hne_n))
          +einc = up.u32_inc_nat_lt(start, c, hst_lt)
          +hle2 = N.le_rw_l(1n+U32.to_nat(start), U32.to_nat(U32.inc(start)), U32.to_nat(c),
            Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), einc), hst_lt)
          +hlt2 = N.le_rw_r(1n+U32.to_nat(c), Nat.add(U32.to_nat(start), 1n+j), Nat.add(U32.to_nat(U32.inc(start)), j),
            Equal.trans(Nat, Nat.add(U32.to_nat(start), 1n+j), 1n+Nat.add(U32.to_nat(start), j), Nat.add(U32.to_nat(U32.inc(start)), j),
              N.add_succ_r(U32.to_nat(start), j),
              Equal.cong(Nat, Nat, z => Nat.add(z, j), 1n+U32.to_nat(start), U32.to_nat(U32.inc(start)),
                Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), einc))), hlt)
          up.imgok_agree_go_at(j, U32.inc(start), m, m2, c, hr, hle2, hlt2)))

def up.imgok_agree_in(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {I.ImgOK.agree(x, m, m2) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hin: {Hp.ImgOK.in(x, c) == True{} : Bool}) ->
  {Hp.V.same(m, m2, c) == True{} : Bool}:
  +h307_n = Z.le.of(307, Hp.Cx.im(x), h307)
  +hbody = up.or_elim(U32.is_lt(Hp.Cx.im(x), 307),
    I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) &&
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2),
    {I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) &&
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool}, ha,
    hlt => Empty.absurd(
      {I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) &&
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool},
      N.not_succ_le(U32.to_nat(Hp.Cx.im(x)), N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), 307n, U32.to_nat(Hp.Cx.im(x)),
        Z.lt.of(Hp.Cx.im(x), 307, hlt), h307_n))),
    hr => hr)
  +hg1 = K.bool.and_l(I.ImgOK.agree.go(282n, 1, m, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2),
    K.bool.and_l(I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2),
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2), hbody))
  +hg2 = K.bool.and_r(I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2),
    I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2), hbody)
  up.or_elim(U32.is_le(1, c) && U32.is_le(c, 282), U32.is_le(Mc.I.book(), c) && U32.is_le(c, Hp.Cx.im(x)),
    {Hp.V.same(m, m2, c) == True{} : Bool}, hin,
    hlow => (
      +h1 = Z.le.of(1, c, K.bool.and_l(U32.is_le(1, c), U32.is_le(c, 282), hlow))
      +h2 = Z.le.of(c, 282, K.bool.and_r(U32.is_le(1, c), U32.is_le(c, 282), hlow))
      up.imgok_agree_go_at(282n, 1, m, m2, c, hg1, h1, h2)),
    hhi => (
      +h1 = Z.le.of(Mc.I.book(), c, K.bool.and_l(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), hhi))
      +h2 = Z.le.of(c, Hp.Cx.im(x), K.bool.and_r(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), hhi))
      +esum = Equal.trans(Nat, Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)),
        1n+Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), 1n+U32.to_nat(Hp.Cx.im(x)),
        {==},
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), U32.to_nat(Hp.Cx.im(x)),
          Equal.trans(Nat, Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)),
            Nat.add(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), 307n), U32.to_nat(Hp.Cx.im(x)),
            Z.add.comm(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), Z.sub.add(U32.to_nat(Hp.Cx.im(x)), 307n, h307_n))))
      +hlt = N.le_rw_r(1n+U32.to_nat(c), 1n+U32.to_nat(Hp.Cx.im(x)), Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)),
        Equal.sym(Nat, Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), 1n+U32.to_nat(Hp.Cx.im(x)), esum), h2)
      up.imgok_agree_go_at(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2, c, hg2, h1, hlt)))

def up.imgok_agree_within(cs: List<&2, U32>, +x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha: {I.ImgOK.agree(x, m, m2) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hw: {Hp.ImgOK.within(cs, x) == True{} : Bool}) ->
  {Hp.Agree(cs, m, m2) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2),
        up.imgok_agree_in(x, m, m2, c, ha, h307, K.bool.and_l(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x), hw)),
        up.imgok_agree_within(rest, x, m, m2, ha, h307, K.bool.and_r(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x), hw)))

def up.img_keep_head_in(+x: Hp.Cx, n1: Nat, +m1: Cr.Cir.Cells, +c: U32,
  +hwi: {Hp.ImgOK.within(Hp.V.cells(n1, m1, c), x) == True{} : Bool},
  p: &f:Nat -> {n1 == 1n+f : Nat}) -> {Hp.ImgOK.in(x, c) == True{} : Bool}:
  up.sig_data_elim(Nat, f => {n1 == 1n+f : Nat}, {Hp.ImgOK.in(x, c) == True{} : Bool}, p,
    f => ef => (
      +hw2 = {(%ef : {Hp.ImgOK.within(Hp.V.cells(_, m1, c), x) == True{} : Bool}; hwi) :
        {Hp.ImgOK.within(Hp.V.cells(1n+f, m1, c), x) == True{} : Bool}}
      K.bool.and_l(Hp.ImgOK.in(x, c), Hp.ImgOK.within(Hp.V.app(U32.and(Hp.V.mask(m1, c), 1), Hp.V.cells(f, m1, Hp.Fd(2n, m1, c)),
        Hp.V.app(U32.and(Hp.V.mask(m1, c), 2), Hp.V.cells(f, m1, Hp.Fd(3n, m1, c)), [])), x), hw2)))

def up.nat_case_pos(+n: Nat, -G: Type, f0: @+e: {n == 0n : Nat} -> G,
  fs: @+p: Nat -> @+e: {n == 1n+p : Nat} -> G) -> G:
  match n:
    case 0n:
      f0({==})
    case 1n+p:
      fs(p, {==})

def up.img_keep(+x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32, +t: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(st1), c) == True{} : Bool},
  +hvis: {Hp.V.is(Hp.V.at(x, st1, c, 0n), t) == True{} : Bool},
  +hwi: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), x) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st1), Lg.St.next(st2)) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(st2), c) == True{} : Bool} &
  ({Hp.V.is(Hp.V.at(x, st2, c, 0n), t) == True{} : Bool} &
   {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), c), x) == True{} : Bool}):
  +m1 = Lg.St.cells(st1)
  +m2 = Lg.St.cells(st2)
  +n1 = U32.to_nat(Lg.St.next(st1))
  +n2 = U32.to_nat(Lg.St.next(st2))
  +etm1 = up.v_is_some(Hp.V.at(x, st1, c, 0n), t, hvis)
  hn1_pos = up.nat_case_pos(n1, &f:Nat -> {n1 == 1n+f : Nat},
    ez => Empty.absurd(&f:Nat -> {n1 == 1n+f : Nat},
      up.none_some(Bk.Term, t, {(%ez : {Hp.V.tm(_, x, m1, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}; etm1) : {None{} == Some{t} : Maybe<&2, Bk.Term>}})),
    f => ef => (f, ef))
  +hagr = up.imgok_agree_within(Hp.V.cells(n1, m1, c), x, m1, m2, hag, h307, hwi)
  +etm2_n1 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(n1, x, m2, c, 0n), Hp.V.tm(n1, x, m1, c, 0n), Some{t},
    Hp.view.frame(n1, x, m1, m2, c, 0n, hagr), etm1)
  +hn1_le_n2 = Z.le.of(Lg.St.next(st1), Lg.St.next(st2), hnx)
  +en2 = Equal.trans(Nat, Nat.add(n1, Nat.sub(n2, n1)), Nat.add(Nat.sub(n2, n1), n1), n2,
    Z.add.comm(n1, Nat.sub(n2, n1)), Z.sub.add(n2, n1, hn1_le_n2))
  +etm2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(n2, x, m2, c, 0n), Hp.V.tm(Nat.add(n1, Nat.sub(n2, n1)), x, m2, c, 0n), Some{t},
    Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m2, c, 0n), n2, Nat.add(n1, Nat.sub(n2, n1)), Equal.sym(Nat, Nat.add(n1, Nat.sub(n2, n1)), n2, en2)),
    Hp.view.more(n1, Nat.sub(n2, n1), x, m2, c, 0n, t, etm2_n1))
  +ecells2 = Equal.trans(List<&2, U32>, Hp.V.cells(n2, m2, c), Hp.V.cells(n1, m2, c), Hp.V.cells(n1, m1, c),
    Equal.trans(List<&2, U32>, Hp.V.cells(n2, m2, c), Hp.V.cells(Nat.add(n1, Nat.sub(n2, n1)), m2, c), Hp.V.cells(n1, m2, c),
      Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, m2, c), n2, Nat.add(n1, Nat.sub(n2, n1)), Equal.sym(Nat, Nat.add(n1, Nat.sub(n2, n1)), n2, en2)),
      RP.pr.vcells_more(n1, Nat.sub(n2, n1), x, m2, c, 0n, t, etm2_n1)),
    RP.pr.vcells_frame(n1, m1, m2, c, hagr))
  +hwi2 = {(%Equal.sym(List<&2, U32>, Hp.V.cells(n2, m2, c), Hp.V.cells(n1, m1, c), ecells2) : {Hp.ImgOK.within(_, x) == True{} : Bool}; hwi) :
    {Hp.ImgOK.within(Hp.V.cells(n2, m2, c), x) == True{} : Bool}}
  +hc_in = up.img_keep_head_in(x, n1, m1, c, hwi, hn1_pos)
  +hsame_c = up.imgok_agree_in(x, m1, m2, c, hag, h307, hc_in)
  +ef0 = up.u32_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c),
    K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
      K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
        U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), hsame_c)))
  +himg2 = {(%Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), ef0) :
    {Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) && U32.is_ne(U32.and(_, Mc.F.static()), 0) == True{} : Bool}; himg) :
    {Hp.V.img(x, m2, c) == True{} : Bool}}
  (himg2, (up.v_is_of(Hp.V.at(x, st2, c, 0n), t, etm2), hwi2))

# Image children (direct 2/3 and Mat aux 2/3)
# -------------------------------------------

def up.within_append_l(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx,
  +h: {Hp.ImgOK.within(List.append(&2, U32, xs, ys), x) == True{} : Bool}) ->
  {Hp.ImgOK.within(xs, x) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.and_i(Hp.ImgOK.in(x, a), Hp.ImgOK.within(rest, x),
        K.bool.and_l(Hp.ImgOK.in(x, a), Hp.ImgOK.within(List.append(&2, U32, rest, ys), x), h),
        up.within_append_l(rest, ys, x, K.bool.and_r(Hp.ImgOK.in(x, a), Hp.ImgOK.within(List.append(&2, U32, rest, ys), x), h)))

def up.within_append_r(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx,
  +h: {Hp.ImgOK.within(List.append(&2, U32, xs, ys), x) == True{} : Bool}) ->
  {Hp.ImgOK.within(ys, x) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+a, +rest}:
      up.within_append_r(rest, ys, x, K.bool.and_r(Hp.ImgOK.in(x, a), Hp.ImgOK.within(List.append(&2, U32, rest, ys), x), h))

def up.img_in_nz_le(+x: Hp.Cx, +c: U32, +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hin: {Hp.ImgOK.in(x, c) == True{} : Bool}) ->
  {Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}:
  +h307_n = Z.le.of(307, Hp.Cx.im(x), h307)
  up.or_elim(U32.is_le(1, c) && U32.is_le(c, 282), U32.is_le(Mc.I.book(), c) && U32.is_le(c, Hp.Cx.im(x)),
    {Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}, hin,
    hlow => (
      +h1 = Z.le.of(1, c, K.bool.and_l(U32.is_le(1, c), U32.is_le(c, 282), hlow))
      +h2 = Z.le.of(c, 282, K.bool.and_r(U32.is_le(1, c), U32.is_le(c, 282), hlow))
      +hnz = K.bool.not_f(U32.is_zero(c), RP.pr.u32_nonzero_of_pos(c, h1))
      +hle = Z.le.to(c, Hp.Cx.im(x), N.le_trans(U32.to_nat(c), 282n, U32.to_nat(Hp.Cx.im(x)), h2,
        N.le_trans(282n, 307n, U32.to_nat(Hp.Cx.im(x)), N.toLe(282n, 307n, {==}), h307_n)))
      K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), hnz, hle)),
    hhi => (
      +h1 = Z.le.of(Mc.I.book(), c, K.bool.and_l(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), hhi))
      +h2 = K.bool.and_r(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), hhi)
      +hnz = K.bool.not_f(U32.is_zero(c), RP.pr.u32_nonzero_of_pos(c, N.le_trans(1n, 308n, U32.to_nat(c), N.toLe(1n, 308n, {==}), h1)))
      K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), hnz, h2)))

def up.v_st_ok_ptrs(+m: Cr.Cir.Cells, +c: U32,
  +hst: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +hok: {Hp.V.st.ok(m, c) == True{} : Bool}) ->
  {Hp.V.all.static(Hp.Ptrs(m, c), m) == True{} : Bool}:
  +h1 = {(%hst :
    {Bool.or(Bool.not(_), Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))))) == True{} : Bool}; hok) :
    {Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c)))) == True{} : Bool}}
  K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m, c), m), Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))), h1)

def up.v_all_static_append(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells,
  +hx: {Hp.V.all.static(xs, m) == True{} : Bool}, +hy: {Hp.V.all.static(ys, m) == True{} : Bool}) ->
  {Hp.V.all.static(List.append(&2, U32, xs, ys), m) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+a, +rest}:
      K.bool.and_i(Hp.Fl(m, a, Mc.F.static()), Hp.V.all.static(List.append(&2, U32, rest, ys), m),
        K.bool.and_l(Hp.Fl(m, a, Mc.F.static()), Hp.V.all.static(rest, m), hx),
        up.v_all_static_append(rest, ys, m, K.bool.and_r(Hp.Fl(m, a, Mc.F.static()), Hp.V.all.static(rest, m), hx), hy))

def up.v_all_static_opt3(+mk: U32, +m: Cr.Cir.Cells, +c: U32,
  +hnz2: {U32.is_zero(U32.and(mk, 2)) == False{} : Bool},
  +hpst: {Hp.V.all.static(Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), [])), m) == True{} : Bool}) ->
  {Hp.Fl(m, Hp.Fd(3n, m, c), Mc.F.static()) == True{} : Bool}:
  +h2 = K.bool.case(U32.is_zero(U32.and(mk, 1)),
    {Hp.V.all.static(Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), []), m) == True{} : Bool},
    hz1 => {(%hz1 :
      {Hp.V.all.static(Bool.pick(List<&2, U32>, _, Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), []), Con{Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), [])}), m) == True{} : Bool}; hpst) :
      {Hp.V.all.static(Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), []), m) == True{} : Bool}},
    hnz1 => K.bool.and_r(Hp.Fl(m, Hp.Fd(2n, m, c), Mc.F.static()), Hp.V.all.static(Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), []), m),
      {(%hnz1 :
        {Hp.V.all.static(Bool.pick(List<&2, U32>, _, Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), []), Con{Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), [])}), m) == True{} : Bool}; hpst) :
        {Hp.V.all.static(Con{Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), [])}, m) == True{} : Bool}}))
  K.bool.and_l(Hp.Fl(m, Hp.Fd(3n, m, c), Mc.F.static()), True{},
    {(%hnz2 :
      {Hp.V.all.static(Bool.pick(List<&2, U32>, _, [], Con{Hp.Fd(3n, m, c), []}), m) == True{} : Bool}; h2) :
      {Hp.V.all.static(Con{Hp.Fd(3n, m, c), []}, m) == True{} : Bool}})

def up.img_within_all_in(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hw: {Hp.ImgOK.within(cs, x) == True{} : Bool},
  +hst: {Hp.V.all.static(cs, Lg.St.cells(st)) == True{} : Bool}) ->
  {Hp.V.all.in(cs, x, st, L) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +hin = up.img_in_nz_le(x, c, h307, K.bool.and_l(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x), hw))
      +himg = K.bool.and_i(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()),
        hin, K.bool.and_l(Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), Hp.V.all.static(rest, Lg.St.cells(st)), hst))
      K.bool.and_i(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L),
        K.bool.or_r(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), himg),
        up.img_within_all_in(rest, x, st, L, h307,
          K.bool.and_r(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x), hw),
          K.bool.and_r(Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), Hp.V.all.static(rest, Lg.St.cells(st)), hst)))

def up.v_all_static_cells_step(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hst: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +etm: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  ih2: @+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term -> @+hs2: {Hp.Fl(m, c2, Mc.F.static()) == True{} : Bool} ->
    @+e2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} -> {Hp.V.all.static(Hp.V.cells(f, m, c2), m) == True{} : Bool},
  ih3: @+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term -> @+hs2: {Hp.Fl(m, c2, Mc.F.static()) == True{} : Bool} ->
    @+e2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} -> {Hp.V.all.static(Hp.V.cells(f, m, c2), m) == True{} : Bool},
  haux1: @+ha: {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool} ->
    @+hst3: {Hp.Fl(m, Hp.Fd(3n, m, c), Mc.F.static()) == True{} : Bool} ->
    {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m) == True{} : Bool}) ->
  {Hp.V.all.static(Hp.V.cells(1n+f, m, c), m) == True{} : Bool}:
  +hchk = Hp.view.chk(1n+f, x, m, c, d, t, etm)
  +hnb = up.chk_nbuild(x, m, c, d, t, hchk)
  +emk = up.v_mask_nbuild(m, c, hnb)
  +hpst = up.v_st_ok_ptrs(m, c, hst, up.chk_st(x, m, c, d, t, hchk))
  +mk = Hp.V.mask(m, c)
  +hs3 = K.bool.case(U32.is_zero(U32.and(mk, 2)),
    {Hp.V.all.static(Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), m) == True{} : Bool},
    hz2 => (%Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, hz2) : {Hp.V.all.static(Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), m) == True{} : Bool}; {==}),
    hnz2 => (
      %Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), False{}, hnz2) : {Hp.V.all.static(Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), m) == True{} : Bool}
      +hst3 = up.v_all_static_opt3(mk, m, c, hnz2, hpst)
      +hbit3 = {(%emk : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hnz2) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool}}
      hc3k = K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), (@+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term -> @+hs2: {Hp.Fl(m, c2, Mc.F.static()) == True{} : Bool} -> @+e2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} -> {Hp.V.all.static(Hp.V.cells(f, m, c2), m) == True{} : Bool}) -> {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m) == True{} : Bool},
        hcon => ih3 => RP.pr.vcon_elim(f, x, m, c, d, t, {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m) == True{} : Bool},
          etm, up.u32_eq_ok(Hp.Tg(m, c), Mc.T.con(), hcon), _ => tl => _ => etl => ih3(Hp.Fd(3n, m, c), d, tl, hst3, etl)),
        hncon => K.bool.case(Hp.V.has_aux(Hp.Tg(m, c)), (@+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term -> @+hs2: {Hp.Fl(m, c2, Mc.F.static()) == True{} : Bool} -> @+e2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} -> {Hp.V.all.static(Hp.V.cells(f, m, c2), m) == True{} : Bool}) -> {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m) == True{} : Bool},
          haux => _ => haux1(haux, hst3),
          hnaux => ih3 => (
            +hd = K.bool.and_i(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Bool.not(Hp.V.has_aux(Hp.Tg(m, c))),
              K.bool.not_f(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), hncon), K.bool.not_f(Hp.V.has_aux(Hp.Tg(m, c)), hnaux))
            RP.pr.vcells_kid_elim(f, x, m, c, d, 3n, t, {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m) == True{} : Bool},
              etm, hbit3, hd, u => eu => ih3(Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u, hst3, eu)))))
      +hc3 : {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m) == True{} : Bool} = hc3k(ih3)
      %Equal.sym(List<&2, U32>, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
        up.append_nil(U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)))) : {Hp.V.all.static(_, m) == True{} : Bool}
      hc3))
  +hs23 = K.bool.case(U32.is_zero(U32.and(mk, 1)),
    {Hp.V.all.static(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), m) == True{} : Bool},
    hz1 => (%Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), True{}, hz1) :
      {Hp.V.all.static(Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []),
        List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))), m) == True{} : Bool}; hs3),
    hnz1 => (
      %Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), False{}, hnz1) :
        {Hp.V.all.static(Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []),
          List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))), m) == True{} : Bool}
      +hst2 = K.bool.and_l(Hp.Fl(m, Hp.Fd(2n, m, c), Mc.F.static()), Hp.V.all.static(Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), []), m),
        {(%hnz1 :
          {Hp.V.all.static(Bool.pick(List<&2, U32>, _, Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), []), Con{Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), [])}), m) == True{} : Bool}; hpst) :
          {Hp.V.all.static(Con{Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), [])}, m) == True{} : Bool}})
      +hbit2 = {(%emk : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hnz1) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool}}
      hc2k = K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), (@+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term -> @+hs2: {Hp.Fl(m, c2, Mc.F.static()) == True{} : Bool} -> @+e2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} -> {Hp.V.all.static(Hp.V.cells(f, m, c2), m) == True{} : Bool}) -> {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), m) == True{} : Bool},
        hcon => ih2 => RP.pr.vcon_elim(f, x, m, c, d, t, {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), m) == True{} : Bool},
          etm, up.u32_eq_ok(Hp.Tg(m, c), Mc.T.con(), hcon), hd => _ => ehd => _ => ih2(Hp.Fd(2n, m, c), d, hd, hst2, ehd)),
        hncon => ih2 => (
          +hd = K.bool.and_i(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), True{}, K.bool.not_f(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), hncon), {==})
          RP.pr.vcells_kid_elim(f, x, m, c, d, 2n, t, {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), m) == True{} : Bool},
            etm, hbit2, hd, u => eu => ih2(Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u, hst2, eu))))
      +hc2 : {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), m) == True{} : Bool} = hc2k(ih2)
      up.v_all_static_append(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), m, hc2, hs3)))
  K.bool.and_i(Hp.Fl(m, c, Mc.F.static()),
    Hp.V.all.static(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), m),
    hst, hs23)

def up.v_all_static_cells(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hst: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +etm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.all.static(Hp.V.cells(g, m, c), m) == True{} : Bool}:
  match g:
    case 0n:
      Empty.absurd({Hp.V.all.static([], m) == True{} : Bool}, up.none_some(Bk.Term, t, etm))
    case 1n:
      up.v_all_static_cells_step(0n, x, m, c, d, t, hst, etm,
        c2 => d2 => t2 => hs2 => e2 => Empty.absurd({Hp.V.all.static([], m) == True{} : Bool}, up.none_some(Bk.Term, t2, e2)),
        c2 => d2 => t2 => hs2 => e2 => Empty.absurd({Hp.V.all.static([], m) == True{} : Bool}, up.none_some(Bk.Term, t2, e2)),
        haux => _ => Empty.absurd({Hp.V.all.static([], m) == True{} : Bool}, Hp.view.aux_deep(x, m, c, d, t, etm, haux)))
    case 2n++f2:
      up.v_all_static_cells_step(1n+f2, x, m, c, d, t, hst, etm,
        c2 => d2 => t2 => hs2 => e2 => up.v_all_static_cells(1n+f2, x, m, c2, d2, t2, hs2, e2),
        c2 => d2 => t2 => hs2 => e2 => up.v_all_static_cells(1n+f2, x, m, c2, d2, t2, hs2, e2),
        haux => hstp => (
          +p = Hp.Fd(3n, m, c)
          RP.pr.vaux_elim(f2, x, m, c, d, t, {Hp.V.all.static(Hp.V.cells(1n+f2, m, p), m) == True{} : Bool},
            etm, haux,
            ta => tb => hachk => ea => eb => (
              +emkp = RP.pr.vaux_mask_3(m, p, t, hachk)
              +hp_st_ok = K.bool.and_r(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), Hp.V.aux.tag(t)) &&
                Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p), Hp.V.st.ok(m, p), hachk)
              +hpst = up.v_st_ok_ptrs(m, p, hstp, hp_st_ok)
              +hpst3 = {(%emkp : {Hp.V.all.static(Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, p), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, p), [])), m) == True{} : Bool}; hpst) :
                {Hp.V.all.static(Con{Hp.Fd(2n, m, p), Con{Hp.Fd(3n, m, p), []}}, m) == True{} : Bool}}
              +hsta = K.bool.and_l(Hp.Fl(m, Hp.Fd(2n, m, p), Mc.F.static()), Hp.V.all.static(Con{Hp.Fd(3n, m, p), []}, m), hpst3)
              +hstb = K.bool.and_l(Hp.Fl(m, Hp.Fd(3n, m, p), Mc.F.static()), True{},
                K.bool.and_r(Hp.Fl(m, Hp.Fd(2n, m, p), Mc.F.static()), Hp.V.all.static(Con{Hp.Fd(3n, m, p), []}, m), hpst3))
              +iha = up.v_all_static_cells(f2, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), ta, hsta, ea)
              +ihb = up.v_all_static_cells(f2, x, m, Hp.Fd(3n, m, p), d, tb, hstb, eb)
              %Equal.sym(U32, Hp.V.mask(m, p), 3, emkp) :
                {Hp.V.all.static(Con{p, Hp.V.app(U32.and(_, 1), Hp.V.cells(f2, m, Hp.Fd(2n, m, p)),
                  Hp.V.app(U32.and(_, 2), Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []))}, m) == True{} : Bool}
              +hb2 = {(%Equal.sym(List<&2, U32>, List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []), Hp.V.cells(f2, m, Hp.Fd(3n, m, p)),
                up.append_nil(U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)))) : {Hp.V.all.static(_, m) == True{} : Bool}; ihb) :
                {Hp.V.all.static(List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []), m) == True{} : Bool}}
              K.bool.and_i(Hp.Fl(m, p, Mc.F.static()),
                Hp.V.all.static(List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), [])), m),
                hstp, up.v_all_static_append(Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []), m, iha, hb2))))))

# Direct image children (field 2 for Lam/App/Prj, field 3 for App) and Mat aux children (p, ch, cm)

def up.img_child_2_go(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term, +u: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, m, c) == True{} : Bool},
  +etm: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +hwi: {Hp.ImgOK.within(Hp.V.cells(g, m, c), x) == True{} : Bool},
  +hbit: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool},
  +hncon: {U32.is_eq(Hp.Tg(m, c), Mc.T.con()) == False{} : Bool},
  +ekid: {Hp.V.kid(t, 2n) == Some{u} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.img(x, m, Hp.Fd(2n, m, c)) == True{} : Bool} &
  ({Hp.V.tm(g, x, m, Hp.Fd(2n, m, c), 0n) == Some{u} : Maybe<&2, Bk.Term>} &
   {Hp.ImgOK.within(Hp.V.cells(g, m, Hp.Fd(2n, m, c)), x) == True{} : Bool}):
  match g:
    case 0n:
      Empty.absurd({Hp.V.img(x, m, Hp.Fd(2n, m, c)) == True{} : Bool} &
        ({Hp.V.tm(0n, x, m, Hp.Fd(2n, m, c), 0n) == Some{u} : Maybe<&2, Bk.Term>} &
         {Hp.ImgOK.within(Hp.V.cells(0n, m, Hp.Fd(2n, m, c)), x) == True{} : Bool}), up.none_some(Bk.Term, t, etm))
    case 1n+f:
      +c2 = Hp.Fd(2n, m, c)
      +hchk = Hp.view.chk(1n+f, x, m, c, 0n, t, etm)
      +hnb = up.chk_nbuild(x, m, c, 0n, t, hchk)
      +emk = up.v_mask_nbuild(m, c, hnb)
      +hst = K.bool.and_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), himg)
      +hpst = up.v_st_ok_ptrs(m, c, hst, up.chk_st(x, m, c, 0n, t, hchk))
      +hbit_m = {(%Equal.sym(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hbit) :
        {U32.is_zero(U32.and(Hp.V.mask(m, c), 1)) == False{} : Bool}}
      +hst2 = K.bool.and_l(Hp.Fl(m, c2, Mc.F.static()), Hp.V.all.static(Hp.V.opt(U32.and(Hp.V.mask(m, c), 2), Hp.Fd(3n, m, c), []), m),
        {(%hbit_m :
          {Hp.V.all.static(Bool.pick(List<&2, U32>, _, Hp.V.opt(U32.and(Hp.V.mask(m, c), 2), Hp.Fd(3n, m, c), []), Con{c2, Hp.V.opt(U32.and(Hp.V.mask(m, c), 2), Hp.Fd(3n, m, c), [])}), m) == True{} : Bool}; hpst) :
          {Hp.V.all.static(Con{c2, Hp.V.opt(U32.and(Hp.V.mask(m, c), 2), Hp.Fd(3n, m, c), [])}, m) == True{} : Bool}})
      +hd = K.bool.and_i(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), True{}, K.bool.not_f(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), hncon), {==})
      +etm2_d = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, c2, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), Hp.V.kid(t, 2n), Some{u},
        Hp.view.kid(f, x, m, c, 0n, 2n, t, etm, hbit, hd), ekid)
      +etm2_f = Hp.view.static(f, x, m, c2, Hs.Tbl.bind(Hp.Tg(m, c), 2n), 0n, u, hst2, etm2_d)
      +e1 = Equal.trans(Nat, 1n+f, Nat.add(f, 1n), Nat.add(f, 1n),
        Equal.trans(Nat, 1n+f, Nat.add(1n, f), Nat.add(f, 1n), {==}, Z.add.comm(1n, f)), {==})
      +etm2 = {(%Equal.sym(Nat, 1n+f, Nat.add(f, 1n), e1) : {Hp.V.tm(_, x, m, c2, 0n) == Some{u} : Maybe<&2, Bk.Term>};
        Hp.view.more(f, 1n, x, m, c2, 0n, u, etm2_f)) : {Hp.V.tm(1n+f, x, m, c2, 0n) == Some{u} : Maybe<&2, Bk.Term>}}
      +hwi_tail = K.bool.and_r(Hp.ImgOK.in(x, c), Hp.ImgOK.within(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, c2),
        Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), x), hwi)
      +hwi_f = up.within_append_l(Hp.V.cells(f, m, c2), Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), x,
        {(%hbit_m :
          {Hp.ImgOK.within(Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []),
            List.append(&2, U32, Hp.V.cells(f, m, c2), Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))), x) == True{} : Bool}; hwi_tail) :
          {Hp.ImgOK.within(List.append(&2, U32, Hp.V.cells(f, m, c2), Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), x) == True{} : Bool}})
      +ec2 = Equal.trans(List<&2, U32>, Hp.V.cells(1n+f, m, c2), Hp.V.cells(Nat.add(f, 1n), m, c2), Hp.V.cells(f, m, c2),
        Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, m, c2), 1n+f, Nat.add(f, 1n), e1),
        RP.pr.vcells_more(f, 1n, x, m, c2, 0n, u, etm2_f))
      +hwi2 = {(%Equal.sym(List<&2, U32>, Hp.V.cells(1n+f, m, c2), Hp.V.cells(f, m, c2), ec2) : {Hp.ImgOK.within(_, x) == True{} : Bool}; hwi_f) :
        {Hp.ImgOK.within(Hp.V.cells(1n+f, m, c2), x) == True{} : Bool}}
      +hc2_in = K.bool.and_l(Hp.ImgOK.in(x, c2), Hp.ImgOK.within(Hp.V.app(U32.and(Hp.V.mask(m, c2), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c2)),
        Hp.V.app(U32.and(Hp.V.mask(m, c2), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c2)), [])), x), hwi2)
      +himg2 = K.bool.and_i(Bool.not(U32.is_zero(c2)) && U32.is_le(c2, Hp.Cx.im(x)), Hp.Fl(m, c2, Mc.F.static()),
        up.img_in_nz_le(x, c2, h307, hc2_in), hst2)
      (himg2, (etm2, hwi2))

def up.img_child_2(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +t: Bk.Term, +u: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool},
  +hvis: {Hp.V.is(Hp.V.at(x, st, c, 0n), t) == True{} : Bool},
  +hwi: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x) == True{} : Bool},
  +hbit: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(st), c)), 1)) == False{} : Bool},
  +hncon: {U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.T.con()) == False{} : Bool},
  +ekid: {Hp.V.kid(t, 2n) == Some{u} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.img(x, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)) == True{} : Bool} &
  ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), 0n), u) == True{} : Bool} &
   {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x) == True{} : Bool}):
  +c2 = Hp.Fd(2n, Lg.St.cells(st), c)
  up.pair_t_elim({Hp.V.img(x, Lg.St.cells(st), c2) == True{} : Bool},
    {Hp.V.at(x, st, c2, 0n) == Some{u} : Maybe<&2, Bk.Term>} & {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c2), x) == True{} : Bool},
    {Hp.V.img(x, Lg.St.cells(st), c2) == True{} : Bool} &
    ({Hp.V.is(Hp.V.at(x, st, c2, 0n), u) == True{} : Bool} &
     {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c2), x) == True{} : Bool}),
    up.img_child_2_go(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, t, u, h307, himg,
      up.v_is_some(Hp.V.at(x, st, c, 0n), t, hvis), hwi, hbit, hncon, ekid),
    h1 => r2 => up.pair_elim({Hp.V.at(x, st, c2, 0n) == Some{u} : Maybe<&2, Bk.Term>},
      {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c2), x) == True{} : Bool},
      {Hp.V.img(x, Lg.St.cells(st), c2) == True{} : Bool} &
      ({Hp.V.is(Hp.V.at(x, st, c2, 0n), u) == True{} : Bool} &
       {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c2), x) == True{} : Bool}), r2,
      etm2 => hwi2 => (h1, (up.v_is_of(Hp.V.at(x, st, c2, 0n), u, etm2), hwi2))))

def up.img_child_3_go(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term, +u: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, m, c) == True{} : Bool},
  +etm: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +hwi: {Hp.ImgOK.within(Hp.V.cells(g, m, c), x) == True{} : Bool},
  +hbit: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool},
  +hncon: {U32.is_eq(Hp.Tg(m, c), Mc.T.con()) == False{} : Bool},
  +hnaux: {Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
  +ekid: {Hp.V.kid(t, 3n) == Some{u} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.img(x, m, Hp.Fd(3n, m, c)) == True{} : Bool} &
  ({Hp.V.tm(g, x, m, Hp.Fd(3n, m, c), 0n) == Some{u} : Maybe<&2, Bk.Term>} &
   {Hp.ImgOK.within(Hp.V.cells(g, m, Hp.Fd(3n, m, c)), x) == True{} : Bool}):
  match g:
    case 0n:
      Empty.absurd({Hp.V.img(x, m, Hp.Fd(3n, m, c)) == True{} : Bool} &
        ({Hp.V.tm(0n, x, m, Hp.Fd(3n, m, c), 0n) == Some{u} : Maybe<&2, Bk.Term>} &
         {Hp.ImgOK.within(Hp.V.cells(0n, m, Hp.Fd(3n, m, c)), x) == True{} : Bool}), up.none_some(Bk.Term, t, etm))
    case 1n+f:
      +c3 = Hp.Fd(3n, m, c)
      +hchk = Hp.view.chk(1n+f, x, m, c, 0n, t, etm)
      +hnb = up.chk_nbuild(x, m, c, 0n, t, hchk)
      +emk = up.v_mask_nbuild(m, c, hnb)
      +hst = K.bool.and_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), himg)
      +hpst = up.v_st_ok_ptrs(m, c, hst, up.chk_st(x, m, c, 0n, t, hchk))
      +hbit_m = {(%Equal.sym(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), emk) : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hbit) :
        {U32.is_zero(U32.and(Hp.V.mask(m, c), 2)) == False{} : Bool}}
      +hst3 = up.v_all_static_opt3(Hp.V.mask(m, c), m, c, hbit_m, hpst)
      +hd = K.bool.and_i(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Bool.not(Hp.V.has_aux(Hp.Tg(m, c))),
        K.bool.not_f(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), hncon), K.bool.not_f(Hp.V.has_aux(Hp.Tg(m, c)), hnaux))
      +etm3_d = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, c3, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), Hp.V.kid(t, 3n), Some{u},
        Hp.view.kid(f, x, m, c, 0n, 3n, t, etm, hbit, hd), ekid)
      +etm3_f = Hp.view.static(f, x, m, c3, Hs.Tbl.bind(Hp.Tg(m, c), 3n), 0n, u, hst3, etm3_d)
      +e1 = Equal.trans(Nat, 1n+f, Nat.add(1n, f), Nat.add(f, 1n), {==}, Z.add.comm(1n, f))
      +etm3 = {(%Equal.sym(Nat, 1n+f, Nat.add(f, 1n), e1) : {Hp.V.tm(_, x, m, c3, 0n) == Some{u} : Maybe<&2, Bk.Term>};
        Hp.view.more(f, 1n, x, m, c3, 0n, u, etm3_f)) : {Hp.V.tm(1n+f, x, m, c3, 0n) == Some{u} : Maybe<&2, Bk.Term>}}
      +hwi_tail = K.bool.and_r(Hp.ImgOK.in(x, c), Hp.ImgOK.within(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, c3), [])), x), hwi)
      +hwi_a3 = K.bool.case(U32.is_zero(U32.and(Hp.V.mask(m, c), 1)),
        {Hp.ImgOK.within(Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, c3), []), x) == True{} : Bool},
        hz1 => {(%hz1 :
          {Hp.ImgOK.within(Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, c3), []),
            List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, c3), []))), x) == True{} : Bool}; hwi_tail) :
          {Hp.ImgOK.within(Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, c3), []), x) == True{} : Bool}},
        hnz1 => up.within_append_r(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, c3), []), x,
          {(%hnz1 :
            {Hp.ImgOK.within(Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, c3), []),
              List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, c3), []))), x) == True{} : Bool}; hwi_tail) :
            {Hp.ImgOK.within(List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, m, c3), [])), x) == True{} : Bool}}))
      +hwi_f = up.within_append_l(Hp.V.cells(f, m, c3), [], x,
        {(%hbit_m :
          {Hp.ImgOK.within(Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m, c3), [])), x) == True{} : Bool}; hwi_a3) :
          {Hp.ImgOK.within(List.append(&2, U32, Hp.V.cells(f, m, c3), []), x) == True{} : Bool}})
      +ec3 = Equal.trans(List<&2, U32>, Hp.V.cells(1n+f, m, c3), Hp.V.cells(Nat.add(f, 1n), m, c3), Hp.V.cells(f, m, c3),
        Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, m, c3), 1n+f, Nat.add(f, 1n), e1),
        RP.pr.vcells_more(f, 1n, x, m, c3, 0n, u, etm3_f))
      +hwi3 = {(%Equal.sym(List<&2, U32>, Hp.V.cells(1n+f, m, c3), Hp.V.cells(f, m, c3), ec3) : {Hp.ImgOK.within(_, x) == True{} : Bool}; hwi_f) :
        {Hp.ImgOK.within(Hp.V.cells(1n+f, m, c3), x) == True{} : Bool}}
      +hc3_in = K.bool.and_l(Hp.ImgOK.in(x, c3), Hp.ImgOK.within(Hp.V.app(U32.and(Hp.V.mask(m, c3), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c3)),
        Hp.V.app(U32.and(Hp.V.mask(m, c3), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c3)), [])), x), hwi3)
      +himg3 = K.bool.and_i(Bool.not(U32.is_zero(c3)) && U32.is_le(c3, Hp.Cx.im(x)), Hp.Fl(m, c3, Mc.F.static()),
        up.img_in_nz_le(x, c3, h307, hc3_in), hst3)
      (himg3, (etm3, hwi3))

def up.img_child_3(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +t: Bk.Term, +u: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool},
  +hvis: {Hp.V.is(Hp.V.at(x, st, c, 0n), t) == True{} : Bool},
  +hwi: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x) == True{} : Bool},
  +hbit: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(st), c)), 2)) == False{} : Bool},
  +hncon: {U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.T.con()) == False{} : Bool},
  +hnaux: {Hp.V.has_aux(Hp.Tg(Lg.St.cells(st), c)) == False{} : Bool},
  +ekid: {Hp.V.kid(t, 3n) == Some{u} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)) == True{} : Bool} &
  ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(3n, Lg.St.cells(st), c), 0n), u) == True{} : Bool} &
   {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), x) == True{} : Bool}):
  +c3 = Hp.Fd(3n, Lg.St.cells(st), c)
  up.pair_t_elim({Hp.V.img(x, Lg.St.cells(st), c3) == True{} : Bool},
    {Hp.V.at(x, st, c3, 0n) == Some{u} : Maybe<&2, Bk.Term>} & {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c3), x) == True{} : Bool},
    {Hp.V.img(x, Lg.St.cells(st), c3) == True{} : Bool} &
    ({Hp.V.is(Hp.V.at(x, st, c3, 0n), u) == True{} : Bool} &
     {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c3), x) == True{} : Bool}),
    up.img_child_3_go(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, t, u, h307, himg,
      up.v_is_some(Hp.V.at(x, st, c, 0n), t, hvis), hwi, hbit, hncon, hnaux, ekid),
    h1 => r2 => up.pair_elim({Hp.V.at(x, st, c3, 0n) == Some{u} : Maybe<&2, Bk.Term>},
      {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c3), x) == True{} : Bool},
      {Hp.V.img(x, Lg.St.cells(st), c3) == True{} : Bool} &
      ({Hp.V.is(Hp.V.at(x, st, c3, 0n), u) == True{} : Bool} &
       {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c3), x) == True{} : Bool}), r2,
      etm3 => hwi3 => (h1, (up.v_is_of(Hp.V.at(x, st, c3, 0n), u, etm3), hwi3))))

def up.img_mat_aux_go(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +ml: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, m, c) == True{} : Bool},
  +etm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Mat{k, h, ml}} : Maybe<&2, Bk.Term>},
  +hwi: {Hp.ImgOK.within(Hp.V.cells(g, m, c), x) == True{} : Bool},
  +htg: {Hp.Tg(m, c) == Mc.T.mat() : U32}) ->
  {Hp.V.img(x, m, Hp.Fd(3n, m, c)) == True{} : Bool} &
  (({Hp.V.img(x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c))) == True{} : Bool} &
    ({Hp.V.tm(g, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), 0n) == Some{h} : Maybe<&2, Bk.Term>} &
     {Hp.ImgOK.within(Hp.V.cells(g, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c))), x) == True{} : Bool})) &
   ({Hp.V.img(x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c))) == True{} : Bool} &
    ({Hp.V.tm(g, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), 0n) == Some{ml} : Maybe<&2, Bk.Term>} &
     {Hp.ImgOK.within(Hp.V.cells(g, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c))), x) == True{} : Bool}))):
  match g:
    case 0n:
      +p = Hp.Fd(3n, m, c)
      +ch = Hp.Fd(2n, m, p)
      +cm = Hp.Fd(3n, m, p)
      Empty.absurd({Hp.V.img(x, m, p) == True{} : Bool} &
        (({Hp.V.img(x, m, ch) == True{} : Bool} & ({Hp.V.tm(0n, x, m, ch, 0n) == Some{h} : Maybe<&2, Bk.Term>} & {Hp.ImgOK.within(Hp.V.cells(0n, m, ch), x) == True{} : Bool})) &
         ({Hp.V.img(x, m, cm) == True{} : Bool} & ({Hp.V.tm(0n, x, m, cm, 0n) == Some{ml} : Maybe<&2, Bk.Term>} & {Hp.ImgOK.within(Hp.V.cells(0n, m, cm), x) == True{} : Bool}))),
        up.none_some(Bk.Term, Bk.Term.Mat{k, h, ml}, etm))
    case 1n:
      +p = Hp.Fd(3n, m, c)
      +ch = Hp.Fd(2n, m, p)
      +cm = Hp.Fd(3n, m, p)
      +haux = {(%Equal.sym(U32, Hp.Tg(m, c), Mc.T.mat(), htg) : {Hp.V.has_aux(_) == True{} : Bool}; {==}) : {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool}}
      Empty.absurd({Hp.V.img(x, m, p) == True{} : Bool} &
        (({Hp.V.img(x, m, ch) == True{} : Bool} & ({Hp.V.tm(1n, x, m, ch, 0n) == Some{h} : Maybe<&2, Bk.Term>} & {Hp.ImgOK.within(Hp.V.cells(1n, m, ch), x) == True{} : Bool})) &
         ({Hp.V.img(x, m, cm) == True{} : Bool} & ({Hp.V.tm(1n, x, m, cm, 0n) == Some{ml} : Maybe<&2, Bk.Term>} & {Hp.ImgOK.within(Hp.V.cells(1n, m, cm), x) == True{} : Bool}))),
        Hp.view.aux_deep(x, m, c, 0n, Bk.Term.Mat{k, h, ml}, etm, haux))
    case 2n++f2:
      +p = Hp.Fd(3n, m, c)
      +ch = Hp.Fd(2n, m, p)
      +cm = Hp.Fd(3n, m, p)
      +haux = {(%Equal.sym(U32, Hp.Tg(m, c), Mc.T.mat(), htg) : {Hp.V.has_aux(_) == True{} : Bool}; {==}) : {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool}}
      +hchk = Hp.view.chk(2n+f2, x, m, c, 0n, Bk.Term.Mat{k, h, ml}, etm)
      +hnb = up.chk_nbuild(x, m, c, 0n, Bk.Term.Mat{k, h, ml}, hchk)
      +emk = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), 2,
        up.v_mask_nbuild(m, c, hnb), Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), Mc.T.mat(), htg))
      +hst = K.bool.and_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), himg)
      +hpst = up.v_st_ok_ptrs(m, c, hst, up.chk_st(x, m, c, 0n, Bk.Term.Mat{k, h, ml}, hchk))
      +hstp = K.bool.and_l(Hp.Fl(m, p, Mc.F.static()), True{},
        {(%emk : {Hp.V.all.static(Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), p, [])), m) == True{} : Bool}; hpst) :
          {Hp.V.all.static(Con{p, []}, m) == True{} : Bool}})
      +hwi_p1 = up.within_append_l(Hp.V.cells(1n+f2, m, p), [], x,
        K.bool.and_r(Hp.ImgOK.in(x, c), Hp.ImgOK.within(List.append(&2, U32, Hp.V.cells(1n+f2, m, p), []), x),
          {(%emk : {Hp.ImgOK.within(Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(_, 2), Hp.V.cells(1n+f2, m, p), []))}, x) == True{} : Bool}; hwi) :
            {Hp.ImgOK.within(Con{c, List.append(&2, U32, Hp.V.cells(1n+f2, m, p), [])}, x) == True{} : Bool}}))
      up.pair_t_elim({Hp.V.aux.chk(m, p, Mc.T.pair()) == True{} : Bool},
        {Hp.V.tm(f2, x, m, ch, 0n) == Some{h} : Maybe<&2, Bk.Term>} & {Hp.V.tm(f2, x, m, cm, 0n) == Some{ml} : Maybe<&2, Bk.Term>},
        {Hp.V.img(x, m, p) == True{} : Bool} &
        (({Hp.V.img(x, m, ch) == True{} : Bool} & ({Hp.V.tm(2n+f2, x, m, ch, 0n) == Some{h} : Maybe<&2, Bk.Term>} & {Hp.ImgOK.within(Hp.V.cells(2n+f2, m, ch), x) == True{} : Bool})) &
         ({Hp.V.img(x, m, cm) == True{} : Bool} & ({Hp.V.tm(2n+f2, x, m, cm, 0n) == Some{ml} : Maybe<&2, Bk.Term>} & {Hp.ImgOK.within(Hp.V.cells(2n+f2, m, cm), x) == True{} : Bool}))),
        Hp.view.aux(f2, x, m, c, 0n, Bk.Term.Mat{k, h, ml}, etm, haux),
        hachk => auxr => up.pair_elim({Hp.V.tm(f2, x, m, ch, 0n) == Some{h} : Maybe<&2, Bk.Term>},
          {Hp.V.tm(f2, x, m, cm, 0n) == Some{ml} : Maybe<&2, Bk.Term>},
          {Hp.V.img(x, m, p) == True{} : Bool} &
          (({Hp.V.img(x, m, ch) == True{} : Bool} & ({Hp.V.tm(2n+f2, x, m, ch, 0n) == Some{h} : Maybe<&2, Bk.Term>} & {Hp.ImgOK.within(Hp.V.cells(2n+f2, m, ch), x) == True{} : Bool})) &
           ({Hp.V.img(x, m, cm) == True{} : Bool} & ({Hp.V.tm(2n+f2, x, m, cm, 0n) == Some{ml} : Maybe<&2, Bk.Term>} & {Hp.ImgOK.within(Hp.V.cells(2n+f2, m, cm), x) == True{} : Bool}))), auxr,
          eh_f2 => em_f2 => (
            +emkp = RP.pr.vaux_mask_3(m, p, Bk.Term.Mat{k, h, ml}, hachk)
            +hp_st_ok = K.bool.and_r(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), Mc.T.pair()) &&
              Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p), Hp.V.st.ok(m, p), hachk)
            +hpst_p = {(%emkp : {Hp.V.all.static(Hp.V.opt(U32.and(_, 1), ch, Hp.V.opt(U32.and(_, 2), cm, [])), m) == True{} : Bool};
              up.v_st_ok_ptrs(m, p, hstp, hp_st_ok)) : {Hp.V.all.static(Con{ch, Con{cm, []}}, m) == True{} : Bool}}
            +hsth = K.bool.and_l(Hp.Fl(m, ch, Mc.F.static()), Hp.V.all.static(Con{cm, []}, m), hpst_p)
            +hstm = K.bool.and_l(Hp.Fl(m, cm, Mc.F.static()), True{},
              K.bool.and_r(Hp.Fl(m, ch, Mc.F.static()), Hp.V.all.static(Con{cm, []}, m), hpst_p))
            +hwi_p3 = {(%emkp : {Hp.ImgOK.within(Con{p, Hp.V.app(U32.and(_, 1), Hp.V.cells(f2, m, ch), Hp.V.app(U32.and(_, 2), Hp.V.cells(f2, m, cm), []))}, x) == True{} : Bool}; hwi_p1) :
              {Hp.ImgOK.within(Con{p, List.append(&2, U32, Hp.V.cells(f2, m, ch), List.append(&2, U32, Hp.V.cells(f2, m, cm), []))}, x) == True{} : Bool}}
            +hp_in = K.bool.and_l(Hp.ImgOK.in(x, p), Hp.ImgOK.within(List.append(&2, U32, Hp.V.cells(f2, m, ch), List.append(&2, U32, Hp.V.cells(f2, m, cm), [])), x), hwi_p3)
            +hwi_hm = K.bool.and_r(Hp.ImgOK.in(x, p), Hp.ImgOK.within(List.append(&2, U32, Hp.V.cells(f2, m, ch), List.append(&2, U32, Hp.V.cells(f2, m, cm), [])), x), hwi_p3)
            +hwi_hf2 = up.within_append_l(Hp.V.cells(f2, m, ch), List.append(&2, U32, Hp.V.cells(f2, m, cm), []), x, hwi_hm)
            +hwi_mf2 = up.within_append_l(Hp.V.cells(f2, m, cm), [], x, up.within_append_r(Hp.V.cells(f2, m, ch), List.append(&2, U32, Hp.V.cells(f2, m, cm), []), x, hwi_hm))
            +e2 = Equal.trans(Nat, 2n+f2, Nat.add(2n, f2), Nat.add(f2, 2n), {==}, Z.add.comm(2n, f2))
            +eh = {(%Equal.sym(Nat, 2n+f2, Nat.add(f2, 2n), e2) : {Hp.V.tm(_, x, m, ch, 0n) == Some{h} : Maybe<&2, Bk.Term>};
              Hp.view.more(f2, 2n, x, m, ch, 0n, h, eh_f2)) : {Hp.V.tm(2n+f2, x, m, ch, 0n) == Some{h} : Maybe<&2, Bk.Term>}}
            +em = {(%Equal.sym(Nat, 2n+f2, Nat.add(f2, 2n), e2) : {Hp.V.tm(_, x, m, cm, 0n) == Some{ml} : Maybe<&2, Bk.Term>};
              Hp.view.more(f2, 2n, x, m, cm, 0n, ml, em_f2)) : {Hp.V.tm(2n+f2, x, m, cm, 0n) == Some{ml} : Maybe<&2, Bk.Term>}}
            +ech = Equal.trans(List<&2, U32>, Hp.V.cells(2n+f2, m, ch), Hp.V.cells(Nat.add(f2, 2n), m, ch), Hp.V.cells(f2, m, ch),
              Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, m, ch), 2n+f2, Nat.add(f2, 2n), e2), RP.pr.vcells_more(f2, 2n, x, m, ch, 0n, h, eh_f2))
            +ecm = Equal.trans(List<&2, U32>, Hp.V.cells(2n+f2, m, cm), Hp.V.cells(Nat.add(f2, 2n), m, cm), Hp.V.cells(f2, m, cm),
              Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, m, cm), 2n+f2, Nat.add(f2, 2n), e2), RP.pr.vcells_more(f2, 2n, x, m, cm, 0n, ml, em_f2))
            +hwi_h = {(%Equal.sym(List<&2, U32>, Hp.V.cells(2n+f2, m, ch), Hp.V.cells(f2, m, ch), ech) : {Hp.ImgOK.within(_, x) == True{} : Bool}; hwi_hf2) :
              {Hp.ImgOK.within(Hp.V.cells(2n+f2, m, ch), x) == True{} : Bool}}
            +hwi_m = {(%Equal.sym(List<&2, U32>, Hp.V.cells(2n+f2, m, cm), Hp.V.cells(f2, m, cm), ecm) : {Hp.ImgOK.within(_, x) == True{} : Bool}; hwi_mf2) :
              {Hp.ImgOK.within(Hp.V.cells(2n+f2, m, cm), x) == True{} : Bool}}
            +hch_in = K.bool.and_l(Hp.ImgOK.in(x, ch), Hp.ImgOK.within(Hp.V.app(U32.and(Hp.V.mask(m, ch), 1), Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, ch)),
              Hp.V.app(U32.and(Hp.V.mask(m, ch), 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, ch)), [])), x), hwi_h)
            +hcm_in = K.bool.and_l(Hp.ImgOK.in(x, cm), Hp.ImgOK.within(Hp.V.app(U32.and(Hp.V.mask(m, cm), 1), Hp.V.cells(1n+f2, m, Hp.Fd(2n, m, cm)),
              Hp.V.app(U32.and(Hp.V.mask(m, cm), 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, cm)), [])), x), hwi_m)
            +himg_p = K.bool.and_i(Bool.not(U32.is_zero(p)) && U32.is_le(p, Hp.Cx.im(x)), Hp.Fl(m, p, Mc.F.static()), up.img_in_nz_le(x, p, h307, hp_in), hstp)
            +himg_h = K.bool.and_i(Bool.not(U32.is_zero(ch)) && U32.is_le(ch, Hp.Cx.im(x)), Hp.Fl(m, ch, Mc.F.static()), up.img_in_nz_le(x, ch, h307, hch_in), hsth)
            +himg_m = K.bool.and_i(Bool.not(U32.is_zero(cm)) && U32.is_le(cm, Hp.Cx.im(x)), Hp.Fl(m, cm, Mc.F.static()), up.img_in_nz_le(x, cm, h307, hcm_in), hstm)
            (himg_p, ((himg_h, (eh, hwi_h)), (himg_m, (em, hwi_m)))))))

def up.img_mat_aux(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +ml: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool},
  +hvis: {Hp.V.is(Hp.V.at(x, st, c, 0n), Bk.Term.Mat{k, h, ml}) == True{} : Bool},
  +hwi: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), c) == Mc.T.mat() : U32}) ->
  {Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)) == True{} : Bool} &
  (({Hp.V.img(x, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
    ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), h) == True{} : Bool} &
     {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool})) &
   ({Hp.V.img(x, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))) == True{} : Bool} &
    ({Hp.V.is(Hp.V.at(x, st, Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), 0n), ml) == True{} : Bool} &
     {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c))), x) == True{} : Bool}))):
  +m = Lg.St.cells(st)
  +p = Hp.Fd(3n, m, c)
  +ch = Hp.Fd(2n, m, p)
  +cm = Hp.Fd(3n, m, p)
  +nx = U32.to_nat(Lg.St.next(st))
  Th = {Hp.V.img(x, m, ch) == True{} : Bool} & ({Hp.V.tm(nx, x, m, ch, 0n) == Some{h} : Maybe<&2, Bk.Term>} & {Hp.ImgOK.within(Hp.V.cells(nx, m, ch), x) == True{} : Bool})
  Tm = {Hp.V.img(x, m, cm) == True{} : Bool} & ({Hp.V.tm(nx, x, m, cm, 0n) == Some{ml} : Maybe<&2, Bk.Term>} & {Hp.ImgOK.within(Hp.V.cells(nx, m, cm), x) == True{} : Bool})
  Res = {Hp.V.img(x, m, p) == True{} : Bool} &
    (({Hp.V.img(x, m, ch) == True{} : Bool} & ({Hp.V.is(Hp.V.at(x, st, ch, 0n), h) == True{} : Bool} & {Hp.ImgOK.within(Hp.V.cells(nx, m, ch), x) == True{} : Bool})) &
     ({Hp.V.img(x, m, cm) == True{} : Bool} & ({Hp.V.is(Hp.V.at(x, st, cm, 0n), ml) == True{} : Bool} & {Hp.ImgOK.within(Hp.V.cells(nx, m, cm), x) == True{} : Bool})))
  up.pair_t_elim({Hp.V.img(x, m, p) == True{} : Bool}, Th & Tm, Res,
    up.img_mat_aux_go(nx, x, m, c, k, h, ml, h307, himg, up.v_is_some(Hp.V.at(x, st, c, 0n), Bk.Term.Mat{k, h, ml}, hvis), hwi, htg),
    hp => rhm => up.pair_tt_elim(Th, Tm, Res, rhm,
      rh => rm => up.pair_t_elim({Hp.V.img(x, m, ch) == True{} : Bool},
        {Hp.V.tm(nx, x, m, ch, 0n) == Some{h} : Maybe<&2, Bk.Term>} & {Hp.ImgOK.within(Hp.V.cells(nx, m, ch), x) == True{} : Bool}, Res, rh,
        hh => rh2 => up.pair_elim({Hp.V.tm(nx, x, m, ch, 0n) == Some{h} : Maybe<&2, Bk.Term>},
          {Hp.ImgOK.within(Hp.V.cells(nx, m, ch), x) == True{} : Bool}, Res, rh2,
          eh => hwi_h => up.pair_t_elim({Hp.V.img(x, m, cm) == True{} : Bool},
            {Hp.V.tm(nx, x, m, cm, 0n) == Some{ml} : Maybe<&2, Bk.Term>} & {Hp.ImgOK.within(Hp.V.cells(nx, m, cm), x) == True{} : Bool}, Res, rm,
            hm => rm2 => up.pair_elim({Hp.V.tm(nx, x, m, cm, 0n) == Some{ml} : Maybe<&2, Bk.Term>},
              {Hp.ImgOK.within(Hp.V.cells(nx, m, cm), x) == True{} : Bool}, Res, rm2,
              em => hwi_m => (hp, ((hh, (up.v_is_of(Hp.V.at(x, st, ch, 0n), h, eh), hwi_h)),
                (hm, (up.v_is_of(Hp.V.at(x, st, cm, 0n), ml, em), hwi_m))))))))))

# Lab / Mat name equality (up.name_eq_iff, up.mat_name_eq_const)
# --------------------------------------------------------------

def up.v_keep_some(z: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {Hp.V.keep(z, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {r == Some{t} : Maybe<&2, Bk.Term>}:
  match z r:
    case False{} Some{+u}:
      K.bool.case(Hp.V.chk(x, m, c, d, u), {Some{u} == Some{t} : Maybe<&2, Bk.Term>},
        hc => {(%hc :
          {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e) : {Some{u} == Some{t} : Maybe<&2, Bk.Term>}},
        hnc => Empty.absurd({Some{u} == Some{t} : Maybe<&2, Bk.Term>}, up.none_some(Bk.Term, t,
          {(%hnc :
            {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e) : {None{} == Some{t} : Maybe<&2, Bk.Term>}})))
    case False{} None{}:
      Empty.absurd({None{} == Some{t} : Maybe<&2, Bk.Term>}, up.none_some(Bk.Term, t, e))
    case True{} _:
      Empty.absurd({r == Some{t} : Maybe<&2, Bk.Term>}, up.none_some(Bk.Term, t, e))

def up.lab_name_or(z: Bk.Term, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match z:
    case Bk.Term.Lab{k}:
      k
    case _:
      d

def up.mat_name_or(z: Bk.Term, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match z:
    case Bk.Term.Mat{k, _, _}:
      k
    case _:
      d

def up.v_lab_inv(r: Maybe<&2, List<&2, Word(8n)>>, +j: List<&2, Word(8n)>,
  +e: {Hp.V.lab(r) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>}) -> {r == Some{j} : Maybe<&2, List<&2, Word(8n)>>}:
  match r:
    case Some{+k}:
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, z => Some{z}, k, j,
        Equal.cong(Bk.Term, List<&2, Word(8n)>, z => up.lab_name_or(z, j), Bk.Term.Lab{k}, Bk.Term.Lab{j},
          RN.nth.some_eq(Bk.Term, Bk.Term.Lab{k}, Bk.Term.Lab{j}, e)))
    case None{}:
      Empty.absurd({None{} == Some{j} : Maybe<&2, List<&2, Word(8n)>>}, up.none_some(Bk.Term, Bk.Term.Lab{j}, e))

def up.v_mat_inv_n(n: Maybe<&2, List<&2, Word(8n)>>, +a: Bk.Term, +b: Bk.Term,
  +k: List<&2, Word(8n)>, +h: Bk.Term, +ml: Bk.Term,
  +e2: {Hp.V.mat(n, Some{a}, Some{b}) == Some{Bk.Term.Mat{k, h, ml}} : Maybe<&2, Bk.Term>}) ->
  {n == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match n:
    case Some{+kn}:
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, z => Some{z}, kn, k,
        Equal.cong(Bk.Term, List<&2, Word(8n)>, z => up.mat_name_or(z, k), Bk.Term.Mat{kn, a, b}, Bk.Term.Mat{k, h, ml},
          RN.nth.some_eq(Bk.Term, Bk.Term.Mat{kn, a, b}, Bk.Term.Mat{k, h, ml}, e2)))
    case None{}:
      Empty.absurd({None{} == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, up.none_some(Bk.Term, Bk.Term.Mat{k, h, ml}, e2))

def up.v_mat_inv_aux(r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>, +m: Cr.Cir.Cells, +p: U32,
  +n: Maybe<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +h: Bk.Term, +ml: Bk.Term,
  +e: {Hp.V.aux(m, p, Mc.T.pair(), r1, r2, a => b => Hp.V.mat(n, Some{a}, Some{b})) == Some{Bk.Term.Mat{k, h, ml}} : Maybe<&2, Bk.Term>}) ->
  {n == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match r1 r2:
    case Some{+a} Some{+b}:
      K.bool.case(Hp.V.aux.chk(m, p, Mc.T.pair()), {n == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
        hc => up.v_mat_inv_n(n, a, b, k, h, ml,
          {(%hc :
            {Bool.pick(Maybe<&2, Bk.Term>, _, Hp.V.mat(n, Some{a}, Some{b}), None{}) == Some{Bk.Term.Mat{k, h, ml}} : Maybe<&2, Bk.Term>}; e) :
            {Hp.V.mat(n, Some{a}, Some{b}) == Some{Bk.Term.Mat{k, h, ml}} : Maybe<&2, Bk.Term>}}),
        hnc => Empty.absurd({n == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, up.none_some(Bk.Term, Bk.Term.Mat{k, h, ml},
          {(%hnc :
            {Bool.pick(Maybe<&2, Bk.Term>, _, Hp.V.mat(n, Some{a}, Some{b}), None{}) == Some{Bk.Term.Mat{k, h, ml}} : Maybe<&2, Bk.Term>}; e) :
            {None{} == Some{Bk.Term.Mat{k, h, ml}} : Maybe<&2, Bk.Term>}})))
    case None{} _:
      Empty.absurd({n == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, up.none_some(Bk.Term, Bk.Term.Mat{k, h, ml}, e))
    case Some{_} None{}:
      Empty.absurd({n == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, up.none_some(Bk.Term, Bk.Term.Mat{k, h, ml}, e))

def up.v_lab_name.go(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +j: List<&2, Word(8n)>,
  +etgn: {U32.to_nat(Hp.Tg(m, c)) == 13n : Nat},
  +etm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{j} : Maybe<&2, List<&2, Word(8n)>>}:
  match g:
    case 0n:
      Empty.absurd({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{j} : Maybe<&2, List<&2, Word(8n)>>}, up.none_some(Bk.Term, Bk.Term.Lab{j}, etm))
    case 1n:
      +eb = up.v_keep_some(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
        e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, c, 0n, Bk.Term.Lab{j}, etm)
      +eb2 = {(%etgn : {Hp.V.build(_, x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>}; eb) :
        {Hp.V.lab(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c))) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>}}
      up.v_lab_inv(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), j, eb2)
    case 2n++f2:
      +p = Hp.Fd(3n, m, c)
      +eb = up.v_keep_some(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
        e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f2, x, m, p, e),
        tg => d1 => d2 => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), k)),
        x, m, c, 0n, Bk.Term.Lab{j}, etm)
      +eb2 = {(%etgn : {Hp.V.build(_, x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
        e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f2, x, m, p, e),
        tg => d1 => d2 => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), k)) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>}; eb) :
        {Hp.V.lab(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c))) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>}}
      up.v_lab_inv(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), j, eb2)

def up.v_lab_name(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +j: List<&2, Word(8n)>,
  +etm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{j} : Maybe<&2, List<&2, Word(8n)>>} &
  {Hp.Fd(2n, m, c) == Mc.Img.id(Hp.Cx.ks(x), j, 0) : U32}:
  +etg_of = Hp.view.tag(g, x, m, c, 0n, Bk.Term.Lab{j}, etm)
  +etg = K.bool.case(U32.is_le(19, Hp.Tg(m, c)) && U32.is_le(Hp.Tg(m, c), 22), {Hp.Tg(m, c) == 13 : U32},
    ht => (
      +e10 = {(%ht : {Bool.pick(U32, _, 10, Hp.Tg(m, c)) == 13 : U32}; etg_of) : {10 == 13 : U32}}
      K.bool.ff({Hp.Tg(m, c) == 13 : U32}, Equal.cong(U32, Bool, z => U32.is_eq(z, 13), 10, 13, e10))),
    hf => {(%hf : {Bool.pick(U32, _, 10, Hp.Tg(m, c)) == 13 : U32}; etg_of) : {Hp.Tg(m, c) == 13 : U32}})
  +etgn = Equal.cong(U32, Nat, z => U32.to_nat(z), Hp.Tg(m, c), 13, etg)
  +hleaf = up.chk_leaf(x, m, c, 0n, Bk.Term.Lab{j}, Hp.view.chk(g, x, m, c, 0n, Bk.Term.Lab{j}, etm))
  +eid = up.u32_eq_ok(Hp.Fd(2n, m, c), Mc.Img.id(Hp.Cx.ks(x), j, 0), hleaf)
  (up.v_lab_name.go(g, x, m, c, j, etgn, etm), eid)

def up.v_mat_name.go(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +ml: Bk.Term,
  +etg: {Hp.Tg(m, c) == 14 : U32}, +etgn: {U32.to_nat(Hp.Tg(m, c)) == 14n : Nat},
  +etm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Mat{k, h, ml}} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match g:
    case 0n:
      Empty.absurd({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, up.none_some(Bk.Term, Bk.Term.Mat{k, h, ml}, etm))
    case 1n:
      +haux = {(%Equal.sym(U32, Hp.Tg(m, c), 14, etg) : {Hp.V.has_aux(_) == True{} : Bool}; {==}) : {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool}}
      Empty.absurd({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, Hp.view.aux_deep(x, m, c, 0n, Bk.Term.Mat{k, h, ml}, etm, haux))
    case 2n++f2:
      +p = Hp.Fd(3n, m, c)
      +eb = up.v_keep_some(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
        e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f2, x, m, p, e),
        tg => d1 => d2 => f => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), f)),
        x, m, c, 0n, Bk.Term.Mat{k, h, ml}, etm)
      +eb2 = {(%etgn : {Hp.V.build(_, x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
        e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f2, x, m, p, e),
        tg => d1 => d2 => f => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), f)) == Some{Bk.Term.Mat{k, h, ml}} : Maybe<&2, Bk.Term>}; eb) :
        {Hp.V.aux(m, p, Mc.T.pair(), Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), 0n), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), 0n),
          a => b => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{a}, Some{b})) == Some{Bk.Term.Mat{k, h, ml}} : Maybe<&2, Bk.Term>}}
      up.v_mat_inv_aux(Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), 0n), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), 0n),
        m, p, Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), k, h, ml, eb2)

def up.v_mat_name(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +ml: Bk.Term,
  +etm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Mat{k, h, ml}} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>} &
  {Hp.Fd(2n, m, c) == Mc.Img.id(Hp.Cx.ks(x), k, 0) : U32}:
  +etg_of = Hp.view.tag(g, x, m, c, 0n, Bk.Term.Mat{k, h, ml}, etm)
  +etg = K.bool.case(U32.is_le(19, Hp.Tg(m, c)) && U32.is_le(Hp.Tg(m, c), 22), {Hp.Tg(m, c) == 14 : U32},
    ht => (
      +e10 = {(%ht : {Bool.pick(U32, _, 10, Hp.Tg(m, c)) == 14 : U32}; etg_of) : {10 == 14 : U32}}
      K.bool.ff({Hp.Tg(m, c) == 14 : U32}, Equal.cong(U32, Bool, z => U32.is_eq(z, 14), 10, 14, e10))),
    hf => {(%hf : {Bool.pick(U32, _, 10, Hp.Tg(m, c)) == 14 : U32}; etg_of) : {Hp.Tg(m, c) == 14 : U32}})
  +etgn = Equal.cong(U32, Nat, z => U32.to_nat(z), Hp.Tg(m, c), 14, etg)
  +hleaf = up.chk_leaf(x, m, c, 0n, Bk.Term.Mat{k, h, ml}, Hp.view.chk(g, x, m, c, 0n, Bk.Term.Mat{k, h, ml}, etm))
  +eid = up.u32_eq_ok(Hp.Fd(2n, m, c), Mc.Img.id(Hp.Cx.ks(x), k, 0), hleaf)
  (up.v_mat_name.go(g, x, m, c, k, h, ml, etg, etgn, etm), eid)

def up.name_eq_iff(+ks: List<&2, List<&2, Word(8n)>>, +i1: U32, +i2: U32,
  +k1: List<&2, Word(8n)>, +k2: List<&2, Word(8n)>,
  +en1: {Hp.V.name(ks, i1) == Some{k1} : Maybe<&2, List<&2, Word(8n)>>},
  +ei1: {i1 == Mc.Img.id(ks, k1, 0) : U32},
  +en2: {Hp.V.name(ks, i2) == Some{k2} : Maybe<&2, List<&2, Word(8n)>>},
  +ei2: {i2 == Mc.Img.id(ks, k2, 0) : U32}) ->
  {U32.is_eq(i1, i2) == Sd.Name.is_eq(k1, k2) : Bool}:
  K.bool.case(U32.is_eq(i1, i2), {U32.is_eq(i1, i2) == Sd.Name.is_eq(k1, k2) : Bool},
    ht => (
      +ei = up.u32_eq_ok(i1, i2, ht)
      +ek = RN.nth.some_eq(List<&2, Word(8n)>, k1, k2,
        Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Some{k1}, Hp.V.name(ks, i1), Some{k2},
          Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(ks, i1), Some{k1}, en1),
          Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(ks, i1), Hp.V.name(ks, i2), Some{k2},
            Equal.cong(U32, Maybe<&2, List<&2, Word(8n)>>, z => Hp.V.name(ks, z), i1, i2, ei), en2)))
      Equal.trans(Bool, U32.is_eq(i1, i2), True{}, Sd.Name.is_eq(k1, k2), ht,
        Equal.sym(Bool, Sd.Name.is_eq(k1, k2), True{},
          (%ek : {Sd.Name.is_eq(k1, _) == True{} : Bool}; up.name_eq_refl(k1))))),
    hf => K.bool.case(Sd.Name.is_eq(k1, k2), {U32.is_eq(i1, i2) == Sd.Name.is_eq(k1, k2) : Bool},
      hnt => (
        +ek = up.name_eq_ok(k1, k2, hnt)
        +ei = Equal.trans(U32, i1, Mc.Img.id(ks, k1, 0), i2, ei1,
          Equal.trans(U32, Mc.Img.id(ks, k1, 0), Mc.Img.id(ks, k2, 0), i2,
            Equal.cong(List<&2, Word(8n)>, U32, z => Mc.Img.id(ks, z, 0), k1, k2, ek),
            Equal.sym(U32, i2, Mc.Img.id(ks, k2, 0), ei2)))
        K.bool.tf2({U32.is_eq(i1, i2) == Sd.Name.is_eq(k1, k2) : Bool}, U32.is_eq(i1, i2),
          (%ei : {U32.is_eq(i1, _) == True{} : Bool}; up.u32_eq_refl(i1)), hf)),
      hnf => Equal.trans(Bool, U32.is_eq(i1, i2), False{}, Sd.Name.is_eq(k1, k2), hf,
        Equal.sym(Bool, Sd.Name.is_eq(k1, k2), False{}, hnf))))

def up.mat_name_eq_const(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +tc: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +ml: Bk.Term,
  +id: U32, +k0: List<&2, Word(8n)>,
  +etm: {Hp.V.tm(g, x, m, tc, 0n) == Some{Bk.Term.Mat{k, h, ml}} : Maybe<&2, Bk.Term>},
  +hlab: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, id, k0) == True{} : Bool}) ->
  {U32.is_eq(Hp.Fd(2n, m, tc), id) == Sd.Name.is_eq(k, k0) : Bool}:
  up.pair_elim({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, tc)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
    {Hp.Fd(2n, m, tc) == Mc.Img.id(Hp.Cx.ks(x), k, 0) : U32},
    {U32.is_eq(Hp.Fd(2n, m, tc), id) == Sd.Name.is_eq(k, k0) : Bool},
    up.v_mat_name(g, x, m, tc, k, h, ml, etm),
    emn1 => emn2 => (
      +ef2_lab = up.u32_eq_ok(Hp.Fd(2n, m, Mc.I.lab(id)), id,
        K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(id)), id), Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.lab(id), Bk.Term.Lab{k0}), hlab))
      +hat = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(id)), id), Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.lab(id), Bk.Term.Lab{k0}), hlab)
      +hvis = K.bool.and_r(Hp.Fl(m, Mc.I.lab(id), Mc.F.static()), Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.lab(id), 0n), Bk.Term.Lab{k0}),
        K.bool.and_l(Hp.Fl(m, Mc.I.lab(id), Mc.F.static()) && Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.lab(id), 0n), Bk.Term.Lab{k0}),
          Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), m, Mc.I.lab(id)), x), hat))
      up.pair_elim({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, Mc.I.lab(id))) == Some{k0} : Maybe<&2, List<&2, Word(8n)>>},
        {Hp.Fd(2n, m, Mc.I.lab(id)) == Mc.Img.id(Hp.Cx.ks(x), k0, 0) : U32},
        {U32.is_eq(Hp.Fd(2n, m, tc), id) == Sd.Name.is_eq(k, k0) : Bool},
        up.v_lab_name(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.lab(id), k0, up.v_is_some(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.lab(id), 0n), Bk.Term.Lab{k0}, hvis)),
        eln1 => eln2 => (
          +en2 = {(%ef2_lab : {Hp.V.name(Hp.Cx.ks(x), _) == Some{k0} : Maybe<&2, List<&2, Word(8n)>>}; eln1) :
            {Hp.V.name(Hp.Cx.ks(x), id) == Some{k0} : Maybe<&2, List<&2, Word(8n)>>}}
          +ei2 = Equal.trans(U32, id, Hp.Fd(2n, m, Mc.I.lab(id)), Mc.Img.id(Hp.Cx.ks(x), k0, 0),
            Equal.sym(U32, Hp.Fd(2n, m, Mc.I.lab(id)), id, ef2_lab), eln2)
          up.name_eq_iff(Hp.Cx.ks(x), Hp.Fd(2n, m, tc), id, k, k0, emn1, emn2, en2, ei2)))))

# Static image roots (fixed labels, constants, byte cache)
# --------------------------------------------------------

def up.img_at_fv_zero(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +etm: {Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +h0: {Hp.Fv(m, c) == 0 : U32}) ->
  {Hp.V.rc(U32.to_nat(Hp.Cx.im(x)), m, c, 0n) == True{} : Bool}:
  Hp.view.rc_fv(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n, 0n, t,
    (%Equal.sym(U32, Hp.Fv(m, c), 0, h0) : {U32.is_lt(_, 524287) == True{} : Bool}; {==}),
    (%Equal.sym(U32, Hp.Fv(m, c), 0, h0) : {Nat.is_le(U32.to_nat(_), 0n) == True{} : Bool}; {==}), etm)

def up.img_at_root(+x: Hp.Cx, +sw: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +t: Bk.Term,
  +hs: {Hp.H(x, sw, L, rs, fs, chs) == True{} : Bool},
  +hat: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(sw), c, t) == True{} : Bool},
  +hfv0: {Hp.Fv(Lg.St.cells(sw), c) == 0 : U32}) ->
  {Hp.H(x, sw, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs) == True{} : Bool}:
  +m = Lg.St.cells(sw)
  +im = Hp.Cx.im(x)
  +nim = U32.to_nat(im)
  +nnx = U32.to_nat(Lg.St.next(sw))
  +hfix = up.h_fix(x, sw, L, rs, fs, chs, hs)
  +h307 = up.imgok_im_ge(x, m, up.fix_imgok(x, sw, hfix))
  +hle = N.le_trans(nim, U32.to_nat(Hp.Cx.fi(x)), nnx,
    N.le_trans(nim, 1n+nim, U32.to_nat(Hp.Cx.fi(x)), N.le_succ(nim, nim, N.le_refl(nim)),
      Z.lt.of(im, Hp.Cx.fi(x), up.fix_im_lt_fi(x, sw, hfix))),
    Z.le.of(Hp.Cx.fi(x), Lg.St.next(sw), up.fix_fi_le_nx(x, sw, hfix)))
  +hst = K.bool.and_l(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t),
    K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(nim, m, c), x), hat))
  +hvis0 = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t),
    K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(nim, m, c), x), hat))
  +hwi0 = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(nim, m, c), x), hat)
  +etm0 = up.v_is_some(Hp.V.tm(nim, x, m, c, 0n), t, hvis0)
  +esum = Equal.trans(Nat, Nat.add(nim, Nat.sub(nnx, nim)), Nat.add(Nat.sub(nnx, nim), nim), nnx,
    Z.add.comm(nim, Nat.sub(nnx, nim)), Z.sub.add(nnx, nim, hle))
  +etm = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(nnx, x, m, c, 0n), Hp.V.tm(Nat.add(nim, Nat.sub(nnx, nim)), x, m, c, 0n), Some{t},
    Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m, c, 0n), nnx, Nat.add(nim, Nat.sub(nnx, nim)), Equal.sym(Nat, Nat.add(nim, Nat.sub(nnx, nim)), nnx, esum)),
    Hp.view.more(nim, Nat.sub(nnx, nim), x, m, c, 0n, t, etm0))
  +hrc0 = up.img_at_fv_zero(x, m, c, t, etm0, hfv0)
  +hrc = {(%esum : {Hp.V.rc(_, m, c, 0n) == True{} : Bool}; Hp.view.rc_more(nim, Nat.sub(nnx, nim), m, c, 0n, hrc0)) : {Hp.V.rc(nnx, m, c, 0n) == True{} : Bool}}
  +ecells = RP.pr.vcells_le(nim, nnx, x, m, c, 0n, t, hle, etm0)
  +hwi = {(%Equal.sym(List<&2, U32>, Hp.V.cells(nnx, m, c), Hp.V.cells(nim, m, c), ecells) : {Hp.ImgOK.within(_, x) == True{} : Bool}; hwi0) :
    {Hp.ImgOK.within(Hp.V.cells(nnx, m, c), x) == True{} : Bool}}
  hn1_pos = up.nat_case_pos(nim, &f:Nat -> {nim == 1n+f : Nat},
    ez => Empty.absurd(&f:Nat -> {nim == 1n+f : Nat}, up.none_some(Bk.Term, t, {(%ez : {Hp.V.tm(_, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}; etm0) : {None{} == Some{t} : Maybe<&2, Bk.Term>}})),
    f => ef => (f, ef))
  +hc_in = up.img_keep_head_in(x, nim, m, c, hwi0, hn1_pos)
  +himg = K.bool.and_i(Bool.not(U32.is_zero(c)) && U32.is_le(c, im), Hp.Fl(m, c, Mc.F.static()), up.img_in_nz_le(x, c, h307, hc_in), hst)
  +hall_st = up.v_all_static_cells(nnx, x, m, c, 0n, t, hst, etm)
  +hall_in = up.img_within_all_in(Hp.V.cells(nnx, m, c), x, sw, L, h307, hwi, hall_st)
  +hheld = K.bool.and_i(Hp.V.is(Hp.V.at(x, sw, c, 0n), t), Hp.V.rc(nnx, m, c, 0n), up.v_is_of(Hp.V.at(x, sw, c, 0n), t, etm), hrc)
  Hp.h.static_root(x, sw, L, rs, fs, chs, c, 0n, t, hs,
    K.bool.and_i(Hp.V.img(x, m, c) && Hp.V.held.at(x, sw, c, 0n, t), Hp.V.all.in(Hp.V.cells(nnx, m, c), x, sw, L),
      K.bool.and_i(Hp.V.img(x, m, c), Hp.V.held.at(x, sw, c, 0n, t), himg, hheld), hall_in))

def up.fv_zero_of_mask0(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +g: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +htg_nz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
  +hm0: {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32}) -> {Hp.Fv(m, c) == 0 : U32}:
  +hfv_ok = up.chk_fv(x, m, c, 0n, t, Hp.view.chk(g, x, m, c, 0n, t, etm))
  +hfv_eq = {(%htg_nz :
    {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c))),
      U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c))) == True{} : Bool}; hfv_ok) :
    {U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c)) == True{} : Bool}}
  +ekids = Equal.cong(U32, U32, z => U32.max(Bool.pick(U32, U32.is_zero(U32.and(z, 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
    Bool.pick(U32, U32.is_zero(U32.and(z, 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n))))),
    Hs.Tbl.mask(Hp.Tg(m, c)), 0, hm0)
  Equal.trans(U32, Hp.Fv(m, c), Hp.V.fv.kids(m, c), 0, up.u32_eq_ok(Hp.Fv(m, c), Hp.V.fv.kids(m, c), hfv_eq), ekids)

def up.fv_zero_lab(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +g: Nat, +k: List<&2, Word(8n)>,
  +etm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}) -> {Hp.Fv(m, c) == 0 : U32}:
  +etg_of = Hp.view.tag(g, x, m, c, 0n, Bk.Term.Lab{k}, etm)
  +etg = K.bool.case(U32.is_le(19, Hp.Tg(m, c)) && U32.is_le(Hp.Tg(m, c), 22), {Hp.Tg(m, c) == 13 : U32},
    ht => (
      +e10 = {(%ht : {Bool.pick(U32, _, 10, Hp.Tg(m, c)) == 13 : U32}; etg_of) : {10 == 13 : U32}}
      K.bool.ff({Hp.Tg(m, c) == 13 : U32}, Equal.cong(U32, Bool, z => U32.is_eq(z, 13), 10, 13, e10))),
    hf => {(%hf : {Bool.pick(U32, _, 10, Hp.Tg(m, c)) == 13 : U32}; etg_of) : {Hp.Tg(m, c) == 13 : U32}})
  up.fv_zero_of_mask0(x, m, c, g, Bk.Term.Lab{k}, etm,
    Equal.cong(U32, Bool, z => U32.is_zero(z), Hp.Tg(m, c), 13, etg),
    Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), 13, etg))

def up.no_var(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{_}:
      True{}
    case Bk.Term.Tup{_, a, b}:
      up.no_var(a) && up.no_var(b)
    case _:
      False{}

def up.v_tag_of_eq(+tg: U32, +k: U32, +hk: {U32.is_eq(k, 10) == False{} : Bool},
  +e: {Hp.V.tag.of(tg) == k : U32}) -> {tg == k : U32}:
  K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22), {tg == k : U32},
    ht => (
      +e10 = {(%ht : {Bool.pick(U32, _, 10, tg) == k : U32}; e) : {10 == k : U32}}
      K.bool.tf2({tg == k : U32}, U32.is_eq(k, 10),
        (%e10 : {U32.is_eq(_, 10) == True{} : Bool}; {==}), hk)),
    hf => {(%hf : {Bool.pick(U32, _, 10, tg) == k : U32}; e) : {tg == k : U32}})

def up.nat_not_19_22(n: Nat, +h19: {Nat.is_le(19n, n) == True{} : Bool}, +h22: {Nat.is_le(n, 22n) == True{} : Bool},
  +hn19: {Nat.is_eq(n, 19n) == False{} : Bool}, +hn20: {Nat.is_eq(n, 20n) == False{} : Bool},
  +hn21: {Nat.is_eq(n, 21n) == False{} : Bool}, +hn22: {Nat.is_eq(n, 22n) == False{} : Bool}) -> Empty:
  match n:
    case 19n:
      K.bool.tf(Empty, hn19)
    case 20n:
      K.bool.tf(Empty, hn20)
    case 21n:
      K.bool.tf(Empty, hn21)
    case 22n:
      K.bool.tf(Empty, hn22)
    case 23n+_:
      K.bool.ff(Empty, h22)
    case 0n:
      K.bool.ff(Empty, h19)
    case 1n:
      K.bool.ff(Empty, h19)
    case 2n:
      K.bool.ff(Empty, h19)
    case 3n:
      K.bool.ff(Empty, h19)
    case 4n:
      K.bool.ff(Empty, h19)
    case 5n:
      K.bool.ff(Empty, h19)
    case 6n:
      K.bool.ff(Empty, h19)
    case 7n:
      K.bool.ff(Empty, h19)
    case 8n:
      K.bool.ff(Empty, h19)
    case 9n:
      K.bool.ff(Empty, h19)
    case 10n:
      K.bool.ff(Empty, h19)
    case 11n:
      K.bool.ff(Empty, h19)
    case 12n:
      K.bool.ff(Empty, h19)
    case 13n:
      K.bool.ff(Empty, h19)
    case 14n:
      K.bool.ff(Empty, h19)
    case 15n:
      K.bool.ff(Empty, h19)
    case 16n:
      K.bool.ff(Empty, h19)
    case 17n:
      K.bool.ff(Empty, h19)
    case 18n:
      K.bool.ff(Empty, h19)

def up.u32_ne_to_nat(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == False{} : Bool}) ->
  {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool}:
  K.bool.case(Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool},
    ht => (
      +eu = up.u32_eq_of_nat_eq(a, b, K.nat.is_eq_ok(U32.to_nat(a), U32.to_nat(b), ht))
      K.bool.tf2({Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool}, U32.is_eq(a, b),
        (%eu : {U32.is_eq(a, _) == True{} : Bool}; up.u32_eq_refl(a)), h)),
    hf => hf)

def up.u32_not_19_22(+tg: U32, +h: {U32.is_le(19, tg) && U32.is_le(tg, 22) == True{} : Bool},
  +hn19: {U32.is_eq(tg, 19) == False{} : Bool}, +hn20: {U32.is_eq(tg, 20) == False{} : Bool},
  +hn21: {U32.is_eq(tg, 21) == False{} : Bool}, +hn22: {U32.is_eq(tg, 22) == False{} : Bool}) -> Empty:
  up.nat_not_19_22(U32.to_nat(tg),
    up.fromT(Nat.is_le(19n, U32.to_nat(tg)), Z.le.of(19, tg, K.bool.and_l(U32.is_le(19, tg), U32.is_le(tg, 22), h))),
    up.fromT(Nat.is_le(U32.to_nat(tg), 22n), Z.le.of(tg, 22, K.bool.and_r(U32.is_le(19, tg), U32.is_le(tg, 22), h))),
    up.u32_ne_to_nat(tg, 19, hn19), up.u32_ne_to_nat(tg, 20, hn20), up.u32_ne_to_nat(tg, 21, hn21), up.u32_ne_to_nat(tg, 22, hn22))

def up.fv_zero_con_step(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32,
  +q: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +e22: {Hp.Tg(m, c) == 22 : U32},
  +hfv_ok: {Hp.V.fv.ok(m, c) == True{} : Bool},
  +hnv: {up.no_var(Bk.Term.Tup{q, a, b}) == True{} : Bool},
  p: &hd:Bk.Term -> &tl:Bk.Term -> Pair({Bk.Term.Tup{q, a, b} == Hp.V.con(hd, tl) : Bk.Term},
    Pair({Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), 0n) == Some{hd} : Maybe<&2, Bk.Term>},
      {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 0n) == Some{tl} : Maybe<&2, Bk.Term>})),
  ih1: @+c2: U32 -> @+t2: Bk.Term -> @+e2: {Hp.V.tm(f, x, m, c2, 0n) == Some{t2} : Maybe<&2, Bk.Term>} ->
    @+hnv2: {up.no_var(t2) == True{} : Bool} -> {Hp.Fv(m, c2) == 0 : U32},
  ih2: @+c2: U32 -> @+t2: Bk.Term -> @+e2: {Hp.V.tm(f, x, m, c2, 0n) == Some{t2} : Maybe<&2, Bk.Term>} ->
    @+hnv2: {up.no_var(t2) == True{} : Bool} -> {Hp.Fv(m, c2) == 0 : U32}) ->
  {Hp.Fv(m, c) == 0 : U32}:
  match p:
    case Tuple{+hd, p1}:
      match p1:
        case Tuple{+tl, p2}:
          up.pair_t_elim({Bk.Term.Tup{q, a, b} == Hp.V.con(hd, tl) : Bk.Term},
            Pair({Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), 0n) == Some{hd} : Maybe<&2, Bk.Term>},
              {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 0n) == Some{tl} : Maybe<&2, Bk.Term>}),
            {Hp.Fv(m, c) == 0 : U32}, p2,
            ec => p3 => up.pair_elim({Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), 0n) == Some{hd} : Maybe<&2, Bk.Term>},
              {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 0n) == Some{tl} : Maybe<&2, Bk.Term>},
              {Hp.Fv(m, c) == 0 : U32}, p3,
              ehd => etl => (
                +hnv_con = {(%ec : {up.no_var(_) == True{} : Bool}; hnv) :
                  {up.no_var(hd) && (up.no_var(tl) && True{}) == True{} : Bool}}
                +hhd = K.bool.and_l(up.no_var(hd), up.no_var(tl) && True{}, hnv_con)
                +htl = K.bool.and_l(up.no_var(tl), True{}, K.bool.and_r(up.no_var(hd), up.no_var(tl) && True{}, hnv_con))
                +efvh = ih1(Hp.Fd(2n, m, c), hd, ehd, hhd)
                +efvt = ih2(Hp.Fd(3n, m, c), tl, etl, htl)
                +hfv_eq = {(%e22 : {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c))),
                  U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c))) == True{} : Bool}; hfv_ok) : {U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c)) == True{} : Bool}}
                +ekids = Equal.trans(U32, Hp.V.fv.kids(m, c), U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), 0), Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), 0)), 0,
                  Equal.cong(U32, U32, z => U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(z), 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(z, 2n)))),
                    Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(z), 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(z, 3n))))), Hp.Tg(m, c), 22, e22),
                  (%Equal.sym(U32, Hp.Fv(m, Hp.Fd(2n, m, c)), 0, efvh) : {U32.max(Mc.Img.down(_, 0), Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), 0)) == 0 : U32};
                   %Equal.sym(U32, Hp.Fv(m, Hp.Fd(3n, m, c)), 0, efvt) : {U32.max(Mc.Img.down(0, 0), Mc.Img.down(_, 0)) == 0 : U32}; {==}))
                Equal.trans(U32, Hp.Fv(m, c), Hp.V.fv.kids(m, c), 0, up.u32_eq_ok(Hp.Fv(m, c), Hp.V.fv.kids(m, c), hfv_eq), ekids))))

def up.fv_zero_of_no_var(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +etm: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +hnv: {up.no_var(t) == True{} : Bool}) -> {Hp.Fv(m, c) == 0 : U32}:
  match g t:
    case 0n _:
      Empty.absurd({Hp.Fv(m, c) == 0 : U32}, up.none_some(Bk.Term, t, etm))
    case 1n+f Bk.Term.Lab{+k}:
      up.fv_zero_lab(x, m, c, 1n+f, k, etm)
    case 1n+f Bk.Term.Tup{+q, +a, +b}:
      +ha = K.bool.and_l(up.no_var(a), up.no_var(b), hnv)
      +hb = K.bool.and_r(up.no_var(a), up.no_var(b), hnv)
      +etg_of = Hp.view.tag(1n+f, x, m, c, 0n, Bk.Term.Tup{q, a, b}, etm)
      +tg = Hp.Tg(m, c)
      +hfv_ok = up.chk_fv(x, m, c, 0n, Bk.Term.Tup{q, a, b}, Hp.view.chk(1n+f, x, m, c, 0n, Bk.Term.Tup{q, a, b}, etm))
      K.bool.case(U32.is_eq(tg, 19), {Hp.Fv(m, c) == 0 : U32},
        h19 => (
          +e19 = up.u32_eq_ok(tg, 19, h19)
          up.fv_zero_of_mask0(x, m, c, 1n+f, Bk.Term.Tup{q, a, b}, etm,
            Equal.cong(U32, Bool, z => U32.is_zero(z), tg, 19, e19), Equal.cong(U32, U32, z => Hs.Tbl.mask(z), tg, 19, e19))),
        hn19 => K.bool.case(U32.is_eq(tg, 20), {Hp.Fv(m, c) == 0 : U32},
          h20 => (
            +e20 = up.u32_eq_ok(tg, 20, h20)
            up.fv_zero_of_mask0(x, m, c, 1n+f, Bk.Term.Tup{q, a, b}, etm,
              Equal.cong(U32, Bool, z => U32.is_zero(z), tg, 20, e20), Equal.cong(U32, U32, z => Hs.Tbl.mask(z), tg, 20, e20))),
          hn20 => K.bool.case(U32.is_eq(tg, 21), {Hp.Fv(m, c) == 0 : U32},
            h21 => (
              +e21 = up.u32_eq_ok(tg, 21, h21)
              up.fv_zero_of_mask0(x, m, c, 1n+f, Bk.Term.Tup{q, a, b}, etm,
                Equal.cong(U32, Bool, z => U32.is_zero(z), tg, 21, e21), Equal.cong(U32, U32, z => Hs.Tbl.mask(z), tg, 21, e21))),
            hn21 => K.bool.case(U32.is_eq(tg, 22), {Hp.Fv(m, c) == 0 : U32},
              h22 => (
                +e22 = up.u32_eq_ok(tg, 22, h22)
                up.fv_zero_con_step(f, x, m, c, q, a, b, e22, hfv_ok, hnv,
                  Hp.view.con(f, x, m, c, 0n, Bk.Term.Tup{q, a, b}, etm, e22),
                  c2 => t2 => e2 => hnv2 => up.fv_zero_of_no_var(f, x, m, c2, t2, e2, hnv2),
                  c2 => t2 => e2 => hnv2 => up.fv_zero_of_no_var(f, x, m, c2, t2, e2, hnv2))),
              hn22 => (
                +hnc = K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22), {U32.is_le(19, tg) && U32.is_le(tg, 22) == False{} : Bool},
                  ht => Empty.absurd({U32.is_le(19, tg) && U32.is_le(tg, 22) == False{} : Bool},
                    up.u32_not_19_22(tg, ht, hn19, hn20, hn21, hn22)),
                  hf => hf)
                +e10 = {(%hnc : {Bool.pick(U32, _, 10, tg) == 10 : U32}; etg_of) : {tg == 10 : U32}}
                +hbit2 = {(%Equal.sym(U32, tg, 10, e10) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}) : {U32.is_zero(U32.and(Hs.Tbl.mask(tg), 1)) == False{} : Bool}}
                +hbit3 = {(%Equal.sym(U32, tg, 10, e10) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}) : {U32.is_zero(U32.and(Hs.Tbl.mask(tg), 2)) == False{} : Bool}}
                +hd2 = {(%Equal.sym(U32, tg, 10, e10) : {Bool.not(U32.is_eq(_, Mc.T.con())) && True{} == True{} : Bool}; {==}) : {Bool.not(U32.is_eq(tg, Mc.T.con())) && True{} == True{} : Bool}}
                +hd3 = {(%Equal.sym(U32, tg, 10, e10) : {Bool.not(U32.is_eq(_, Mc.T.con())) && Bool.not(Hp.V.has_aux(_)) == True{} : Bool}; {==}) : {Bool.not(U32.is_eq(tg, Mc.T.con())) && Bool.not(Hp.V.has_aux(tg)) == True{} : Bool}}
                +ea = {(%e10 : {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Hs.Tbl.bind(_, 2n)) == Some{a} : Maybe<&2, Bk.Term>};
                  Hp.view.kid(f, x, m, c, 0n, 2n, Bk.Term.Tup{q, a, b}, etm, hbit2, hd2)) : {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), 0n) == Some{a} : Maybe<&2, Bk.Term>}}
                +eb = {(%e10 : {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Hs.Tbl.bind(_, 3n)) == Some{b} : Maybe<&2, Bk.Term>};
                  Hp.view.kid(f, x, m, c, 0n, 3n, Bk.Term.Tup{q, a, b}, etm, hbit3, hd3)) : {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 0n) == Some{b} : Maybe<&2, Bk.Term>}}
                +efva = up.fv_zero_of_no_var(f, x, m, Hp.Fd(2n, m, c), a, ea, ha)
                +efvb = up.fv_zero_of_no_var(f, x, m, Hp.Fd(3n, m, c), b, eb, hb)
                +hfv_eq = {(%e10 : {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c))),
                  U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c))) == True{} : Bool}; hfv_ok) : {U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c)) == True{} : Bool}}
                +ekids = Equal.trans(U32, Hp.V.fv.kids(m, c), U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), 0), Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), 0)), 0,
                  Equal.cong(U32, U32, z => U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(z), 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(z, 2n)))),
                    Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(z), 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(z, 3n))))), tg, 10, e10),
                  (%Equal.sym(U32, Hp.Fv(m, Hp.Fd(2n, m, c)), 0, efva) : {U32.max(Mc.Img.down(_, 0), Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), 0)) == 0 : U32};
                   %Equal.sym(U32, Hp.Fv(m, Hp.Fd(3n, m, c)), 0, efvb) : {U32.max(Mc.Img.down(0, 0), Mc.Img.down(_, 0)) == 0 : U32}; {==}))
                Equal.trans(U32, Hp.Fv(m, c), Hp.V.fv.kids(m, c), 0, up.u32_eq_ok(Hp.Fv(m, c), Hp.V.fv.kids(m, c), hfv_eq), ekids))))))
    case 1n+_ Bk.Term.Var{_}:
      K.bool.ff({Hp.Fv(m, c) == 0 : U32}, hnv)
    case 1n+_ Bk.Term.Ref{_}:
      K.bool.ff({Hp.Fv(m, c) == 0 : U32}, hnv)
    case 1n+_ Bk.Term.Ann{_, _}:
      K.bool.ff({Hp.Fv(m, c) == 0 : U32}, hnv)
    case 1n+_ Bk.Term.Let{_, _, _}:
      K.bool.ff({Hp.Fv(m, c) == 0 : U32}, hnv)
    case 1n+_ Bk.Term.Typ{_}:
      K.bool.ff({Hp.Fv(m, c) == 0 : U32}, hnv)
    case 1n+_ Bk.Term.Min{_, _}:
      K.bool.ff({Hp.Fv(m, c) == 0 : U32}, hnv)
    case 1n+_ Bk.Term.All{_, _, _}:
      K.bool.ff({Hp.Fv(m, c) == 0 : U32}, hnv)
    case 1n+_ Bk.Term.Lam{_, _}:
      K.bool.ff({Hp.Fv(m, c) == 0 : U32}, hnv)
    case 1n+_ Bk.Term.App{_, _, _}:
      K.bool.ff({Hp.Fv(m, c) == 0 : U32}, hnv)
    case 1n+_ Bk.Term.Sig{_, _, _}:
      K.bool.ff({Hp.Fv(m, c) == 0 : U32}, hnv)
    case 1n+_ Bk.Term.Prj{_}:
      K.bool.ff({Hp.Fv(m, c) == 0 : U32}, hnv)
    case 1n+_ Bk.Term.Enu{_}:
      K.bool.ff({Hp.Fv(m, c) == 0 : U32}, hnv)
    case 1n+_ Bk.Term.Mat{_, _, _}:
      K.bool.ff({Hp.Fv(m, c) == 0 : U32}, hnv)
    case 1n+_ Bk.Term.Efq{}:
      K.bool.ff({Hp.Fv(m, c) == 0 : U32}, hnv)
    case 1n+_ Bk.Term.Eql{_, _, _}:
      K.bool.ff({Hp.Fv(m, c) == 0 : U32}, hnv)
    case 1n+_ Bk.Term.Rfl{}:
      K.bool.ff({Hp.Fv(m, c) == 0 : U32}, hnv)
    case 1n+_ Bk.Term.Rwt{_, _, _}:
      K.bool.ff({Hp.Fv(m, c) == 0 : U32}, hnv)

def up.img_at_root_nv(+x: Hp.Cx, +sw: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +t: Bk.Term,
  +hs: {Hp.H(x, sw, L, rs, fs, chs) == True{} : Bool},
  +hat: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(sw), c, t) == True{} : Bool},
  +hnv: {up.no_var(t) == True{} : Bool}) ->
  {Hp.H(x, sw, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs) == True{} : Bool}:
  +m = Lg.St.cells(sw)
  +nim = U32.to_nat(Hp.Cx.im(x))
  +hvis = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t),
    K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(nim, m, c), x), hat))
  +etm = up.v_is_some(Hp.V.tm(nim, x, m, c, 0n), t, hvis)
  up.img_at_root(x, sw, L, rs, fs, chs, c, t, hs, hat, up.fv_zero_of_no_var(nim, x, m, c, t, etm, hnv))

# Fixed image cell extractors (from Hp.ImgOK.fixed)
# -------------------------------------------------

def up.fix_p25(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()) &&
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})) &&
    Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})) && Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) &&
    Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n)) == True{} : Bool}:
  +a1 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()) &&
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})) &&
    Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})) && Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) &&
    Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n)) && Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])) &&
    Hp.ImgOK.at(g, x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])) && Hp.ImgOK.at(g, x, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])),
    Hp.ImgOK.at(g, x, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), h)
  +a2 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()) &&
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})) &&
    Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})) && Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) &&
    Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n)) && Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])) &&
    Hp.ImgOK.at(g, x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), Hp.ImgOK.at(g, x, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), a1)
  +a3 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()) &&
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})) &&
    Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})) && Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) &&
    Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n)) && Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])),
    Hp.ImgOK.at(g, x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), a2)
  K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()) &&
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})) &&
    Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})) && Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) &&
    Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n)), Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), a3)

def up.fix_at_zero(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n)) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()) &&
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})) &&
    Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})) && Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})),
    Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n)), up.fix_p25(g, x, m, h))

def up.fix_p21(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()) &&
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})) &&
    Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})) && Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()) &&
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})) &&
    Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})) && Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})),
    Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n)), up.fix_p25(g, x, m, h))

def up.fix_at_wnil(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Hp.V.word(0n, 0)) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()) &&
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})) &&
    Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})),
    Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), up.fix_p21(g, x, m, h))

def up.fix_p20(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()) &&
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})) &&
    Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()) &&
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})) &&
    Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})),
    Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), up.fix_p21(g, x, m, h))

def up.fix_at_false(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()) &&
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})),
    Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})), up.fix_p20(g, x, m, h))

def up.fix_p19(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()) &&
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()) &&
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])) && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})),
    Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})), up.fix_p20(g, x, m, h))

def up.fix_at_true(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()) &&
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])),
    Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})), up.fix_p19(g, x, m, h))

def up.fix_p14(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) == True{} : Bool}:
  +a1 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()) &&
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])), Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})), up.fix_p19(g, x, m, h))
  +a2 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()) && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()),
    Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])), a1)
  +a3 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()), Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()), a2)
  +a4 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()),
    Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()), a3)
  K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()), Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()), a4)

def up.fix_lab_succ(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()),
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()), up.fix_p14(g, x, m, h))

def up.fix_p13(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()),
    Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()), up.fix_p14(g, x, m, h))

def up.fix_lab_zero(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()),
    Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()), up.fix_p13(g, x, m, h))

def up.fix_p12(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()),
    Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()), up.fix_p13(g, x, m, h))

def up.fix_lab_u32(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()),
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()), up.fix_p12(g, x, m, h))

def up.fix_p5(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) == True{} : Bool}:
  +a1 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()),
    Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()), up.fix_p12(g, x, m, h))
  +a2 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()), a1)
  +a3 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})),
    Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), a2)
  +a4 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()) && Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})),
    Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), a3)
  +a5 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()), Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), a4)
  +a6 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()),
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false()), a5)
  K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()), Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()), a6)

def up.fix_lab_wcon(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()),
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()), up.fix_p5(g, x, m, h))

def up.fix_lab_wnil(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()), Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()),
    K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
      Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()),
      Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()), up.fix_p5(g, x, m, h)))

def up.fix_lab_con(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) == True{} : Bool}:
  +p4 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()),
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()), up.fix_p5(g, x, m, h))
  K.bool.and_r(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()),
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()),
    K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
      Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()), Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()), p4))

def up.fix_lab_unit(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.fixed(g, x, m) == True{} : Bool}) ->
  {Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) == True{} : Bool}:
  +p4 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()),
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()), up.fix_p5(g, x, m, h))
  +p3 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()), Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()), p4)
  +p2 = K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()),
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()), p3)
  K.bool.and_l(Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()), Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()), p2)

def up.img_lab_root(+x: Hp.Cx, +sw: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +id: U32, +k: List<&2, Word(8n)>,
  +hs: {Hp.H(x, sw, L, rs, fs, chs) == True{} : Bool},
  +hlab: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(sw), id, k) == True{} : Bool}) ->
  {Hp.H(x, sw, L, Con{Hp.Rt{Mc.I.lab(id), 0n, Bk.Term.Lab{k}}, rs}, fs, chs) == True{} : Bool}:
  +hat = K.bool.and_r(U32.is_eq(Hp.Fd(2n, Lg.St.cells(sw), Mc.I.lab(id)), id),
    Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(sw), Mc.I.lab(id), Bk.Term.Lab{k}), hlab)
  up.img_at_root_nv(x, sw, L, rs, fs, chs, Mc.I.lab(id), Bk.Term.Lab{k}, hs, hat, {==})

# Compact value properties & static byte cache root
# -------------------------------------------------

def up.word_is_data(+n: Nat, +v: U32) -> {El.Term.is_data(Hp.V.word(n, v)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      K.bool.case(U32.is_ne(U32.and(v, 1), 0),
        {El.Term.is_data(Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0))) && (El.Term.is_data(Hp.V.word(p, U32.shrn(v, 1n))) && True{}) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_ne(U32.and(v, 1), 0), True{}, ht) :
            {El.Term.is_data(Pg.Program.bit(_)) && (El.Term.is_data(Hp.V.word(p, U32.shrn(v, 1n))) && True{}) == True{} : Bool}
          K.bool.and_i(El.Term.is_data(Hp.V.word(p, U32.shrn(v, 1n))), True{}, up.word_is_data(p, U32.shrn(v, 1n)), {==})),
        hf => (
          %Equal.sym(Bool, U32.is_ne(U32.and(v, 1), 0), False{}, hf) :
            {El.Term.is_data(Pg.Program.bit(_)) && (El.Term.is_data(Hp.V.word(p, U32.shrn(v, 1n))) && True{}) == True{} : Bool}
          K.bool.and_i(El.Term.is_data(Hp.V.word(p, U32.shrn(v, 1n))), True{}, up.word_is_data(p, U32.shrn(v, 1n)), {==})))

def up.word_vals(+ds: List<&2, Bk.Def>, +n: Nat, +v: U32) -> {El.Eval.vals(ds, Hp.V.word(n, v), False{}) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      K.bool.case(U32.is_ne(U32.and(v, 1), 0),
        {El.Eval.vals(ds, Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), False{}) && (El.Eval.vals(ds, Hp.V.word(p, U32.shrn(v, 1n)), False{}) && True{}) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_ne(U32.and(v, 1), 0), True{}, ht) :
            {El.Eval.vals(ds, Pg.Program.bit(_), False{}) && (El.Eval.vals(ds, Hp.V.word(p, U32.shrn(v, 1n)), False{}) && True{}) == True{} : Bool}
          K.bool.and_i(El.Eval.vals(ds, Hp.V.word(p, U32.shrn(v, 1n)), False{}), True{}, up.word_vals(ds, p, U32.shrn(v, 1n)), {==})),
        hf => (
          %Equal.sym(Bool, U32.is_ne(U32.and(v, 1), 0), False{}, hf) :
            {El.Eval.vals(ds, Pg.Program.bit(_), False{}) && (El.Eval.vals(ds, Hp.V.word(p, U32.shrn(v, 1n)), False{}) && True{}) == True{} : Bool}
          K.bool.and_i(El.Eval.vals(ds, Hp.V.word(p, U32.shrn(v, 1n)), False{}), True{}, up.word_vals(ds, p, U32.shrn(v, 1n)), {==})))

def up.nat_is_data(+n: Nat) -> {El.Term.is_data(Hp.V.nat(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      K.bool.and_i(El.Term.is_data(Hp.V.nat(p)), True{}, up.nat_is_data(p), {==})

def up.nat_vals(+ds: List<&2, Bk.Def>, +n: Nat) -> {El.Eval.vals(ds, Hp.V.nat(n), False{}) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      K.bool.and_i(El.Eval.vals(ds, Hp.V.nat(p), False{}), True{}, up.nat_vals(ds, p), {==})

def up.bit_is_data(b: Bool) -> {El.Term.is_data(Pg.Program.bit(b)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def up.bit_vals(+ds: List<&2, Bk.Def>, b: Bool) -> {El.Eval.vals(ds, Pg.Program.bit(b), False{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def up.con_vals_inv(+ds: List<&2, Bk.Def>, +h: Bk.Term, +tl: Bk.Term,
  +hv: {El.Eval.vals(ds, Hp.V.con(h, tl), False{}) == True{} : Bool}) ->
  {El.Eval.vals(ds, h, False{}) == True{} : Bool} & {El.Eval.vals(ds, tl, False{}) == True{} : Bool}:
  +hh = K.bool.and_l(El.Eval.vals(ds, h, False{}), El.Eval.vals(ds, tl, False{}) && True{}, hv)
  +ht = K.bool.and_l(El.Eval.vals(ds, tl, False{}), True{}, K.bool.and_r(El.Eval.vals(ds, h, False{}), El.Eval.vals(ds, tl, False{}) && True{}, hv))
  (hh, ht)

def up.u32_shrn_32(+v: U32) -> {U32.shrn(v, 32n) == 0 : U32}:
  +e1 = Equal.cong(U32, U32, z => U32.shrn(z, 32n), v, U32.and(v, 4294967295),
    Equal.sym(U32, U32.and(v, 4294967295), v, up.u32_and_ones(v)))
  +e2 = Hs.mask.shr_and(v, 4294967295, 32n)
  Equal.trans(U32, U32.shrn(v, 32n), U32.and(U32.shrn(v, 32n), 0), 0,
    Equal.trans(U32, U32.shrn(v, 32n), U32.shrn(U32.and(v, 4294967295), 32n), U32.and(U32.shrn(v, 32n), 0), e1, e2),
    Hs.mask.and_zero(U32.shrn(v, 32n)))

def up.u32_shrn_add(+v: U32, +a: Nat, +b: Nat) -> {U32.shrn(U32.shrn(v, a), b) == U32.shrn(v, Nat.add(a, b)) : U32}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      +e1 = HsP.mask.shrn_shr(U32.shrn(v, ap), b)
      +e2 = Equal.cong(U32, U32, z => U32.shr(z), U32.shrn(U32.shrn(v, ap), b), U32.shrn(v, Nat.add(ap, b)), up.u32_shrn_add(v, ap, b))
      Equal.trans(U32, U32.shrn(U32.shr(U32.shrn(v, ap)), b), U32.shr(U32.shrn(U32.shrn(v, ap), b)), U32.shr(U32.shrn(v, Nat.add(ap, b))), e1, e2)

def up.wcmp_zero_zero(+n: Nat) -> {Word.cmp(n, Word.zero(n), Word.zero(n)) == EQ{} : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Cmp, Word.cmp(p, Word.zero(p), Word.zero(p)), EQ{}, up.wcmp_zero_zero(p)) :
        {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
      {==}

def up.wcmp_zero_one(+n: Nat) -> {Word.cmp(1n+n, Word.zero(1n+n), HsP.mask.wone(1n+n)) == LT{} : Cmp}:
  %Equal.sym(Cmp, Word.cmp(n, Word.zero(n), Word.zero(n)), EQ{}, up.wcmp_zero_zero(n)) :
    {Word.cmp.fin(False{}, True{}, _) == LT{} : Cmp}
  {==}

def up.wshr_pad_zero_inv(+p: Nat, +w: Word(p), +h: {Word.shr.pad(p, w) == Word.zero(1n+p) : Word(1n+p)}) ->
  {w == Word.zero(p) : Word(p)}:
  match p:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+q:
      match w:
        case WCon{+b, +wt}:
          +eb = Equal.cong(Word(2n+q), Bool, z => HsP.mask.whead(1n+q, z), WCon{b, Word.shr.pad(q, wt)}, WCon{False{}, Word.zero(1n+q)}, h)
          +et = Equal.cong(Word(2n+q), Word(1n+q), z => HsP.mask.wtail(1n+q, z), WCon{b, Word.shr.pad(q, wt)}, WCon{False{}, Word.zero(1n+q)}, h)
          +iht = up.wshr_pad_zero_inv(q, wt, et)
          %Equal.sym(Bool, b, False{}, eb) : {WCon{_, wt} == WCon{False{}, Word.zero(q)} : Word(1n+q)}
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, wt, Word.zero(q), iht)

def up.wshrn_zero_lt_pow2(+n: Nat, +k: Nat, +a: Word(n), +hk: {Nat.is_lt(k, n) == True{} : Bool},
  +hz: {HsP.mask.wshrn(n, a, k) == Word.zero(n) : Word(n)}) ->
  {Word.cmp(n, a, HsP.mask.wshln(n, HsP.mask.wone(n), k)) == LT{} : Cmp}:
  match n:
    case 0n:
      K.bool.ff({Word.cmp(0n, a, HsP.mask.wshln(0n, HsP.mask.wone(0n), k)) == LT{} : Cmp},
        Equal.trans(Bool, False{}, Nat.is_lt(k, 0n), True{}, Equal.sym(Bool, Nat.is_lt(k, 0n), False{}, up.nat_lt_0_f(k)), hk))
    case 1n+p:
      match k:
        case 0n:
          %Equal.sym(Word(1n+p), a, Word.zero(1n+p), hz) : {Word.cmp(1n+p, _, HsP.mask.wone(1n+p)) == LT{} : Cmp}
          up.wcmp_zero_one(p)
        case 1n+kp:
          match a:
            case WCon{+ab, +at}:
              +e1 = Equal.trans(Word(1n+p), Word.shr.pad(p, HsP.mask.wshrn(p, at, kp)), HsP.mask.wshrn(1n+p, Word.shr.pad(p, at), kp),
                Word.zero(1n+p),
                Equal.sym(Word(1n+p), HsP.mask.wshrn(1n+p, Word.shr.pad(p, at), kp), Word.shr.pad(p, HsP.mask.wshrn(p, at, kp)),
                  HsP.mask.wshrn_pad(p, at, kp)),
                Equal.trans(Word(1n+p), HsP.mask.wshrn(1n+p, Word.shr.pad(p, at), kp), Word.shr(1n+p, HsP.mask.wshrn(1n+p, WCon{ab, at}, kp)),
                  Word.zero(1n+p), HsP.mask.wshrn_shr(1n+p, WCon{ab, at}, kp), hz))
              +ih = up.wshrn_zero_lt_pow2(p, kp, at, hk, up.wshr_pad_zero_inv(p, HsP.mask.wshrn(p, at, kp), e1))
              +pw = HsP.mask.wpow2_step(p, kp)
              %Equal.sym(Word(1n+p), HsP.mask.wshln(1n+p, HsP.mask.wone(1n+p), 1n+kp), WCon{False{}, HsP.mask.wshln(p, HsP.mask.wone(p), kp)}, pw) :
                {Word.cmp(1n+p, WCon{ab, at}, _) == LT{} : Cmp}
              %Equal.sym(Cmp, Word.cmp(p, at, HsP.mask.wshln(p, HsP.mask.wone(p), kp)), LT{}, ih) :
                {Word.cmp.fin(ab, False{}, _) == LT{} : Cmp}
              {==}

def up.u32_lt_pow2_of_shrn_zero(+u: U32, +k: Nat, +hk: {Nat.is_lt(k, 32n) == True{} : Bool},
  +hz: {U32.shrn(u, k) == 0 : U32}) -> {U32.is_lt(u, U32.shln(1, k)) == True{} : Bool}:
  match u:
    case U32{+aw}:
      +ewz = Equal.cong(U32, Word(32n), z => up.u32_bits(z), U32{HsP.mask.wshrn(32n, aw, k)}, 0,
        Equal.trans(U32, U32{HsP.mask.wshrn(32n, aw, k)}, U32.shrn(U32{aw}, k), 0,
          Equal.sym(U32, U32.shrn(U32{aw}, k), U32{HsP.mask.wshrn(32n, aw, k)}, HsP.mask.wshrn.u32(aw, k)), hz))
      +ecmp = up.wshrn_zero_lt_pow2(32n, k, aw, hk, ewz)
      +epk = HsP.mask.wshln.u32(k)
      %Equal.sym(U32, U32.shln(1, k), U32{HsP.mask.wshln(32n, HsP.mask.wone(32n), k)}, epk) :
        {Cmp.is_lt(U32.cmp(U32{aw}, _)) == True{} : Bool}
      Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Word.cmp(32n, aw, HsP.mask.wshln(32n, HsP.mask.wone(32n), k)), LT{}, ecmp)

def up.fv_lt_524288(+u: U32) -> {U32.is_lt(U32.shrn(u, 13n), 524288) == True{} : Bool}:
  +hz = Equal.trans(U32, U32.shrn(U32.shrn(u, 13n), 19n), U32.shrn(u, 32n), 0,
    up.u32_shrn_add(u, 13n, 19n), up.u32_shrn_32(u))
  up.u32_lt_pow2_of_shrn_zero(U32.shrn(u, 13n), 19n, {==}, hz)

def up.word_and_zero_r(+n: Nat, a: Word(n)) -> {Word.and(n, a, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, at, Word.zero(p)), Word.zero(p), up.word_and_zero_r(p, at))
        case WCon{True{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, at, Word.zero(p)), Word.zero(p), up.word_and_zero_r(p, at))

def up.word_and_pow2_cases.step(+p: Nat, +kp: Nat, +ab: Bool, +at: Word(p),
  c: Either<&2, &2, {Word.and(p, at, HsP.mask.wshln(p, HsP.mask.wone(p), kp)) == Word.zero(p) : Word(p)},
    {Word.and(p, at, HsP.mask.wshln(p, HsP.mask.wone(p), kp)) == HsP.mask.wshln(p, HsP.mask.wone(p), kp) : Word(p)}>) ->
  Either<&2, &2, {Word.and(1n+p, WCon{ab, at}, WCon{False{}, HsP.mask.wshln(p, HsP.mask.wone(p), kp)}) == Word.zero(1n+p) : Word(1n+p)},
    {Word.and(1n+p, WCon{ab, at}, WCon{False{}, HsP.mask.wshln(p, HsP.mask.wone(p), kp)}) == WCon{False{}, HsP.mask.wshln(p, HsP.mask.wone(p), kp)} : Word(1n+p)}>:
  match ab:
    case True{}:
      match c:
        case Inl{+ez}:
          Inl{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, at, HsP.mask.wshln(p, HsP.mask.wone(p), kp)), Word.zero(p), ez)}
        case Inr{+ep}:
          Inr{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, at, HsP.mask.wshln(p, HsP.mask.wone(p), kp)), HsP.mask.wshln(p, HsP.mask.wone(p), kp), ep)}
    case False{}:
      match c:
        case Inl{+ez}:
          Inl{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, at, HsP.mask.wshln(p, HsP.mask.wone(p), kp)), Word.zero(p), ez)}
        case Inr{+ep}:
          Inr{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, at, HsP.mask.wshln(p, HsP.mask.wone(p), kp)), HsP.mask.wshln(p, HsP.mask.wone(p), kp), ep)}

def up.word_and_pow2_cases(+n: Nat, +k: Nat, +a: Word(n)) ->
  Either<&2, &2, {Word.and(n, a, HsP.mask.wshln(n, HsP.mask.wone(n), k)) == Word.zero(n) : Word(n)},
    {Word.and(n, a, HsP.mask.wshln(n, HsP.mask.wone(n), k)) == HsP.mask.wshln(n, HsP.mask.wone(n), k) : Word(n)}>:
  match n:
    case 0n:
      match a:
        case WNil{}:
          Inl{{==}}
    case 1n+p:
      match k:
        case 0n:
          match a:
            case WCon{False{}, +at}:
              Inl{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, at, Word.zero(p)), Word.zero(p), up.word_and_zero_r(p, at))}
            case WCon{True{}, +at}:
              Inr{Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.and(p, at, Word.zero(p)), Word.zero(p), up.word_and_zero_r(p, at))}
        case 1n+kp:
          match a:
            case WCon{+ab, +at}:
              +pw = HsP.mask.wpow2_step(p, kp)
              %Equal.sym(Word(1n+p), HsP.mask.wshln(1n+p, HsP.mask.wone(1n+p), 1n+kp), WCon{False{}, HsP.mask.wshln(p, HsP.mask.wone(p), kp)}, pw) :
                Either<&2, &2, {Word.and(1n+p, WCon{ab, at}, _) == Word.zero(1n+p) : Word(1n+p)}, {Word.and(1n+p, WCon{ab, at}, _) == _ : Word(1n+p)}>
              up.word_and_pow2_cases.step(p, kp, ab, at, up.word_and_pow2_cases(p, kp, at))

def up.u32_and_pow2.go(+aw: Word(32n), +k: Nat,
  c: Either<&2, &2, {Word.and(32n, aw, HsP.mask.wshln(32n, HsP.mask.wone(32n), k)) == Word.zero(32n) : Word(32n)},
    {Word.and(32n, aw, HsP.mask.wshln(32n, HsP.mask.wone(32n), k)) == HsP.mask.wshln(32n, HsP.mask.wone(32n), k) : Word(32n)}>) ->
  {U32.and(U32{aw}, U32.shln(1, k)) == Bool.pick(U32, U32.is_ne(U32.and(U32{aw}, U32.shln(1, k)), 0), U32.shln(1, k), 0) : U32}:
  match c:
    case Inl{+ez}:
      +epk = HsP.mask.wshln.u32(k)
      +b = U32.shln(1, k)
      +eu = Equal.trans(U32, U32.and(U32{aw}, b), U32{Word.and(32n, aw, HsP.mask.wshln(32n, HsP.mask.wone(32n), k))}, 0,
        Equal.cong(U32, U32, z => U32.and(U32{aw}, z), b, U32{HsP.mask.wshln(32n, HsP.mask.wone(32n), k)}, epk),
        Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, aw, HsP.mask.wshln(32n, HsP.mask.wone(32n), k)), Word.zero(32n), ez))
      %Equal.sym(U32, U32.and(U32{aw}, b), 0, eu) : {_ == Bool.pick(U32, U32.is_ne(_, 0), b, 0) : U32}
      {==}
    case Inr{+ep}:
      +epk = HsP.mask.wshln.u32(k)
      +b = U32.shln(1, k)
      +eu = Equal.trans(U32, U32.and(U32{aw}, b), U32{Word.and(32n, aw, HsP.mask.wshln(32n, HsP.mask.wone(32n), k))}, b,
        Equal.cong(U32, U32, z => U32.and(U32{aw}, z), b, U32{HsP.mask.wshln(32n, HsP.mask.wone(32n), k)}, epk),
        Equal.trans(U32, U32{Word.and(32n, aw, HsP.mask.wshln(32n, HsP.mask.wone(32n), k))}, U32{HsP.mask.wshln(32n, HsP.mask.wone(32n), k)}, b,
          Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, aw, HsP.mask.wshln(32n, HsP.mask.wone(32n), k)), HsP.mask.wshln(32n, HsP.mask.wone(32n), k), ep),
          Equal.sym(U32, b, U32{HsP.mask.wshln(32n, HsP.mask.wone(32n), k)}, epk)))
      K.bool.case(U32.is_zero(b),
        {U32.and(U32{aw}, b) == Bool.pick(U32, U32.is_ne(U32.and(U32{aw}, b), 0), b, 0) : U32},
        ht => (
          +eb0 = K.u32.is_zero_t(b, ht)
          +e0 = Equal.trans(U32, U32.and(U32{aw}, b), b, 0, eu, eb0)
          %Equal.sym(U32, U32.and(U32{aw}, b), 0, e0) : {_ == Bool.pick(U32, U32.is_ne(_, 0), b, 0) : U32}
          {==}),
        hf => (
          %Equal.sym(U32, U32.and(U32{aw}, b), b, eu) : {_ == Bool.pick(U32, U32.is_ne(_, 0), b, 0) : U32}
          %Equal.sym(Bool, U32.is_zero(b), False{}, hf) : {b == Bool.pick(U32, Bool.not(_), b, 0) : U32}
          {==}))

def up.u32_and_pow2(+u: U32, +k: Nat) ->
  {U32.and(u, U32.shln(1, k)) == Bool.pick(U32, U32.is_ne(U32.and(u, U32.shln(1, k)), 0), U32.shln(1, k), 0) : U32}:
  match u:
    case U32{+aw}:
      up.u32_and_pow2.go(aw, k, up.word_and_pow2_cases(32n, k, aw))

def up.u32_sub1_nat.go(+n: Nat, +w: U32, +e: {U32.to_nat(w) == n : Nat}, +hnz: {U32.is_zero(w) == False{} : Bool}) ->
  {1n+U32.to_nat(U32.sub(w, 1)) == U32.to_nat(w) : Nat}:
  match n:
    case 0n:
      +ez = up.u32_eq_of_nat_eq(w, 0, e)
      K.bool.tf({1n+U32.to_nat(U32.sub(w, 1)) == U32.to_nat(w) : Nat},
        Equal.trans(Bool, True{}, U32.is_zero(w), False{},
          Equal.cong(U32, Bool, z => U32.is_zero(z), 0, w, Equal.sym(U32, w, 0, ez)), hnz))
    case 1n+p:
      +ew = Equal.trans(U32, w, U32.from_nat(U32.to_nat(w)), U32.inc(U32.from_nat(p)),
        Equal.sym(U32, U32.from_nat(U32.to_nat(w)), w, Z.from.to(w)),
        Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(w), 1n+p, e))
      +esub = Equal.trans(U32, U32.sub(w, 1), U32.sub(U32.inc(U32.from_nat(p)), 1), U32.from_nat(p),
        Equal.cong(U32, U32, z => U32.sub(z, 1), w, U32.inc(U32.from_nat(p)), ew),
        RN.nth.u32_sub_inc_one(U32.from_nat(p)))
      +ep = up.from_nat_to_nat(p, w, N.le_rw_r(p, 1n+p, U32.to_nat(w), Equal.sym(Nat, U32.to_nat(w), 1n+p, e), N.weaken(p, 1n+p, N.le_refl(1n+p))))
      Equal.trans(Nat, 1n+U32.to_nat(U32.sub(w, 1)), 1n+p, U32.to_nat(w),
        Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(U32.sub(w, 1)), p,
          Equal.trans(Nat, U32.to_nat(U32.sub(w, 1)), U32.to_nat(U32.from_nat(p)), p,
            Equal.cong(U32, Nat, z => U32.to_nat(z), U32.sub(w, 1), U32.from_nat(p), esub), ep)),
        Equal.sym(Nat, U32.to_nat(w), 1n+p, e))

def up.u32_sub1_nat(+w: U32, +hnz: {U32.is_zero(w) == False{} : Bool}) ->
  {1n+U32.to_nat(U32.sub(w, 1)) == U32.to_nat(w) : Nat}:
  up.u32_sub1_nat.go(U32.to_nat(w), w, {==}, hnz)

def up.word_ok_32(+v: U32) -> {Hp.V.word.ok(32, v) == True{} : Bool}:
  Equal.cong(U32, Bool, z => U32.is_zero(z), U32.shrn(v, 32n), 0, up.u32_shrn_32(v))

def up.word_ok_byte(+i: U32, +hlt: {U32.is_lt(i, 256) == True{} : Bool}) -> {Hp.V.word.ok(8, i) == True{} : Bool}:
  Equal.cong(U32, Bool, z => U32.is_zero(z), U32.shrn(i, 8n), 0, Hs.mask.shr_low(i, 8n, hlt))

def up.word_ok_step(+w: U32, +v: U32, +hw: {Hp.V.word.ok(w, v) == True{} : Bool},
  +hnz: {U32.is_zero(w) == False{} : Bool}) -> {Hp.V.word.ok(U32.sub(w, 1), U32.shrn(v, 1n)) == True{} : Bool}:
  +hle32 = K.bool.and_l(U32.is_le(w, 32), U32.is_zero(U32.shrn(v, U32.to_nat(w))), hw)
  +hsh = K.bool.and_r(U32.is_le(w, 32), U32.is_zero(U32.shrn(v, U32.to_nat(w))), hw)
  +esub = up.u32_sub1_nat(w, hnz)
  +hle1 = Z.le.to(U32.sub(w, 1), 32, N.le_trans(U32.to_nat(U32.sub(w, 1)), U32.to_nat(w), 32n,
    N.weaken(U32.to_nat(U32.sub(w, 1)), U32.to_nat(w), N.le_rw_r(1n+U32.to_nat(U32.sub(w, 1)), 1n+U32.to_nat(U32.sub(w, 1)), U32.to_nat(w), esub, N.le_refl(1n+U32.to_nat(U32.sub(w, 1))))),
    Z.le.of(w, 32, hle32)))
  +esh = Equal.trans(U32, U32.shrn(U32.shrn(v, 1n), U32.to_nat(U32.sub(w, 1))), U32.shrn(v, 1n+U32.to_nat(U32.sub(w, 1))),
    U32.shrn(v, U32.to_nat(w)),
    HsP.mask.shrn_shr(v, U32.to_nat(U32.sub(w, 1))),
    Equal.cong(Nat, U32, z => U32.shrn(v, z), 1n+U32.to_nat(U32.sub(w, 1)), U32.to_nat(w), esub))
  K.bool.and_i(U32.is_le(U32.sub(w, 1), 32), U32.is_zero(U32.shrn(U32.shrn(v, 1n), U32.to_nat(U32.sub(w, 1)))),
    hle1, Equal.trans(Bool, U32.is_zero(U32.shrn(U32.shrn(v, 1n), U32.to_nat(U32.sub(w, 1)))), U32.is_zero(U32.shrn(v, U32.to_nat(w))), True{},
      Equal.cong(U32, Bool, z => U32.is_zero(z), U32.shrn(U32.shrn(v, 1n), U32.to_nat(U32.sub(w, 1))), U32.shrn(v, U32.to_nat(w)), esh), hsh))

def up.word_ok_8_lt(+v: U32, +hw: {Hp.V.word.ok(8, v) == True{} : Bool}) -> {U32.is_lt(v, 256) == True{} : Bool}:
  up.u32_lt_pow2_of_shrn_zero(v, 8n, {==}, K.u32.is_zero_t(U32.shrn(v, 8n), hw))

def up.img_bytes_at(+n: Nat, +start: U32, +i: U32, +m: Cr.Cir.Cells,
  +hb: {Hp.ImgOK.bytes(n, start, m) == True{} : Bool},
  +hle: N.Le(U32.to_nat(start), U32.to_nat(i)),
  +hlt: N.Le(1n+U32.to_nat(i), Nat.add(U32.to_nat(start), n))) ->
  {Hp.Fd(0n, m, U32.add(Mc.I.cache(), i)) == Mc.M.h.word_static() : U32} &
  ({Hp.Fd(2n, m, U32.add(Mc.I.cache(), i)) == 8 : U32} & {Hp.Fd(3n, m, U32.add(Mc.I.cache(), i)) == i : U32}):
  match n:
    case 0n:
      +h1 = N.le_trans(1n+U32.to_nat(i), Nat.add(U32.to_nat(start), 0n), U32.to_nat(i), hlt,
        N.le_rw_l(U32.to_nat(start), Nat.add(U32.to_nat(start), 0n), U32.to_nat(i),
          Equal.sym(Nat, Nat.add(U32.to_nat(start), 0n), U32.to_nat(start), N.add_zero(U32.to_nat(start))), hle))
      Empty.absurd({Hp.Fd(0n, m, U32.add(Mc.I.cache(), i)) == Mc.M.h.word_static() : U32} &
        ({Hp.Fd(2n, m, U32.add(Mc.I.cache(), i)) == 8 : U32} & {Hp.Fd(3n, m, U32.add(Mc.I.cache(), i)) == i : U32}), N.not_succ_le(U32.to_nat(i), h1))
    case 1n+j:
      +c = U32.add(Mc.I.cache(), start)
      +h012 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()) && U32.is_eq(Hp.Fd(2n, m, c), 8) && U32.is_eq(Hp.Fd(3n, m, c), start),
        Hp.ImgOK.bytes(j, U32.inc(start), m), hb)
      +hrest = K.bool.and_r(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()) && U32.is_eq(Hp.Fd(2n, m, c), 8) && U32.is_eq(Hp.Fd(3n, m, c), start),
        Hp.ImgOK.bytes(j, U32.inc(start), m), hb)
      K.bool.case(U32.is_eq(start, i),
        {Hp.Fd(0n, m, U32.add(Mc.I.cache(), i)) == Mc.M.h.word_static() : U32} &
        ({Hp.Fd(2n, m, U32.add(Mc.I.cache(), i)) == 8 : U32} & {Hp.Fd(3n, m, U32.add(Mc.I.cache(), i)) == i : U32}),
        heq => (
          %up.u32_eq_ok(start, i, heq) :
            {Hp.Fd(0n, m, U32.add(Mc.I.cache(), _)) == Mc.M.h.word_static() : U32} &
            ({Hp.Fd(2n, m, U32.add(Mc.I.cache(), _)) == 8 : U32} & {Hp.Fd(3n, m, U32.add(Mc.I.cache(), _)) == _ : U32})
          +h01 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()) && U32.is_eq(Hp.Fd(2n, m, c), 8), U32.is_eq(Hp.Fd(3n, m, c), start), h012)
          (up.u32_eq_ok(Hp.Fd(0n, m, c), Mc.M.h.word_static(), K.bool.and_l(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()), U32.is_eq(Hp.Fd(2n, m, c), 8), h01)),
           (up.u32_eq_ok(Hp.Fd(2n, m, c), 8, K.bool.and_r(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()), U32.is_eq(Hp.Fd(2n, m, c), 8), h01)),
            up.u32_eq_ok(Hp.Fd(3n, m, c), start, K.bool.and_r(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()) && U32.is_eq(Hp.Fd(2n, m, c), 8), U32.is_eq(Hp.Fd(3n, m, c), start), h012))))),
        hne => (
          +hst_lt = up.nat_le_succ_of_lt(U32.to_nat(start), U32.to_nat(i),
            up.nat_lt_of_le_ne(U32.to_nat(start), U32.to_nat(i), up.fromT(Nat.is_le(U32.to_nat(start), U32.to_nat(i)), hle), up.u32_ne_to_nat(start, i, hne)))
          +einc = up.u32_inc_nat_lt(start, i, hst_lt)
          +hle2 = N.le_rw_l(1n+U32.to_nat(start), U32.to_nat(U32.inc(start)), U32.to_nat(i),
            Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), einc), hst_lt)
          +hlt2 = N.le_rw_r(1n+U32.to_nat(i), Nat.add(U32.to_nat(start), 1n+j), Nat.add(U32.to_nat(U32.inc(start)), j),
            Equal.trans(Nat, Nat.add(U32.to_nat(start), 1n+j), 1n+Nat.add(U32.to_nat(start), j), Nat.add(U32.to_nat(U32.inc(start)), j),
              N.add_succ_r(U32.to_nat(start), j),
              Equal.cong(Nat, Nat, z => Nat.add(z, j), 1n+U32.to_nat(start), U32.to_nat(U32.inc(start)),
                Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), einc))), hlt)
          up.img_bytes_at(j, U32.inc(start), i, m, hrest, hle2, hlt2)))

def up.img_bytes_at.elim(+i: U32, +m: Cr.Cir.Cells, -R: Type,
  p: {Hp.Fd(0n, m, U32.add(Mc.I.cache(), i)) == Mc.M.h.word_static() : U32} &
     ({Hp.Fd(2n, m, U32.add(Mc.I.cache(), i)) == 8 : U32} & {Hp.Fd(3n, m, U32.add(Mc.I.cache(), i)) == i : U32}),
  k: @+h0: {Hp.Fd(0n, m, U32.add(Mc.I.cache(), i)) == Mc.M.h.word_static() : U32} ->
     @+h2: {Hp.Fd(2n, m, U32.add(Mc.I.cache(), i)) == 8 : U32} ->
     @+h3: {Hp.Fd(3n, m, U32.add(Mc.I.cache(), i)) == i : U32} -> R) -> R:
  match p:
    case Tuple{+h0, p1}:
      match p1:
        case Tuple{+h2, h3}:
          k(h0, h2, h3)

def up.le_add_r(k: Nat, +c: Nat, +d: Nat, hcd: N.Le(c, d)) -> N.Le(Nat.add(k, c), Nat.add(k, d)):
  match k:
    case 0n:
      hcd
    case 1n+p:
      up.le_add_r(p, c, d, hcd)

def up.le_add_both(+a: Nat, +b: Nat, +c: Nat, +d: Nat, hab: N.Le(a, b), hcd: N.Le(c, d)) ->
  N.Le(Nat.add(a, c), Nat.add(b, d)):
  match a b:
    case 0n 0n:
      hcd
    case 0n 1n+bp:
      N.le_trans(c, d, Nat.add(1n+bp, d), hcd, N.le_add_l(1n+bp, d))
    case 1n+ap 0n:
      Empty.absurd(N.Le(1n+Nat.add(ap, c), d), hab)
    case 1n+ap 1n+bp:
      up.le_add_both(ap, bp, c, d, hab, hcd)

def up.u32_add_cache_nat(+i: U32, +hlt: {U32.is_lt(i, 256) == True{} : Bool}) ->
  {U32.to_nat(U32.add(Mc.I.cache(), i)) == Nat.add(27n, U32.to_nat(i)) : Nat}:
  +e1 = Equal.trans(U32, U32.add(27, i), U32.add(U32.from_nat(27n), U32.from_nat(U32.to_nat(i))), U32.from_nat(Nat.add(27n, U32.to_nat(i))),
    Equal.cong(U32, U32, z => U32.add(27, z), i, U32.from_nat(U32.to_nat(i)), Equal.sym(U32, U32.from_nat(U32.to_nat(i)), i, Z.from.to(i))),
    Z.add.from(27n, U32.to_nat(i)))
  +hsum = N.le_trans(Nat.add(27n, U32.to_nat(i)), Nat.add(27n, 256n), 300n,
    up.le_add_both(27n, 27n, U32.to_nat(i), 256n, N.le_refl(27n), N.weaken(U32.to_nat(i), 256n, Z.lt.of(i, 256, hlt))),
    N.toT(Nat.is_le(283n, 300n), {==}))
  Equal.trans(Nat, U32.to_nat(U32.add(27, i)), U32.to_nat(U32.from_nat(Nat.add(27n, U32.to_nat(i)))), Nat.add(27n, U32.to_nat(i)),
    Equal.cong(U32, Nat, z => U32.to_nat(z), U32.add(27, i), U32.from_nat(Nat.add(27n, U32.to_nat(i))), e1),
    up.from_nat_to_nat(Nat.add(27n, U32.to_nat(i)), 300, hsum))

def up.v_word_q_ok(n: Nat, +v: U32) -> {Hp.V.q.ok(1, Hp.V.word(n, v)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def up.v_word_leaf_ok(n: Nat, +x: Hp.Cx, +z: Bool, +a: U32, +b: U32, +d: Nat, +v: U32) ->
  {Hp.V.leaf.ok(x, z, a, b, d, Hp.V.word(n, v)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def up.v_nat_q_ok(n: Nat) -> {Hp.V.q.ok(1, Hp.V.nat(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def up.v_nat_leaf_ok(n: Nat, +x: Hp.Cx, +z: Bool, +a: U32, +b: U32, +d: Nat) ->
  {Hp.V.leaf.ok(x, z, a, b, d, Hp.V.nat(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def up.v_beq_refl(b: Bool) -> {Hp.V.beq(b, b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def up.v_chk_word_static(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +w: U32, +v: U32,
  +h0: {Hp.Fd(0n, m, c) == Mc.M.h.word_static() : U32}) ->
  {Hp.V.chk(x, m, c, d, Hp.V.word(U32.to_nat(w), v)) == True{} : Bool}:
  +t = Hp.V.word(U32.to_nat(w), v)
  +hd = Equal.cong(Bool, Bool, z => Hp.V.beq(True{}, z), El.Term.is_data(t), True{}, up.word_is_data(U32.to_nat(w), v))
  +hv = up.word_vals(Hp.Cx.ds(x), U32.to_nat(w), v)
  +hq = up.v_word_q_ok(U32.to_nat(w), v)
  +hl = up.v_word_leaf_ok(U32.to_nat(w), x, True{}, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, v)
  +hfv = {(%Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) :
      {Bool.pick(Bool, U32.is_zero(U32.and(_, 63)),
        U32.is_zero(U32.shrn(_, 13n)) || U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.var(Hp.Fd(2n, m, c))),
        U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.kids(m, c))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) :
      {U32.is_eq(0, U32.max(
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 1)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 2n)))),
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 2)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 3n)))))) == True{} : Bool}
    {==}) : {Hp.V.fv.ok(m, c) == True{} : Bool}}
  +hst = {(%Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
        (Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n))))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) :
      {Hp.V.all.static(
        Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
          U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 1), Hp.Fd(2n, m, c),
        Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
          U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 2), Hp.Fd(3n, m, c), [])), m) && True{} == True{} : Bool}
    {==}) : {Hp.V.st.ok(m, c) == True{} : Bool}}
  %Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) :
    {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), El.Term.is_data(t)) &&
     (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
     (Bool.not(U32.is_eq(U32.and(_, 63), Mc.T.con())) || U32.is_ne(U32.and(_, Mc.F.value()), 0)) &&
     Hp.V.q.ok(U32.and(U32.shrn(_, 6n), 3), t) &&
     Hp.V.leaf.ok(x, U32.is_zero(U32.shrn(_, 13n)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) &&
     Hp.V.fv.ok(m, c) && Hp.V.st.ok(m, c) == True{} : Bool}
  K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} &&
    Hp.V.q.ok(1, t) && Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) && Hp.V.fv.ok(m, c),
    Hp.V.st.ok(m, c),
    K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} &&
      Hp.V.q.ok(1, t) && Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
      Hp.V.fv.ok(m, c),
      K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} && Hp.V.q.ok(1, t),
        Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
        K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{}, Hp.V.q.ok(1, t),
          K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}), True{},
            K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)), El.Eval.vals(Hp.Cx.ds(x), t, False{}), hd, hv), {==}),
          hq),
        hl),
      hfv),
    hst)

def up.v_tm_word_at(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +w: U32, +v: U32,
  +h0: {Hp.Fd(0n, m, c) == Mc.M.h.word_static() : U32},
  +h2: {Hp.Fd(2n, m, c) == w : U32},
  +h3: {Hp.Fd(3n, m, c) == v : U32},
  +hc0: {U32.is_zero(c) == False{} : Bool},
  +hw: {Hp.V.word.ok(w, v) == True{} : Bool}) ->
  {Hp.V.tm(1n+g, x, m, c, d) == Some{Hp.V.word(U32.to_nat(w), v)} : Maybe<&2, Bk.Term>}:
  match g:
    case 0n:
      +t = Hp.V.word(U32.to_nat(w), v)
      +hchk = up.v_chk_word_static(x, m, c, d, w, v, h0)
      %Equal.sym(Bool, U32.is_zero(c), False{}, hc0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, c, d, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(2n, m, c), w, h2) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(_, Hp.Fd(3n, m, c)), Some{Hp.V.word(U32.to_nat(_), Hp.Fd(3n, m, c))}, None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(3n, m, c), v, h3) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(w, _), Some{Hp.V.word(U32.to_nat(w), _)}, None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.word.ok(w, v), True{}, hw) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, c, d, t), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      {==}
    case 1n+f2:
      +t = Hp.V.word(U32.to_nat(w), v)
      +hchk = up.v_chk_word_static(x, m, c, d, w, v, h0)
      %Equal.sym(Bool, U32.is_zero(c), False{}, hc0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, c, d, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(2n, m, c), w, h2) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(_, Hp.Fd(3n, m, c)), Some{Hp.V.word(U32.to_nat(_), Hp.Fd(3n, m, c))}, None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(3n, m, c), v, h3) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(w, _), Some{Hp.V.word(U32.to_nat(w), _)}, None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.word.ok(w, v), True{}, hw) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, c, d, t), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      {==}

def up.v_rc_leaf(g: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +htg: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
  +hmk: {Hp.V.mask(m, c) == 0 : U32}) -> {Hp.V.rc(1n+g, m, c, d) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), False{}, htg) :
    {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(g, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(g, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}
  %Equal.sym(U32, Hp.V.mask(m, c), 0, hmk) :
    {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(g, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
     Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(g, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}
  {==}

def up.v_cells_leaf(g: Nat, +m: Cr.Cir.Cells, +c: U32, +hmk: {Hp.V.mask(m, c) == 0 : U32}) ->
  {Hp.V.cells(1n+g, m, c) == [c] : List<&2, U32>}:
  %Equal.sym(U32, Hp.V.mask(m, c), 0, hmk) :
    {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(g, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(_, 2), Hp.V.cells(g, m, Hp.Fd(3n, m, c)), []))} == [c] : List<&2, U32>}
  {==}

def up.img_cache_root(+x: Hp.Cx, +sw: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +i: U32,
  +hs: {Hp.H(x, sw, L, rs, fs, chs) == True{} : Bool},
  +hlt: {U32.is_lt(i, 256) == True{} : Bool}) ->
  {Hp.H(x, sw, L, Con{Hp.Rt{U32.add(Mc.I.cache(), i), 0n, Hp.V.word(8n, i)}, rs}, fs, chs) == True{} : Bool}:
  +m = Lg.St.cells(sw)
  +c = U32.add(Mc.I.cache(), i)
  +himg = up.h_img(x, sw, L, rs, fs, chs, hs)
  +hbytes = up.imgok_bytes(x, m, himg)
  up.img_bytes_at.elim(i, m, {Hp.H(x, sw, L, Con{Hp.Rt{U32.add(Mc.I.cache(), i), 0n, Hp.V.word(8n, i)}, rs}, fs, chs) == True{} : Bool},
    up.img_bytes_at(256n, 0, i, m, hbytes, N.le_zero(U32.to_nat(i)), Z.lt.of(i, 256, hlt)),
    h0 => h2 => h3 => (
      +ecn = up.u32_add_cache_nat(i, hlt)
      +hc0 = K.bool.case(U32.is_zero(c), {U32.is_zero(c) == False{} : Bool},
        ht => (
          +e1 = Equal.trans(Nat, Nat.add(27n, U32.to_nat(i)), U32.to_nat(c), 0n,
            Equal.sym(Nat, U32.to_nat(c), Nat.add(27n, U32.to_nat(i)), ecn),
            Equal.cong(U32, Nat, z => U32.to_nat(z), c, 0, K.u32.is_zero_t(c, ht)))
          K.bool.ff({U32.is_zero(c) == False{} : Bool}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 27n+U32.to_nat(i), 0n, e1))),
        hf => hf)
      +hcle = Z.le.to(c, Hp.Cx.im(x), N.le_trans(U32.to_nat(c), 307n, U32.to_nat(Hp.Cx.im(x)),
        N.le_rw_l(Nat.add(27n, U32.to_nat(i)), U32.to_nat(c), 307n, Equal.sym(Nat, U32.to_nat(c), Nat.add(27n, U32.to_nat(i)), ecn),
          N.le_trans(Nat.add(27n, U32.to_nat(i)), 283n, 307n,
            up.le_add_both(27n, 27n, U32.to_nat(i), 256n, N.le_refl(27n), N.weaken(U32.to_nat(i), 256n, Z.lt.of(i, 256, hlt))),
            N.toT(Nat.is_le(283n, 307n), {==}))),
        Z.le.of(307, Hp.Cx.im(x), up.imgok_im_ge(x, m, himg))))
      +hst = {(%Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) : {U32.is_ne(U32.and(_, Mc.F.static()), 0) == True{} : Bool}; {==}) :
        {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool}}
      +hvimg = K.bool.and_i(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()),
        K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), K.bool.not_f(U32.is_zero(c), hc0), hcle), hst)
      +hnpos = up.h_next_pos(x, sw, L, rs, fs, chs, hs)
      +hmk = {(%Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) :
          {Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
            U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))),
            Hs.Tbl.mask(U32.and(_, 63))) == 0 : U32}; {==}) : {Hp.V.mask(m, c) == 0 : U32}}
      +htg0 = {(%Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) : {U32.is_zero(U32.and(_, 63)) == False{} : Bool}; {==}) :
        {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool}}
      +epred = up.nat_pred_succ(U32.to_nat(Lg.St.next(sw)), hnpos)
      +p = Nat.sub(U32.to_nat(Lg.St.next(sw)), 1n)
      +hheld = {(%epred : {Hp.V.is(Hp.V.tm(_, x, m, c, 0n), Hp.V.word(8n, i)) && Hp.V.rc(_, m, c, 0n) == True{} : Bool}
        K.bool.and_i(Hp.V.is(Hp.V.tm(1n+p, x, m, c, 0n), Hp.V.word(8n, i)), Hp.V.rc(1n+p, m, c, 0n),
          up.v_is_of(Hp.V.tm(1n+p, x, m, c, 0n), Hp.V.word(8n, i),
            up.v_tm_word_at(p, x, m, c, 0n, 8, i, h0, h2, h3, hc0, up.word_ok_byte(i, hlt))),
          up.v_rc_leaf(p, m, c, 0n, htg0, hmk))) : {Hp.V.held.at(x, sw, c, 0n, Hp.V.word(8n, i)) == True{} : Bool}}
      +hall = {(%epred : {Hp.V.all.in(Hp.V.cells(_, m, c), x, sw, L) == True{} : Bool}
        %Equal.sym(List<&2, U32>, Hp.V.cells(1n+p, m, c), [c], up.v_cells_leaf(p, m, c, hmk)) :
          {Hp.V.all.in(_, x, sw, L) == True{} : Bool}
        K.bool.and_i(Hp.V.in(x, sw, L, c), True{}, K.bool.or_r(K.Mem(L, c), Hp.V.img(x, m, c), hvimg), {==})) :
        {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw)), m, c), x, sw, L) == True{} : Bool}}
      Hp.h.static_root(x, sw, L, rs, fs, chs, c, 0n, Hp.V.word(8n, i), hs,
        K.bool.and_i(Hp.V.img(x, m, c) && Hp.V.held.at(x, sw, c, 0n, Hp.V.word(8n, i)),
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw)), m, c), x, sw, L),
          K.bool.and_i(Hp.V.img(x, m, c), Hp.V.held.at(x, sw, c, 0n, Hp.V.word(8n, i)), hvimg, hheld), hall))))

# Node-construction lemmas for R.Node.ok
# --------------------------------------

def up.node_poison.tm(+p: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +n: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +h0: {Hp.Fd(0n, m, n) == 0 : U32},
  +hchk: {Hp.V.chk(x, m, n, 0n, Bk.Term.Var{0n}) == True{} : Bool}) ->
  {Hp.V.tm(1n+p, x, m, n, 0n) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>}:
  match p:
    case 0n:
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, n, 0n) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), 0, h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, n, 0n) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), 0, h0) :
        {Hp.V.keep(False{}, Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(U32.shrn(_, 13n)), 0n, U32.to_nat(Hp.Fd(2n, m, n)))}}, x, m, n, 0n) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, Bk.Term.Var{0n}), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Bk.Term.Var{0n}}, None{}) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>}
      {==}
    case 1n+f2:
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), 0, h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), 0, h0) :
        {Hp.V.keep(False{}, Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(U32.shrn(_, 13n)), 0n, U32.to_nat(Hp.Fd(2n, m, n)))}}, x, m, n, 0n) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, Bk.Term.Var{0n}), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Bk.Term.Var{0n}}, None{}) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>}
      {==}

def up.node_poison(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{Mc.T.var(), 1, 0, 0} : Cr.Cir.Cell}) ->
  {R.Node.ok(x, st2, n, [], Bk.Term.Var{0n}) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +epred = up.nat_pred_succ(U32.to_nat(Lg.St.next(st2)), hnpos)
  +p = Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n)
  +h0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{0, 1, 0, 0}, hc)
  +hchk = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 0, h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), False{}) &&
       (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Var{0n}, False{})) &&
       (Bool.not(U32.is_eq(U32.and(_, 63), Mc.T.con())) || U32.is_ne(U32.and(_, Mc.F.value()), 0)) &&
       True{} && Bool.pick(Bool, U32.is_zero(U32.shrn(_, 13n)), True{}, Nat.is_eq(0n, U32.to_nat(Hp.Fd(2n, m, n)))) &&
       Bool.pick(Bool, U32.is_zero(U32.and(_, 63)),
         U32.is_zero(U32.shrn(_, 13n)) || U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.var(Hp.Fd(2n, m, n))),
         U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.kids(m, n))) &&
       (Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
         (Hp.V.all.static(Hp.Ptrs(m, n), m) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n)))))) == True{} : Bool};
    {==}) : {Hp.V.chk(x, m, n, 0n, Bk.Term.Var{0n}) == True{} : Bool}}
  +htm = up.node_poison.tm(p, x, m, n, hn0, h0, hchk)
  +hrc = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 0, h0) :
      {Bool.pick(Bool, U32.is_zero(U32.and(_, 63)), U32.is_zero(U32.shrn(_, 13n)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, n)), 0n),
        Hp.V.rc.kid(U32.and(Hp.V.mask(m, n), 1), Hp.V.rc(p, m, Hp.Fd(2n, m, n), Nat.add(0n, Hs.Tbl.bind(U32.and(_, 63), 2n)))) &&
        Hp.V.rc.kid(U32.and(Hp.V.mask(m, n), 2), Hp.V.rc(p, m, Hp.Fd(3n, m, n), Nat.add(0n, Hs.Tbl.bind(U32.and(_, 63), 3n))))) == True{} : Bool};
    {==}) : {Hp.V.rc(1n+p, m, n, 0n) == True{} : Bool}}
  +hptrs = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 0, h0) :
      {R.Cells.is_eq([], Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 1), Hp.Fd(2n, m, n),
      Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 2), Hp.Fd(3n, m, n), []))) == True{} : Bool};
    {==}) : {R.Cells.is_eq([], Hp.Ptrs(m, n)) == True{} : Bool}}
  +hheld = {(%epred : {Hp.V.is(Hp.V.tm(_, x, m, n, 0n), Bk.Term.Var{0n}) && Hp.V.rc(_, m, n, 0n) == True{} : Bool}
    K.bool.and_i(Hp.V.is(Hp.V.tm(1n+p, x, m, n, 0n), Bk.Term.Var{0n}), Hp.V.rc(1n+p, m, n, 0n),
      up.v_is_of(Hp.V.tm(1n+p, x, m, n, 0n), Bk.Term.Var{0n}, htm), hrc)) : {Hp.V.held.at(x, st2, n, 0n, Bk.Term.Var{0n}) == True{} : Bool}}
  K.bool.and_i(Hp.V.held.at(x, st2, n, 0n, Bk.Term.Var{0n}), R.Cells.is_eq([], Hp.Ptrs(m, n)), hheld, hptrs)

def up.node_word.tm(+p: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +n: U32, +w: U32, +v: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +h0: {Hp.Fd(0n, m, n) == Mc.M.h.word() : U32},
  +h2: {Hp.Fd(2n, m, n) == w : U32},
  +h3: {Hp.Fd(3n, m, n) == v : U32},
  +hw: {Hp.V.word.ok(w, v) == True{} : Bool},
  +hchk: {Hp.V.chk(x, m, n, 0n, Hp.V.word(U32.to_nat(w), v)) == True{} : Bool}) ->
  {Hp.V.tm(1n+p, x, m, n, 0n) == Some{Hp.V.word(U32.to_nat(w), v)} : Maybe<&2, Bk.Term>}:
  match p:
    case 0n:
      +t = Hp.V.word(U32.to_nat(w), v)
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.word(), h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(2n, m, n), w, h2) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(_, Hp.Fd(3n, m, n)), Some{Hp.V.word(U32.to_nat(_), Hp.Fd(3n, m, n))}, None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(3n, m, n), v, h3) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(w, _), Some{Hp.V.word(U32.to_nat(w), _)}, None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.word.ok(w, v), True{}, hw) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, t), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      {==}
    case 1n+f2:
      +t = Hp.V.word(U32.to_nat(w), v)
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.word(), h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(2n, m, n), w, h2) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(_, Hp.Fd(3n, m, n)), Some{Hp.V.word(U32.to_nat(_), Hp.Fd(3n, m, n))}, None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(3n, m, n), v, h3) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(w, _), Some{Hp.V.word(U32.to_nat(w), _)}, None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.word.ok(w, v), True{}, hw) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, t), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      {==}

def up.node_word(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +w: U32, +v: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{Mc.M.h.word(), 1, w, v} : Cr.Cir.Cell},
  +hw: {Hp.V.word.ok(w, v) == True{} : Bool}) ->
  {R.Node.ok(x, st2, n, [], Hp.V.word(U32.to_nat(w), v)) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +t = Hp.V.word(U32.to_nat(w), v)
  +epred = up.nat_pred_succ(U32.to_nat(Lg.St.next(st2)), hnpos)
  +p = Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n)
  +h0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{Mc.M.h.word(), 1, w, v}, hc)
  +h2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{Mc.M.h.word(), 1, w, v}, hc)
  +h3 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{Mc.M.h.word(), 1, w, v}, hc)
  +hd = Equal.cong(Bool, Bool, z => Hp.V.beq(True{}, z), El.Term.is_data(t), True{}, up.word_is_data(U32.to_nat(w), v))
  +hv = up.word_vals(Hp.Cx.ds(x), U32.to_nat(w), v)
  +hq = up.v_word_q_ok(U32.to_nat(w), v)
  +hl = up.v_word_leaf_ok(U32.to_nat(w), x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, v)
  +hfv = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.word(), h0) :
      {Bool.pick(Bool, U32.is_zero(U32.and(_, 63)),
        U32.is_zero(U32.shrn(_, 13n)) || U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.var(Hp.Fd(2n, m, n))),
        U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.kids(m, n))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.word(), h0) :
      {U32.is_eq(0, U32.max(
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 1)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, n)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 2n)))),
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 2)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, n)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 3n)))))) == True{} : Bool}
    {==}) : {Hp.V.fv.ok(m, n) == True{} : Bool}}
  +hst = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.word(), h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
        (Hp.V.all.static(Hp.Ptrs(m, n), m) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n))))) == True{} : Bool};
    {==}) : {Hp.V.st.ok(m, n) == True{} : Bool}}
  +hchk = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.word(), h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), El.Term.is_data(t)) &&
       (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
       (Bool.not(U32.is_eq(U32.and(_, 63), Mc.T.con())) || U32.is_ne(U32.and(_, Mc.F.value()), 0)) &&
       Hp.V.q.ok(U32.and(U32.shrn(_, 6n), 3), t) &&
       Hp.V.leaf.ok(x, U32.is_zero(U32.shrn(_, 13n)), Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t) &&
       Hp.V.fv.ok(m, n) && Hp.V.st.ok(m, n) == True{} : Bool}
    K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} &&
      Hp.V.q.ok(1, t) && Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t) && Hp.V.fv.ok(m, n),
      Hp.V.st.ok(m, n),
      K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} &&
        Hp.V.q.ok(1, t) && Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t),
        Hp.V.fv.ok(m, n),
        K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} && Hp.V.q.ok(1, t),
          Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t),
          K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{}, Hp.V.q.ok(1, t),
            K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}), True{},
              K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)), El.Eval.vals(Hp.Cx.ds(x), t, False{}), hd, hv), {==}),
            hq),
          hl),
        hfv),
      hst)) : {Hp.V.chk(x, m, n, 0n, t) == True{} : Bool}}
  +htm = up.node_word.tm(p, x, m, n, w, v, hn0, h0, h2, h3, hw, hchk)
  +hmk = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.word(), h0) :
      {Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))),
        Hs.Tbl.mask(U32.and(_, 63))) == 0 : U32}; {==}) : {Hp.V.mask(m, n) == 0 : U32}}
  +htg0 = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.word(), h0) : {U32.is_zero(U32.and(_, 63)) == False{} : Bool}; {==}) :
    {U32.is_zero(Hp.Tg(m, n)) == False{} : Bool}}
  +hptrs = {(%Equal.sym(U32, Hp.V.mask(m, n), 0, hmk) :
      {R.Cells.is_eq([], Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, n), []))) == True{} : Bool};
    {==}) : {R.Cells.is_eq([], Hp.Ptrs(m, n)) == True{} : Bool}}
  +hheld = {(%epred : {Hp.V.is(Hp.V.tm(_, x, m, n, 0n), t) && Hp.V.rc(_, m, n, 0n) == True{} : Bool}
    K.bool.and_i(Hp.V.is(Hp.V.tm(1n+p, x, m, n, 0n), t), Hp.V.rc(1n+p, m, n, 0n),
      up.v_is_of(Hp.V.tm(1n+p, x, m, n, 0n), t, htm), up.v_rc_leaf(p, m, n, 0n, htg0, hmk))) : {Hp.V.held.at(x, st2, n, 0n, t) == True{} : Bool}}
  K.bool.and_i(Hp.V.held.at(x, st2, n, 0n, t), R.Cells.is_eq([], Hp.Ptrs(m, n)), hheld, hptrs)

def up.node_nat.tm(+p: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +n: U32, +k: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +h0: {Hp.Fd(0n, m, n) == Mc.M.h.nat() : U32},
  +h2: {Hp.Fd(2n, m, n) == k : U32},
  +hchk: {Hp.V.chk(x, m, n, 0n, Hp.V.nat(U32.to_nat(k))) == True{} : Bool}) ->
  {Hp.V.tm(1n+p, x, m, n, 0n) == Some{Hp.V.nat(U32.to_nat(k))} : Maybe<&2, Bk.Term>}:
  match p:
    case 0n:
      +t = Hp.V.nat(U32.to_nat(k))
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.nat(), h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(2n, m, n), k, h2) :
        {Hp.V.keep(False{}, Some{Hp.V.nat(U32.to_nat(_))}, x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, t), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      {==}
    case 1n+f2:
      +t = Hp.V.nat(U32.to_nat(k))
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.nat(), h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(2n, m, n), k, h2) :
        {Hp.V.keep(False{}, Some{Hp.V.nat(U32.to_nat(_))}, x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, t), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      {==}

def up.node_nat(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +k: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0} : Cr.Cir.Cell}) ->
  {R.Node.ok(x, st2, n, [], Hp.V.nat(U32.to_nat(k))) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +t = Hp.V.nat(U32.to_nat(k))
  +epred = up.nat_pred_succ(U32.to_nat(Lg.St.next(st2)), hnpos)
  +p = Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n)
  +h0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0}, hc)
  +h2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0}, hc)
  +hd = Equal.cong(Bool, Bool, z => Hp.V.beq(True{}, z), El.Term.is_data(t), True{}, up.nat_is_data(U32.to_nat(k)))
  +hv = up.nat_vals(Hp.Cx.ds(x), U32.to_nat(k))
  +hq = up.v_nat_q_ok(U32.to_nat(k))
  +hl = up.v_nat_leaf_ok(U32.to_nat(k), x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n)
  +hfv = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.nat(), h0) :
      {Bool.pick(Bool, U32.is_zero(U32.and(_, 63)),
        U32.is_zero(U32.shrn(_, 13n)) || U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.var(Hp.Fd(2n, m, n))),
        U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.kids(m, n))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.nat(), h0) :
      {U32.is_eq(0, U32.max(
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 1)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, n)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 2n)))),
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 2)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, n)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 3n)))))) == True{} : Bool}
    {==}) : {Hp.V.fv.ok(m, n) == True{} : Bool}}
  +hst = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.nat(), h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
        (Hp.V.all.static(Hp.Ptrs(m, n), m) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n))))) == True{} : Bool};
    {==}) : {Hp.V.st.ok(m, n) == True{} : Bool}}
  +hchk = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.nat(), h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), El.Term.is_data(t)) &&
       (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
       (Bool.not(U32.is_eq(U32.and(_, 63), Mc.T.con())) || U32.is_ne(U32.and(_, Mc.F.value()), 0)) &&
       Hp.V.q.ok(U32.and(U32.shrn(_, 6n), 3), t) &&
       Hp.V.leaf.ok(x, U32.is_zero(U32.shrn(_, 13n)), Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t) &&
       Hp.V.fv.ok(m, n) && Hp.V.st.ok(m, n) == True{} : Bool}
    K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} &&
      Hp.V.q.ok(1, t) && Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t) && Hp.V.fv.ok(m, n),
      Hp.V.st.ok(m, n),
      K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} &&
        Hp.V.q.ok(1, t) && Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t),
        Hp.V.fv.ok(m, n),
        K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} && Hp.V.q.ok(1, t),
          Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t),
          K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{}, Hp.V.q.ok(1, t),
            K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}), True{},
              K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)), El.Eval.vals(Hp.Cx.ds(x), t, False{}), hd, hv), {==}),
            hq),
          hl),
        hfv),
      hst)) : {Hp.V.chk(x, m, n, 0n, t) == True{} : Bool}}
  +htm = up.node_nat.tm(p, x, m, n, k, hn0, h0, h2, hchk)
  +hmk = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.nat(), h0) :
      {Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))),
        Hs.Tbl.mask(U32.and(_, 63))) == 0 : U32}; {==}) : {Hp.V.mask(m, n) == 0 : U32}}
  +htg0 = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.nat(), h0) : {U32.is_zero(U32.and(_, 63)) == False{} : Bool}; {==}) :
    {U32.is_zero(Hp.Tg(m, n)) == False{} : Bool}}
  +hptrs = {(%Equal.sym(U32, Hp.V.mask(m, n), 0, hmk) :
      {R.Cells.is_eq([], Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, n), []))) == True{} : Bool};
    {==}) : {R.Cells.is_eq([], Hp.Ptrs(m, n)) == True{} : Bool}}
  +hheld = {(%epred : {Hp.V.is(Hp.V.tm(_, x, m, n, 0n), t) && Hp.V.rc(_, m, n, 0n) == True{} : Bool}
    K.bool.and_i(Hp.V.is(Hp.V.tm(1n+p, x, m, n, 0n), t), Hp.V.rc(1n+p, m, n, 0n),
      up.v_is_of(Hp.V.tm(1n+p, x, m, n, 0n), t, htm), up.v_rc_leaf(p, m, n, 0n, htg0, hmk))) : {Hp.V.held.at(x, st2, n, 0n, t) == True{} : Bool}}
  K.bool.and_i(Hp.V.held.at(x, st2, n, 0n, t), R.Cells.is_eq([], Hp.Ptrs(m, n)), hheld, hptrs)

def up.rel_gt_zero(c: Cmp, +x: Nat, r: N.Rel(c, x, 0n), +hnz: {Nat.is_eq(x, 0n) == False{} : Bool}) ->
  {Cmp.is_gt(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(0n, N.le_trans(1n, 1n+x, 0n, N.le_zero(x), r)))
    case EQ{}:
      K.bool.tf({False{} == True{} : Bool},
        Equal.trans(Bool, True{}, Nat.is_eq(x, 0n), False{},
          Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, x, Equal.sym(Nat, x, 0n, r)), hnz))
    case GT{}:
      {==}

def up.u32_gt_zero(+fv: U32, +hnz: {U32.is_zero(fv) == False{} : Bool}) -> {U32.is_gt(fv, 0) == True{} : Bool}:
  up.rel_gt_zero(U32.cmp(fv, 0), U32.to_nat(fv), N.U32.rel(fv, 0), up.u32_ne_to_nat(fv, 0, hnz))

def up.u32_sub_zero(fv: U32) -> {U32.sub(fv, 0) == fv : U32}:
  match fv:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, w, N.ones(32n, 0n), True{}, True{}), w, RN.nth.adc_zero_t(32n, w))

def up.u32_img_down_0(+fv: U32) -> {Mc.Img.down(fv, 0) == fv : U32}:
  K.bool.case(U32.is_eq(fv, 524287), {Mc.Img.down(fv, 0) == fv : U32},
    ht => (
      %Equal.sym(Bool, U32.is_eq(fv, 524287), True{}, ht) :
        {Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(fv, 0), U32.sub(fv, 0), 0)) == fv : U32}
      Equal.sym(U32, fv, 524287, up.u32_eq_ok(fv, 524287, ht))),
    hf => (
      %Equal.sym(Bool, U32.is_eq(fv, 524287), False{}, hf) :
        {Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(fv, 0), U32.sub(fv, 0), 0)) == fv : U32}
      K.bool.case(U32.is_zero(fv), {Bool.pick(U32, U32.is_gt(fv, 0), U32.sub(fv, 0), 0) == fv : U32},
        hz => (
          +e0 = K.u32.is_zero_t(fv, hz)
          %Equal.sym(U32, fv, 0, e0) : {Bool.pick(U32, U32.is_gt(_, 0), U32.sub(_, 0), 0) == _ : U32}
          {==}),
        hnz => (
          %Equal.sym(Bool, U32.is_gt(fv, 0), True{}, up.u32_gt_zero(fv, hnz)) : {Bool.pick(U32, _, U32.sub(fv, 0), 0) == fv : U32}
          up.u32_sub_zero(fv)))))

def up.u32_max_lt(+a: U32, +b: U32, +c: U32, +ha: {U32.is_lt(a, c) == True{} : Bool}, +hb: {U32.is_lt(b, c) == True{} : Bool}) ->
  {U32.is_lt(U32.max(a, b), c) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      K.bool.case(U32.is_lt(U32{x}, U32{y}), {U32.is_lt(Bool.pick(U32, U32.is_lt(U32{x}, U32{y}), U32{y}, U32{x}), c) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), True{}, ht) : {U32.is_lt(Bool.pick(U32, _, U32{y}, U32{x}), c) == True{} : Bool}
          hb),
        hf => (
          %Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), False{}, hf) : {U32.is_lt(Bool.pick(U32, _, U32{y}, U32{x}), c) == True{} : Bool}
          ha))

def up.node_tup_val.fl_fits(dflag: Bool) ->
  {U32.is_lt(Mc.T.tup(), 64) && U32.is_lt(1, 4) && U32.is_eq(U32.and(Bool.pick(U32, dflag, 768, 256), 4294959359), 0) == True{} : Bool}:
  match dflag:
    case True{}:
      {==}
    case False{}:
      {==}

def up.node_tup_val.fl_nbld(dflag: Bool) -> {Hs.Hd.has(Bool.pick(U32, dflag, 768, 256), Mc.F.build()) == False{} : Bool}:
  match dflag:
    case True{}:
      {==}
    case False{}:
      {==}

def up.node_tup_val.fl_nst(dflag: Bool) -> {Hs.Hd.has(Bool.pick(U32, dflag, 768, 256), Mc.F.static()) == False{} : Bool}:
  match dflag:
    case True{}:
      {==}
    case False{}:
      {==}

def up.node_tup_val.fl_data(dflag: Bool) -> {Hs.Hd.has(Bool.pick(U32, dflag, 768, 256), Mc.F.data()) == dflag : Bool}:
  match dflag:
    case True{}:
      {==}
    case False{}:
      {==}

def up.node_tup_val(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +ca: U32, +cb: U32, +ta: Bk.Term, +tb: Bk.Term,
  +dflag: Bool, +fv: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnge2: N.Le(2n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), 1, Bool.pick(U32, dflag, 768, 256), fv), 1, ca, cb} : Cr.Cir.Cell},
  +hfv_lt: {U32.is_lt(fv, 524288) == True{} : Bool},
  +hfv_eq: {fv == U32.max(Hp.Fv(Lg.St.cells(st2), ca), Hp.Fv(Lg.St.cells(st2), cb)) : U32},
  +hd_eq: {dflag == (El.Term.is_data(ta) && El.Term.is_data(tb)) : Bool},
  +hva: {El.Eval.vals(Hp.Cx.ds(x), ta, False{}) == True{} : Bool},
  +hvb: {El.Eval.vals(Hp.Cx.ds(x), tb, False{}) == True{} : Bool},
  +ha_tm: {Hp.V.tm(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), x, Lg.St.cells(st2), ca, 0n) == Some{ta} : Maybe<&2, Bk.Term>},
  +hb_tm: {Hp.V.tm(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), x, Lg.St.cells(st2), cb, 0n) == Some{tb} : Maybe<&2, Bk.Term>},
  +ha_rc: {Hp.V.rc(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), Lg.St.cells(st2), ca, 0n) == True{} : Bool},
  +hb_rc: {Hp.V.rc(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), Lg.St.cells(st2), cb, 0n) == True{} : Bool}) ->
  {R.Node.ok(x, st2, n, [Hp.Rt{ca, 0n, ta}, Hp.Rt{cb, 0n, tb}], Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb}) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +fl = Bool.pick(U32, dflag, 768, 256)
  +hdr = Mc.Img.header(Mc.T.tup(), 1, fl, fv)
  +t : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb}
  +hfits = K.bool.and_i(U32.is_lt(Mc.T.tup(), 64) && U32.is_lt(1, 4) && U32.is_eq(U32.and(fl, 4294959359), 0),
    U32.is_lt(fv, 524288), up.node_tup_val.fl_fits(dflag), hfv_lt)
  +h0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{hdr, 1, ca, cb}, hc)
  +h2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{hdr, 1, ca, cb}, hc)
  +h3 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{hdr, 1, ca, cb}, hc)
  +etg = Equal.trans(U32, Hp.Tg(m, n), Hs.Hd.tag(hdr), Mc.T.tup(),
    Equal.cong(U32, U32, z => Hs.Hd.tag(z), Hp.Fd(0n, m, n), hdr, h0), Hs.hd.tag_of(Mc.T.tup(), 1, fl, fv, hfits))
  +eqn = Equal.trans(U32, Hp.Qn(m, n), Hs.Hd.q(hdr), 1,
    Equal.cong(U32, U32, z => Hs.Hd.q(z), Hp.Fd(0n, m, n), hdr, h0), Hs.hd.q_of(Mc.T.tup(), 1, fl, fv, hfits))
  +efv = Equal.trans(U32, Hp.Fv(m, n), Hs.Hd.fv(hdr), fv,
    Equal.cong(U32, U32, z => Hs.Hd.fv(z), Hp.Fd(0n, m, n), hdr, h0), Hs.hd.fv_of(Mc.T.tup(), 1, fl, fv, hfits))
  +ebld = Equal.trans(Bool, Hp.Fl(m, n, Mc.F.build()), Hs.Hd.has(fl, Mc.F.build()), False{},
    Equal.trans(Bool, Hp.Fl(m, n, Mc.F.build()), Hs.Hd.has(hdr, Mc.F.build()), Hs.Hd.has(fl, Mc.F.build()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.build()), Hp.Fd(0n, m, n), hdr, h0),
      Hs.hd.has_of(Mc.T.tup(), 1, fl, fv, Mc.F.build(), hfits, {==})),
    up.node_tup_val.fl_nbld(dflag))
  +est = Equal.trans(Bool, Hp.Fl(m, n, Mc.F.static()), Hs.Hd.has(fl, Mc.F.static()), False{},
    Equal.trans(Bool, Hp.Fl(m, n, Mc.F.static()), Hs.Hd.has(hdr, Mc.F.static()), Hs.Hd.has(fl, Mc.F.static()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.static()), Hp.Fd(0n, m, n), hdr, h0),
      Hs.hd.has_of(Mc.T.tup(), 1, fl, fv, Mc.F.static(), hfits, {==})),
    up.node_tup_val.fl_nst(dflag))
  +edata = Equal.trans(Bool, Hp.Fl(m, n, Mc.F.data()), Hs.Hd.has(fl, Mc.F.data()), dflag,
    Equal.trans(Bool, Hp.Fl(m, n, Mc.F.data()), Hs.Hd.has(hdr, Mc.F.data()), Hs.Hd.has(fl, Mc.F.data()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.data()), Hp.Fd(0n, m, n), hdr, h0),
      Hs.hd.has_of(Mc.T.tup(), 1, fl, fv, Mc.F.data(), hfits, {==})),
    up.node_tup_val.fl_data(dflag))
  +hmk = {(%Equal.sym(Bool, Hp.Fl(m, n, Mc.F.build()), False{}, ebld) :
      {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, n), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, n))) == 3 : U32}
    %Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) : {Hs.Tbl.mask(_) == 3 : U32}
    {==}) : {Hp.V.mask(m, n) == 3 : U32}}
  +hfv_ok = {(%Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) :
      {Bool.pick(Bool, U32.is_zero(_),
        U32.is_zero(Hp.Fv(m, n)) || U32.is_eq(Hp.Fv(m, n), Hp.V.fv.var(Hp.Fd(2n, m, n))),
        U32.is_eq(Hp.Fv(m, n), U32.max(
          Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, n)), U32.from_nat(Hs.Tbl.bind(_, 2n)))),
          Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, n)), U32.from_nat(Hs.Tbl.bind(_, 3n))))))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(2n, m, n), ca, h2) :
      {U32.is_eq(Hp.Fv(m, n), U32.max(Mc.Img.down(Hp.Fv(m, _), 0), Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, n)), 0))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(3n, m, n), cb, h3) :
      {U32.is_eq(Hp.Fv(m, n), U32.max(Mc.Img.down(Hp.Fv(m, ca), 0), Mc.Img.down(Hp.Fv(m, _), 0))) == True{} : Bool}
    %Equal.sym(U32, Mc.Img.down(Hp.Fv(m, ca), 0), Hp.Fv(m, ca), up.u32_img_down_0(Hp.Fv(m, ca))) :
      {U32.is_eq(Hp.Fv(m, n), U32.max(_, Mc.Img.down(Hp.Fv(m, cb), 0))) == True{} : Bool}
    %Equal.sym(U32, Mc.Img.down(Hp.Fv(m, cb), 0), Hp.Fv(m, cb), up.u32_img_down_0(Hp.Fv(m, cb))) :
      {U32.is_eq(Hp.Fv(m, n), U32.max(Hp.Fv(m, ca), _)) == True{} : Bool}
    %Equal.sym(U32, Hp.Fv(m, n), fv, efv) : {U32.is_eq(_, U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb))) == True{} : Bool}
    %Equal.sym(U32, fv, U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb)), hfv_eq) :
      {U32.is_eq(_, U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb))) == True{} : Bool}
    up.u32_eq_refl(U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb)))) : {Hp.V.fv.ok(m, n) == True{} : Bool}}
  +hb1 = K.bool.not_f(Hp.Fl(m, n, Mc.F.build()), ebld)
  +hb2 = {(%Equal.sym(Bool, Hp.Fl(m, n, Mc.F.data()), dflag, edata) : {Hp.V.beq(_, El.Term.is_data(ta) && El.Term.is_data(tb)) == True{} : Bool}
    %Equal.sym(Bool, dflag, El.Term.is_data(ta) && El.Term.is_data(tb), hd_eq) : {Hp.V.beq(_, El.Term.is_data(ta) && El.Term.is_data(tb)) == True{} : Bool}
    up.v_beq_refl(El.Term.is_data(ta) && El.Term.is_data(tb))) : {Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) == True{} : Bool}}
  +hb3 = K.bool.or_r(Bool.not(Hp.Fl(m, n, Mc.F.value())), El.Eval.vals(Hp.Cx.ds(x), ta, False{}) && El.Eval.vals(Hp.Cx.ds(x), tb, False{}),
    K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), ta, False{}), El.Eval.vals(Hp.Cx.ds(x), tb, False{}), hva, hvb))
  +hb4 = {(%Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) : {Bool.not(U32.is_eq(_, Mc.T.con())) || Hp.Fl(m, n, Mc.F.value()) == True{} : Bool}; {==}) :
    {Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value()) == True{} : Bool}}
  +hb5 = {(%Equal.sym(U32, Hp.Qn(m, n), 1, eqn) : {U32.is_eq(_, 1) == True{} : Bool}; {==}) : {Hp.V.q.ok(Hp.Qn(m, n), t) == True{} : Bool}}
  +hb8 = K.bool.or_l(Bool.not(Hp.Fl(m, n, Mc.F.static())),
    Hp.V.all.static(Hp.Ptrs(m, n), m) && (Bool.not(U32.is_zero(Hp.Tg(m, n))) || Bool.not(U32.is_zero(Hp.Fv(m, n)))),
    K.bool.not_f(Hp.Fl(m, n, Mc.F.static()), est))
  +hchk = K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value())) &&
    Hp.V.q.ok(Hp.Qn(m, n), t) && True{} && Hp.V.fv.ok(m, n), Hp.V.st.ok(m, n),
    K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value())) &&
      Hp.V.q.ok(Hp.Qn(m, n), t) && True{}, Hp.V.fv.ok(m, n),
      K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
        (Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, n), t), True{},
        K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
          (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
          (Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value())), Hp.V.q.ok(Hp.Qn(m, n), t),
          K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
            (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
            Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value()),
            K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)),
              Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}),
              K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())), Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)), hb1, hb2), hb3),
            hb4),
          hb5),
        {==}),
      hfv_ok),
    hb8)
  +f2 = Nat.sub(U32.to_nat(Lg.St.next(st2)), 2n)
  +ep1 = up.nat_pred_succ(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n),
    N.le_rw_l(Nat.sub(2n, 1n), 1n, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), {==},
      up.nat_sub_le_mono_l(2n, U32.to_nat(Lg.St.next(st2)), 1n, hnge2)))
  +ef1 = Equal.trans(Nat, 1n+f2, 1n+Nat.sub(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), 1n), Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n),
    Equal.cong(Nat, Nat, z => 1n+z, f2, Nat.sub(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), 1n),
      Equal.sym(Nat, Nat.sub(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), 1n), f2, up.nat_sub_sub(U32.to_nat(Lg.St.next(st2)), 1n, 1n))),
    ep1)
  +e2p = Equal.trans(Nat, 2n+f2, 1n+Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), U32.to_nat(Lg.St.next(st2)),
    Equal.cong(Nat, Nat, z => 1n+z, 1n+f2, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), ef1),
    up.nat_pred_succ(U32.to_nat(Lg.St.next(st2)), N.weaken(1n, U32.to_nat(Lg.St.next(st2)), hnge2)))
  +ha_tm2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f2, x, m, ca, 0n), Hp.V.tm(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), x, m, ca, 0n), Some{ta},
    Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m, ca, 0n), 1n+f2, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), ef1), ha_tm)
  +hb_tm2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f2, x, m, cb, 0n), Hp.V.tm(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), x, m, cb, 0n), Some{tb},
    Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m, cb, 0n), 1n+f2, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), ef1), hb_tm)
  +ha_rc2 = Equal.trans(Bool, Hp.V.rc(1n+f2, m, ca, 0n), Hp.V.rc(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), m, ca, 0n), True{},
    Equal.cong(Nat, Bool, z => Hp.V.rc(z, m, ca, 0n), 1n+f2, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), ef1), ha_rc)
  +hb_rc2 = Equal.trans(Bool, Hp.V.rc(1n+f2, m, cb, 0n), Hp.V.rc(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), m, cb, 0n), True{},
    Equal.cong(Nat, Bool, z => Hp.V.rc(z, m, cb, 0n), 1n+f2, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), ef1), hb_rc)
  +htm = {(%Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
      {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)),
        e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
        tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
    %Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) :
      {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(_), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)),
        e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
        tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
    %Equal.sym(U32, Hp.Qn(m, n), 1, eqn) :
      {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{Hp.V.quan(_), a, b}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), 0n), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), 0n)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
    %Equal.sym(U32, Hp.Fd(2n, m, n), ca, h2) :
      {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Hp.V.tm(1n+f2, x, m, _, 0n), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), 0n)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
    %Equal.sym(U32, Hp.Fd(3n, m, n), cb, h3) :
      {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Hp.V.tm(1n+f2, x, m, ca, 0n), Hp.V.tm(1n+f2, x, m, _, 0n)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
    %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f2, x, m, ca, 0n), Some{ta}, ha_tm2) :
      {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, _, Hp.V.tm(1n+f2, x, m, cb, 0n)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
    %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f2, x, m, cb, 0n), Some{tb}, hb_tm2) :
      {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Some{ta}, _), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
    %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, t), True{}, hchk) :
      {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
    {==}) : {Hp.V.tm(2n+f2, x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}}
  +hrc = {(%Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) :
      {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, n)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, n)), 0n),
        Hp.V.rc.kid(U32.and(Hp.V.mask(m, n), 1), Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, n), Nat.add(0n, Hs.Tbl.bind(_, 2n)))) &&
        Hp.V.rc.kid(U32.and(Hp.V.mask(m, n), 2), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, n), Nat.add(0n, Hs.Tbl.bind(_, 3n))))) == True{} : Bool}
    %Equal.sym(U32, Hp.V.mask(m, n), 3, hmk) :
      {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, n), 0n)) &&
       Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, n), 0n)) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(2n, m, n), ca, h2) :
      {Hp.V.rc(1n+f2, m, _, 0n) && Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, n), 0n) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(3n, m, n), cb, h3) :
      {Hp.V.rc(1n+f2, m, ca, 0n) && Hp.V.rc(1n+f2, m, _, 0n) == True{} : Bool}
    K.bool.and_i(Hp.V.rc(1n+f2, m, ca, 0n), Hp.V.rc(1n+f2, m, cb, 0n), ha_rc2, hb_rc2)) : {Hp.V.rc(2n+f2, m, n, 0n) == True{} : Bool}}
  +hptrs = {(%Equal.sym(U32, Hp.V.mask(m, n), 3, hmk) :
      {R.Cells.is_eq([ca, cb], Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, n), []))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(2n, m, n), ca, h2) : {U32.is_eq(ca, _) && (U32.is_eq(cb, Hp.Fd(3n, m, n)) && True{}) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(3n, m, n), cb, h3) : {U32.is_eq(ca, ca) && (U32.is_eq(cb, _) && True{}) == True{} : Bool}
    K.bool.and_i(U32.is_eq(ca, ca), U32.is_eq(cb, cb) && True{}, up.u32_eq_refl(ca), K.bool.and_i(U32.is_eq(cb, cb), True{}, up.u32_eq_refl(cb), {==}))) :
    {R.Cells.is_eq([ca, cb], Hp.Ptrs(m, n)) == True{} : Bool}}
  +hheld = {(%e2p : {Hp.V.is(Hp.V.tm(_, x, m, n, 0n), t) && Hp.V.rc(_, m, n, 0n) == True{} : Bool}
    K.bool.and_i(Hp.V.is(Hp.V.tm(2n+f2, x, m, n, 0n), t), Hp.V.rc(2n+f2, m, n, 0n),
      up.v_is_of(Hp.V.tm(2n+f2, x, m, n, 0n), t, htm), hrc)) : {Hp.V.held.at(x, st2, n, 0n, t) == True{} : Bool}}
  K.bool.and_i(Hp.V.held.at(x, st2, n, 0n, t), R.Cells.is_eq([ca, cb], Hp.Ptrs(m, n)), hheld, hptrs)

def up.node_tup_data(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +ca: U32, +cb: U32, +ta: Bk.Term, +tb: Bk.Term,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnge2: N.Le(2n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{842, 1, ca, cb} : Cr.Cir.Cell},
  +hfva: {Hp.Fv(Lg.St.cells(st2), ca) == 0 : U32},
  +hfvb: {Hp.Fv(Lg.St.cells(st2), cb) == 0 : U32},
  +hda: {El.Term.is_data(ta) == True{} : Bool},
  +hdb: {El.Term.is_data(tb) == True{} : Bool},
  +hva: {El.Eval.vals(Hp.Cx.ds(x), ta, False{}) == True{} : Bool},
  +hvb: {El.Eval.vals(Hp.Cx.ds(x), tb, False{}) == True{} : Bool},
  +ha_tm: {Hp.V.tm(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), x, Lg.St.cells(st2), ca, 0n) == Some{ta} : Maybe<&2, Bk.Term>},
  +hb_tm: {Hp.V.tm(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), x, Lg.St.cells(st2), cb, 0n) == Some{tb} : Maybe<&2, Bk.Term>},
  +ha_rc: {Hp.V.rc(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), Lg.St.cells(st2), ca, 0n) == True{} : Bool},
  +hb_rc: {Hp.V.rc(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), Lg.St.cells(st2), cb, 0n) == True{} : Bool}) ->
  {R.Node.ok(x, st2, n, [Hp.Rt{ca, 0n, ta}, Hp.Rt{cb, 0n, tb}], Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb}) == True{} : Bool}:
  +hfv_eq = {(%Equal.sym(U32, Hp.Fv(Lg.St.cells(st2), ca), 0, hfva) : {0 == U32.max(_, Hp.Fv(Lg.St.cells(st2), cb)) : U32}
    %Equal.sym(U32, Hp.Fv(Lg.St.cells(st2), cb), 0, hfvb) : {0 == U32.max(0, _) : U32}
    {==}) : {0 == U32.max(Hp.Fv(Lg.St.cells(st2), ca), Hp.Fv(Lg.St.cells(st2), cb)) : U32}}
  +hd_eq = Equal.sym(Bool, El.Term.is_data(ta) && El.Term.is_data(tb), True{}, K.bool.and_i(El.Term.is_data(ta), El.Term.is_data(tb), hda, hdb))
  up.node_tup_val(x, st2, n, ca, cb, ta, tb, True{}, 0, hn0, hnge2, hc, {==}, hfv_eq, hd_eq, hva, hvb, ha_tm, hb_tm, ha_rc, hb_rc)

def up.u32_tup_hdr_pick(b: Bool, +fv: U32) ->
  {U32.or(U32.or(330, Bool.pick(U32, b, 512, 0)), U32.shln(fv, 13n)) ==
   Mc.Img.header(Mc.T.tup(), 1, Bool.pick(U32, b, 768, 256), fv) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def up.u32_tup_con1_hdr(+f0: U32) ->
  {U32.or(U32.or(330, U32.and(f0, Mc.F.data())), U32.shln(U32.shrn(f0, 13n), 13n)) ==
   Mc.Img.header(Mc.T.tup(), 1, Bool.pick(U32, U32.is_ne(U32.and(f0, Mc.F.data()), 0), 768, 256), U32.shrn(f0, 13n)) : U32}:
  +ea = up.u32_and_pow2(f0, 9n)
  %Equal.sym(U32, U32.and(f0, 512), Bool.pick(U32, U32.is_ne(U32.and(f0, 512), 0), 512, 0), ea) :
    {U32.or(U32.or(330, _), U32.shln(U32.shrn(f0, 13n), 13n)) ==
     Mc.Img.header(Mc.T.tup(), 1, Bool.pick(U32, U32.is_ne(U32.and(f0, 512), 0), 768, 256), U32.shrn(f0, 13n)) : U32}
  up.u32_tup_hdr_pick(U32.is_ne(U32.and(f0, 512), 0), U32.shrn(f0, 13n))

def up.u32_tup_con2_hdr(+fa: U32, +fb: U32) ->
  {U32.or(U32.or(330, U32.and(U32.and(fb, U32.or(fa, 0)), Mc.F.data())), U32.shln(U32.max(U32.shrn(fa, 13n), U32.shrn(fb, 13n)), 13n)) ==
   Mc.Img.header(Mc.T.tup(), 1, Bool.pick(U32, U32.is_ne(U32.and(fa, Mc.F.data()), 0) && U32.is_ne(U32.and(fb, Mc.F.data()), 0), 768, 256),
     U32.max(U32.shrn(fa, 13n), U32.shrn(fb, 13n))) : U32}:
  +e1 = Equal.cong(U32, U32, z => U32.and(U32.and(fb, z), 512), U32.or(fa, 0), fa, Hs.mask.or_zero(fa))
  +e2 = Hs.mask.and_and(fb, fa, 512)
  +e3 = Equal.cong(U32, U32, z => U32.and(fb, z), U32.and(fa, 512), Bool.pick(U32, U32.is_ne(U32.and(fa, 512), 0), 512, 0), up.u32_and_pow2(fa, 9n))
  +efl = Equal.trans(U32, U32.and(U32.and(fb, U32.or(fa, 0)), 512), U32.and(fb, Bool.pick(U32, U32.is_ne(U32.and(fa, 512), 0), 512, 0)),
    Bool.pick(U32, U32.is_ne(U32.and(fa, 512), 0) && U32.is_ne(U32.and(fb, 512), 0), 512, 0),
    Equal.trans(U32, U32.and(U32.and(fb, U32.or(fa, 0)), 512), U32.and(U32.and(fb, fa), 512),
      U32.and(fb, Bool.pick(U32, U32.is_ne(U32.and(fa, 512), 0), 512, 0)), e1,
      Equal.trans(U32, U32.and(U32.and(fb, fa), 512), U32.and(fb, U32.and(fa, 512)),
        U32.and(fb, Bool.pick(U32, U32.is_ne(U32.and(fa, 512), 0), 512, 0)), e2, e3)),
    K.bool.case(U32.is_ne(U32.and(fa, 512), 0),
      {U32.and(fb, Bool.pick(U32, U32.is_ne(U32.and(fa, 512), 0), 512, 0)) ==
       Bool.pick(U32, U32.is_ne(U32.and(fa, 512), 0) && U32.is_ne(U32.and(fb, 512), 0), 512, 0) : U32},
      ht => (
        %Equal.sym(Bool, U32.is_ne(U32.and(fa, 512), 0), True{}, ht) :
          {U32.and(fb, Bool.pick(U32, _, 512, 0)) == Bool.pick(U32, _ && U32.is_ne(U32.and(fb, 512), 0), 512, 0) : U32}
        up.u32_and_pow2(fb, 9n)),
      hf => (
        %Equal.sym(Bool, U32.is_ne(U32.and(fa, 512), 0), False{}, hf) :
          {U32.and(fb, Bool.pick(U32, _, 512, 0)) == Bool.pick(U32, _ && U32.is_ne(U32.and(fb, 512), 0), 512, 0) : U32}
        Hs.mask.and_zero(fb))))
  %Equal.sym(U32, U32.and(U32.and(fb, U32.or(fa, 0)), 512),
    Bool.pick(U32, U32.is_ne(U32.and(fa, 512), 0) && U32.is_ne(U32.and(fb, 512), 0), 512, 0), efl) :
    {U32.or(U32.or(330, _), U32.shln(U32.max(U32.shrn(fa, 13n), U32.shrn(fb, 13n)), 13n)) ==
     Mc.Img.header(Mc.T.tup(), 1, Bool.pick(U32, U32.is_ne(U32.and(fa, 512), 0) && U32.is_ne(U32.and(fb, 512), 0), 768, 256),
       U32.max(U32.shrn(fa, 13n), U32.shrn(fb, 13n))) : U32}
  up.u32_tup_hdr_pick(U32.is_ne(U32.and(fa, 512), 0) && U32.is_ne(U32.and(fb, 512), 0), U32.max(U32.shrn(fa, 13n), U32.shrn(fb, 13n)))

# =============================================================================
# Section 3: Chains, Make/Store Commutation, In-Place Heap Ops, and M.inc
# =============================================================================

# 3A. Chain extractors, up.chs_nth, up.local_oob, up.chs_len_le_nx, up.h_add_empty_ch
# -----------------------------------------------------------------------------------

def up.chs_con_p7(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(Lg.St.cells(st), c, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(Lg.St.cells(st), c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
    Hp.V.beq(Hp.Fl(Lg.St.cells(st), c, Mc.F.known()), Hp.V.ag.k(ag)) &&
    Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), 0n, Hp.V.ag.t(ag)) == True{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
    Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), h)

def up.chs_con_rest(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.Chs.go(rest, x, st, Hp.Fd(1n, Lg.St.cells(st), c)) == True{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.and_r(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
    Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), h)

def up.chs_con_p6(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(Lg.St.cells(st), c, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(Lg.St.cells(st), c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
    Hp.V.beq(Hp.Fl(Lg.St.cells(st), c, Mc.F.known()), Hp.V.ag.k(ag)) == True{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)),
    Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), up.chs_con_p7(x, st, ag, rest, c, h))

def up.chs_con_held(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), 0n, Hp.V.ag.t(ag)) == True{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.and_r(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)),
    Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), up.chs_con_p7(x, st, ag, rest, c, h))

def up.chs_con_p5(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(Lg.St.cells(st), c, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(Lg.St.cells(st), c), Mc.Img.quan(Hp.V.ag.q(ag))) == True{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))),
    Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), up.chs_con_p6(x, st, ag, rest, c, h))

def up.chs_con_kn(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.Fl(Lg.St.cells(st), c, Mc.F.known()) == Hp.V.ag.k(ag) : Bool}:
  +m = Lg.St.cells(st)
  up.beq_ok(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag),
    K.bool.and_r(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
      Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
      U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))),
      Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), up.chs_con_p6(x, st, ag, rest, c, h)))

def up.chs_con_p4(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(Lg.St.cells(st), c, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.K.arg()) == True{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
    U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), up.chs_con_p5(x, st, ag, rest, c, h))

def up.chs_con_qn(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.Qn(Lg.St.cells(st), c) == Mc.Img.quan(Hp.V.ag.q(ag)) : U32}:
  +m = Lg.St.cells(st)
  up.u32_eq_ok(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag)),
    K.bool.and_r(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
      Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
      U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), up.chs_con_p5(x, st, ag, rest, c, h)))

def up.chs_con_p3(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(Lg.St.cells(st), c, Mc.F.static())) == True{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), up.chs_con_p4(x, st, ag, rest, c, h))

def up.chs_con_tg(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32}:
  +m = Lg.St.cells(st)
  up.u32_eq_ok(Hp.Tg(m, c), Mc.K.arg(),
    K.bool.and_r(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
      Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), up.chs_con_p4(x, st, ag, rest, c, h)))

def up.chs_con_p2(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
    Bool.not(Hp.Fl(m, c, Mc.F.static())), up.chs_con_p3(x, st, ag, rest, c, h))

def up.chs_con_nst(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == False{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.not_t(Hp.Fl(m, c, Mc.F.static()),
    K.bool.and_r(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
      Bool.not(Hp.Fl(m, c, Mc.F.static())), up.chs_con_p3(x, st, ag, rest, c, h)))

def up.chs_con_own(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) -> {Hp.V.own(x, st, c) == True{} : Bool}:
  K.bool.and_l(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), up.chs_con_p2(x, st, ag, rest, c, h))

def up.chs_con_cell(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) -> {Lg.St.is_cell(st, c) == True{} : Bool}:
  K.bool.and_r(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), up.chs_con_p2(x, st, ag, rest, c, h))

def up.chs_cells_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool}:
  +hcov = up.h_cov(x, st, L, rs, fs, chs, hs)
  +hheld_in = K.bool.and_r(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)),
    Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L),
    K.bool.and_l(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)) && Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L),
      Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov))
  +hfc = RP.pr.all_in_app_r(Hp.Rts.cells(rs, st),
    List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L, hheld_in)
  RP.pr.all_in_app_r(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st), x, st, L, hfc)

def up.chs_con_ptrs_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs_all: List<&2, Hp.Ch>, +c: U32, +ag: A.Ag, +rest: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, chs_all) == True{} : Bool},
  +hgo: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(Con{ag, rest}, st, c), x, st, L) == True{} : Bool}) ->
  {K.Mem(L, c) == True{} : Bool} &
  ({Hp.Ptrs(Lg.St.cells(st), c) == [Hp.Fd(2n, Lg.St.cells(st), c)] : List<&2, U32>} &
   ({Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool} &
    {Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool})):
  +m = Lg.St.cells(st)
  +hfix = up.h_fix(x, st, L, rs, fs, chs_all, hs)
  +hown = up.chs_con_own(x, st, ag, rest, c, hgo)
  +hin_c = K.bool.and_l(Hp.V.in(x, st, L, c),
    Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
  +hin_tail = K.bool.and_r(Hp.V.in(x, st, L, c),
    Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
  +hin_p = RP.pr.all_in_app_l(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L, hin_tail)
  +hin_r = RP.pr.all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L, hin_tail)
  +hmL = RP.pr.own_in_live(x, st, L, c, hfix, hown, hin_c)
  +hcov = up.h_cov(x, st, L, rs, fs, chs_all, hs)
  +hcov_go = K.bool.and_l(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, chs_all)),
    Hp.V.all.in(Hp.V.held(st, rs, fs, chs_all), x, st, L),
    K.bool.and_l(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, chs_all)) && Hp.V.all.in(Hp.V.held(st, rs, fs, chs_all), x, st, L),
      Nat.is_le(Hp.V.stat(L, m), 6144n), hcov))
  +hcov_c = RP.pr.cov_go_mem(L, m, Hp.V.held(st, rs, fs, chs_all), c, hcov_go, hmL)
  +hnb_c = K.bool.not_t(Hp.Fl(m, c, Mc.F.build()),
    K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(Hp.V.held(st, rs, fs, chs_all), c),
      K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(Hp.V.held(st, rs, fs, chs_all), c)),
        Hp.V.st.ok(m, c), hcov_c)))
  +eptrs = RP.pr.arg_ptrs(m, c, hnb_c, up.chs_con_tg(x, st, ag, rest, c, hgo))
  +hin_vc = RP.pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)), [], x, st, L,
    Equal.trans(Bool, Hp.V.all.in(Hp.V.cells.ptrs([Hp.Fd(2n, m, c)], st), x, st, L), Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L), True{},
      Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(Hp.V.cells.ptrs(z, st), x, st, L), [Hp.Fd(2n, m, c)], Hp.Ptrs(m, c),
        Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [Hp.Fd(2n, m, c)], eptrs)), hin_p))
  (hmL, (eptrs, (hin_vc, hin_r)))

def up.chs_con_ptrs_in.elim(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +rest: List<&2, A.Ag>, -R: Type,
  p: {K.Mem(L, c) == True{} : Bool} &
     ({Hp.Ptrs(Lg.St.cells(st), c) == [Hp.Fd(2n, Lg.St.cells(st), c)] : List<&2, U32>} &
      ({Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool} &
       {Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool})),
  k: @+hmL: {K.Mem(L, c) == True{} : Bool} ->
     @+eptrs: {Hp.Ptrs(Lg.St.cells(st), c) == [Hp.Fd(2n, Lg.St.cells(st), c)] : List<&2, U32>} ->
     @+hin_vc: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool} ->
     @+hin_r: {Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool} -> R) -> R:
  match p:
    case Tuple{+hmL, p1}:
      match p1:
        case Tuple{+eptrs, p2}:
          match p2:
            case Tuple{+hin_vc, hin_r}:
              k(hmL, eptrs, hin_vc, hin_r)

def up.chs_con_ptrs_in.mem(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +rest: List<&2, A.Ag>,
  p: {K.Mem(L, c) == True{} : Bool} &
     ({Hp.Ptrs(Lg.St.cells(st), c) == [Hp.Fd(2n, Lg.St.cells(st), c)] : List<&2, U32>} &
      ({Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool} &
       {Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}))) ->
  {K.Mem(L, c) == True{} : Bool}:
  up.chs_con_ptrs_in.elim(x, st, L, c, rest, {K.Mem(L, c) == True{} : Bool}, p, hmL => _ => _ => _ => hmL)

def up.chs_con_ptrs_in.ptrs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +rest: List<&2, A.Ag>,
  p: {K.Mem(L, c) == True{} : Bool} &
     ({Hp.Ptrs(Lg.St.cells(st), c) == [Hp.Fd(2n, Lg.St.cells(st), c)] : List<&2, U32>} &
      ({Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool} &
       {Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}))) ->
  {Hp.Ptrs(Lg.St.cells(st), c) == [Hp.Fd(2n, Lg.St.cells(st), c)] : List<&2, U32>}:
  up.chs_con_ptrs_in.elim(x, st, L, c, rest, {Hp.Ptrs(Lg.St.cells(st), c) == [Hp.Fd(2n, Lg.St.cells(st), c)] : List<&2, U32>}, p, _ => ep => _ => _ => ep)

def up.chs_con_ptrs_in.vc(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +rest: List<&2, A.Ag>,
  p: {K.Mem(L, c) == True{} : Bool} &
     ({Hp.Ptrs(Lg.St.cells(st), c) == [Hp.Fd(2n, Lg.St.cells(st), c)] : List<&2, U32>} &
      ({Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool} &
       {Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}))) ->
  {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  up.chs_con_ptrs_in.elim(x, st, L, c, rest, {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}, p, _ => _ => hvc => _ => hvc)

def up.chs_con_ptrs_in.rest(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +rest: List<&2, A.Ag>,
  p: {K.Mem(L, c) == True{} : Bool} &
     ({Hp.Ptrs(Lg.St.cells(st), c) == [Hp.Fd(2n, Lg.St.cells(st), c)] : List<&2, U32>} &
      ({Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool} &
       {Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}))) ->
  {Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  up.chs_con_ptrs_in.elim(x, st, L, c, rest, {Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}, p, _ => _ => _ => hr => hr)

def up.chs_con_wx_info(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +ce: U32, +e: List<&2, A.Ag>,
  +ca: U32, +q: Bk.Quan, +k: Bool, +tw: Bk.Term, +rest: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, tw}, rest}}, chs}}) == True{} : Bool}) ->
  {K.Mem(L, ca) == True{} : Bool} &
  ({Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), ca), 0n, tw) == True{} : Bool} &
   ({Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), ca)), x, st, L) == True{} : Bool} &
    ({Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), ca)) == True{} : Bool} &
     {Lg.St.is_cell(st, Hp.Fd(2n, Lg.St.cells(st), ca)) == True{} : Bool}))):
  +m = Lg.St.cells(st)
  +chs_all = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, tw}, rest}}, chs}} : List<&2, Hp.Ch>}
  +hchs = up.h_chs(x, st, L, rs, fs, chs_all, hs)
  +hall = K.bool.and_l(Hp.Chs.all(chs_all, x, st), Hp.V.nodup(Hp.Chs.nodes(chs_all, m)), hchs)
  +hgo = K.bool.and_l(Hp.Chs.go(Con{A.Ag{q, k, tw}, rest}, x, st, ca), Hp.Chs.all(chs, x, st),
    K.bool.and_r(Hp.Chs.go(e, x, st, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{A.Ag{q, k, tw}, rest}}, chs}, x, st), hall))
  +hci = up.chs_cells_in(x, st, L, rs, fs, chs_all, hs)
  +hin_ca = RP.pr.all_in_app_l(Hp.Chs.cells.go(Con{A.Ag{q, k, tw}, rest}, st, ca), Hp.Chs.cells(chs, st), x, st, L,
    RP.pr.all_in_app_r(Hp.Chs.cells.go(e, st, ce), Hp.Chs.cells(Con{Hp.Ch{ca, Con{A.Ag{q, k, tw}, rest}}, chs}, st), x, st, L, hci))
  up.chs_con_ptrs_in.elim(x, st, L, ca, rest,
    {K.Mem(L, ca) == True{} : Bool} &
    ({Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), ca), 0n, tw) == True{} : Bool} &
     ({Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), ca)), x, st, L) == True{} : Bool} &
      ({Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), ca)) == True{} : Bool} &
       {Lg.St.is_cell(st, Hp.Fd(2n, Lg.St.cells(st), ca)) == True{} : Bool}))),
    up.chs_con_ptrs_in(x, st, L, rs, fs, chs_all, ca, A.Ag{q, k, tw}, rest, hs, hgo, hin_ca),
    hmL => _ => hvc_in => _ => (
      +hnpos = up.h_next_pos(x, st, L, rs, fs, chs_all, hs)
      +epred = up.nat_pred_succ(U32.to_nat(Lg.St.next(st)), hnpos)
      +wx = Hp.Fd(2n, m, ca)
      +hwx_in = K.bool.and_l(Hp.V.in(x, st, L, wx),
        Hp.V.all.in(Hp.V.app(U32.and(Hp.V.mask(m, wx), 1), Hp.V.cells(Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), m, Hp.Fd(2n, m, wx)),
          Hp.V.app(U32.and(Hp.V.mask(m, wx), 2), Hp.V.cells(Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), m, Hp.Fd(3n, m, wx)), [])), x, st, L),
        {(%Equal.sym(Nat, 1n+Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), U32.to_nat(Lg.St.next(st)), epred) :
          {Hp.V.all.in(Hp.V.cells(_, m, wx), x, st, L) == True{} : Bool}; hvc_in) :
          {Hp.V.all.in(Hp.V.cells(1n+Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), m, wx), x, st, L) == True{} : Bool}})
      +hwx_cell = RP.pr.in_is_cell(x, st, L, wx, up.h_room(x, st, L, rs, fs, chs_all, hs), hwx_in)
      (hmL, (up.chs_con_held(x, st, A.Ag{q, k, tw}, rest, ca, hgo), (hvc_in, (hwx_in, hwx_cell))))))

def up.chs_nth(as: List<&2, A.Ag>, +j: Nat, +q_in: Bk.Quan, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs_all: List<&2, Hp.Ch>, +c: U32,
  +hs: {Hp.H(x, st, L, rs, fs, chs_all) == True{} : Bool},
  +hgo: {Hp.Chs.go(as, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L) == True{} : Bool},
  +hlt: {Nat.is_lt(j, List.length(&2, A.Ag, as)) == True{} : Bool}) ->
  &kj:Bool -> &tj:Bk.Term ->
    {A.AM.local(as, q_in, j) == A.Ag{q_in, kj, tj} : A.Ag} &
    ({Hp.V.own(x, st, R.Nth(j, Lg.St.cells(st), c)) == True{} : Bool} &
     ({Lg.St.is_cell(st, R.Nth(j, Lg.St.cells(st), c)) == True{} : Bool} &
      ({Hp.Fl(Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), c), Mc.F.known()) == kj : Bool} &
       ({Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), c)), 0n, tj) == True{} : Bool} &
        ({Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), c))), x, st, L) == True{} : Bool} &
         {Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), c))) == True{} : Bool}))))):
  match as j:
    case Nil{} _:
      K.bool.ff(&kj:Bool -> &tj:Bk.Term ->
        {A.AM.local([], q_in, j) == A.Ag{q_in, kj, tj} : A.Ag} &
        ({Hp.V.own(x, st, R.Nth(j, Lg.St.cells(st), c)) == True{} : Bool} &
         ({Lg.St.is_cell(st, R.Nth(j, Lg.St.cells(st), c)) == True{} : Bool} &
          ({Hp.Fl(Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), c), Mc.F.known()) == kj : Bool} &
           ({Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), c)), 0n, tj) == True{} : Bool} &
            ({Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), c))), x, st, L) == True{} : Bool} &
             {Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), c))) == True{} : Bool}))))),
        Equal.trans(Bool, False{}, Nat.is_lt(j, 0n), True{}, Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, up.nat_lt_0_f(j)), hlt))
    case Con{A.Ag{+q0, +k0, +t0}, +rest} 0n:
      +m = Lg.St.cells(st)
      up.chs_con_ptrs_in.elim(x, st, L, c, rest,
        &kj:Bool -> &tj:Bk.Term ->
          {A.AM.local(Con{A.Ag{q0, k0, t0}, rest}, q_in, 0n) == A.Ag{q_in, kj, tj} : A.Ag} &
          ({Hp.V.own(x, st, c) == True{} : Bool} &
           ({Lg.St.is_cell(st, c) == True{} : Bool} &
            ({Hp.Fl(m, c, Mc.F.known()) == kj : Bool} &
             ({Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, tj) == True{} : Bool} &
              ({Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)), x, st, L) == True{} : Bool} &
               {Hp.V.in(x, st, L, Hp.Fd(2n, m, c)) == True{} : Bool}))))),
        up.chs_con_ptrs_in(x, st, L, rs, fs, chs_all, c, A.Ag{q0, k0, t0}, rest, hs, hgo, hin),
        _ => _ => hvc_in => _ => (
          +hnpos = up.h_next_pos(x, st, L, rs, fs, chs_all, hs)
          +epred = up.nat_pred_succ(U32.to_nat(Lg.St.next(st)), hnpos)
          +wx = Hp.Fd(2n, m, c)
          +hwx_in = K.bool.and_l(Hp.V.in(x, st, L, wx),
            Hp.V.all.in(Hp.V.app(U32.and(Hp.V.mask(m, wx), 1), Hp.V.cells(Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), m, Hp.Fd(2n, m, wx)),
              Hp.V.app(U32.and(Hp.V.mask(m, wx), 2), Hp.V.cells(Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), m, Hp.Fd(3n, m, wx)), [])), x, st, L),
            {(%Equal.sym(Nat, 1n+Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), U32.to_nat(Lg.St.next(st)), epred) :
              {Hp.V.all.in(Hp.V.cells(_, m, wx), x, st, L) == True{} : Bool}; hvc_in) :
              {Hp.V.all.in(Hp.V.cells(1n+Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), m, wx), x, st, L) == True{} : Bool}})
          (k0, (t0, ({==}, (up.chs_con_own(x, st, A.Ag{q0, k0, t0}, rest, c, hgo),
            (up.chs_con_cell(x, st, A.Ag{q0, k0, t0}, rest, c, hgo),
             (up.chs_con_kn(x, st, A.Ag{q0, k0, t0}, rest, c, hgo),
              (up.chs_con_held(x, st, A.Ag{q0, k0, t0}, rest, c, hgo), (hvc_in, hwx_in))))))))))
    case Con{+ag, +rest} 1n+jp:
      up.chs_con_ptrs_in.elim(x, st, L, c, rest,
        &kj:Bool -> &tj:Bk.Term ->
          {A.AM.local(Con{ag, rest}, q_in, 1n+jp) == A.Ag{q_in, kj, tj} : A.Ag} &
          ({Hp.V.own(x, st, R.Nth(1n+jp, Lg.St.cells(st), c)) == True{} : Bool} &
           ({Lg.St.is_cell(st, R.Nth(1n+jp, Lg.St.cells(st), c)) == True{} : Bool} &
            ({Hp.Fl(Lg.St.cells(st), R.Nth(1n+jp, Lg.St.cells(st), c), Mc.F.known()) == kj : Bool} &
             ({Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), R.Nth(1n+jp, Lg.St.cells(st), c)), 0n, tj) == True{} : Bool} &
              ({Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), R.Nth(1n+jp, Lg.St.cells(st), c))), x, st, L) == True{} : Bool} &
               {Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), R.Nth(1n+jp, Lg.St.cells(st), c))) == True{} : Bool}))))),
        up.chs_con_ptrs_in(x, st, L, rs, fs, chs_all, c, ag, rest, hs, hgo, hin),
        _ => _ => _ => hin_r => up.chs_nth(rest, jp, q_in, x, st, L, rs, fs, chs_all, Hp.Fd(1n, Lg.St.cells(st), c), hs,
          up.chs_con_rest(x, st, ag, rest, c, hgo), hin_r, hlt))

def up.local_oob(e: List<&2, A.Ag>, +q: Bk.Quan, +v: Nat,
  +hge: {Nat.is_lt(v, List.length(&2, A.Ag, e)) == False{} : Bool}) ->
  {A.AM.local(e, q, v) == A.Ag{q, False{}, Bk.Term.Var{0n}} : A.Ag}:
  match e v:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      K.bool.tf({A.AM.local(e, q, 0n) == A.Ag{q, False{}, Bk.Term.Var{0n}} : A.Ag}, hge)
    case Con{A.Ag{_, _, _}, +rest} 1n+vp:
      up.local_oob(rest, q, vp, hge)

def up.remove(xs: List<&2, U32>, +a: U32) -> List<&2, U32>:
  match xs:
    case Nil{}:
      []
    case Con{+x, +rest}:
      Bool.pick(List<&2, U32>, U32.is_eq(x, a), rest, Con{x, up.remove(rest, a)})

def up.remove_len(xs: List<&2, U32>, +a: U32, +hm: {K.Mem(xs, a) == True{} : Bool}) ->
  {List.length(&2, U32, xs) == 1n+List.length(&2, U32, up.remove(xs, a)) : Nat}:
  match xs:
    case Nil{}:
      K.bool.ff({0n == 1n : Nat}, hm)
    case Con{+x, +rest}:
      K.bool.case(U32.is_eq(x, a), {1n+List.length(&2, U32, rest) == 1n+List.length(&2, U32, up.remove(Con{x, rest}, a)) : Nat},
        ht => (
          %Equal.sym(Bool, U32.is_eq(x, a), True{}, ht) :
            {1n+List.length(&2, U32, rest) == 1n+List.length(&2, U32, Bool.pick(List<&2, U32>, _, rest, Con{x, up.remove(rest, a)})) : Nat}
          {==}),
        hf => (
          %Equal.sym(Bool, U32.is_eq(x, a), False{}, hf) :
            {1n+List.length(&2, U32, rest) == 1n+List.length(&2, U32, Bool.pick(List<&2, U32>, _, rest, Con{x, up.remove(rest, a)})) : Nat}
          +hmr = up.or_elim(U32.is_eq(x, a), K.Mem(rest, a), {K.Mem(rest, a) == True{} : Bool}, hm,
            h => K.bool.tf2({K.Mem(rest, a) == True{} : Bool}, U32.is_eq(x, a), h, hf), h => h)
          Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, rest), 1n+List.length(&2, U32, up.remove(rest, a)), up.remove_len(rest, a, hmr))))

def up.remove_mem(xs: List<&2, U32>, +a: U32, +b: U32,
  +hne: {U32.is_eq(a, b) == False{} : Bool}, +hm: {K.Mem(xs, b) == True{} : Bool}) ->
  {K.Mem(up.remove(xs, a), b) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({False{} == True{} : Bool}, hm)
    case Con{+x, +rest}:
      K.bool.case(U32.is_eq(x, a), {K.Mem(Bool.pick(List<&2, U32>, U32.is_eq(x, a), rest, Con{x, up.remove(rest, a)}), b) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_eq(x, a), True{}, ht) :
            {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{x, up.remove(rest, a)}), b) == True{} : Bool}
          +exa = up.u32_eq_ok(x, a, ht)
          up.or_elim(U32.is_eq(x, b), K.Mem(rest, b), {K.Mem(rest, b) == True{} : Bool}, hm,
            hxb => K.bool.tf2({K.Mem(rest, b) == True{} : Bool}, U32.is_eq(a, b),
              Equal.trans(Bool, U32.is_eq(a, b), U32.is_eq(x, b), True{},
                Equal.cong(U32, Bool, z => U32.is_eq(z, b), a, x, Equal.sym(U32, x, a, exa)), hxb), hne),
            hr => hr)),
        hf => (
          %Equal.sym(Bool, U32.is_eq(x, a), False{}, hf) :
            {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{x, up.remove(rest, a)}), b) == True{} : Bool}
          up.or_elim(U32.is_eq(x, b), K.Mem(rest, b), {U32.is_eq(x, b) || K.Mem(up.remove(rest, a), b) == True{} : Bool}, hm,
            hxb => K.bool.or_l(U32.is_eq(x, b), K.Mem(up.remove(rest, a), b), hxb),
            hr => K.bool.or_r(U32.is_eq(x, b), K.Mem(up.remove(rest, a), b), up.remove_mem(rest, a, b, hne, hr)))))

def up.sub_remove(xs: List<&2, U32>, +ys: List<&2, U32>, +a: U32,
  +hnm: {K.Mem(xs, a) == False{} : Bool}, +hsub: {R.Live.sub(xs, ys) == True{} : Bool}) ->
  {R.Live.sub(xs, up.remove(ys, a)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hne = up.u32_ne_sym(x, a, up.or_fl(U32.is_eq(x, a), K.Mem(rest, a), hnm))
      +hnmr = up.or_fr(U32.is_eq(x, a), K.Mem(rest, a), hnm)
      +hx = K.bool.and_l(K.Mem(ys, x), R.Live.sub(rest, ys), hsub)
      +hr = K.bool.and_r(K.Mem(ys, x), R.Live.sub(rest, ys), hsub)
      K.bool.and_i(K.Mem(up.remove(ys, a), x), R.Live.sub(rest, up.remove(ys, a)),
        up.remove_mem(ys, a, x, hne, hx), up.sub_remove(rest, ys, a, hnmr, hr))

def up.nodup_sub_len(xs: List<&2, U32>, +ys: List<&2, U32>,
  +hnd: {Hp.V.nodup(xs) == True{} : Bool}, +hsub: {R.Live.sub(xs, ys) == True{} : Bool}) ->
  N.Le(List.length(&2, U32, xs), List.length(&2, U32, ys)):
  match xs:
    case Nil{}:
      N.le_zero(List.length(&2, U32, ys))
    case Con{+x, +rest}:
      +hnm = K.bool.not_t(K.Mem(rest, x), K.bool.and_l(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), hnd))
      +hndr = K.bool.and_r(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), hnd)
      +hx = K.bool.and_l(K.Mem(ys, x), R.Live.sub(rest, ys), hsub)
      +hr = K.bool.and_r(K.Mem(ys, x), R.Live.sub(rest, ys), hsub)
      +ih = up.nodup_sub_len(rest, up.remove(ys, x), hndr, up.sub_remove(rest, ys, x, hnm, hr))
      N.le_rw_r(1n+List.length(&2, U32, rest), 1n+List.length(&2, U32, up.remove(ys, x)), List.length(&2, U32, ys),
        Equal.sym(Nat, List.length(&2, U32, ys), 1n+List.length(&2, U32, up.remove(ys, x)), up.remove_len(ys, x, hx)), ih)

def up.chs_nodes_len(as: List<&2, A.Ag>, +m: Cr.Cir.Cells, +c: U32) ->
  {List.length(&2, U32, Hp.Chs.nodes.go(as, m, c)) == List.length(&2, A.Ag, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c))), List.length(&2, A.Ag, rest),
        up.chs_nodes_len(rest, m, Hp.Fd(1n, m, c)))

def up.chs_nodes_sub_L(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hgo: {Hp.Chs.go(as, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L) == True{} : Bool}) ->
  {R.Live.sub(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), L) == True{} : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      +m = Lg.St.cells(st)
      +hin_c = K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hin_r = RP.pr.all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L,
        K.bool.and_r(Hp.V.in(x, st, L, c),
          Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin))
      +hmL = RP.pr.own_in_live(x, st, L, c, hfix, up.chs_con_own(x, st, ag, rest, c, hgo), hin_c)
      K.bool.and_i(K.Mem(L, c), R.Live.sub(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), L),
        hmL, up.chs_nodes_sub_L(rest, x, st, L, Hp.Fd(1n, m, c), hfix, up.chs_con_rest(x, st, ag, rest, c, hgo), hin_r))

def up.nodup_app_l(xs: List<&2, U32>, +ys: List<&2, U32>,
  +hnd: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}) -> {Hp.V.nodup(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hnm = K.bool.not_t(K.Mem(List.append(&2, U32, rest, ys), x),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), hnd))
      +hr = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), hnd)
      +hnm_r = K.bool.case(K.Mem(rest, x), {K.Mem(rest, x) == False{} : Bool},
        ht => K.bool.tf2({K.Mem(rest, x) == False{} : Bool}, K.Mem(List.append(&2, U32, rest, ys), x),
          RP.pr.mem_app_l(rest, ys, x, ht), hnm), hf => hf)
      K.bool.and_i(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest), K.bool.not_f(K.Mem(rest, x), hnm_r), up.nodup_app_l(rest, ys, hr))

def up.nodup_app_r(xs: List<&2, U32>, +ys: List<&2, U32>,
  +hnd: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}) -> {Hp.V.nodup(ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      hnd
    case Con{+x, +rest}:
      up.nodup_app_r(rest, ys, K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), hnd))

def up.part_len_L_le(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hpart: {Hp.Part(x, st, L) == True{} : Bool}) ->
  N.Le(List.length(&2, U32, L), U32.to_nat(Lg.St.next(st))):
  RP.pr.part_elim(Hp.V.free(st), x, st, L, N.Le(List.length(&2, U32, L), U32.to_nat(Lg.St.next(st))), hpart,
    F => efree => hnd => hown => hlen => (
      +elen = Equal.trans(Nat, Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)),
        List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, L, F)), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)),
          up.len_append(U32, L, F)),
        RP.pr.nat_eq_ok(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), hlen))
      N.le_trans(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), U32.to_nat(Lg.St.next(st)),
        N.le_rw_r(List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)),
          Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), elen, N.le_add_r(List.length(&2, U32, L), List.length(&2, U32, F))),
        up.nat_sub_le(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))))))

def up.chs_len_le_nx(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +ce: U32, +e: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, chs}) == True{} : Bool}) ->
  N.Le(List.length(&2, A.Ag, e), U32.to_nat(Lg.St.next(st))):
  +m = Lg.St.cells(st)
  +chs_all = {Con{Hp.Ch{ce, e}, chs} : List<&2, Hp.Ch>}
  +hchs = up.h_chs(x, st, L, rs, fs, chs_all, hs)
  +hgo = K.bool.and_l(Hp.Chs.go(e, x, st, ce), Hp.Chs.all(chs, x, st),
    K.bool.and_l(Hp.Chs.all(chs_all, x, st), Hp.V.nodup(Hp.Chs.nodes(chs_all, m)), hchs))
  +hnd = up.nodup_app_l(Hp.Chs.nodes.go(e, m, ce), Hp.Chs.nodes(chs, m),
    K.bool.and_r(Hp.Chs.all(chs_all, x, st), Hp.V.nodup(Hp.Chs.nodes(chs_all, m)), hchs))
  +hin = RP.pr.all_in_app_l(Hp.Chs.cells.go(e, st, ce), Hp.Chs.cells(chs, st), x, st, L,
    up.chs_cells_in(x, st, L, rs, fs, chs_all, hs))
  +hsub = up.chs_nodes_sub_L(e, x, st, L, ce, up.h_fix(x, st, L, rs, fs, chs_all, hs), hgo, hin)
  +hleL = up.nodup_sub_len(Hp.Chs.nodes.go(e, m, ce), L, hnd, hsub)
  N.le_trans(List.length(&2, A.Ag, e), List.length(&2, U32, L), U32.to_nat(Lg.St.next(st)),
    N.le_rw_l(List.length(&2, U32, Hp.Chs.nodes.go(e, m, ce)), List.length(&2, A.Ag, e), List.length(&2, U32, L),
      up.chs_nodes_len(e, m, ce), hleL),
    up.part_len_L_le(x, st, L, up.h_part(x, st, L, rs, fs, chs_all, hs)))

def up.h_add_empty_ch(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{0, []}, chs}) == True{} : Bool}:
  +hchs = up.h_chs(x, st, L, rs, fs, chs, hh)
  +hall = K.bool.and_l(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st))), hchs)
  +hnd = K.bool.and_r(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st))), hchs)
  +hchs2 = K.bool.and_i(Hp.Chs.all(Con{Hp.Ch{0, []}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{0, []}, chs}, Lg.St.cells(st))), hall, hnd)
  RP.pr.mk_h(x, st, L, rs, fs, Con{Hp.Ch{0, []}, chs},
    up.h_room(x, st, L, rs, fs, chs, hh), up.h_cnt(x, st, L, rs, fs, chs, hh), up.h_clo(x, st, L, rs, fs, chs, hh),
    up.h_rts(x, st, L, rs, fs, chs, hh), up.h_frs(x, st, L, rs, fs, chs, hh), hchs2, up.h_cov(x, st, L, rs, fs, chs, hh))

# 3B. Exact Cells / Make.st + Lg.St.store commutation
# ---------------------------------------------------

def up.cmp_fin_eq_same_f(b: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(b, b, c)) == False{} : Bool}) ->
  {Cmp.is_eq(c) == False{} : Bool}:
  match b c:
    case False{} LT{}:
      {==}
    case False{} EQ{}:
      h
    case False{} GT{}:
      {==}
    case True{} LT{}:
      {==}
    case True{} EQ{}:
      h
    case True{} GT{}:
      {==}

def up.cells_set_comm_at(+n: Nat, +wa: Word(n), +wb: Word(n), m: Cr.Cir.Cells, +va: Cr.Cir.Cell, +vb: Cr.Cir.Cell,
  +hne: {Cmp.is_eq(Word.cmp(n, wa, wb)) == False{} : Bool}) ->
  {Cr.Cir.Cells.set.at(n, wb, Cr.Cir.Cells.set.at(n, wa, m, va), vb) ==
   Cr.Cir.Cells.set.at(n, wa, Cr.Cir.Cells.set.at(n, wb, m, vb), va) : Cr.Cir.Cells}:
  match n:
    case 0n:
      match wa wb:
        case WNil{} WNil{}:
          K.bool.tf({Cr.Cir.Cells.one{vb} == Cr.Cir.Cells.one{va} : Cr.Cir.Cells}, hne)
    case 1n+p:
      match wa wb:
        case WCon{False{}, +ta} WCon{True{}, +tb}:
          match m:
            case Cr.Cir.Cells.none{}:
              {==}
            case Cr.Cir.Cells.one{_}:
              {==}
            case Cr.Cir.Cells.node{_, _}:
              {==}
        case WCon{True{}, +ta} WCon{False{}, +tb}:
          match m:
            case Cr.Cir.Cells.none{}:
              {==}
            case Cr.Cir.Cells.one{_}:
              {==}
            case Cr.Cir.Cells.node{_, _}:
              {==}
        case WCon{False{}, +ta} WCon{False{}, +tb}:
          match m:
            case Cr.Cir.Cells.none{}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, Cr.Cir.Cells.none{}},
                Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.none{}, va), vb),
                Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.none{}, vb), va),
                up.cells_set_comm_at(p, ta, tb, Cr.Cir.Cells.none{}, va, vb, up.cmp_fin_eq_same_f(False{}, Word.cmp(p, ta, tb), hne)))
            case Cr.Cir.Cells.one{_}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, Cr.Cir.Cells.none{}},
                Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.none{}, va), vb),
                Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.none{}, vb), va),
                up.cells_set_comm_at(p, ta, tb, Cr.Cir.Cells.none{}, va, vb, up.cmp_fin_eq_same_f(False{}, Word.cmp(p, ta, tb), hne)))
            case Cr.Cir.Cells.node{+lo, +hi}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, hi},
                Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.set.at(p, ta, lo, va), vb),
                Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.set.at(p, tb, lo, vb), va),
                up.cells_set_comm_at(p, ta, tb, lo, va, vb, up.cmp_fin_eq_same_f(False{}, Word.cmp(p, ta, tb), hne)))
        case WCon{True{}, +ta} WCon{True{}, +tb}:
          match m:
            case Cr.Cir.Cells.none{}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{Cr.Cir.Cells.none{}, z},
                Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.none{}, va), vb),
                Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.none{}, vb), va),
                up.cells_set_comm_at(p, ta, tb, Cr.Cir.Cells.none{}, va, vb, up.cmp_fin_eq_same_f(True{}, Word.cmp(p, ta, tb), hne)))
            case Cr.Cir.Cells.one{_}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{Cr.Cir.Cells.none{}, z},
                Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.none{}, va), vb),
                Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.none{}, vb), va),
                up.cells_set_comm_at(p, ta, tb, Cr.Cir.Cells.none{}, va, vb, up.cmp_fin_eq_same_f(True{}, Word.cmp(p, ta, tb), hne)))
            case Cr.Cir.Cells.node{+lo, +hi}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{lo, z},
                Cr.Cir.Cells.set.at(p, tb, Cr.Cir.Cells.set.at(p, ta, hi, va), vb),
                Cr.Cir.Cells.set.at(p, ta, Cr.Cir.Cells.set.at(p, tb, hi, vb), va),
                up.cells_set_comm_at(p, ta, tb, hi, va, vb, up.cmp_fin_eq_same_f(True{}, Word.cmp(p, ta, tb), hne)))

def up.cells_set_comm(+m: Cr.Cir.Cells, +a: U32, +va: Cr.Cir.Cell, +b: U32, +vb: Cr.Cir.Cell,
  +hne: {U32.is_eq(a, b) == False{} : Bool}) ->
  {Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, a, va), b, vb) == Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, b, vb), a, va) : Cr.Cir.Cells}:
  match a b:
    case U32{+wa} U32{+wb}:
      up.cells_set_comm_at(32n, wa, wb, m, va, vb, hne)

def up.make_store_comm(sw: Cr.Cir.State, +r: Nat, +u: Cr.Cir.Cell, +k: Nat, +ca: U32, +v: U32,
  +hne: {U32.is_eq(R.Alloc.cell(sw), ca) == False{} : Bool}) ->
  {Lg.St.store(R.Make.st(sw, r, u), k, ca, v) == R.Make.st(Lg.St.store(sw, k, ca, v), r, u) : Cr.Cir.State}:
  match sw:
    case Cr.Cir.State{+regs, +m, +fr, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, m, fr, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +vc = Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, ca), v)
      K.bool.case(U32.is_zero(fr),
        {Lg.St.store(R.Make.st(s0, r, u), k, ca, v) == R.Make.st(Lg.St.store(s0, k, ca, v), r, u) : Cr.Cir.State},
        hz => (
          +hne_nx = {(%hz :
            {U32.is_eq(Bool.pick(U32, _, next, fr), ca) == False{} : Bool}; hne) : {U32.is_eq(next, ca) == False{} : Bool}}
          %Equal.sym(Bool, U32.is_zero(fr), True{}, hz) :
            {Lg.St.store(R.Make.st.of(_, s0, r, u), k, ca, v) == R.Make.st.of(_, Lg.St.store(s0, k, ca, v), r, u) : Cr.Cir.State}
          +eg = RP.pr.cells_get_set_ne(m, next, u, ca, hne_nx)
          +ec = Equal.trans(Cr.Cir.Cells,
            Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, next, u), ca, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, next, u), ca), v)),
            Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, next, u), ca, vc),
            Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, ca, vc), next, u),
            Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, next, u), ca, Cr.Cir.Cell.set(k, z, v)),
              Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, next, u), ca), Cr.Cir.Cells.get(m, ca), eg),
            up.cells_set_comm(m, next, u, ca, vc, hne_nx))
          Equal.cong(Cr.Cir.Cells, Cr.Cir.State, z => Cr.Cir.State{List.set(&2, U32, regs, r, next), z, 0, U32.inc(next), first, image, R.Alloc.pages(s0), limit, input, out, outn},
            Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, next, u), ca, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, next, u), ca), v)),
            Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, ca, vc), next, u), ec)),
        hnz => (
          +hne_fr = {(%hnz :
            {U32.is_eq(Bool.pick(U32, _, next, fr), ca) == False{} : Bool}; hne) : {U32.is_eq(fr, ca) == False{} : Bool}}
          %Equal.sym(Bool, U32.is_zero(fr), False{}, hnz) :
            {Lg.St.store(R.Make.st.of(_, s0, r, u), k, ca, v) == R.Make.st.of(_, Lg.St.store(s0, k, ca, v), r, u) : Cr.Cir.State}
          +eg = RP.pr.cells_get_set_ne(m, fr, u, ca, hne_fr)
          +ec = Equal.trans(Cr.Cir.Cells,
            Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, fr, u), ca, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, fr, u), ca), v)),
            Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, fr, u), ca, vc),
            Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, ca, vc), fr, u),
            Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, fr, u), ca, Cr.Cir.Cell.set(k, z, v)),
              Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, fr, u), ca), Cr.Cir.Cells.get(m, ca), eg),
            up.cells_set_comm(m, fr, u, ca, vc, hne_fr))
          +efr1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z),
            Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, ca, vc), fr), Cr.Cir.Cells.get(m, fr),
            RP.pr.cells_get_set_ne(m, ca, vc, fr, up.u32_ne_sym(fr, ca, hne_fr)))
          %Equal.sym(U32, Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, ca, vc), fr)), Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(m, fr)), efr1) : {Cr.Cir.State{List.set(&2, U32, regs, r, fr),
            Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, fr, u), ca, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, fr, u), ca), v)),
            Hp.Fd(1n, m, fr), next, first, image, pages, limit, input, out, outn} ==
            Cr.Cir.State{List.set(&2, U32, regs, r, fr),
            Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, ca, vc), fr, u),
            _, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
          Equal.cong(Cr.Cir.Cells, Cr.Cir.State, z => Cr.Cir.State{List.set(&2, U32, regs, r, fr), z, Hp.Fd(1n, m, fr), next, first, image, pages, limit, input, out, outn},
            Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, fr, u), ca, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, fr, u), ca), v)),
            Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, ca, vc), fr, u), ec)))

# 3C. In-place Hp.H operations on K.arg cells: up.h_move_arg and up.h_replace_head
# --------------------------------------------------------------------------------

def up.fk_tag_ne_arg(k: A.FK) -> {U32.is_eq(A.FK.tag(k), Mc.K.arg()) == False{} : Bool}:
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

def up.vframe_tg_ne_arg(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, fr: A.AF,
  +hfr: {Hp.V.frame(x, st, c, fr) == True{} : Bool}) ->
  {U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.K.arg()) == False{} : Bool}:
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      +m = Lg.St.cells(st)
      +h5 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k) &&
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b), hfr)
      +h4 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
        Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), h5)
      +h3 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k), h4)
      +h2 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)),
        U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), h3)
      +etg = up.u32_eq_ok(Hp.Tg(m, c), A.FK.tag(kind), K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)), h2))
      Equal.trans(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), U32.is_eq(A.FK.tag(kind), Mc.K.arg()), False{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.K.arg()), Hp.Tg(m, c), A.FK.tag(kind), etg), up.fk_tag_ne_arg(kind))

def up.frs_nodes_not_mem_arg(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +ca: U32,
  +hfrs: {Hp.Frs.go(fs, x, st, c) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), ca) == Mc.K.arg() : U32}) ->
  {K.Mem(Hp.Frs.nodes(fs, Lg.St.cells(st), c), ca) == False{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+fr, +rest}:
      +m = Lg.St.cells(st)
      +h1 = K.bool.and_l(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Hp.V.frame(x, st, c, fr), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfrs)
      +hr = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Hp.V.frame(x, st, c, fr), Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, c)), hfrs)
      +hvfr = K.bool.and_r(Hp.V.own(x, st, c) && Lg.St.is_cell(st, c), Hp.V.frame(x, st, c, fr), h1)
      +hne_arg = up.vframe_tg_ne_arg(x, st, c, fr, hvfr)
      +hne = K.bool.case(U32.is_eq(c, ca), {U32.is_eq(c, ca) == False{} : Bool},
        ht => K.bool.tf2({U32.is_eq(c, ca) == False{} : Bool}, U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
          Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.K.arg()), Hp.Tg(m, c), Mc.K.arg(),
            Equal.trans(U32, Hp.Tg(m, c), Hp.Tg(m, ca), Mc.K.arg(),
              Equal.cong(U32, U32, z => Hp.Tg(m, z), c, ca, up.u32_eq_ok(c, ca, ht)), htg)),
          hne_arg),
        hf => hf)
      K.bool.or_f(U32.is_eq(c, ca), K.Mem(Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), ca),
        hne, up.frs_nodes_not_mem_arg(rest, x, st, Hp.Fd(1n, m, c), ca, hr, htg))

def up.put_chs_go_nm(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +sp: U32, +v: Cr.Cir.Cell, +c: U32,
  +eim: {Lg.St.image(st2) == Lg.St.image(st) : U32},
  +efi: {Lg.St.first(st2) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, v) : Cr.Cir.Cells},
  +hnm: {K.Mem(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), sp) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool},
  +hch: {Hp.Chs.go(as, x, st, c) == True{} : Bool}) ->
  {Hp.Chs.go(as, x, st2, c) == True{} : Bool}:
  match as:
    case Nil{}:
      hch
    case Con{+ag, +rest}:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +hne = up.u32_ne_sym(c, sp, up.or_fl(U32.is_eq(c, sp), K.Mem(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), sp), hnm))
      +hnmr = up.or_fr(U32.is_eq(c, sp), K.Mem(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), sp), hnm)
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, v), c), Cr.Cir.Cells.get(m, c),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), m2, Cr.Cir.Cells.set(m, sp, v), ecells),
        RP.pr.cells_get_set_ne(m, sp, v, c, hne))
      +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      +ef2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      +h6 = up.chs_con_p6(x, st, ag, rest, c, hch)
      +hha = up.chs_con_held(x, st, ag, rest, c, hch)
      +hr = up.chs_con_rest(x, st, ag, rest, c, hch)
      +h6_2 = Equal.trans(Bool,
        Hp.V.own(x, st2, c) && Lg.St.is_cell(st2, c) && Bool.not(Hp.Fl(m2, c, Mc.F.static())) &&
          U32.is_eq(Hp.Tg(m2, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
          Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
          U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
          Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), True{},
        {(%Equal.sym(Bool, Hp.V.own(x, st2, c), Hp.V.own(x, st, c), RP.pr.put_own_eq(x, st, st2, c, enx)) :
          {(_ && Lg.St.is_cell(st2, c) && Bool.not(Hp.Fl(m2, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, c), Mc.K.arg()) &&
            U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), Hp.V.ag.k(ag))) ==
            (Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
              U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag))) : Bool}
          %Equal.sym(Bool, Lg.St.is_cell(st2, c), Lg.St.is_cell(st, c), RP.pr.put_is_cell_eq(st, st2, c, eim, efi, enx)) :
          {(Hp.V.own(x, st, c) && _ && Bool.not(Hp.Fl(m2, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, c), Mc.K.arg()) &&
            U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), Hp.V.ag.k(ag))) ==
            (Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
              U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag))) : Bool}
          Equal.cong(U32, Bool, z => Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) &&
            U32.is_eq(U32.and(z, 63), Mc.K.arg()) && U32.is_eq(U32.and(U32.shrn(z, 6n), 3), Mc.Img.quan(Hp.V.ag.q(ag))) &&
            Hp.V.beq(U32.is_ne(U32.and(z, Mc.F.known()), 0), Hp.V.ag.k(ag)), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0)) :
          {(Hp.V.own(x, st2, c) && Lg.St.is_cell(st2, c) && Bool.not(Hp.Fl(m2, c, Mc.F.static())) &&
            U32.is_eq(Hp.Tg(m2, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
            Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), Hp.V.ag.k(ag))) ==
            (Hp.V.own(x, st, c) && Lg.St.is_cell(st, c) && Bool.not(Hp.Fl(m, c, Mc.F.static())) &&
              U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
              Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag))) : Bool}}, h6)
      +hha2 = Equal.trans(Bool, Hp.V.held.at(x, st2, Hp.Fd(2n, m2, c), 0n, Hp.V.ag.t(ag)),
        Hp.V.held.at(x, st2, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), True{},
        Equal.cong(U32, Bool, z => Hp.V.held.at(x, st2, z, 0n, Hp.V.ag.t(ag)), Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), ef2),
        RP.pr.put_held_at(x, st, st2, sp, v, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag), enx, ecells, hge25, hha))
      +hr2 = Equal.trans(Bool, Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m2, c)), Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m, c)), True{},
        Equal.cong(U32, Bool, z => Hp.Chs.go(rest, x, st2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1),
        up.put_chs_go_nm(rest, x, st, st2, sp, v, Hp.Fd(1n, m, c), eim, efi, enx, ecells, hnmr, hge25, hr))
      K.bool.and_i(Hp.V.own(x, st2, c) && Lg.St.is_cell(st2, c) && Bool.not(Hp.Fl(m2, c, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(m2, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st2, Hp.Fd(2n, m2, c), 0n, Hp.V.ag.t(ag)),
        Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m2, c)),
        K.bool.and_i(Hp.V.own(x, st2, c) && Lg.St.is_cell(st2, c) && Bool.not(Hp.Fl(m2, c, Mc.F.static())) &&
          U32.is_eq(Hp.Tg(m2, c), Mc.K.arg()) && U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
          Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st2, Hp.Fd(2n, m2, c), 0n, Hp.V.ag.t(ag)), h6_2, hha2), hr2)

def up.put_chs_all_nm(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +sp: U32, +v: Cr.Cir.Cell,
  +eim: {Lg.St.image(st2) == Lg.St.image(st) : U32},
  +efi: {Lg.St.first(st2) == Lg.St.first(st) : U32},
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, v) : Cr.Cir.Cells},
  +hnm: {K.Mem(Hp.Chs.nodes(chs, Lg.St.cells(st)), sp) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool},
  +hchs: {Hp.Chs.all(chs, x, st) == True{} : Bool}) ->
  {Hp.Chs.all(chs, x, st2) == True{} : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +m = Lg.St.cells(st)
      +h1 = K.bool.and_l(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hchs)
      +hr = K.bool.and_r(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hchs)
      +hnm1 = K.bool.case(K.Mem(Hp.Chs.nodes.go(as, m, c), sp), {K.Mem(Hp.Chs.nodes.go(as, m, c), sp) == False{} : Bool},
        ht => K.bool.tf2({K.Mem(Hp.Chs.nodes.go(as, m, c), sp) == False{} : Bool}, K.Mem(Hp.Chs.nodes(Con{Hp.Ch{c, as}, rest}, m), sp),
          RP.pr.mem_app_l(Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m), sp, ht), hnm), hf => hf)
      +hnmr = K.bool.case(K.Mem(Hp.Chs.nodes(rest, m), sp), {K.Mem(Hp.Chs.nodes(rest, m), sp) == False{} : Bool},
        ht => K.bool.tf2({K.Mem(Hp.Chs.nodes(rest, m), sp) == False{} : Bool}, K.Mem(Hp.Chs.nodes(Con{Hp.Ch{c, as}, rest}, m), sp),
          RP.pr.mem_app_r(Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m), sp, ht), hnm), hf => hf)
      K.bool.and_i(Hp.Chs.go(as, x, st2, c), Hp.Chs.all(rest, x, st2),
        up.put_chs_go_nm(as, x, st, st2, sp, v, c, eim, efi, enx, ecells, hnm1, hge25, h1),
        up.put_chs_all_nm(rest, x, st, st2, sp, v, eim, efi, enx, ecells, hnmr, hge25, hr))

def up.put_chs_nodes_go_nm(as: List<&2, A.Ag>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +sp: U32, +v: Cr.Cir.Cell, +c: U32,
  +ecells: {m2 == Cr.Cir.Cells.set(m, sp, v) : Cr.Cir.Cells},
  +hnm: {K.Mem(Hp.Chs.nodes.go(as, m, c), sp) == False{} : Bool}) ->
  {Hp.Chs.nodes.go(as, m2, c) == Hp.Chs.nodes.go(as, m, c) : List<&2, U32>}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +hne = up.u32_ne_sym(c, sp, up.or_fl(U32.is_eq(c, sp), K.Mem(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), sp), hnm))
      +hnmr = up.or_fr(U32.is_eq(c, sp), K.Mem(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), sp), hnm)
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, v), c), Cr.Cir.Cells.get(m, c),
          Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), m2, Cr.Cir.Cells.set(m, sp, v), ecells),
          RP.pr.cells_get_set_ne(m, sp, v, c, hne)))
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.Chs.nodes.go(rest, m2, Hp.Fd(1n, m2, c)), Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)),
        Equal.trans(List<&2, U32>, Hp.Chs.nodes.go(rest, m2, Hp.Fd(1n, m2, c)), Hp.Chs.nodes.go(rest, m2, Hp.Fd(1n, m, c)),
          Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)),
          Equal.cong(U32, List<&2, U32>, z => Hp.Chs.nodes.go(rest, m2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1),
          up.put_chs_nodes_go_nm(rest, m, m2, sp, v, Hp.Fd(1n, m, c), ecells, hnmr)))

def up.put_chs_nodes_nm(chs: List<&2, Hp.Ch>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +sp: U32, +v: Cr.Cir.Cell,
  +ecells: {m2 == Cr.Cir.Cells.set(m, sp, v) : Cr.Cir.Cells},
  +hnm: {K.Mem(Hp.Chs.nodes(chs, m), sp) == False{} : Bool}) ->
  {Hp.Chs.nodes(chs, m2) == Hp.Chs.nodes(chs, m) : List<&2, U32>}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +hnm1 = K.bool.case(K.Mem(Hp.Chs.nodes.go(as, m, c), sp), {K.Mem(Hp.Chs.nodes.go(as, m, c), sp) == False{} : Bool},
        ht => K.bool.tf2({K.Mem(Hp.Chs.nodes.go(as, m, c), sp) == False{} : Bool}, K.Mem(Hp.Chs.nodes(Con{Hp.Ch{c, as}, rest}, m), sp),
          RP.pr.mem_app_l(Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m), sp, ht), hnm), hf => hf)
      +hnmr = K.bool.case(K.Mem(Hp.Chs.nodes(rest, m), sp), {K.Mem(Hp.Chs.nodes(rest, m), sp) == False{} : Bool},
        ht => K.bool.tf2({K.Mem(Hp.Chs.nodes(rest, m), sp) == False{} : Bool}, K.Mem(Hp.Chs.nodes(Con{Hp.Ch{c, as}, rest}, m), sp),
          RP.pr.mem_app_r(Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m), sp, ht), hnm), hf => hf)
      %Equal.sym(List<&2, U32>, Hp.Chs.nodes.go(as, m2, c), Hp.Chs.nodes.go(as, m, c),
        up.put_chs_nodes_go_nm(as, m, m2, sp, v, c, ecells, hnm1)) :
        {List.append(&2, U32, _, Hp.Chs.nodes(rest, m2)) == List.append(&2, U32, Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.nodes.go(as, m, c), z),
        Hp.Chs.nodes(rest, m2), Hp.Chs.nodes(rest, m), up.put_chs_nodes_nm(rest, m, m2, sp, v, ecells, hnmr))

def up.put_chs_cells_go_nm(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +sp: U32, +v: Cr.Cir.Cell,
  +c: U32, +L: List<&2, U32>, +hs0: List<&2, U32>,
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, v) : Cr.Cir.Cells},
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), hs0) == True{} : Bool},
  +hch: {Hp.Chs.go(as, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L) == True{} : Bool},
  +hnm: {K.Mem(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), sp) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool}) ->
  {Hp.Chs.cells.go(as, st2, c) == Hp.Chs.cells.go(as, st, c) : List<&2, U32>}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +hne = up.u32_ne_sym(c, sp, up.or_fl(U32.is_eq(c, sp), K.Mem(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), sp), hnm))
      +hnmr = up.or_fr(U32.is_eq(c, sp), K.Mem(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), sp), hnm)
      +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, sp, v), c), Cr.Cir.Cells.get(m, c),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), m2, Cr.Cir.Cells.set(m, sp, v), ecells),
        RP.pr.cells_get_set_ne(m, sp, v, c, hne))
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      +epc_eq = Equal.cong(Cr.Cir.Cell, List<&2, U32>, z => RP.pr.cell_ptrs(z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), eg)
      +hha = up.chs_con_held(x, st, ag, rest, c, hch)
      +hr = up.chs_con_rest(x, st, ag, rest, c, hch)
      +hown_c = up.chs_con_own(x, st, ag, rest, c, hch)
      +etg = up.chs_con_tg(x, st, ag, rest, c, hch)
      +hin_c = K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
      +hin_rest = RP.pr.all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L,
        K.bool.and_r(Hp.V.in(x, st, L, c),
          Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin))
      +hcov_c = RP.pr.cov_go_mem(L, m, hs0, c, hgo, RP.pr.own_in_live(x, st, L, c, hfix, hown_c, hin_c))
      +hnb_c = K.bool.not_t(Hp.Fl(m, c, Mc.F.build()),
        K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs0, c),
          K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs0, c)), Hp.V.st.ok(m, c), hcov_c)))
      +eptrs = RP.pr.arg_ptrs(m, c, hnb_c, etg)
      +evcp = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, c), st2), Hp.V.cells.ptrs([Hp.Fd(2n, m, c)], st2), Hp.V.cells.ptrs(Hp.Ptrs(m, c), st),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st2), Hp.Ptrs(m2, c), [Hp.Fd(2n, m, c)],
          Equal.trans(List<&2, U32>, Hp.Ptrs(m2, c), Hp.Ptrs(m, c), [Hp.Fd(2n, m, c)], epc_eq, eptrs)),
        Equal.trans(List<&2, U32>, Hp.V.cells.ptrs([Hp.Fd(2n, m, c)], st2), Hp.V.cells.ptrs([Hp.Fd(2n, m, c)], st), Hp.V.cells.ptrs(Hp.Ptrs(m, c), st),
          RP.pr.put_fk_cells_ptrs_one(x, st, st2, sp, v, c, 0n, Hp.V.ag.t(ag), enx, ecells, hge25, hha),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st), [Hp.Fd(2n, m, c)], Hp.Ptrs(m, c),
            Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [Hp.Fd(2n, m, c)], eptrs))))
      +et = Equal.trans(List<&2, U32>, Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m2, c)), Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m, c)), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)),
        Equal.cong(U32, List<&2, U32>, z => Hp.Chs.cells.go(rest, st2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1),
        up.put_chs_cells_go_nm(rest, x, st, st2, sp, v, Hp.Fd(1n, m, c), L, hs0, enx, ecells, hfix, hgo, hr, hin_rest, hnmr, hge25))
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, c), st2), Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), evcp) :
        {Con{c, List.append(&2, U32, _, Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m2, c)))} ==
         Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), z)},
        Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m2, c)), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), et)

def up.put_chs_cells_nm(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +sp: U32, +v: Cr.Cir.Cell,
  +L: List<&2, U32>, +hs0: List<&2, U32>,
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ecells: {Lg.St.cells(st2) == Cr.Cir.Cells.set(Lg.St.cells(st), sp, v) : Cr.Cir.Cells},
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), hs0) == True{} : Bool},
  +hchs: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool},
  +hnm: {K.Mem(Hp.Chs.nodes(chs, Lg.St.cells(st)), sp) == False{} : Bool},
  +hge25: {U32.is_lt(Hp.Tg(Lg.St.cells(st), sp), 25) == False{} : Bool}) ->
  {Hp.Chs.cells(chs, st2) == Hp.Chs.cells(chs, st) : List<&2, U32>}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +m = Lg.St.cells(st)
      +h1 = K.bool.and_l(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hchs)
      +hr = K.bool.and_r(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hchs)
      +hin1 = RP.pr.all_in_app_l(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), x, st, L, hin)
      +hinr = RP.pr.all_in_app_r(Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st), x, st, L, hin)
      +hnm1 = K.bool.case(K.Mem(Hp.Chs.nodes.go(as, m, c), sp), {K.Mem(Hp.Chs.nodes.go(as, m, c), sp) == False{} : Bool},
        ht => K.bool.tf2({K.Mem(Hp.Chs.nodes.go(as, m, c), sp) == False{} : Bool}, K.Mem(Hp.Chs.nodes(Con{Hp.Ch{c, as}, rest}, m), sp),
          RP.pr.mem_app_l(Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m), sp, ht), hnm), hf => hf)
      +hnmr = K.bool.case(K.Mem(Hp.Chs.nodes(rest, m), sp), {K.Mem(Hp.Chs.nodes(rest, m), sp) == False{} : Bool},
        ht => K.bool.tf2({K.Mem(Hp.Chs.nodes(rest, m), sp) == False{} : Bool}, K.Mem(Hp.Chs.nodes(Con{Hp.Ch{c, as}, rest}, m), sp),
          RP.pr.mem_app_r(Hp.Chs.nodes.go(as, m, c), Hp.Chs.nodes(rest, m), sp, ht), hnm), hf => hf)
      %Equal.sym(List<&2, U32>, Hp.Chs.cells.go(as, st2, c), Hp.Chs.cells.go(as, st, c),
        up.put_chs_cells_go_nm(as, x, st, st2, sp, v, c, L, hs0, enx, ecells, hfix, hgo, h1, hin1, hnm1, hge25)) :
        {List.append(&2, U32, _, Hp.Chs.cells(rest, st2)) == List.append(&2, U32, Hp.Chs.cells.go(as, st, c), Hp.Chs.cells(rest, st)) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.cells.go(as, st, c), z),
        Hp.Chs.cells(rest, st2), Hp.Chs.cells(rest, st),
        up.put_chs_cells_nm(rest, x, st, st2, sp, v, L, hs0, enx, ecells, hfix, hgo, hr, hinr, hnmr, hge25))

def up.nodup_move_front(xs: List<&2, U32>, +a: U32, +ys: List<&2, U32>,
  +hnd: {Hp.V.nodup(List.append(&2, U32, xs, Con{a, ys})) == True{} : Bool}) ->
  {Hp.V.nodup(Con{a, List.append(&2, U32, xs, ys)}) == True{} : Bool}:
  match xs:
    case Nil{}:
      hnd
    case Con{+x, +rest}:
      +hnm_x = K.bool.not_t(K.Mem(List.append(&2, U32, rest, Con{a, ys}), x),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, Con{a, ys}), x)), Hp.V.nodup(List.append(&2, U32, rest, Con{a, ys})), hnd))
      +ih = up.nodup_move_front(rest, a, ys,
        K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, Con{a, ys}), x)), Hp.V.nodup(List.append(&2, U32, rest, Con{a, ys})), hnd))
      +hnm_a = K.bool.not_t(K.Mem(List.append(&2, U32, rest, ys), a),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)), ih))
      +hnd_ry = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)), ih)
      +hne_xa = K.bool.case(U32.is_eq(x, a), {U32.is_eq(x, a) == False{} : Bool},
        ht => K.bool.tf2({U32.is_eq(x, a) == False{} : Bool}, K.Mem(List.append(&2, U32, rest, Con{a, ys}), x),
          RP.pr.mem_app_r(rest, Con{a, ys}, x, K.bool.or_l(U32.is_eq(a, x), K.Mem(ys, x),
            Equal.trans(Bool, U32.is_eq(a, x), U32.is_eq(x, a), True{}, Equal.sym(Bool, U32.is_eq(x, a), U32.is_eq(a, x), up.u32_eq_sym(x, a)), ht))), hnm_x),
        hf => hf)
      +hnm_x_ry = K.bool.case(K.Mem(List.append(&2, U32, rest, ys), x), {K.Mem(List.append(&2, U32, rest, ys), x) == False{} : Bool},
        ht => (
          +hor = up.mem_append(rest, ys, x)
          +hsplit = Equal.trans(Bool, K.Mem(rest, x) || K.Mem(ys, x), K.Mem(List.append(&2, U32, rest, ys), x), True{},
            Equal.sym(Bool, K.Mem(List.append(&2, U32, rest, ys), x), K.Mem(rest, x) || K.Mem(ys, x), hor), ht)
          +hmem = up.or_elim(K.Mem(rest, x), K.Mem(ys, x), {K.Mem(List.append(&2, U32, rest, Con{a, ys}), x) == True{} : Bool}, hsplit,
            hr => RP.pr.mem_app_l(rest, Con{a, ys}, x, hr),
            hy => RP.pr.mem_app_r(rest, Con{a, ys}, x, K.bool.or_r(U32.is_eq(a, x), K.Mem(ys, x), hy)))
          K.bool.tf2({K.Mem(List.append(&2, U32, rest, ys), x) == False{} : Bool}, K.Mem(List.append(&2, U32, rest, Con{a, ys}), x), hmem, hnm_x)),
        hf => hf)
      K.bool.and_i(Bool.not(K.Mem(Con{x, List.append(&2, U32, rest, ys)}, a)), Hp.V.nodup(Con{x, List.append(&2, U32, rest, ys)}),
        K.bool.not_f(U32.is_eq(x, a) || K.Mem(List.append(&2, U32, rest, ys), a), K.bool.or_f(U32.is_eq(x, a), K.Mem(List.append(&2, U32, rest, ys), a), hne_xa, hnm_a)),
        K.bool.and_i(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)),
          K.bool.not_f(K.Mem(List.append(&2, U32, rest, ys), x), hnm_x_ry), hnd_ry))

def up.cov_go_sub(cs: List<&2, U32>, +m: Cr.Cir.Cells, +hs1: List<&2, U32>, +hs2: List<&2, U32>,
  +hsub: {R.Live.sub(hs1, hs2) == True{} : Bool},
  +hgo: {Hp.Cov.go(cs, m, hs1) == True{} : Bool}) ->
  {Hp.Cov.go(cs, m, hs2) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +h1 = K.bool.and_l(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs1, q)) && Hp.V.st.ok(m, q),
        Hp.Cov.go(rest, m, hs1), hgo)
      +hr = K.bool.and_r(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs1, q)) && Hp.V.st.ok(m, q),
        Hp.Cov.go(rest, m, hs1), hgo)
      +hnb = K.bool.and_l(Bool.not(Hp.Fl(m, q, Mc.F.build())), Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs1, q),
        K.bool.and_l(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs1, q)), Hp.V.st.ok(m, q), h1))
      +hor = K.bool.and_r(Bool.not(Hp.Fl(m, q, Mc.F.build())), Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs1, q),
        K.bool.and_l(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs1, q)), Hp.V.st.ok(m, q), h1))
      +hst = K.bool.and_r(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs1, q)), Hp.V.st.ok(m, q), h1)
      +hor2 = up.or_elim(Hp.Fl(m, q, Mc.F.static()), K.Mem(hs1, q), {Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs2, q) == True{} : Bool}, hor,
        hs => K.bool.or_l(Hp.Fl(m, q, Mc.F.static()), K.Mem(hs2, q), hs),
        hm => K.bool.or_r(Hp.Fl(m, q, Mc.F.static()), K.Mem(hs2, q), RP.pr.mem_of_sub(hs1, hs2, q, hsub, hm)))
      K.bool.and_i(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs2, q)) && Hp.V.st.ok(m, q),
        Hp.Cov.go(rest, m, hs2),
        K.bool.and_i(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs2, q)), Hp.V.st.ok(m, q),
          K.bool.and_i(Bool.not(Hp.Fl(m, q, Mc.F.build())), Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs2, q), hnb, hor2), hst),
        up.cov_go_sub(rest, m, hs1, hs2, hsub, hr))

def up.store1_cnt_noncounted(cs: List<&2, U32>, +L: List<&2, U32>, +m: Cr.Cir.Cells, +rs: List<&2, Hp.Rt>,
  +ca: U32, +v: U32,
  +hnc: {Hp.V.counted(m, ca) == False{} : Bool},
  +hcnt: {Hp.Cnt.go(cs, m, L, rs) == True{} : Bool}) ->
  {Hp.Cnt.go(cs, Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, ca), v)), L, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +m2 = Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, ca), v))
      +h1 = K.bool.and_l(Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +ect = Equal.cong(U32, Bool, z => U32.is_lt(U32.and(z, 63), 25) && Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) && Bool.not(U32.is_ne(U32.and(z, Mc.F.build()), 0)),
        Hp.Fd(0n, m2, q), Hp.Fd(0n, m, q), RP.pr.store1_fd_ne(m, ca, v, 0n, q, {==}))
      +h1n = K.bool.case(Hp.V.counted(m, q),
        {Bool.not(Hp.V.counted(m2, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(rs, q))) == True{} : Bool},
        hct => (
          +hne = K.bool.case(U32.is_eq(ca, q), {U32.is_eq(ca, q) == False{} : Bool},
            heq => K.bool.tf2({U32.is_eq(ca, q) == False{} : Bool}, Hp.V.counted(m, ca),
              Equal.trans(Bool, Hp.V.counted(m, ca), Hp.V.counted(m, q), True{},
                Equal.cong(U32, Bool, z => Hp.V.counted(m, z), ca, q, up.u32_eq_ok(ca, q, heq)), hct), hnc),
            hf => hf)
          +ef1 = RP.pr.store1_fd1_ne(m, ca, v, q, hne)
          +erefs = RP.pr.store1_refs(L, m, ca, v, q)
          +heq_old = up.or_elim(Bool.not(Hp.V.counted(m, q)),
            Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))),
            {Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))) == True{} : Bool}, h1,
            hnot => K.bool.tf2({Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))) == True{} : Bool},
              Hp.V.counted(m, q), hct, K.bool.not_t(Hp.V.counted(m, q), hnot)), he => he)
          K.bool.or_r(Bool.not(Hp.V.counted(m2, q)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(rs, q))),
            {(%Equal.sym(U32, Hp.Fd(1n, m2, q), Hp.Fd(1n, m, q), ef1) :
              {Nat.is_eq(U32.to_nat(_), Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(rs, q))) == True{} : Bool}
              %Equal.sym(Nat, Hp.V.refs(L, m2, q), Hp.V.refs(L, m, q), erefs) :
              {Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(_, Hp.Rt.count(rs, q))) == True{} : Bool}
              heq_old) : {Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(rs, q))) == True{} : Bool}})),
        hnct => K.bool.or_l(Bool.not(Hp.V.counted(m2, q)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(rs, q))),
          K.bool.not_f(Hp.V.counted(m2, q), Equal.trans(Bool, Hp.V.counted(m2, q), Hp.V.counted(m, q), False{}, ect, hnct))))
      K.bool.and_i(Bool.not(Hp.V.counted(m2, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, q)), Nat.add(Hp.V.refs(L, m2, q), Hp.Rt.count(rs, q))),
        Hp.Cnt.go(rest, m2, L, rs), h1n, up.store1_cnt_noncounted(rest, L, m, rs, ca, v, hnc, hr))

def up.h_move_arg(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +ag: A.Ag, +xs: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, xs}}, chs}}) == True{} : Bool}) ->
  {Hp.H(x, Lg.St.store(st, 1n, ca, ce), L, rs, fs,
    Con{Hp.Ch{ca, Con{ag, e}}, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st), ca), xs}, chs}}) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +st2 = Lg.St.store(st, 1n, ca, ce)
  +vcell = Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, ca), ce)
  +m2 = Cr.Cir.Cells.set(m, ca, vcell)
  +ec = RP.pr.st_store_cells(st, 1n, ca, ce)
  +eim = RP.pr.st_store_image(st, 1n, ca, ce)
  +efi = RP.pr.st_store_first(st, 1n, ca, ce)
  +enx = RP.pr.st_store_next(st, 1n, ca, ce)
  +esp = RP.pr.st_store_reg(st, 1n, ca, ce, Mc.R.sp())
  +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, xs}}, chs}} : List<&2, Hp.Ch>}
  +chs2 = {Con{Hp.Ch{ca, Con{ag, e}}, Con{Hp.Ch{Hp.Fd(1n, m, ca), xs}, chs}} : List<&2, Hp.Ch>}
  +hroom = up.h_room(x, st, L, rs, fs, chs1, hs)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hcnt = up.h_cnt(x, st, L, rs, fs, chs1, hs)
  +hclo = up.h_clo(x, st, L, rs, fs, chs1, hs)
  +hrts = up.h_rts(x, st, L, rs, fs, chs1, hs)
  +hfrs = up.h_frs(x, st, L, rs, fs, chs1, hs)
  +hchs = up.h_chs(x, st, L, rs, fs, chs1, hs)
  +hcov = up.h_cov(x, st, L, rs, fs, chs1, hs)
  +hcov_go = K.bool.and_l(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, chs1)), Hp.V.all.in(Hp.V.held(st, rs, fs, chs1), x, st, L),
    K.bool.and_l(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, chs1)) && Hp.V.all.in(Hp.V.held(st, rs, fs, chs1), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov))
  +hcov_in = K.bool.and_r(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, chs1)), Hp.V.all.in(Hp.V.held(st, rs, fs, chs1), x, st, L),
    K.bool.and_l(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, chs1)) && Hp.V.all.in(Hp.V.held(st, rs, fs, chs1), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov))
  +hstat = K.bool.and_r(Hp.Cov.go(L, m, Hp.V.held(st, rs, fs, chs1)) && Hp.V.all.in(Hp.V.held(st, rs, fs, chs1), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
  +hall = K.bool.and_l(Hp.Chs.all(chs1, x, st), Hp.V.nodup(Hp.Chs.nodes(chs1, m)), hchs)
  +hnd = K.bool.and_r(Hp.Chs.all(chs1, x, st), Hp.V.nodup(Hp.Chs.nodes(chs1, m)), hchs)
  +hgo_e = K.bool.and_l(Hp.Chs.go(e, x, st, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, xs}}, chs}, x, st), hall)
  +hall_r = K.bool.and_r(Hp.Chs.go(e, x, st, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, xs}}, chs}, x, st), hall)
  +hgo_ca = K.bool.and_l(Hp.Chs.go(Con{ag, xs}, x, st, ca), Hp.Chs.all(chs, x, st), hall_r)
  +hall_chs = K.bool.and_r(Hp.Chs.go(Con{ag, xs}, x, st, ca), Hp.Chs.all(chs, x, st), hall_r)
  +hgo_xs = up.chs_con_rest(x, st, ag, xs, ca, hgo_ca)
  +htg_ca = up.chs_con_tg(x, st, ag, xs, ca, hgo_ca)
  +hge25 = {(%Equal.sym(U32, Hp.Tg(m, ca), Mc.K.arg(), htg_ca) : {U32.is_lt(_, 25) == False{} : Bool}; {==}) :
    {U32.is_lt(Hp.Tg(m, ca), 25) == False{} : Bool}}
  +hnc_ca = {(%Equal.sym(U32, Hp.Tg(m, ca), Mc.K.arg(), htg_ca) :
    {U32.is_lt(_, 25) && Bool.not(Hp.Fl(m, ca, Mc.F.static())) && Bool.not(Hp.Fl(m, ca, Mc.F.build())) == False{} : Bool}; {==}) :
    {Hp.V.counted(m, ca) == False{} : Bool}}
  +hci = up.chs_cells_in(x, st, L, rs, fs, chs1, hs)
  +hin_e = RP.pr.all_in_app_l(Hp.Chs.cells.go(e, st, ce), Hp.Chs.cells(Con{Hp.Ch{ca, Con{ag, xs}}, chs}, st), x, st, L, hci)
  +hin_ac = RP.pr.all_in_app_r(Hp.Chs.cells.go(e, st, ce), Hp.Chs.cells(Con{Hp.Ch{ca, Con{ag, xs}}, chs}, st), x, st, L, hci)
  +hin_ca = RP.pr.all_in_app_l(Hp.Chs.cells.go(Con{ag, xs}, st, ca), Hp.Chs.cells(chs, st), x, st, L, hin_ac)
  +hin_chs = RP.pr.all_in_app_r(Hp.Chs.cells.go(Con{ag, xs}, st, ca), Hp.Chs.cells(chs, st), x, st, L, hin_ac)
  +hmL = up.chs_con_ptrs_in.mem(x, st, L, ca, xs, up.chs_con_ptrs_in(x, st, L, rs, fs, chs1, ca, ag, xs, hs, hgo_ca, hin_ca))
  +epca_m = up.chs_con_ptrs_in.ptrs(x, st, L, ca, xs, up.chs_con_ptrs_in(x, st, L, rs, fs, chs1, ca, ag, xs, hs, hgo_ca, hin_ca))
  +hin_xs = up.chs_con_ptrs_in.rest(x, st, L, ca, xs, up.chs_con_ptrs_in(x, st, L, rs, fs, chs1, ca, ag, xs, hs, hgo_ca, hin_ca))
  +hlt_im = RP.pr.mem_L_gt_im(x, st, L, ca, hroom, hmL)
  # nodup splits for ca not in e, xs, chs
  +hnd_mv = up.nodup_move_front(Hp.Chs.nodes.go(e, m, ce), ca,
    List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m)),
    Equal.trans(Bool,
      Hp.V.nodup(List.append(&2, U32, Hp.Chs.nodes.go(e, m, ce), Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m))})),
      Hp.V.nodup(Hp.Chs.nodes(chs1, m)), True{},
      Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(List.append(&2, U32, Hp.Chs.nodes.go(e, m, ce), z)),
        Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m))},
        List.append(&2, U32, Con{ca, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca))}, Hp.Chs.nodes(chs, m)), {==}), hnd))
  +hnm_all = K.bool.not_t(K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(e, m, ce), List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m))), ca),
    K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(e, m, ce), List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m))), ca)),
      Hp.V.nodup(List.append(&2, U32, Hp.Chs.nodes.go(e, m, ce), List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m)))), hnd_mv))
  +hnm_e = K.bool.case(K.Mem(Hp.Chs.nodes.go(e, m, ce), ca), {K.Mem(Hp.Chs.nodes.go(e, m, ce), ca) == False{} : Bool},
    ht => K.bool.tf2({K.Mem(Hp.Chs.nodes.go(e, m, ce), ca) == False{} : Bool},
      K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(e, m, ce), List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m))), ca),
      RP.pr.mem_app_l(Hp.Chs.nodes.go(e, m, ce), List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m)), ca, ht), hnm_all), hf => hf)
  +hnm_xs = K.bool.case(K.Mem(Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), ca), {K.Mem(Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), ca) == False{} : Bool},
    ht => K.bool.tf2({K.Mem(Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), ca) == False{} : Bool},
      K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(e, m, ce), List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m))), ca),
      RP.pr.mem_app_r(Hp.Chs.nodes.go(e, m, ce), List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m)), ca,
        RP.pr.mem_app_l(Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m), ca, ht)), hnm_all), hf => hf)
  +hnm_chs = K.bool.case(K.Mem(Hp.Chs.nodes(chs, m), ca), {K.Mem(Hp.Chs.nodes(chs, m), ca) == False{} : Bool},
    ht => K.bool.tf2({K.Mem(Hp.Chs.nodes(chs, m), ca) == False{} : Bool},
      K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(e, m, ce), List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m))), ca),
      RP.pr.mem_app_r(Hp.Chs.nodes.go(e, m, ce), List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m)), ca,
        RP.pr.mem_app_r(Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m), ca, ht)), hnm_all), hf => hf)
  # 1. Room, Cnt, Clo, Rts
  +hroom2 = K.bool.and_i(Hp.Part(x, st2, L), Hp.Fix(x, st2),
    RP.pr.inc_part_nonstatic(x, st, L, ca, ce, hpart, hmL),
    RP.pr.inc_fix_nonstatic(x, st, ca, ce, hfix, hlt_im))
  +hcnt2 = Equal.trans(Bool, Hp.Cnt(Lg.St.cells(st2), L, rs), Hp.Cnt(m2, L, rs), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Cnt(z, L, rs), Lg.St.cells(st2), m2, ec),
    up.store1_cnt_noncounted(L, L, m, rs, ca, ce, hnc_ca, hcnt))
  +hclo2 = Equal.trans(Bool, Hp.Clo(x, st2, L), Hp.Clo(x, st, L), True{}, RP.pr.store1_clo_go(L, x, st, L, ca, ce), hclo)
  +hrts2 = Equal.trans(Bool, Hp.Rts(rs, x, st2), Hp.Rts(rs, x, st), True{}, RP.pr.store1_rts(rs, x, st, ca, ce), hrts)
  # 2. Frs
  +hfg = K.bool.and_l(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
  +hfnd = K.bool.and_r(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
  +hnm_frs = up.frs_nodes_not_mem_arg(fs, x, st, Lg.St.reg(st, Mc.R.sp()), ca, hfg, htg_ca)
  +hfg2 = Equal.trans(Bool, Hp.Frs.go(fs, x, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.go(fs, x, st2, Lg.St.reg(st, Mc.R.sp())), True{},
    Equal.cong(U32, Bool, z => Hp.Frs.go(fs, x, st2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
    RP.pr.put_frs_go(fs, x, st, st2, ca, vcell, Lg.St.reg(st, Mc.R.sp()), eim, efi, enx, ec, hnm_frs, hge25, hfg))
  +efn = Equal.trans(List<&2, U32>, Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp())),
    Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st, Mc.R.sp())), Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp())),
    Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(fs, Lg.St.cells(st2), z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
    RP.pr.put_frs_nodes(fs, m, Lg.St.cells(st2), ca, vcell, Lg.St.reg(st, Mc.R.sp()), ec, hnm_frs))
  +hfrs2 = K.bool.and_i(Hp.Frs.go(fs, x, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp()))),
    hfg2, Equal.trans(Bool, Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp()))), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), True{},
      Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp())), efn), hfnd))
  # 3. Chs
  +hgo_e2 = up.put_chs_go_nm(e, x, st, st2, ca, vcell, ce, eim, efi, enx, ec, hnm_e, hge25, hgo_e)
  +hgo_xs2 = up.put_chs_go_nm(xs, x, st, st2, ca, vcell, Hp.Fd(1n, m, ca), eim, efi, enx, ec, hnm_xs, hge25, hgo_xs)
  +hall_chs2 = up.put_chs_all_nm(chs, x, st, st2, ca, vcell, eim, efi, enx, ec, hnm_chs, hge25, hall_chs)
  +ef0_ca = Equal.trans(U32, Hp.Fd(0n, Lg.St.cells(st2), ca), Hp.Fd(0n, m2, ca), Hp.Fd(0n, m, ca),
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(0n, z, ca), Lg.St.cells(st2), m2, ec), RP.pr.store1_fd_ne(m, ca, ce, 0n, ca, {==}))
  +ef1_ca = Equal.trans(U32, Hp.Fd(1n, Lg.St.cells(st2), ca), Hp.Fd(1n, m2, ca), ce,
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, ca), Lg.St.cells(st2), m2, ec), RP.pr.store1_fd1_same(m, ca, ce))
  +ef2_ca = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(st2), ca), Hp.Fd(2n, m2, ca), Hp.Fd(2n, m, ca),
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, ca), Lg.St.cells(st2), m2, ec), RP.pr.store1_fd_ne(m, ca, ce, 2n, ca, {==}))
  +hca6_2 = Equal.trans(Bool,
    Hp.V.own(x, st2, ca) && Lg.St.is_cell(st2, ca) && Bool.not(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.static())) &&
      U32.is_eq(Hp.Tg(Lg.St.cells(st2), ca), Mc.K.arg()) && U32.is_eq(Hp.Qn(Lg.St.cells(st2), ca), Mc.Img.quan(Hp.V.ag.q(ag))) &&
      Hp.V.beq(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.known()), Hp.V.ag.k(ag)),
    Hp.V.own(x, st, ca) && Lg.St.is_cell(st, ca) && Bool.not(Hp.Fl(m, ca, Mc.F.static())) &&
      U32.is_eq(Hp.Tg(m, ca), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, ca), Mc.Img.quan(Hp.V.ag.q(ag))) &&
      Hp.V.beq(Hp.Fl(m, ca, Mc.F.known()), Hp.V.ag.k(ag)), True{},
    {(%Equal.sym(Bool, Hp.V.own(x, st2, ca), Hp.V.own(x, st, ca), RP.pr.put_own_eq(x, st, st2, ca, enx)) :
      {(_ && Lg.St.is_cell(st2, ca) && Bool.not(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(st2), ca), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(Lg.St.cells(st2), ca), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.known()), Hp.V.ag.k(ag))) ==
        (Hp.V.own(x, st, ca) && Lg.St.is_cell(st, ca) && Bool.not(Hp.Fl(m, ca, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ca), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m, ca), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, ca, Mc.F.known()), Hp.V.ag.k(ag))) : Bool}
      %Equal.sym(Bool, Lg.St.is_cell(st2, ca), Lg.St.is_cell(st, ca), RP.pr.put_is_cell_eq(st, st2, ca, eim, efi, enx)) :
      {(Hp.V.own(x, st, ca) && _ && Bool.not(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(st2), ca), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(Lg.St.cells(st2), ca), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.known()), Hp.V.ag.k(ag))) ==
        (Hp.V.own(x, st, ca) && Lg.St.is_cell(st, ca) && Bool.not(Hp.Fl(m, ca, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ca), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m, ca), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, ca, Mc.F.known()), Hp.V.ag.k(ag))) : Bool}
      Equal.cong(U32, Bool, z => Hp.V.own(x, st, ca) && Lg.St.is_cell(st, ca) && Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) &&
        U32.is_eq(U32.and(z, 63), Mc.K.arg()) && U32.is_eq(U32.and(U32.shrn(z, 6n), 3), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(U32.is_ne(U32.and(z, Mc.F.known()), 0), Hp.V.ag.k(ag)), Hp.Fd(0n, Lg.St.cells(st2), ca), Hp.Fd(0n, m, ca), ef0_ca)) :
      {(Hp.V.own(x, st2, ca) && Lg.St.is_cell(st2, ca) && Bool.not(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(Lg.St.cells(st2), ca), Mc.K.arg()) && U32.is_eq(Hp.Qn(Lg.St.cells(st2), ca), Mc.Img.quan(Hp.V.ag.q(ag))) &&
        Hp.V.beq(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.known()), Hp.V.ag.k(ag))) ==
        (Hp.V.own(x, st, ca) && Lg.St.is_cell(st, ca) && Bool.not(Hp.Fl(m, ca, Mc.F.static())) &&
          U32.is_eq(Hp.Tg(m, ca), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, ca), Mc.Img.quan(Hp.V.ag.q(ag))) &&
          Hp.V.beq(Hp.Fl(m, ca, Mc.F.known()), Hp.V.ag.k(ag))) : Bool}},
    up.chs_con_p6(x, st, ag, xs, ca, hgo_ca))
  +hca_held2 = Equal.trans(Bool, Hp.V.held.at(x, st2, Hp.Fd(2n, Lg.St.cells(st2), ca), 0n, Hp.V.ag.t(ag)),
    Hp.V.held.at(x, st2, Hp.Fd(2n, m, ca), 0n, Hp.V.ag.t(ag)), True{},
    Equal.cong(U32, Bool, z => Hp.V.held.at(x, st2, z, 0n, Hp.V.ag.t(ag)), Hp.Fd(2n, Lg.St.cells(st2), ca), Hp.Fd(2n, m, ca), ef2_ca),
    RP.pr.put_held_at(x, st, st2, ca, vcell, Hp.Fd(2n, m, ca), 0n, Hp.V.ag.t(ag), enx, ec, hge25, up.chs_con_held(x, st, ag, xs, ca, hgo_ca)))
  +hgo_ca2 = K.bool.and_i(Hp.V.own(x, st2, ca) && Lg.St.is_cell(st2, ca) && Bool.not(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.static())) &&
    U32.is_eq(Hp.Tg(Lg.St.cells(st2), ca), Mc.K.arg()) && U32.is_eq(Hp.Qn(Lg.St.cells(st2), ca), Mc.Img.quan(Hp.V.ag.q(ag))) &&
    Hp.V.beq(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.known()), Hp.V.ag.k(ag)) && Hp.V.held.at(x, st2, Hp.Fd(2n, Lg.St.cells(st2), ca), 0n, Hp.V.ag.t(ag)),
    Hp.Chs.go(e, x, st2, Hp.Fd(1n, Lg.St.cells(st2), ca)),
    K.bool.and_i(Hp.V.own(x, st2, ca) && Lg.St.is_cell(st2, ca) && Bool.not(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.static())) &&
      U32.is_eq(Hp.Tg(Lg.St.cells(st2), ca), Mc.K.arg()) && U32.is_eq(Hp.Qn(Lg.St.cells(st2), ca), Mc.Img.quan(Hp.V.ag.q(ag))) &&
      Hp.V.beq(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.known()), Hp.V.ag.k(ag)), Hp.V.held.at(x, st2, Hp.Fd(2n, Lg.St.cells(st2), ca), 0n, Hp.V.ag.t(ag)), hca6_2, hca_held2),
    Equal.trans(Bool, Hp.Chs.go(e, x, st2, Hp.Fd(1n, Lg.St.cells(st2), ca)), Hp.Chs.go(e, x, st2, ce), True{},
      Equal.cong(U32, Bool, z => Hp.Chs.go(e, x, st2, z), Hp.Fd(1n, Lg.St.cells(st2), ca), ce, ef1_ca), hgo_e2))
  +hall2 = K.bool.and_i(Hp.Chs.go(Con{ag, e}, x, st2, ca), Hp.Chs.all(Con{Hp.Ch{Hp.Fd(1n, m, ca), xs}, chs}, x, st2),
    hgo_ca2, K.bool.and_i(Hp.Chs.go(xs, x, st2, Hp.Fd(1n, m, ca)), Hp.Chs.all(chs, x, st2), hgo_xs2, hall_chs2))
  +en_e = up.put_chs_nodes_go_nm(e, m, Lg.St.cells(st2), ca, vcell, ce, ec, hnm_e)
  +en_xs = up.put_chs_nodes_go_nm(xs, m, Lg.St.cells(st2), ca, vcell, Hp.Fd(1n, m, ca), ec, hnm_xs)
  +en_chs = up.put_chs_nodes_nm(chs, m, Lg.St.cells(st2), ca, vcell, ec, hnm_chs)
  +en_all = {(%Equal.sym(U32, Hp.Fd(1n, Lg.St.cells(st2), ca), ce, ef1_ca) :
    {Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(e, Lg.St.cells(st2), _), List.append(&2, U32, Hp.Chs.nodes.go(xs, Lg.St.cells(st2), Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, Lg.St.cells(st2))))} ==
     Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(e, m, ce), List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m)))} : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Chs.nodes.go(e, Lg.St.cells(st2), ce), Hp.Chs.nodes.go(e, m, ce), en_e) :
    {Con{ca, List.append(&2, U32, _, List.append(&2, U32, Hp.Chs.nodes.go(xs, Lg.St.cells(st2), Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, Lg.St.cells(st2))))} ==
     Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(e, m, ce), List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m)))} : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Chs.nodes.go(xs, Lg.St.cells(st2), Hp.Fd(1n, m, ca)), Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), en_xs) :
    {Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(e, m, ce), List.append(&2, U32, _, Hp.Chs.nodes(chs, Lg.St.cells(st2))))} ==
     Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(e, m, ce), List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m)))} : List<&2, U32>}
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(e, m, ce), List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), z))},
      Hp.Chs.nodes(chs, Lg.St.cells(st2)), Hp.Chs.nodes(chs, m), en_chs)) :
    {Hp.Chs.nodes(chs2, Lg.St.cells(st2)) == Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(e, m, ce), List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m)))} : List<&2, U32>}}
  +hchs2 = K.bool.and_i(Hp.Chs.all(chs2, x, st2), Hp.V.nodup(Hp.Chs.nodes(chs2, Lg.St.cells(st2))), hall2,
    Equal.trans(Bool, Hp.V.nodup(Hp.Chs.nodes(chs2, Lg.St.cells(st2))),
      Hp.V.nodup(Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(e, m, ce), List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m)))}), True{},
      Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), Hp.Chs.nodes(chs2, Lg.St.cells(st2)),
        Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(e, m, ce), List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m)))}, en_all), hnd_mv))
  # 4. Cov: held2 has exact same members as held1
  +ercs = RP.pr.store1_rts_cells(rs, st, ca, ce)
  +efcs = Equal.trans(List<&2, U32>, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())),
    Hp.Frs.cells(fs, st2, Lg.St.reg(st, Mc.R.sp())), Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())),
    Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs, st2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
    RP.pr.put_frs_cells(fs, x, st, st2, ca, vcell, Lg.St.reg(st, Mc.R.sp()), L, Hp.V.held(st, rs, fs, chs1), enx, ec, hfix, hcov_go, hfg,
      RP.pr.all_in_app_l(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs1, st), x, st, L,
        RP.pr.all_in_app_r(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs1, st)), x, st, L, hcov_in)),
      hnm_frs, hge25))
  +ec_e = up.put_chs_cells_go_nm(e, x, st, st2, ca, vcell, ce, L, Hp.V.held(st, rs, fs, chs1), enx, ec, hfix, hcov_go, hgo_e, hin_e, hnm_e, hge25)
  +ec_xs = up.put_chs_cells_go_nm(xs, x, st, st2, ca, vcell, Hp.Fd(1n, m, ca), L, Hp.V.held(st, rs, fs, chs1), enx, ec, hfix, hcov_go, hgo_xs, hin_xs, hnm_xs, hge25)
  +ec_chs = up.put_chs_cells_nm(chs, x, st, st2, ca, vcell, L, Hp.V.held(st, rs, fs, chs1), enx, ec, hfix, hcov_go, hall_chs, hin_chs, hnm_chs, hge25)
  +epca = Equal.trans(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st2), ca), Hp.Ptrs(m2, ca), Hp.Ptrs(m, ca),
    Equal.cong(Cr.Cir.Cells, List<&2, U32>, z => Hp.Ptrs(z, ca), Lg.St.cells(st2), m2, ec), RP.pr.store1_ptrs(m, ca, ce, ca))
  +evcp_ca = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st2), ca), st2),
    Hp.V.cells.ptrs([Hp.Fd(2n, m, ca)], st2), Hp.V.cells.ptrs(Hp.Ptrs(m, ca), st),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st2), Hp.Ptrs(Lg.St.cells(st2), ca), [Hp.Fd(2n, m, ca)],
      Equal.trans(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st2), ca), Hp.Ptrs(m, ca), [Hp.Fd(2n, m, ca)], epca, epca_m)),
    Equal.trans(List<&2, U32>, Hp.V.cells.ptrs([Hp.Fd(2n, m, ca)], st2), Hp.V.cells.ptrs([Hp.Fd(2n, m, ca)], st), Hp.V.cells.ptrs(Hp.Ptrs(m, ca), st),
      RP.pr.put_fk_cells_ptrs_one(x, st, st2, ca, vcell, ca, 0n, Hp.V.ag.t(ag), enx, ec, hge25, up.chs_con_held(x, st, ag, xs, ca, hgo_ca)),
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st), [Hp.Fd(2n, m, ca)], Hp.Ptrs(m, ca),
        Equal.sym(List<&2, U32>, Hp.Ptrs(m, ca), [Hp.Fd(2n, m, ca)], epca_m))))
  +e_ca_cells = {(%Equal.sym(U32, Hp.Fd(1n, Lg.St.cells(st2), ca), ce, ef1_ca) :
    {Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st2), ca), st2), Hp.Chs.cells.go(e, st2, _))} ==
     Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, ca), st), Hp.Chs.cells.go(e, st, ce))} : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st2), ca), st2), Hp.V.cells.ptrs(Hp.Ptrs(m, ca), st), evcp_ca) :
    {Con{ca, List.append(&2, U32, _, Hp.Chs.cells.go(e, st2, ce))} ==
     Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, ca), st), Hp.Chs.cells.go(e, st, ce))} : List<&2, U32>}
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, ca), st), z)},
      Hp.Chs.cells.go(e, st2, ce), Hp.Chs.cells.go(e, st, ce), ec_e)) :
    {Hp.Chs.cells.go(Con{ag, e}, st2, ca) == Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, ca), st), Hp.Chs.cells.go(e, st, ce))} : List<&2, U32>}}
  +e_chs2_cells = {(%Equal.sym(List<&2, U32>, Hp.Chs.cells.go(Con{ag, e}, st2, ca),
      Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, ca), st), Hp.Chs.cells.go(e, st, ce))}, e_ca_cells) :
    {List.append(&2, U32, _, List.append(&2, U32, Hp.Chs.cells.go(xs, st2, Hp.Fd(1n, m, ca)), Hp.Chs.cells(chs, st2))) ==
     Con{ca, List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, ca), st), Hp.Chs.cells.go(e, st, ce)),
       List.append(&2, U32, Hp.Chs.cells.go(xs, st, Hp.Fd(1n, m, ca)), Hp.Chs.cells(chs, st)))} : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Chs.cells.go(xs, st2, Hp.Fd(1n, m, ca)), Hp.Chs.cells.go(xs, st, Hp.Fd(1n, m, ca)), ec_xs) :
    {Con{ca, List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, ca), st), Hp.Chs.cells.go(e, st, ce)),
       List.append(&2, U32, _, Hp.Chs.cells(chs, st2)))} ==
     Con{ca, List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, ca), st), Hp.Chs.cells.go(e, st, ce)),
       List.append(&2, U32, Hp.Chs.cells.go(xs, st, Hp.Fd(1n, m, ca)), Hp.Chs.cells(chs, st)))} : List<&2, U32>}
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{ca, List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, ca), st), Hp.Chs.cells.go(e, st, ce)),
      List.append(&2, U32, Hp.Chs.cells.go(xs, st, Hp.Fd(1n, m, ca)), z))}, Hp.Chs.cells(chs, st2), Hp.Chs.cells(chs, st), ec_chs)) :
    {Hp.Chs.cells(chs2, st2) == Con{ca, List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, ca), st), Hp.Chs.cells.go(e, st, ce)),
      List.append(&2, U32, Hp.Chs.cells.go(xs, st, Hp.Fd(1n, m, ca)), Hp.Chs.cells(chs, st)))} : List<&2, U32>}}
  +cR = Hp.Rts.cells(rs, st)
  +cF = Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp()))
  +cE = Hp.Chs.cells.go(e, st, ce)
  +cP = Hp.V.cells.ptrs(Hp.Ptrs(m, ca), st)
  +cX = Hp.Chs.cells.go(xs, st, Hp.Fd(1n, m, ca))
  +cC = Hp.Chs.cells(chs, st)
  +e_held2 = {(%Equal.sym(List<&2, U32>, Hp.Rts.cells(rs, st2), cR, ercs) :
    {List.append(&2, U32, _, List.append(&2, U32, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Chs.cells(chs2, st2))) ==
     List.append(&2, U32, cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))})) : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), cF, efcs) :
    {List.append(&2, U32, cR, List.append(&2, U32, _, Hp.Chs.cells(chs2, st2))) ==
     List.append(&2, U32, cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))})) : List<&2, U32>}
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, cR, List.append(&2, U32, cF, z)),
      Hp.Chs.cells(chs2, st2), Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))}, e_chs2_cells)) :
    {Hp.V.held(st2, rs, fs, chs2) ==
     List.append(&2, U32, cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))})) : List<&2, U32>}}
  +h2_list = List.append(&2, U32, cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))}))
  +hsub12 = {RP.pr.live_sub_app_i(cR, List.append(&2, U32, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC))), List.append(&2, U32, cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))})), RP.pr.live_sub_to_app_l(cR, cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))}), RP.pr.live_sub_refl(cR)), RP.pr.live_sub_app_i(cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC)), List.append(&2, U32, cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))})), RP.pr.live_sub_to_app_r(cF, cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))}), RP.pr.live_sub_to_app_l(cF, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))}, RP.pr.live_sub_refl(cF))), RP.pr.live_sub_app_i(cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC), List.append(&2, U32, cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))})), RP.pr.live_sub_to_app_r(cE, cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))}), RP.pr.live_sub_to_app_r(cE, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))}, RP.pr.live_sub_con(cE, ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC)), RP.pr.live_sub_to_app_l(cE, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC), RP.pr.live_sub_to_app_r(cE, cP, cE, RP.pr.live_sub_refl(cE)))))), RP.pr.live_sub_app_i(Con{ca, List.append(&2, U32, cP, cX)}, cC, List.append(&2, U32, cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))})), K.bool.and_i(K.Mem(List.append(&2, U32, cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))})), ca), R.Live.sub(List.append(&2, U32, cP, cX), List.append(&2, U32, cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))}))), RP.pr.mem_app_r(cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))}), ca, RP.pr.mem_app_r(cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))}, ca, K.bool.or_l(U32.is_eq(ca, ca), K.Mem(List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC)), ca), up.u32_eq_refl(ca)))), RP.pr.live_sub_app_i(cP, cX, List.append(&2, U32, cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))})), RP.pr.live_sub_to_app_r(cP, cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))}), RP.pr.live_sub_to_app_r(cP, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))}, RP.pr.live_sub_con(cP, ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC)), RP.pr.live_sub_to_app_l(cP, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC), RP.pr.live_sub_to_app_l(cP, cP, cE, RP.pr.live_sub_refl(cP)))))), RP.pr.live_sub_to_app_r(cX, cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))}), RP.pr.live_sub_to_app_r(cX, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))}, RP.pr.live_sub_con(cX, ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC)), RP.pr.live_sub_to_app_r(cX, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC), RP.pr.live_sub_to_app_l(cX, cX, cC, RP.pr.live_sub_refl(cX)))))))), RP.pr.live_sub_to_app_r(cC, cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))}), RP.pr.live_sub_to_app_r(cC, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))}, RP.pr.live_sub_con(cC, ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC)), RP.pr.live_sub_to_app_r(cC, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC), RP.pr.live_sub_to_app_r(cC, cX, cC, RP.pr.live_sub_refl(cC)))))))))) :
    {R.Live.sub(Hp.V.held(st, rs, fs, chs1), h2_list) == True{} : Bool}}
  +hsub21 = {RP.pr.live_sub_app_i(cR, List.append(&2, U32, cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))}), List.append(&2, U32, cR, List.append(&2, U32, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC)))), RP.pr.live_sub_to_app_l(cR, cR, List.append(&2, U32, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC))), RP.pr.live_sub_refl(cR)), RP.pr.live_sub_app_i(cF, Con{ca, List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC))}, List.append(&2, U32, cR, List.append(&2, U32, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC)))), RP.pr.live_sub_to_app_r(cF, cR, List.append(&2, U32, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC))), RP.pr.live_sub_to_app_l(cF, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC)), RP.pr.live_sub_refl(cF))), K.bool.and_i(K.Mem(List.append(&2, U32, cR, List.append(&2, U32, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC)))), ca), R.Live.sub(List.append(&2, U32, List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC)), List.append(&2, U32, cR, List.append(&2, U32, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC))))), RP.pr.mem_app_r(cR, List.append(&2, U32, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC))), ca, RP.pr.mem_app_r(cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC)), ca, RP.pr.mem_app_r(cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC), ca, RP.pr.mem_app_l(Con{ca, List.append(&2, U32, cP, cX)}, cC, ca, K.bool.or_l(U32.is_eq(ca, ca), K.Mem(List.append(&2, U32, cP, cX), ca), up.u32_eq_refl(ca)))))), RP.pr.live_sub_app_i(List.append(&2, U32, cP, cE), List.append(&2, U32, cX, cC), List.append(&2, U32, cR, List.append(&2, U32, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC)))), RP.pr.live_sub_app_i(cP, cE, List.append(&2, U32, cR, List.append(&2, U32, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC)))), RP.pr.live_sub_to_app_r(cP, cR, List.append(&2, U32, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC))), RP.pr.live_sub_to_app_r(cP, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC)), RP.pr.live_sub_to_app_r(cP, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC), RP.pr.live_sub_to_app_l(cP, Con{ca, List.append(&2, U32, cP, cX)}, cC, RP.pr.live_sub_con(cP, ca, List.append(&2, U32, cP, cX), RP.pr.live_sub_to_app_l(cP, cP, cX, RP.pr.live_sub_refl(cP))))))), RP.pr.live_sub_to_app_r(cE, cR, List.append(&2, U32, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC))), RP.pr.live_sub_to_app_r(cE, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC)), RP.pr.live_sub_to_app_l(cE, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC), RP.pr.live_sub_refl(cE))))), RP.pr.live_sub_app_i(cX, cC, List.append(&2, U32, cR, List.append(&2, U32, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC)))), RP.pr.live_sub_to_app_r(cX, cR, List.append(&2, U32, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC))), RP.pr.live_sub_to_app_r(cX, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC)), RP.pr.live_sub_to_app_r(cX, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC), RP.pr.live_sub_to_app_l(cX, Con{ca, List.append(&2, U32, cP, cX)}, cC, RP.pr.live_sub_con(cX, ca, List.append(&2, U32, cP, cX), RP.pr.live_sub_to_app_r(cX, cP, cX, RP.pr.live_sub_refl(cX))))))), RP.pr.live_sub_to_app_r(cC, cR, List.append(&2, U32, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC))), RP.pr.live_sub_to_app_r(cC, cF, List.append(&2, U32, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC)), RP.pr.live_sub_to_app_r(cC, cE, List.append(&2, U32, Con{ca, List.append(&2, U32, cP, cX)}, cC), RP.pr.live_sub_to_app_r(cC, Con{ca, List.append(&2, U32, cP, cX)}, cC, RP.pr.live_sub_refl(cC)))))))))) :
    {R.Live.sub(h2_list, Hp.V.held(st, rs, fs, chs1)) == True{} : Bool}}
  +hgo2 = Equal.trans(Bool, Hp.Cov.go(L, Lg.St.cells(st2), Hp.V.held(st2, rs, fs, chs2)), Hp.Cov.go(L, m, h2_list), True{},
    Equal.trans(Bool, Hp.Cov.go(L, Lg.St.cells(st2), Hp.V.held(st2, rs, fs, chs2)), Hp.Cov.go(L, m2, h2_list), Hp.Cov.go(L, m, h2_list),
      {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec) : {Hp.Cov.go(L, _, Hp.V.held(st2, rs, fs, chs2)) == Hp.Cov.go(L, m2, h2_list) : Bool}
        Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(L, m2, z), Hp.V.held(st2, rs, fs, chs2), h2_list, e_held2)) :
        {Hp.Cov.go(L, Lg.St.cells(st2), Hp.V.held(st2, rs, fs, chs2)) == Hp.Cov.go(L, m2, h2_list) : Bool}},
      RP.pr.store1_cov_go(L, m, ca, ce, h2_list)),
    up.cov_go_sub(L, m, Hp.V.held(st, rs, fs, chs1), h2_list, hsub12, hcov_go))
  +hin2 = Equal.trans(Bool, Hp.V.all.in(Hp.V.held(st2, rs, fs, chs2), x, st2, L), Hp.V.all.in(h2_list, x, st, L), True{},
    Equal.trans(Bool, Hp.V.all.in(Hp.V.held(st2, rs, fs, chs2), x, st2, L), Hp.V.all.in(h2_list, x, st2, L), Hp.V.all.in(h2_list, x, st, L),
      Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st2, L), Hp.V.held(st2, rs, fs, chs2), h2_list, e_held2),
      RP.pr.store1_all_in(h2_list, x, st, L, ca, ce)),
    RP.pr.all_in_of_sub(h2_list, Hp.V.held(st, rs, fs, chs1), x, st, L, hsub21, hcov_in))
  +hstat2 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(L, Lg.St.cells(st2)), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(L, Lg.St.cells(st2)), Hp.V.stat(L, m),
      Equal.trans(Nat, Hp.V.stat(L, Lg.St.cells(st2)), Hp.V.stat(L, m2), Hp.V.stat(L, m),
        Equal.cong(Cr.Cir.Cells, Nat, z => Hp.V.stat(L, z), Lg.St.cells(st2), m2, ec), RP.pr.store1_vstat(L, m, ca, ce))), hstat)
  RP.pr.mk_h(x, st2, L, rs, fs, chs2, hroom2, hcnt2, hclo2, hrts2, hfrs2, hchs2,
    RP.pr.mk_cov(x, st2, L, rs, fs, chs2, hgo2, hin2, hstat2))

# Store field 2 of an arg cell ca: helpers for up.h_replace_head

def up.cell_get_set2_ne(z: Cr.Cir.Cell, +k: Nat, +v: U32, +hk: {Nat.is_eq(k, 2n) == False{} : Bool}) ->
  {Cr.Cir.Cell.get(k, Cr.Cir.Cell.set(2n, z, v)) == Cr.Cir.Cell.get(k, z) : U32}:
  match z:
    case Cr.Cir.Cell{_, _, f2, _}:
      match k:
        case 0n:
          {==}
        case 1n:
          {==}
        case 2n:
          K.bool.tf({v == f2 : U32}, hk)
        case 3n+_:
          {==}

def up.cell_get_set2_same(z: Cr.Cir.Cell, +v: U32) -> {Cr.Cir.Cell.get(2n, Cr.Cir.Cell.set(2n, z, v)) == v : U32}:
  match z:
    case Cr.Cir.Cell{_, _, _, _}:
      {==}

def up.store2_fd_ne(+m: Cr.Cir.Cells, +o: U32, +v: U32, +k: Nat, +j: U32, +hk: {Nat.is_eq(k, 2n) == False{} : Bool}) ->
  {Hp.Fd(k, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, o), v)), j) == Hp.Fd(k, m, j) : U32}:
  +cnew = Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, o), v)
  +m2 = Cr.Cir.Cells.set(m, o, cnew)
  K.bool.case(U32.is_eq(o, j), {Hp.Fd(k, m2, j) == Hp.Fd(k, m, j) : U32},
    heq => (
      +eoj = up.u32_eq_ok(o, j, heq)
      %eoj : {Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(m2, _)) == Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(m, _)) : U32}
      Equal.trans(U32, Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(m2, o)), Cr.Cir.Cell.get(k, cnew), Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(m, o)),
        Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(k, z), Cr.Cir.Cells.get(m2, o), cnew, RP.pr.cells_get_set_same(m, o, cnew)),
        up.cell_get_set2_ne(Cr.Cir.Cells.get(m, o), k, v, hk))),
    hne => Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(k, z), Cr.Cir.Cells.get(m2, j), Cr.Cir.Cells.get(m, j),
      RP.pr.cells_get_set_ne(m, o, cnew, j, hne)))

def up.store2_fd2_same(+m: Cr.Cir.Cells, +o: U32, +v: U32) ->
  {Hp.Fd(2n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, o), v)), o) == v : U32}:
  +cnew = Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, o), v)
  Equal.trans(U32, Hp.Fd(2n, Cr.Cir.Cells.set(m, o, cnew), o), Cr.Cir.Cell.get(2n, cnew), v,
    Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, cnew), o), cnew,
      RP.pr.cells_get_set_same(m, o, cnew)),
    up.cell_get_set2_same(Cr.Cir.Cells.get(m, o), v))

def up.store2_ptrs_ne(+m: Cr.Cir.Cells, +o: U32, +v: U32, +j: U32, +hne: {U32.is_eq(o, j) == False{} : Bool}) ->
  {Hp.Ptrs(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, o), v)), j) == Hp.Ptrs(m, j) : List<&2, U32>}:
  +cnew = Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, o), v)
  Equal.cong(Cr.Cir.Cell, List<&2, U32>, z => RP.pr.cell_ptrs(z),
    Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, cnew), j), Cr.Cir.Cells.get(m, j), RP.pr.cells_get_set_ne(m, o, cnew, j, hne))

def up.store2_refs_arg(cs: List<&2, U32>, +m: Cr.Cir.Cells, +ca: U32, +c2: U32, +p: U32,
  +hnd: {Hp.V.nodup(cs) == True{} : Bool},
  +hm: {K.Mem(cs, ca) == True{} : Bool},
  +ep1: {Hp.Ptrs(m, ca) == [Hp.Fd(2n, m, ca)] : List<&2, U32>},
  +ep2: {Hp.Ptrs(Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2)), ca) == [c2] : List<&2, U32>}) ->
  {Nat.add(Hp.V.refs(cs, Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2)), p),
     Bool.pick(Nat, U32.is_eq(Hp.Fd(2n, m, ca), p), 1n, 0n)) ==
   Nat.add(Hp.V.refs(cs, m, p), Bool.pick(Nat, U32.is_eq(c2, p), 1n, 0n)) : Nat}:
  match cs:
    case Nil{}:
      K.bool.ff({Nat.add(0n, Bool.pick(Nat, U32.is_eq(Hp.Fd(2n, m, ca), p), 1n, 0n)) == Nat.add(0n, Bool.pick(Nat, U32.is_eq(c2, p), 1n, 0n)) : Nat}, hm)
    case Con{+c, +rest}:
      +vcell = Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2)
      +m2 = Cr.Cir.Cells.set(m, ca, vcell)
      +wx = Hp.Fd(2n, m, ca)
      +bw = Bool.pick(Nat, U32.is_eq(wx, p), 1n, 0n)
      +bc = Bool.pick(Nat, U32.is_eq(c2, p), 1n, 0n)
      +hnm = K.bool.not_t(K.Mem(rest, c), K.bool.and_l(Bool.not(K.Mem(rest, c)), Hp.V.nodup(rest), hnd))
      +hndr = K.bool.and_r(Bool.not(K.Mem(rest, c)), Hp.V.nodup(rest), hnd)
      K.bool.case(U32.is_eq(c, ca),
        {Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m2, c), p), Hp.V.refs(rest, m2, p)), bw) ==
         Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m, c), p), Hp.V.refs(rest, m, p)), bc) : Nat},
        heq => (
          +eca = up.u32_eq_ok(c, ca, heq)
          +hnm_ca = Equal.trans(Bool, K.Mem(rest, ca), K.Mem(rest, c), False{},
            Equal.cong(U32, Bool, z => K.Mem(rest, z), ca, c, Equal.sym(U32, c, ca, eca)), hnm)
          +er = RP.pr.put_refs_eq(rest, m, m2, ca, vcell, p, {==}, hnm_ca)
          +eo1 = Equal.trans(Nat, Hp.V.occ(Hp.Ptrs(m, c), p), Hp.V.occ([wx], p), bw,
            Equal.cong(List<&2, U32>, Nat, z => Hp.V.occ(z, p), Hp.Ptrs(m, c), [wx],
              Equal.trans(List<&2, U32>, Hp.Ptrs(m, c), Hp.Ptrs(m, ca), [wx],
                Equal.cong(U32, List<&2, U32>, z => Hp.Ptrs(m, z), c, ca, eca), ep1)), N.add_zero(bw))
          +eo2 = Equal.trans(Nat, Hp.V.occ(Hp.Ptrs(m2, c), p), Hp.V.occ([c2], p), bc,
            Equal.cong(List<&2, U32>, Nat, z => Hp.V.occ(z, p), Hp.Ptrs(m2, c), [c2],
              Equal.trans(List<&2, U32>, Hp.Ptrs(m2, c), Hp.Ptrs(m2, ca), [c2],
                Equal.cong(U32, List<&2, U32>, z => Hp.Ptrs(m2, z), c, ca, eca), ep2)), N.add_zero(bc))
          %Equal.sym(Nat, Hp.V.occ(Hp.Ptrs(m2, c), p), bc, eo2) :
            {Nat.add(Nat.add(_, Hp.V.refs(rest, m2, p)), bw) == Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m, c), p), Hp.V.refs(rest, m, p)), bc) : Nat}
          %Equal.sym(Nat, Hp.V.occ(Hp.Ptrs(m, c), p), bw, eo1) :
            {Nat.add(Nat.add(bc, Hp.V.refs(rest, m2, p)), bw) == Nat.add(Nat.add(_, Hp.V.refs(rest, m, p)), bc) : Nat}
          %Equal.sym(Nat, Hp.V.refs(rest, m2, p), Hp.V.refs(rest, m, p), er) :
            {Nat.add(Nat.add(bc, _), bw) == Nat.add(Nat.add(bw, Hp.V.refs(rest, m, p)), bc) : Nat}
          +r = Hp.V.refs(rest, m, p)
          Equal.trans(Nat, Nat.add(Nat.add(bc, r), bw), Nat.add(bc, Nat.add(r, bw)), Nat.add(Nat.add(bw, r), bc),
            up.nat_add_assoc(bc, r, bw),
            Equal.trans(Nat, Nat.add(bc, Nat.add(r, bw)), Nat.add(Nat.add(r, bw), bc), Nat.add(Nat.add(bw, r), bc),
              up.nat_add_comm(bc, Nat.add(r, bw)),
              Equal.cong(Nat, Nat, z => Nat.add(z, bc), Nat.add(r, bw), Nat.add(bw, r), up.nat_add_comm(r, bw))))),
        hne => (
          +hmr = up.or_elim(U32.is_eq(c, ca), K.Mem(rest, ca), {K.Mem(rest, ca) == True{} : Bool}, hm,
            h => K.bool.tf2({K.Mem(rest, ca) == True{} : Bool}, U32.is_eq(c, ca), h, hne), h => h)
          +ih = up.store2_refs_arg(rest, m, ca, c2, p, hndr, hmr, ep1, ep2)
          +epc = up.store2_ptrs_ne(m, ca, c2, c, up.u32_ne_sym(c, ca, hne))
          %Equal.sym(List<&2, U32>, Hp.Ptrs(m2, c), Hp.Ptrs(m, c), epc) :
            {Nat.add(Nat.add(Hp.V.occ(_, p), Hp.V.refs(rest, m2, p)), bw) == Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m, c), p), Hp.V.refs(rest, m, p)), bc) : Nat}
          +oc = Hp.V.occ(Hp.Ptrs(m, c), p)
          Equal.trans(Nat, Nat.add(Nat.add(oc, Hp.V.refs(rest, m2, p)), bw),
            Nat.add(oc, Nat.add(Hp.V.refs(rest, m2, p), bw)), Nat.add(Nat.add(oc, Hp.V.refs(rest, m, p)), bc),
            up.nat_add_assoc(oc, Hp.V.refs(rest, m2, p), bw),
            Equal.trans(Nat, Nat.add(oc, Nat.add(Hp.V.refs(rest, m2, p), bw)),
              Nat.add(oc, Nat.add(Hp.V.refs(rest, m, p), bc)), Nat.add(Nat.add(oc, Hp.V.refs(rest, m, p)), bc),
              Equal.cong(Nat, Nat, z => Nat.add(oc, z), Nat.add(Hp.V.refs(rest, m2, p), bw), Nat.add(Hp.V.refs(rest, m, p), bc), ih),
              Equal.sym(Nat, Nat.add(Nat.add(oc, Hp.V.refs(rest, m, p)), bc), Nat.add(oc, Nat.add(Hp.V.refs(rest, m, p), bc)),
                up.nat_add_assoc(oc, Hp.V.refs(rest, m, p), bc))))))

def up.store2_cnt_arg(cs: List<&2, U32>, +L: List<&2, U32>, +m: Cr.Cir.Cells, +rs: List<&2, Hp.Rt>,
  +ca: U32, +c2: U32, +tw: Bk.Term, +b: Bk.Term,
  +hndL: {Hp.V.nodup(L) == True{} : Bool},
  +hmL: {K.Mem(L, ca) == True{} : Bool},
  +ep1: {Hp.Ptrs(m, ca) == [Hp.Fd(2n, m, ca)] : List<&2, U32>},
  +ep2: {Hp.Ptrs(Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2)), ca) == [c2] : List<&2, U32>},
  +hcnt: {Hp.Cnt.go(cs, m, L, Con{Hp.Rt{c2, 0n, b}, rs}) == True{} : Bool}) ->
  {Hp.Cnt.go(cs, Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2)), L,
    Con{Hp.Rt{Hp.Fd(2n, m, ca), 0n, tw}, rs}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +vcell = Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2)
      +m2 = Cr.Cir.Cells.set(m, ca, vcell)
      +wx = Hp.Fd(2n, m, ca)
      +rs1 = {Con{Hp.Rt{c2, 0n, b}, rs} : List<&2, Hp.Rt>}
      +rs2 = {Con{Hp.Rt{wx, 0n, tw}, rs} : List<&2, Hp.Rt>}
      +h1 = K.bool.and_l(Bool.not(Hp.V.counted(m, p)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, p)), Nat.add(Hp.V.refs(L, m, p), Hp.Rt.count(rs1, p))),
        Hp.Cnt.go(rest, m, L, rs1), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, p)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, p)), Nat.add(Hp.V.refs(L, m, p), Hp.Rt.count(rs1, p))),
        Hp.Cnt.go(rest, m, L, rs1), hcnt)
      +ef0 = up.store2_fd_ne(m, ca, c2, 0n, p, {==})
      +ef1 = up.store2_fd_ne(m, ca, c2, 1n, p, {==})
      +ect = Equal.cong(U32, Bool, z => U32.is_lt(U32.and(z, 63), 25) && Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) && Bool.not(U32.is_ne(U32.and(z, Mc.F.build()), 0)),
        Hp.Fd(0n, m2, p), Hp.Fd(0n, m, p), ef0)
      +bw = Bool.pick(Nat, U32.is_eq(wx, p), 1n, 0n)
      +bc = Bool.pick(Nat, U32.is_eq(c2, p), 1n, 0n)
      +esum = Equal.trans(Nat, Nat.add(Hp.V.refs(L, m2, p), Nat.add(bw, Hp.Rt.count(rs, p))),
        Nat.add(Nat.add(Hp.V.refs(L, m2, p), bw), Hp.Rt.count(rs, p)),
        Nat.add(Hp.V.refs(L, m, p), Nat.add(bc, Hp.Rt.count(rs, p))),
        Equal.sym(Nat, Nat.add(Nat.add(Hp.V.refs(L, m2, p), bw), Hp.Rt.count(rs, p)), Nat.add(Hp.V.refs(L, m2, p), Nat.add(bw, Hp.Rt.count(rs, p))),
          up.nat_add_assoc(Hp.V.refs(L, m2, p), bw, Hp.Rt.count(rs, p))),
        Equal.trans(Nat, Nat.add(Nat.add(Hp.V.refs(L, m2, p), bw), Hp.Rt.count(rs, p)),
          Nat.add(Nat.add(Hp.V.refs(L, m, p), bc), Hp.Rt.count(rs, p)),
          Nat.add(Hp.V.refs(L, m, p), Nat.add(bc, Hp.Rt.count(rs, p))),
          Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(rs, p)),
            Nat.add(Hp.V.refs(L, m2, p), bw), Nat.add(Hp.V.refs(L, m, p), bc),
            up.store2_refs_arg(L, m, ca, c2, p, hndL, hmL, ep1, ep2)),
          up.nat_add_assoc(Hp.V.refs(L, m, p), bc, Hp.Rt.count(rs, p))))
      +h1n = {(%Equal.sym(Bool, Hp.V.counted(m2, p), Hp.V.counted(m, p), ect) :
        {Bool.not(_) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, p)), Nat.add(Hp.V.refs(L, m2, p), Hp.Rt.count(rs2, p))) == True{} : Bool}
        %Equal.sym(U32, Hp.Fd(1n, m2, p), Hp.Fd(1n, m, p), ef1) :
        {Bool.not(Hp.V.counted(m, p)) || Nat.is_eq(U32.to_nat(_), Nat.add(Hp.V.refs(L, m2, p), Hp.Rt.count(rs2, p))) == True{} : Bool}
        %Equal.sym(Nat, Nat.add(Hp.V.refs(L, m2, p), Hp.Rt.count(rs2, p)), Nat.add(Hp.V.refs(L, m, p), Hp.Rt.count(rs1, p)), esum) :
        {Bool.not(Hp.V.counted(m, p)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, p)), _) == True{} : Bool}
        h1) : {Bool.not(Hp.V.counted(m2, p)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, p)), Nat.add(Hp.V.refs(L, m2, p), Hp.Rt.count(rs2, p))) == True{} : Bool}}
      K.bool.and_i(Bool.not(Hp.V.counted(m2, p)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, p)), Nat.add(Hp.V.refs(L, m2, p), Hp.Rt.count(rs2, p))),
        Hp.Cnt.go(rest, m2, L, rs2), h1n, up.store2_cnt_arg(rest, L, m, rs, ca, c2, tw, b, hndL, hmL, ep1, ep2, hr))

def up.store2_part(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ca: U32, +c2: U32,
  +hpart: {Hp.Part(x, st, L) == True{} : Bool},
  +hmL: {K.Mem(L, ca) == True{} : Bool}) ->
  {Hp.Part(x, Lg.St.store(st, 2n, ca, c2), L) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +st2 = Lg.St.store(st, 2n, ca, c2)
  +vcell = Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2)
  +m2 = Cr.Cir.Cells.set(m, ca, vcell)
  +ec = RP.pr.st_store_cells(st, 2n, ca, c2)
  RP.pr.part_elim(Hp.V.free(st), x, st, L, {Hp.Part(x, st2, L) == True{} : Bool}, hpart,
    F => efree => hnd => hown => hlen => (
      +hnmF = K.bool.case(K.Mem(F, ca), {K.Mem(F, ca) == False{} : Bool},
        ht => Empty.absurd({K.Mem(F, ca) == False{} : Bool}, RP.pr.nodup_app_disj(L, F, ca, hnd, hmL, ht)), hf => hf)
      +efree2 = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(st2),
        Hp.Free.list(U32.to_nat(Lg.St.next(st)), m2, Lg.St.free(st)), Some{F},
        {(%Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), RP.pr.st_store_next(st, 2n, ca, c2)) :
          {Hp.Free.list(U32.to_nat(_), Lg.St.cells(st2), Lg.St.free(st2)) == Hp.Free.list(U32.to_nat(Lg.St.next(st)), m2, Lg.St.free(st)) : Maybe<&2, List<&2, U32>>}
          %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec) :
          {Hp.Free.list(U32.to_nat(Lg.St.next(st)), _, Lg.St.free(st2)) == Hp.Free.list(U32.to_nat(Lg.St.next(st)), m2, Lg.St.free(st)) : Maybe<&2, List<&2, U32>>}
          Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(Lg.St.next(st)), m2, z),
            Lg.St.free(st2), Lg.St.free(st), RP.pr.st_store_free(st, 2n, ca, c2))) :
          {Hp.V.free(st2) == Hp.Free.list(U32.to_nat(Lg.St.next(st)), m2, Lg.St.free(st)) : Maybe<&2, List<&2, U32>>}},
        RP.pr.free_list_put_outside(U32.to_nat(Lg.St.next(st)), m, Lg.St.free(st), ca, vcell, F, efree, hnmF))
      +all = List.append(&2, U32, L, F)
      +hown2 = Equal.trans(Bool, Hp.V.all.own(all, x, st2), Hp.V.all.own(all, x, st), True{},
        RP.pr.put_all_own_eq(all, x, st, st2, RP.pr.st_store_next(st, 2n, ca, c2)), hown)
      +hlen2 = Equal.trans(Bool, Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), True{},
        Equal.cong(U32, Bool, z => Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(z), U32.to_nat(Hp.Cx.fi(x)))),
          Lg.St.next(st2), Lg.St.next(st), RP.pr.st_store_next(st, 2n, ca, c2)), hlen)
      Equal.trans(Bool, Hp.Part.of(Hp.V.free(st2), x, st2, L), Hp.Part.of(Some{F}, x, st2, L), True{},
        Equal.cong(Maybe<&2, List<&2, U32>>, Bool, z => Hp.Part.of(z, x, st2, L), Hp.V.free(st2), Some{F}, efree2),
        K.bool.and_i(Hp.V.nodup(all) && Hp.V.all.own(all, x, st2),
          Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))),
          K.bool.and_i(Hp.V.nodup(all), Hp.V.all.own(all, x, st2), hnd, hown2), hlen2))))

def up.store2_fix(+x: Hp.Cx, +st: Cr.Cir.State, +ca: U32, +c2: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hlt: {U32.is_lt(Hp.Cx.im(x), ca) == True{} : Bool}) ->
  {Hp.Fix(x, Lg.St.store(st, 2n, ca, c2)) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +st2 = Lg.St.store(st, 2n, ca, c2)
  +vcell = Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2)
  +m2 = Cr.Cir.Cells.set(m, ca, vcell)
  +ec = RP.pr.st_store_cells(st, 2n, ca, c2)
  +eim = RP.pr.st_store_image(st, 2n, ca, c2)
  +efi = RP.pr.st_store_first(st, 2n, ca, c2)
  +enx = RP.pr.st_store_next(st, 2n, ca, c2)
  +enr = RP.pr.st_store_nregs(st, 2n, ca, c2)
  +eon = RP.pr.st_store_outn(st, 2n, ca, c2)
  +eou = RP.pr.st_store_out(st, 2n, ca, c2)
  +efr = RP.pr.st_store_free(st, 2n, ca, c2)
  +hout = K.bool.or_l(U32.is_lt(Hp.Cx.im(x), ca), Nat.is_eq(2n, 1n) && (U32.is_lt(ca, Mc.I.table()) || U32.is_le(Mc.I.book(), ca)), hlt)
  +himgok2 = Equal.trans(Bool, Hp.ImgOK(x, Lg.St.cells(st2)), Hp.ImgOK(x, m2), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.ImgOK(x, z), Lg.St.cells(st2), m2, ec),
    I.img.frame(x, m, m2, RP.pr.fix_img(x, st, hfix), I.img.store(x, m, ca, 2n, c2, hout)))
  +h10 = Equal.trans(Bool,
    U32.is_zero(Lg.St.free(st2)) || Cr.Cir.is_cell(Lg.St.free(st2), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
    U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), True{},
    {(%Equal.sym(U32, Lg.St.free(st2), Lg.St.free(st), efr) :
      {U32.is_zero(_) || Cr.Cir.is_cell(_, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) ==
        U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) : Bool}
      %Equal.sym(U32, Lg.St.image(st2), Lg.St.image(st), eim) :
      {U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), _, Lg.St.first(st2), Lg.St.next(st2)) ==
        U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) : Bool}
      %Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), efi) :
      {U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), _, Lg.St.next(st2)) ==
        U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) : Bool}
      Equal.cong(U32, Bool, z => U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), z),
        Lg.St.next(st2), Lg.St.next(st), enx)) :
      {U32.is_zero(Lg.St.free(st2)) || Cr.Cir.is_cell(Lg.St.free(st2), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) ==
        U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) : Bool}},
    RP.pr.fix_free(x, st, hfix))
  RP.pr.mk_fix(x, st2, himgok2,
    Equal.trans(Bool, U32.is_eq(Hp.Cx.im(x), Lg.St.image(st2)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), True{},
      Equal.cong(U32, Bool, z => U32.is_eq(Hp.Cx.im(x), z), Lg.St.image(st2), Lg.St.image(st), eim),
      K.bool.and_r(Hp.ImgOK(x, m), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), RP.pr.fix_2(x, st, hfix))),
    Equal.trans(Bool, U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st2)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), True{},
      Equal.cong(U32, Bool, z => U32.is_eq(Hp.Cx.fi(x), z), Lg.St.first(st2), Lg.St.first(st), efi),
      K.bool.and_r(Hp.ImgOK(x, m) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), RP.pr.fix_3(x, st, hfix))),
    RP.pr.fix_im_lt_fi(x, st, hfix),
    Equal.trans(Bool, U32.is_le(Hp.Cx.fi(x), Lg.St.next(st2)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), True{},
      Equal.cong(U32, Bool, z => U32.is_le(Hp.Cx.fi(x), z), Lg.St.next(st2), Lg.St.next(st), enx), RP.pr.fix_fi_le_next(x, st, hfix)),
    Equal.trans(Bool, U32.is_le(Lg.St.next(st2), 268435456), U32.is_le(Lg.St.next(st), 268435456), True{},
      Equal.cong(U32, Bool, z => U32.is_le(z, 268435456), Lg.St.next(st2), Lg.St.next(st), enx), RP.pr.fix_cap(x, st, hfix)),
    Equal.cong(Nat, Bool, z => Nat.is_eq(z, Mc.Mach.regs()), Lg.St.nregs(st2), Mc.Mach.regs(),
      Equal.trans(Nat, Lg.St.nregs(st2), Lg.St.nregs(st), Mc.Mach.regs(), enr, RP.pr.fix_nregs(x, st, hfix))),
    Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.outn(st2), 0,
      Equal.trans(U32, Lg.St.outn(st2), Lg.St.outn(st), 0, eon, RP.pr.fix_outn(x, st, hfix))),
    Equal.trans(Bool, Hp.V.no_out(Lg.St.out(st2)), Hp.V.no_out(Lg.St.out(st)), True{},
      Equal.cong(List<&2, Word(8n)>, Bool, z => Hp.V.no_out(z), Lg.St.out(st2), Lg.St.out(st), eou), RP.pr.fix_no_out(x, st, hfix)),
    h10)

def up.store2_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ca: U32, +c2: U32, +q: U32,
  +hlt: {U32.is_lt(Hp.Cx.im(x), ca) == True{} : Bool}) ->
  {Hp.V.in(x, Lg.St.store(st, 2n, ca, c2), L, q) == Hp.V.in(x, st, L, q) : Bool}:
  +m = Lg.St.cells(st)
  +st2 = Lg.St.store(st, 2n, ca, c2)
  +vcell = Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2)
  Equal.cong(Bool, Bool, z => K.Mem(L, q) || z, Hp.V.img(x, Lg.St.cells(st2), q), Hp.V.img(x, m, q),
    RP.pr.put_img_eq(x, m, Lg.St.cells(st2), ca, vcell, q, RP.pr.st_store_cells(st, 2n, ca, c2), hlt))

def up.store2_all_in(ps: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ca: U32, +c2: U32,
  +hlt: {U32.is_lt(Hp.Cx.im(x), ca) == True{} : Bool}) ->
  {Hp.V.all.in(ps, x, Lg.St.store(st, 2n, ca, c2), L) == Hp.V.all.in(ps, x, st, L) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      %Equal.sym(Bool, Hp.V.in(x, Lg.St.store(st, 2n, ca, c2), L, p), Hp.V.in(x, st, L, p), up.store2_in(x, st, L, ca, c2, p, hlt)) :
        {Bool.and(_, Hp.V.all.in(rest, x, Lg.St.store(st, 2n, ca, c2), L)) == Bool.and(Hp.V.in(x, st, L, p), Hp.V.all.in(rest, x, st, L)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.V.in(x, st, L, p), z),
        Hp.V.all.in(rest, x, Lg.St.store(st, 2n, ca, c2), L), Hp.V.all.in(rest, x, st, L),
        up.store2_all_in(rest, x, st, L, ca, c2, hlt))

def up.store2_clo_go(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ca: U32, +c2: U32,
  +hlt: {U32.is_lt(Hp.Cx.im(x), ca) == True{} : Bool},
  +hc2_in: {Hp.V.in(x, st, L, c2) == True{} : Bool},
  +ep2: {Hp.Ptrs(Cr.Cir.Cells.set(Lg.St.cells(st), ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(Lg.St.cells(st), ca), c2)), ca) == [c2] : List<&2, U32>},
  +hclo: {Hp.Clo.go(cs, x, st, L) == True{} : Bool}) ->
  {Hp.Clo.go(cs, x, Lg.St.store(st, 2n, ca, c2), L) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m = Lg.St.cells(st)
      +st2 = Lg.St.store(st, 2n, ca, c2)
      +m2 = Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2))
      +ec = RP.pr.st_store_cells(st, 2n, ca, c2)
      +h1 = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(m, c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +hr = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(m, c), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +h1n = K.bool.case(U32.is_eq(ca, c), {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st2), c), x, st2, L) == True{} : Bool},
        heq => (
          +eca = up.u32_eq_ok(ca, c, heq)
          +epc = Equal.trans(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st2), c), Hp.Ptrs(m2, ca), [c2],
            Equal.trans(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st2), c), Hp.Ptrs(m2, c), Hp.Ptrs(m2, ca),
              Equal.cong(Cr.Cir.Cells, List<&2, U32>, z => Hp.Ptrs(z, c), Lg.St.cells(st2), m2, ec),
              Equal.cong(U32, List<&2, U32>, z => Hp.Ptrs(m2, z), c, ca, Equal.sym(U32, ca, c, eca))), ep2)
          %Equal.sym(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st2), c), [c2], epc) : {Hp.V.all.in(_, x, st2, L) == True{} : Bool}
          K.bool.and_i(Hp.V.in(x, st2, L, c2), True{},
            Equal.trans(Bool, Hp.V.in(x, st2, L, c2), Hp.V.in(x, st, L, c2), True{}, up.store2_in(x, st, L, ca, c2, c2, hlt), hc2_in), {==})),
        hne => (
          +epc = Equal.trans(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st2), c), Hp.Ptrs(m2, c), Hp.Ptrs(m, c),
            Equal.cong(Cr.Cir.Cells, List<&2, U32>, z => Hp.Ptrs(z, c), Lg.St.cells(st2), m2, ec), up.store2_ptrs_ne(m, ca, c2, c, hne))
          %Equal.sym(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st2), c), Hp.Ptrs(m, c), epc) : {Hp.V.all.in(_, x, st2, L) == True{} : Bool}
          Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m, c), x, st2, L), Hp.V.all.in(Hp.Ptrs(m, c), x, st, L), True{},
            up.store2_all_in(Hp.Ptrs(m, c), x, st, L, ca, c2, hlt), h1)))
      K.bool.and_i(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st2), c), x, st2, L), Hp.Clo.go(rest, x, st2, L), h1n,
        up.store2_clo_go(rest, x, st, L, ca, c2, hlt, hc2_in, ep2, hr))

def up.store2_all_static(ps: List<&2, U32>, +m: Cr.Cir.Cells, +ca: U32, +c2: U32) ->
  {Hp.V.all.static(ps, Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2))) == Hp.V.all.static(ps, m) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +m2 = Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2))
      +ef0 = up.store2_fd_ne(m, ca, c2, 0n, p, {==})
      +efl = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, p), Hp.Fd(0n, m, p), ef0)
      %Equal.sym(Bool, Hp.Fl(m2, p, Mc.F.static()), Hp.Fl(m, p, Mc.F.static()), efl) :
        {Bool.and(_, Hp.V.all.static(rest, m2)) == Bool.and(Hp.Fl(m, p, Mc.F.static()), Hp.V.all.static(rest, m)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.Fl(m, p, Mc.F.static()), z),
        Hp.V.all.static(rest, m2), Hp.V.all.static(rest, m), up.store2_all_static(rest, m, ca, c2))

def up.store2_cov_go(cs: List<&2, U32>, +m: Cr.Cir.Cells, +ca: U32, +c2: U32, +hs0: List<&2, U32>,
  +hst_ca: {Hp.Fl(m, ca, Mc.F.static()) == False{} : Bool},
  +hgo: {Hp.Cov.go(cs, m, hs0) == True{} : Bool}) ->
  {Hp.Cov.go(cs, Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2)), hs0) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +m2 = Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2))
      +h1 = K.bool.and_l(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs0, q)) && Hp.V.st.ok(m, q),
        Hp.Cov.go(rest, m, hs0), hgo)
      +hr = K.bool.and_r(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs0, q)) && Hp.V.st.ok(m, q),
        Hp.Cov.go(rest, m, hs0), hgo)
      +ef0 = up.store2_fd_ne(m, ca, c2, 0n, q, {==})
      +h12 = K.bool.and_l(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs0, q)), Hp.V.st.ok(m, q), h1)
      +hst = K.bool.and_r(Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs0, q)), Hp.V.st.ok(m, q), h1)
      +h12_n = Equal.trans(Bool,
        Bool.not(Hp.Fl(m2, q, Mc.F.build())) && (Hp.Fl(m2, q, Mc.F.static()) || K.Mem(hs0, q)),
        Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs0, q)), True{},
        Equal.cong(U32, Bool, z => Bool.not(U32.is_ne(U32.and(z, Mc.F.build()), 0)) && (U32.is_ne(U32.and(z, Mc.F.static()), 0) || K.Mem(hs0, q)),
          Hp.Fd(0n, m2, q), Hp.Fd(0n, m, q), ef0), h12)
      +hst_n = K.bool.case(U32.is_eq(ca, q), {Hp.V.st.ok(m2, q) == True{} : Bool},
        heq => (
          +eca = up.u32_eq_ok(ca, q, heq)
          +hns_q = Equal.trans(Bool, Hp.Fl(m2, q, Mc.F.static()), Hp.Fl(m, ca, Mc.F.static()), False{},
            Equal.trans(Bool, Hp.Fl(m2, q, Mc.F.static()), Hp.Fl(m, q, Mc.F.static()), Hp.Fl(m, ca, Mc.F.static()),
              Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, q), Hp.Fd(0n, m, q), ef0),
              Equal.cong(U32, Bool, z => Hp.Fl(m, z, Mc.F.static()), q, ca, Equal.sym(U32, ca, q, eca))), hst_ca)
          K.bool.or_l(Bool.not(Hp.Fl(m2, q, Mc.F.static())),
            Hp.V.all.static(Hp.Ptrs(m2, q), m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, q))) || Bool.not(U32.is_zero(Hp.Fv(m2, q)))),
            K.bool.not_f(Hp.Fl(m2, q, Mc.F.static()), hns_q))),
        hne => (
          +ep = up.store2_ptrs_ne(m, ca, c2, q, hne)
          +est = up.store2_all_static(Hp.Ptrs(m, q), m, ca, c2)
          %Equal.sym(U32, Hp.Fd(0n, m2, q), Hp.Fd(0n, m, q), ef0) :
            {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
              (Hp.V.all.static(Hp.Ptrs(m2, q), m2) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n))))) == True{} : Bool}
          %Equal.sym(List<&2, U32>, Hp.Ptrs(m2, q), Hp.Ptrs(m, q), ep) :
            {Bool.not(Hp.Fl(m, q, Mc.F.static())) ||
              (Hp.V.all.static(_, m2) && (Bool.not(U32.is_zero(Hp.Tg(m, q))) || Bool.not(U32.is_zero(Hp.Fv(m, q))))) == True{} : Bool}
          %Equal.sym(Bool, Hp.V.all.static(Hp.Ptrs(m, q), m2), Hp.V.all.static(Hp.Ptrs(m, q), m), est) :
            {Bool.not(Hp.Fl(m, q, Mc.F.static())) ||
              (_ && (Bool.not(U32.is_zero(Hp.Tg(m, q))) || Bool.not(U32.is_zero(Hp.Fv(m, q))))) == True{} : Bool}
          hst))
      K.bool.and_i(Bool.not(Hp.Fl(m2, q, Mc.F.build())) && (Hp.Fl(m2, q, Mc.F.static()) || K.Mem(hs0, q)) && Hp.V.st.ok(m2, q),
        Hp.Cov.go(rest, m2, hs0),
        K.bool.and_i(Bool.not(Hp.Fl(m2, q, Mc.F.build())) && (Hp.Fl(m2, q, Mc.F.static()) || K.Mem(hs0, q)), Hp.V.st.ok(m2, q), h12_n, hst_n),
        up.store2_cov_go(rest, m, ca, c2, hs0, hst_ca, hr))

def up.store2_vstat(cs: List<&2, U32>, +m: Cr.Cir.Cells, +ca: U32, +c2: U32) ->
  {Hp.V.stat(cs, Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2))) == Hp.V.stat(cs, m) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m2 = Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2))
      +efl = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0),
        Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), up.store2_fd_ne(m, ca, c2, 0n, c, {==}))
      %Equal.sym(Bool, Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), efl) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.V.stat(rest, m2)) == Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z),
        Hp.V.stat(rest, m2), Hp.V.stat(rest, m), up.store2_vstat(rest, m, ca, c2))

def up.h_replace_head(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +ca: U32, +q: Bk.Quan, +k: Bool, +tw: Bk.Term, +xs: List<&2, A.Ag>,
  +c2: U32, +b: Bk.Term,
  +hs: {Hp.H(x, st, L, Con{Hp.Rt{c2, 0n, b}, rs}, fs, Con{Hp.Ch{ca, Con{A.Ag{q, k, tw}, xs}}, chs}) == True{} : Bool}) ->
  {Hp.H(x, Lg.St.store(st, 2n, ca, c2), L, Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(st), ca), 0n, tw}, rs}, fs,
    Con{Hp.Ch{ca, Con{A.Ag{q, k, b}, xs}}, chs}) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +wx = Hp.Fd(2n, m, ca)
  +st2 = Lg.St.store(st, 2n, ca, c2)
  +vcell = Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2)
  +m2 = Cr.Cir.Cells.set(m, ca, vcell)
  +ec = RP.pr.st_store_cells(st, 2n, ca, c2)
  +eim = RP.pr.st_store_image(st, 2n, ca, c2)
  +efi = RP.pr.st_store_first(st, 2n, ca, c2)
  +enx = RP.pr.st_store_next(st, 2n, ca, c2)
  +esp = RP.pr.st_store_reg(st, 2n, ca, c2, Mc.R.sp())
  +rs1 = {Con{Hp.Rt{c2, 0n, b}, rs} : List<&2, Hp.Rt>}
  +rs2 = {Con{Hp.Rt{wx, 0n, tw}, rs} : List<&2, Hp.Rt>}
  +chs1 = {Con{Hp.Ch{ca, Con{A.Ag{q, k, tw}, xs}}, chs} : List<&2, Hp.Ch>}
  +chs2 = {Con{Hp.Ch{ca, Con{A.Ag{q, k, b}, xs}}, chs} : List<&2, Hp.Ch>}
  +hroom = up.h_room(x, st, L, rs1, fs, chs1, hs)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hcnt = up.h_cnt(x, st, L, rs1, fs, chs1, hs)
  +hclo = up.h_clo(x, st, L, rs1, fs, chs1, hs)
  +hrts = up.h_rts(x, st, L, rs1, fs, chs1, hs)
  +hfrs = up.h_frs(x, st, L, rs1, fs, chs1, hs)
  +hchs = up.h_chs(x, st, L, rs1, fs, chs1, hs)
  +hcov = up.h_cov(x, st, L, rs1, fs, chs1, hs)
  +hcov_go = K.bool.and_l(Hp.Cov.go(L, m, Hp.V.held(st, rs1, fs, chs1)), Hp.V.all.in(Hp.V.held(st, rs1, fs, chs1), x, st, L),
    K.bool.and_l(Hp.Cov.go(L, m, Hp.V.held(st, rs1, fs, chs1)) && Hp.V.all.in(Hp.V.held(st, rs1, fs, chs1), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov))
  +hcov_in = K.bool.and_r(Hp.Cov.go(L, m, Hp.V.held(st, rs1, fs, chs1)), Hp.V.all.in(Hp.V.held(st, rs1, fs, chs1), x, st, L),
    K.bool.and_l(Hp.Cov.go(L, m, Hp.V.held(st, rs1, fs, chs1)) && Hp.V.all.in(Hp.V.held(st, rs1, fs, chs1), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov))
  +hstat = K.bool.and_r(Hp.Cov.go(L, m, Hp.V.held(st, rs1, fs, chs1)) && Hp.V.all.in(Hp.V.held(st, rs1, fs, chs1), x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
  +hr_c2 = K.bool.and_l((Hp.V.own(x, st, c2) || Hp.V.img(x, m, c2)) && Lg.St.is_cell(st, c2) && Hp.V.held.at(x, st, c2, 0n, b), Hp.Rts(rs, x, st), hrts)
  +hr_rs = K.bool.and_r((Hp.V.own(x, st, c2) || Hp.V.img(x, m, c2)) && Lg.St.is_cell(st, c2) && Hp.V.held.at(x, st, c2, 0n, b), Hp.Rts(rs, x, st), hrts)
  +hha_c2 = K.bool.and_r((Hp.V.own(x, st, c2) || Hp.V.img(x, m, c2)) && Lg.St.is_cell(st, c2), Hp.V.held.at(x, st, c2, 0n, b), hr_c2)
  +hall = K.bool.and_l(Hp.Chs.all(chs1, x, st), Hp.V.nodup(Hp.Chs.nodes(chs1, m)), hchs)
  +hnd = K.bool.and_r(Hp.Chs.all(chs1, x, st), Hp.V.nodup(Hp.Chs.nodes(chs1, m)), hchs)
  +hgo_ca = K.bool.and_l(Hp.Chs.go(Con{A.Ag{q, k, tw}, xs}, x, st, ca), Hp.Chs.all(chs, x, st), hall)
  +hall_chs = K.bool.and_r(Hp.Chs.go(Con{A.Ag{q, k, tw}, xs}, x, st, ca), Hp.Chs.all(chs, x, st), hall)
  +hgo_xs = up.chs_con_rest(x, st, A.Ag{q, k, tw}, xs, ca, hgo_ca)
  +htg_ca = up.chs_con_tg(x, st, A.Ag{q, k, tw}, xs, ca, hgo_ca)
  +hns_ca = up.chs_con_nst(x, st, A.Ag{q, k, tw}, xs, ca, hgo_ca)
  +hge25 = {(%Equal.sym(U32, Hp.Tg(m, ca), Mc.K.arg(), htg_ca) : {U32.is_lt(_, 25) == False{} : Bool}; {==}) :
    {U32.is_lt(Hp.Tg(m, ca), 25) == False{} : Bool}}
  +hci = up.chs_cells_in(x, st, L, rs1, fs, chs1, hs)
  +hin_ca = RP.pr.all_in_app_l(Hp.Chs.cells.go(Con{A.Ag{q, k, tw}, xs}, st, ca), Hp.Chs.cells(chs, st), x, st, L, hci)
  +hin_chs = RP.pr.all_in_app_r(Hp.Chs.cells.go(Con{A.Ag{q, k, tw}, xs}, st, ca), Hp.Chs.cells(chs, st), x, st, L, hci)
  +hmL = up.chs_con_ptrs_in.mem(x, st, L, ca, xs, up.chs_con_ptrs_in(x, st, L, rs1, fs, chs1, ca, A.Ag{q, k, tw}, xs, hs, hgo_ca, hin_ca))
  +ep1 = up.chs_con_ptrs_in.ptrs(x, st, L, ca, xs, up.chs_con_ptrs_in(x, st, L, rs1, fs, chs1, ca, A.Ag{q, k, tw}, xs, hs, hgo_ca, hin_ca))
  +hin_vc_wx = up.chs_con_ptrs_in.vc(x, st, L, ca, xs, up.chs_con_ptrs_in(x, st, L, rs1, fs, chs1, ca, A.Ag{q, k, tw}, xs, hs, hgo_ca, hin_ca))
  +hin_xs = up.chs_con_ptrs_in.rest(x, st, L, ca, xs, up.chs_con_ptrs_in(x, st, L, rs1, fs, chs1, ca, A.Ag{q, k, tw}, xs, hs, hgo_ca, hin_ca))
  +hlt_im = RP.pr.mem_L_gt_im(x, st, L, ca, hroom, hmL)
  +hnpos = up.h_next_pos(x, st, L, rs1, fs, chs1, hs)
  +epred = up.nat_pred_succ(U32.to_nat(Lg.St.next(st)), hnpos)
  +hwx_in = K.bool.and_l(Hp.V.in(x, st, L, wx),
    Hp.V.all.in(Hp.V.app(U32.and(Hp.V.mask(m, wx), 1), Hp.V.cells(Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), m, Hp.Fd(2n, m, wx)),
      Hp.V.app(U32.and(Hp.V.mask(m, wx), 2), Hp.V.cells(Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), m, Hp.Fd(3n, m, wx)), [])), x, st, L),
    {(%Equal.sym(Nat, 1n+Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), U32.to_nat(Lg.St.next(st)), epred) :
      {Hp.V.all.in(Hp.V.cells(_, m, wx), x, st, L) == True{} : Bool}; hin_vc_wx) :
      {Hp.V.all.in(Hp.V.cells(1n+Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), m, wx), x, st, L) == True{} : Bool}})
  +hin_rts1 = RP.pr.all_in_app_l(Hp.Rts.cells(rs1, st), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs1, st)), x, st, L, hcov_in)
  +hin_vc_c2 = RP.pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c2), Hp.Rts.cells(rs, st), x, st, L, hin_rts1)
  +hc2_in = K.bool.and_l(Hp.V.in(x, st, L, c2),
    Hp.V.all.in(Hp.V.app(U32.and(Hp.V.mask(m, c2), 1), Hp.V.cells(Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), m, Hp.Fd(2n, m, c2)),
      Hp.V.app(U32.and(Hp.V.mask(m, c2), 2), Hp.V.cells(Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), m, Hp.Fd(3n, m, c2)), [])), x, st, L),
    {(%Equal.sym(Nat, 1n+Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), U32.to_nat(Lg.St.next(st)), epred) :
      {Hp.V.all.in(Hp.V.cells(_, m, c2), x, st, L) == True{} : Bool}; hin_vc_c2) :
      {Hp.V.all.in(Hp.V.cells(1n+Nat.sub(U32.to_nat(Lg.St.next(st)), 1n), m, c2), x, st, L) == True{} : Bool}})
  +hndL = RP.pr.part_elim(Hp.V.free(st), x, st, L, {Hp.V.nodup(L) == True{} : Bool}, hpart,
    F => ef => hndLF => hown => hlen => up.nodup_app_l(L, F, hndLF))
  +ef0_ca = up.store2_fd_ne(m, ca, c2, 0n, ca, {==})
  +ef1_ca = up.store2_fd_ne(m, ca, c2, 1n, ca, {==})
  +ef2_ca = up.store2_fd2_same(m, ca, c2)
  +hcov_ca = RP.pr.cov_go_mem(L, m, Hp.V.held(st, rs1, fs, chs1), ca, hcov_go, hmL)
  +hnb_ca = K.bool.not_t(Hp.Fl(m, ca, Mc.F.build()),
    K.bool.and_l(Bool.not(Hp.Fl(m, ca, Mc.F.build())), Hp.Fl(m, ca, Mc.F.static()) || K.Mem(Hp.V.held(st, rs1, fs, chs1), ca),
      K.bool.and_l(Bool.not(Hp.Fl(m, ca, Mc.F.build())) && (Hp.Fl(m, ca, Mc.F.static()) || K.Mem(Hp.V.held(st, rs1, fs, chs1), ca)), Hp.V.st.ok(m, ca), hcov_ca)))
  +hnb_ca2 = Equal.trans(Bool, Hp.Fl(m2, ca, Mc.F.build()), Hp.Fl(m, ca, Mc.F.build()), False{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m2, ca), Hp.Fd(0n, m, ca), ef0_ca), hnb_ca)
  +htg_ca2 = Equal.trans(U32, Hp.Tg(m2, ca), Hp.Tg(m, ca), Mc.K.arg(),
    Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, ca), Hp.Fd(0n, m, ca), ef0_ca), htg_ca)
  +ep2 = Equal.trans(List<&2, U32>, Hp.Ptrs(m2, ca), [Hp.Fd(2n, m2, ca)], [c2],
    RP.pr.arg_ptrs(m2, ca, hnb_ca2, htg_ca2), Equal.cong(U32, List<&2, U32>, z => [z], Hp.Fd(2n, m2, ca), c2, ef2_ca))
  +hnm_tail = K.bool.not_t(K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m)), ca),
    K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m)), ca)),
      Hp.V.nodup(List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m))), hnd))
  +hnm_xs = K.bool.case(K.Mem(Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), ca), {K.Mem(Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), ca) == False{} : Bool},
    ht => K.bool.tf2({K.Mem(Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), ca) == False{} : Bool},
      K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m)), ca),
      RP.pr.mem_app_l(Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m), ca, ht), hnm_tail), hf => hf)
  +hnm_chs = K.bool.case(K.Mem(Hp.Chs.nodes(chs, m), ca), {K.Mem(Hp.Chs.nodes(chs, m), ca) == False{} : Bool},
    ht => K.bool.tf2({K.Mem(Hp.Chs.nodes(chs, m), ca) == False{} : Bool},
      K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m)), ca),
      RP.pr.mem_app_r(Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), Hp.Chs.nodes(chs, m), ca, ht), hnm_tail), hf => hf)
  # 1. Room, Cnt, Clo, Rts
  +hroom2 = K.bool.and_i(Hp.Part(x, st2, L), Hp.Fix(x, st2), up.store2_part(x, st, L, ca, c2, hpart, hmL), up.store2_fix(x, st, ca, c2, hfix, hlt_im))
  +hcnt2 = Equal.trans(Bool, Hp.Cnt(Lg.St.cells(st2), L, rs2), Hp.Cnt(m2, L, rs2), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Cnt(z, L, rs2), Lg.St.cells(st2), m2, ec),
    up.store2_cnt_arg(L, L, m, rs, ca, c2, tw, b, hndL, hmL, ep1, ep2, hcnt))
  +hclo2 = up.store2_clo_go(L, x, st, L, ca, c2, hlt_im, hc2_in, ep2, hclo)
  +hwx_in2 = Equal.trans(Bool, Hp.V.in(x, st2, L, wx), Hp.V.in(x, st, L, wx), True{}, up.store2_in(x, st, L, ca, c2, wx, hlt_im), hwx_in)
  +hrts_wx = K.bool.and_i((Hp.V.own(x, st2, wx) || Hp.V.img(x, Lg.St.cells(st2), wx)) && Lg.St.is_cell(st2, wx),
    Hp.V.held.at(x, st2, wx, 0n, tw),
    K.bool.and_i(Hp.V.own(x, st2, wx) || Hp.V.img(x, Lg.St.cells(st2), wx), Lg.St.is_cell(st2, wx),
      RP.pr.in_to_own_or_img(x, st2, L, wx, hroom2, hwx_in2), RP.pr.in_is_cell(x, st2, L, wx, hroom2, hwx_in2)),
    RP.pr.put_held_at(x, st, st2, ca, vcell, wx, 0n, tw, enx, ec, hge25, up.chs_con_held(x, st, A.Ag{q, k, tw}, xs, ca, hgo_ca)))
  +hrts2 = K.bool.and_i((Hp.V.own(x, st2, wx) || Hp.V.img(x, Lg.St.cells(st2), wx)) && Lg.St.is_cell(st2, wx) && Hp.V.held.at(x, st2, wx, 0n, tw),
    Hp.Rts(rs, x, st2), hrts_wx, RP.pr.put_rts(rs, x, st, st2, ca, vcell, eim, efi, enx, ec, hlt_im, hge25, hr_rs))
  # 2. Frs
  +hfg = K.bool.and_l(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
  +hfnd = K.bool.and_r(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
  +hnm_frs = up.frs_nodes_not_mem_arg(fs, x, st, Lg.St.reg(st, Mc.R.sp()), ca, hfg, htg_ca)
  +hfg2 = Equal.trans(Bool, Hp.Frs.go(fs, x, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.go(fs, x, st2, Lg.St.reg(st, Mc.R.sp())), True{},
    Equal.cong(U32, Bool, z => Hp.Frs.go(fs, x, st2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
    RP.pr.put_frs_go(fs, x, st, st2, ca, vcell, Lg.St.reg(st, Mc.R.sp()), eim, efi, enx, ec, hnm_frs, hge25, hfg))
  +efn = Equal.trans(List<&2, U32>, Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp())),
    Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st, Mc.R.sp())), Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp())),
    Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(fs, Lg.St.cells(st2), z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
    RP.pr.put_frs_nodes(fs, m, Lg.St.cells(st2), ca, vcell, Lg.St.reg(st, Mc.R.sp()), ec, hnm_frs))
  +hfrs2 = K.bool.and_i(Hp.Frs.go(fs, x, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp()))),
    hfg2, Equal.trans(Bool, Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp()))), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), True{},
      Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp())), efn), hfnd))
  # 3. Chs
  +hgo_xs2 = up.put_chs_go_nm(xs, x, st, st2, ca, vcell, Hp.Fd(1n, m, ca), eim, efi, enx, ec, hnm_xs, hge25, hgo_xs)
  +hall_chs2 = up.put_chs_all_nm(chs, x, st, st2, ca, vcell, eim, efi, enx, ec, hnm_chs, hge25, hall_chs)
  +ef0_s = Equal.trans(U32, Hp.Fd(0n, Lg.St.cells(st2), ca), Hp.Fd(0n, m2, ca), Hp.Fd(0n, m, ca),
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(0n, z, ca), Lg.St.cells(st2), m2, ec), ef0_ca)
  +ef1_s = Equal.trans(U32, Hp.Fd(1n, Lg.St.cells(st2), ca), Hp.Fd(1n, m2, ca), Hp.Fd(1n, m, ca),
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, ca), Lg.St.cells(st2), m2, ec), ef1_ca)
  +ef2_s = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(st2), ca), Hp.Fd(2n, m2, ca), c2,
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, ca), Lg.St.cells(st2), m2, ec), ef2_ca)
  +hca6_2 = Equal.trans(Bool,
    Hp.V.own(x, st2, ca) && Lg.St.is_cell(st2, ca) && Bool.not(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.static())) &&
      U32.is_eq(Hp.Tg(Lg.St.cells(st2), ca), Mc.K.arg()) && U32.is_eq(Hp.Qn(Lg.St.cells(st2), ca), Mc.Img.quan(q)) &&
      Hp.V.beq(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.known()), k),
    Hp.V.own(x, st, ca) && Lg.St.is_cell(st, ca) && Bool.not(Hp.Fl(m, ca, Mc.F.static())) &&
      U32.is_eq(Hp.Tg(m, ca), Mc.K.arg()) && U32.is_eq(Hp.Qn(m, ca), Mc.Img.quan(q)) &&
      Hp.V.beq(Hp.Fl(m, ca, Mc.F.known()), k), True{},
    {(%Equal.sym(Bool, Hp.V.own(x, st2, ca), Hp.V.own(x, st, ca), RP.pr.put_own_eq(x, st, st2, ca, enx)) :
      {(_ && Lg.St.is_cell(st2, ca) && Bool.not(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(st2), ca), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(Lg.St.cells(st2), ca), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.known()), k)) ==
        (Hp.V.own(x, st, ca) && Lg.St.is_cell(st, ca) && Bool.not(Hp.Fl(m, ca, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ca), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m, ca), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, ca, Mc.F.known()), k)) : Bool}
      %Equal.sym(Bool, Lg.St.is_cell(st2, ca), Lg.St.is_cell(st, ca), RP.pr.put_is_cell_eq(st, st2, ca, eim, efi, enx)) :
      {(Hp.V.own(x, st, ca) && _ && Bool.not(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(st2), ca), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(Lg.St.cells(st2), ca), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.known()), k)) ==
        (Hp.V.own(x, st, ca) && Lg.St.is_cell(st, ca) && Bool.not(Hp.Fl(m, ca, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ca), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m, ca), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, ca, Mc.F.known()), k)) : Bool}
      Equal.cong(U32, Bool, z => Hp.V.own(x, st, ca) && Lg.St.is_cell(st, ca) && Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) &&
        U32.is_eq(U32.and(z, 63), Mc.K.arg()) && U32.is_eq(U32.and(U32.shrn(z, 6n), 3), Mc.Img.quan(q)) &&
        Hp.V.beq(U32.is_ne(U32.and(z, Mc.F.known()), 0), k), Hp.Fd(0n, Lg.St.cells(st2), ca), Hp.Fd(0n, m, ca), ef0_s)) :
      {(Hp.V.own(x, st2, ca) && Lg.St.is_cell(st2, ca) && Bool.not(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.static())) &&
        U32.is_eq(Hp.Tg(Lg.St.cells(st2), ca), Mc.K.arg()) && U32.is_eq(Hp.Qn(Lg.St.cells(st2), ca), Mc.Img.quan(q)) &&
        Hp.V.beq(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.known()), k)) ==
        (Hp.V.own(x, st, ca) && Lg.St.is_cell(st, ca) && Bool.not(Hp.Fl(m, ca, Mc.F.static())) && U32.is_eq(Hp.Tg(m, ca), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m, ca), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, ca, Mc.F.known()), k)) : Bool}},
    up.chs_con_p6(x, st, A.Ag{q, k, tw}, xs, ca, hgo_ca))
  +hca_held2 = Equal.trans(Bool, Hp.V.held.at(x, st2, Hp.Fd(2n, Lg.St.cells(st2), ca), 0n, b), Hp.V.held.at(x, st2, c2, 0n, b), True{},
    Equal.cong(U32, Bool, z => Hp.V.held.at(x, st2, z, 0n, b), Hp.Fd(2n, Lg.St.cells(st2), ca), c2, ef2_s),
    RP.pr.put_held_at(x, st, st2, ca, vcell, c2, 0n, b, enx, ec, hge25, hha_c2))
  +hgo_ca2 = K.bool.and_i(Hp.V.own(x, st2, ca) && Lg.St.is_cell(st2, ca) && Bool.not(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.static())) &&
    U32.is_eq(Hp.Tg(Lg.St.cells(st2), ca), Mc.K.arg()) && U32.is_eq(Hp.Qn(Lg.St.cells(st2), ca), Mc.Img.quan(q)) &&
    Hp.V.beq(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.known()), k) && Hp.V.held.at(x, st2, Hp.Fd(2n, Lg.St.cells(st2), ca), 0n, b),
    Hp.Chs.go(xs, x, st2, Hp.Fd(1n, Lg.St.cells(st2), ca)),
    K.bool.and_i(Hp.V.own(x, st2, ca) && Lg.St.is_cell(st2, ca) && Bool.not(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.static())) &&
      U32.is_eq(Hp.Tg(Lg.St.cells(st2), ca), Mc.K.arg()) && U32.is_eq(Hp.Qn(Lg.St.cells(st2), ca), Mc.Img.quan(q)) &&
      Hp.V.beq(Hp.Fl(Lg.St.cells(st2), ca, Mc.F.known()), k), Hp.V.held.at(x, st2, Hp.Fd(2n, Lg.St.cells(st2), ca), 0n, b), hca6_2, hca_held2),
    Equal.trans(Bool, Hp.Chs.go(xs, x, st2, Hp.Fd(1n, Lg.St.cells(st2), ca)), Hp.Chs.go(xs, x, st2, Hp.Fd(1n, m, ca)), True{},
      Equal.cong(U32, Bool, z => Hp.Chs.go(xs, x, st2, z), Hp.Fd(1n, Lg.St.cells(st2), ca), Hp.Fd(1n, m, ca), ef1_s), hgo_xs2))
  +en_xs = up.put_chs_nodes_go_nm(xs, m, Lg.St.cells(st2), ca, vcell, Hp.Fd(1n, m, ca), ec, hnm_xs)
  +en_chs = up.put_chs_nodes_nm(chs, m, Lg.St.cells(st2), ca, vcell, ec, hnm_chs)
  +en_all = {(%Equal.sym(U32, Hp.Fd(1n, Lg.St.cells(st2), ca), Hp.Fd(1n, m, ca), ef1_s) :
    {Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(xs, Lg.St.cells(st2), _), Hp.Chs.nodes(chs, Lg.St.cells(st2)))} ==
     Hp.Chs.nodes(chs1, m) : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Chs.nodes.go(xs, Lg.St.cells(st2), Hp.Fd(1n, m, ca)), Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), en_xs) :
    {Con{ca, List.append(&2, U32, _, Hp.Chs.nodes(chs, Lg.St.cells(st2)))} == Hp.Chs.nodes(chs1, m) : List<&2, U32>}
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(xs, m, Hp.Fd(1n, m, ca)), z)},
      Hp.Chs.nodes(chs, Lg.St.cells(st2)), Hp.Chs.nodes(chs, m), en_chs)) :
    {Hp.Chs.nodes(chs2, Lg.St.cells(st2)) == Hp.Chs.nodes(chs1, m) : List<&2, U32>}}
  +hchs2 = K.bool.and_i(Hp.Chs.all(chs2, x, st2), Hp.V.nodup(Hp.Chs.nodes(chs2, Lg.St.cells(st2))),
    K.bool.and_i(Hp.Chs.go(Con{A.Ag{q, k, b}, xs}, x, st2, ca), Hp.Chs.all(chs, x, st2), hgo_ca2, hall_chs2),
    Equal.trans(Bool, Hp.V.nodup(Hp.Chs.nodes(chs2, Lg.St.cells(st2))), Hp.V.nodup(Hp.Chs.nodes(chs1, m)), True{},
      Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), Hp.Chs.nodes(chs2, Lg.St.cells(st2)), Hp.Chs.nodes(chs1, m), en_all), hnd))
  # 4. Cov: held2 swaps V.cells(c2) and V.cells(wx)
  +evc_wx = RP.pr.put_vcells_eq(x, st, st2, ca, vcell, wx, 0n, tw, enx, ec, hge25, up.chs_con_held(x, st, A.Ag{q, k, tw}, xs, ca, hgo_ca))
  +evc_c2 = RP.pr.put_vcells_eq(x, st, st2, ca, vcell, c2, 0n, b, enx, ec, hge25, hha_c2)
  +ercs = RP.pr.put_rts_cells(rs, x, st, st2, ca, vcell, enx, ec, hge25, hr_rs)
  +efcs = Equal.trans(List<&2, U32>, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())),
    Hp.Frs.cells(fs, st2, Lg.St.reg(st, Mc.R.sp())), Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())),
    Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs, st2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
    RP.pr.put_frs_cells(fs, x, st, st2, ca, vcell, Lg.St.reg(st, Mc.R.sp()), L, Hp.V.held(st, rs1, fs, chs1), enx, ec, hfix, hcov_go, hfg,
      RP.pr.all_in_app_l(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs1, st), x, st, L,
        RP.pr.all_in_app_r(Hp.Rts.cells(rs1, st), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs1, st)), x, st, L, hcov_in)),
      hnm_frs, hge25))
  +ec_xs = up.put_chs_cells_go_nm(xs, x, st, st2, ca, vcell, Hp.Fd(1n, m, ca), L, Hp.V.held(st, rs1, fs, chs1), enx, ec, hfix, hcov_go, hgo_xs, hin_xs, hnm_xs, hge25)
  +ec_chs = up.put_chs_cells_nm(chs, x, st, st2, ca, vcell, L, Hp.V.held(st, rs1, fs, chs1), enx, ec, hfix, hcov_go, hall_chs, hin_chs, hnm_chs, hge25)
  +vW = Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, wx)
  +vC = Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c2)
  +cR = Hp.Rts.cells(rs, st)
  +cF = Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp()))
  +cX = Hp.Chs.cells.go(xs, st, Hp.Fd(1n, m, ca))
  +cC = Hp.Chs.cells(chs, st)
  +ep1_cells = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m, ca), st), Hp.V.cells.ptrs([wx], st), vW,
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st), Hp.Ptrs(m, ca), [wx], ep1), up.append_nil(U32, vW))
  +ep2_cells = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st2), ca), st2), Hp.V.cells.ptrs([c2], st2), vC,
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st2), Hp.Ptrs(Lg.St.cells(st2), ca), [c2],
      Equal.trans(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st2), ca), Hp.Ptrs(m2, ca), [c2],
        Equal.cong(Cr.Cir.Cells, List<&2, U32>, z => Hp.Ptrs(z, ca), Lg.St.cells(st2), m2, ec), ep2)),
    Equal.trans(List<&2, U32>, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), c2), []),
      Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), c2), vC,
      up.append_nil(U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), c2)), evc_c2))
  +e_held1 = Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, List.append(&2, U32, vC, cR),
    List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, z, cX)}, cC))),
    Hp.V.cells.ptrs(Hp.Ptrs(m, ca), st), vW, ep1_cells)
  +h1_list = List.append(&2, U32, List.append(&2, U32, vC, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC)))
  +h2_list = List.append(&2, U32, List.append(&2, U32, vW, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC)))
  +e_held2 = {(%Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), wx), vW, evc_wx) :
    {List.append(&2, U32, List.append(&2, U32, _, Hp.Rts.cells(rs, st2)), List.append(&2, U32, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())),
      List.append(&2, U32, Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st2), ca), st2), Hp.Chs.cells.go(xs, st2, Hp.Fd(1n, Lg.St.cells(st2), ca)))}, Hp.Chs.cells(chs, st2)))) ==
     h2_list : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Rts.cells(rs, st2), cR, ercs) :
    {List.append(&2, U32, List.append(&2, U32, vW, _), List.append(&2, U32, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())),
      List.append(&2, U32, Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st2), ca), st2), Hp.Chs.cells.go(xs, st2, Hp.Fd(1n, Lg.St.cells(st2), ca)))}, Hp.Chs.cells(chs, st2)))) ==
     h2_list : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Frs.cells(fs, st2, Lg.St.reg(st2, Mc.R.sp())), cF, efcs) :
    {List.append(&2, U32, List.append(&2, U32, vW, cR), List.append(&2, U32, _,
      List.append(&2, U32, Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st2), ca), st2), Hp.Chs.cells.go(xs, st2, Hp.Fd(1n, Lg.St.cells(st2), ca)))}, Hp.Chs.cells(chs, st2)))) ==
     h2_list : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st2), ca), st2), vC, ep2_cells) :
    {List.append(&2, U32, List.append(&2, U32, vW, cR), List.append(&2, U32, cF,
      List.append(&2, U32, Con{ca, List.append(&2, U32, _, Hp.Chs.cells.go(xs, st2, Hp.Fd(1n, Lg.St.cells(st2), ca)))}, Hp.Chs.cells(chs, st2)))) ==
     h2_list : List<&2, U32>}
    %Equal.sym(U32, Hp.Fd(1n, Lg.St.cells(st2), ca), Hp.Fd(1n, m, ca), ef1_s) :
    {List.append(&2, U32, List.append(&2, U32, vW, cR), List.append(&2, U32, cF,
      List.append(&2, U32, Con{ca, List.append(&2, U32, vC, Hp.Chs.cells.go(xs, st2, _))}, Hp.Chs.cells(chs, st2)))) ==
     h2_list : List<&2, U32>}
    %Equal.sym(List<&2, U32>, Hp.Chs.cells.go(xs, st2, Hp.Fd(1n, m, ca)), cX, ec_xs) :
    {List.append(&2, U32, List.append(&2, U32, vW, cR), List.append(&2, U32, cF,
      List.append(&2, U32, Con{ca, List.append(&2, U32, vC, _)}, Hp.Chs.cells(chs, st2)))) ==
     h2_list : List<&2, U32>}
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, List.append(&2, U32, vW, cR), List.append(&2, U32, cF,
      List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, z))), Hp.Chs.cells(chs, st2), cC, ec_chs)) :
    {Hp.V.held(st2, rs2, fs, chs2) == h2_list : List<&2, U32>}}
  +hcov_go1 = Equal.trans(Bool, Hp.Cov.go(L, m, h1_list), Hp.Cov.go(L, m, Hp.V.held(st, rs1, fs, chs1)), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(L, m, z), h1_list, Hp.V.held(st, rs1, fs, chs1),
      Equal.sym(List<&2, U32>, Hp.V.held(st, rs1, fs, chs1), h1_list, e_held1)), hcov_go)
  +hcov_in1 = Equal.trans(Bool, Hp.V.all.in(h1_list, x, st, L), Hp.V.all.in(Hp.V.held(st, rs1, fs, chs1), x, st, L), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L), h1_list, Hp.V.held(st, rs1, fs, chs1),
      Equal.sym(List<&2, U32>, Hp.V.held(st, rs1, fs, chs1), h1_list, e_held1)), hcov_in)
  +hgo2 = Equal.trans(Bool, Hp.Cov.go(L, Lg.St.cells(st2), Hp.V.held(st2, rs2, fs, chs2)), Hp.Cov.go(L, m2, h2_list), True{},
    {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec) : {Hp.Cov.go(L, _, Hp.V.held(st2, rs2, fs, chs2)) == Hp.Cov.go(L, m2, h2_list) : Bool}
      Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(L, m2, z), Hp.V.held(st2, rs2, fs, chs2), h2_list, e_held2)) :
      {Hp.Cov.go(L, Lg.St.cells(st2), Hp.V.held(st2, rs2, fs, chs2)) == Hp.Cov.go(L, m2, h2_list) : Bool}},
    up.store2_cov_go(L, m, ca, c2, h2_list, hns_ca, up.cov_go_sub(L, m, h1_list, h2_list, {RP.pr.live_sub_app_i(List.append(&2, U32, vC, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC)), List.append(&2, U32, List.append(&2, U32, vW, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC))), RP.pr.live_sub_app_i(vC, cR, List.append(&2, U32, List.append(&2, U32, vW, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC))), RP.pr.live_sub_to_app_r(vC, List.append(&2, U32, vW, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC)), RP.pr.live_sub_to_app_r(vC, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC), RP.pr.live_sub_to_app_l(vC, Con{ca, List.append(&2, U32, vC, cX)}, cC, RP.pr.live_sub_con(vC, ca, List.append(&2, U32, vC, cX), RP.pr.live_sub_to_app_l(vC, vC, cX, RP.pr.live_sub_refl(vC)))))), RP.pr.live_sub_to_app_l(cR, List.append(&2, U32, vW, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC)), RP.pr.live_sub_to_app_r(cR, vW, cR, RP.pr.live_sub_refl(cR)))), RP.pr.live_sub_app_i(cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC), List.append(&2, U32, List.append(&2, U32, vW, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC))), RP.pr.live_sub_to_app_r(cF, List.append(&2, U32, vW, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC)), RP.pr.live_sub_to_app_l(cF, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC), RP.pr.live_sub_refl(cF))), RP.pr.live_sub_app_i(Con{ca, List.append(&2, U32, vW, cX)}, cC, List.append(&2, U32, List.append(&2, U32, vW, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC))), K.bool.and_i(K.Mem(List.append(&2, U32, List.append(&2, U32, vW, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC))), ca), R.Live.sub(List.append(&2, U32, vW, cX), List.append(&2, U32, List.append(&2, U32, vW, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC)))), RP.pr.mem_app_r(List.append(&2, U32, vW, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC)), ca, RP.pr.mem_app_r(cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC), ca, RP.pr.mem_app_l(Con{ca, List.append(&2, U32, vC, cX)}, cC, ca, K.bool.or_l(U32.is_eq(ca, ca), K.Mem(List.append(&2, U32, vC, cX), ca), up.u32_eq_refl(ca))))), RP.pr.live_sub_app_i(vW, cX, List.append(&2, U32, List.append(&2, U32, vW, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC))), RP.pr.live_sub_to_app_l(vW, List.append(&2, U32, vW, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC)), RP.pr.live_sub_to_app_l(vW, vW, cR, RP.pr.live_sub_refl(vW))), RP.pr.live_sub_to_app_r(cX, List.append(&2, U32, vW, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC)), RP.pr.live_sub_to_app_r(cX, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC), RP.pr.live_sub_to_app_l(cX, Con{ca, List.append(&2, U32, vC, cX)}, cC, RP.pr.live_sub_con(cX, ca, List.append(&2, U32, vC, cX), RP.pr.live_sub_to_app_r(cX, vC, cX, RP.pr.live_sub_refl(cX)))))))), RP.pr.live_sub_to_app_r(cC, List.append(&2, U32, vW, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC)), RP.pr.live_sub_to_app_r(cC, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC), RP.pr.live_sub_to_app_r(cC, Con{ca, List.append(&2, U32, vC, cX)}, cC, RP.pr.live_sub_refl(cC))))))) : {R.Live.sub(h1_list, h2_list) == True{} : Bool}}, hcov_go1)))
  +hin2 = Equal.trans(Bool, Hp.V.all.in(Hp.V.held(st2, rs2, fs, chs2), x, st2, L), Hp.V.all.in(h2_list, x, st, L), True{},
    Equal.trans(Bool, Hp.V.all.in(Hp.V.held(st2, rs2, fs, chs2), x, st2, L), Hp.V.all.in(h2_list, x, st2, L), Hp.V.all.in(h2_list, x, st, L),
      Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st2, L), Hp.V.held(st2, rs2, fs, chs2), h2_list, e_held2),
      up.store2_all_in(h2_list, x, st, L, ca, c2, hlt_im)),
    RP.pr.all_in_of_sub(h2_list, h1_list, x, st, L, {RP.pr.live_sub_app_i(List.append(&2, U32, vW, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC)), List.append(&2, U32, List.append(&2, U32, vC, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC))), RP.pr.live_sub_app_i(vW, cR, List.append(&2, U32, List.append(&2, U32, vC, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC))), RP.pr.live_sub_to_app_r(vW, List.append(&2, U32, vC, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC)), RP.pr.live_sub_to_app_r(vW, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC), RP.pr.live_sub_to_app_l(vW, Con{ca, List.append(&2, U32, vW, cX)}, cC, RP.pr.live_sub_con(vW, ca, List.append(&2, U32, vW, cX), RP.pr.live_sub_to_app_l(vW, vW, cX, RP.pr.live_sub_refl(vW)))))), RP.pr.live_sub_to_app_l(cR, List.append(&2, U32, vC, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC)), RP.pr.live_sub_to_app_r(cR, vC, cR, RP.pr.live_sub_refl(cR)))), RP.pr.live_sub_app_i(cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vC, cX)}, cC), List.append(&2, U32, List.append(&2, U32, vC, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC))), RP.pr.live_sub_to_app_r(cF, List.append(&2, U32, vC, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC)), RP.pr.live_sub_to_app_l(cF, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC), RP.pr.live_sub_refl(cF))), RP.pr.live_sub_app_i(Con{ca, List.append(&2, U32, vC, cX)}, cC, List.append(&2, U32, List.append(&2, U32, vC, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC))), K.bool.and_i(K.Mem(List.append(&2, U32, List.append(&2, U32, vC, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC))), ca), R.Live.sub(List.append(&2, U32, vC, cX), List.append(&2, U32, List.append(&2, U32, vC, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC)))), RP.pr.mem_app_r(List.append(&2, U32, vC, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC)), ca, RP.pr.mem_app_r(cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC), ca, RP.pr.mem_app_l(Con{ca, List.append(&2, U32, vW, cX)}, cC, ca, K.bool.or_l(U32.is_eq(ca, ca), K.Mem(List.append(&2, U32, vW, cX), ca), up.u32_eq_refl(ca))))), RP.pr.live_sub_app_i(vC, cX, List.append(&2, U32, List.append(&2, U32, vC, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC))), RP.pr.live_sub_to_app_l(vC, List.append(&2, U32, vC, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC)), RP.pr.live_sub_to_app_l(vC, vC, cR, RP.pr.live_sub_refl(vC))), RP.pr.live_sub_to_app_r(cX, List.append(&2, U32, vC, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC)), RP.pr.live_sub_to_app_r(cX, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC), RP.pr.live_sub_to_app_l(cX, Con{ca, List.append(&2, U32, vW, cX)}, cC, RP.pr.live_sub_con(cX, ca, List.append(&2, U32, vW, cX), RP.pr.live_sub_to_app_r(cX, vW, cX, RP.pr.live_sub_refl(cX)))))))), RP.pr.live_sub_to_app_r(cC, List.append(&2, U32, vC, cR), List.append(&2, U32, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC)), RP.pr.live_sub_to_app_r(cC, cF, List.append(&2, U32, Con{ca, List.append(&2, U32, vW, cX)}, cC), RP.pr.live_sub_to_app_r(cC, Con{ca, List.append(&2, U32, vW, cX)}, cC, RP.pr.live_sub_refl(cC))))))) : {R.Live.sub(h2_list, h1_list) == True{} : Bool}}, hcov_in1))
  +hstat2 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(L, Lg.St.cells(st2)), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(L, Lg.St.cells(st2)), Hp.V.stat(L, m),
      Equal.trans(Nat, Hp.V.stat(L, Lg.St.cells(st2)), Hp.V.stat(L, m2), Hp.V.stat(L, m),
        Equal.cong(Cr.Cir.Cells, Nat, z => Hp.V.stat(L, z), Lg.St.cells(st2), m2, ec), up.store2_vstat(L, m, ca, c2))), hstat)
  RP.pr.mk_h(x, st2, L, rs2, fs, chs2, hroom2, hcnt2, hclo2, hrts2, hfrs2, hchs2,
    RP.pr.mk_cov(x, st2, L, rs2, fs, chs2, hgo2, hin2, hstat2))

# 3D. M.inc inside helper functions (single & consecutive pair)
# -------------------------------------------------------------

def up.u32_inc_nat_lt_u32(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  up.u32_inc_nat_lt(a, b, Z.lt.of(a, b, h))

def up.u32_lt_le(+a: U32, +b: U32, +c: U32,
  +hab: {U32.is_lt(a, b) == True{} : Bool},
  +hbc: {U32.is_le(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  Z.lt.to(a, c, N.le_trans(1n+U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
    Z.lt.of(a, b, hab), Z.le.of(b, c, hbc)))

def up.u32_lt_inc_lt(+a: U32, +b: U32, +c: U32,
  +hab: {U32.is_lt(a, b) == True{} : Bool},
  +hbc: {U32.is_lt(b, c) == True{} : Bool}) ->
  {U32.is_lt(U32.add(a, 1), c) == True{} : Bool}:
  +ea = Equal.trans(Nat, U32.to_nat(U32.add(a, 1)), U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a),
    Equal.cong(U32, Nat, z => U32.to_nat(z), U32.add(a, 1), U32.inc(a), RP.pr.u32_add_1(a)),
    up.u32_inc_nat_lt(a, b, Z.lt.of(a, b, hab)))
  Z.lt.to(U32.add(a, 1), c, N.le_rw_l(1n+(1n+U32.to_nat(a)), 1n+U32.to_nat(U32.add(a, 1)), U32.to_nat(c),
    Equal.cong(Nat, Nat, z => 1n+z, 1n+U32.to_nat(a), U32.to_nat(U32.add(a, 1)), Equal.sym(Nat, U32.to_nat(U32.add(a, 1)), 1n+U32.to_nat(a), ea)),
    N.le_trans(1n+(1n+U32.to_nat(a)), 1n+U32.to_nat(b), U32.to_nat(c),
      Z.lt.of(a, b, hab),
      Z.lt.of(b, c, hbc))))

def up.inc_h_nonstatic_at(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +d: Nat, +t: Bk.Term,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  +hn: {Hp.V.Held(x, st, L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hns: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == False{} : Bool},
  +hlt_max: {U32.is_lt(Hp.Fd(1n, Lg.St.cells(st), c), 4294967295) == True{} : Bool}) ->
  {Hp.H(x, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)), L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +v = U32.add(Hp.Fd(1n, m, c), 1)
  +st2 = Lg.St.store(st, 1n, c, v)
  +m2 = Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v))
  +ec = RP.pr.st_store_cells(st, 1n, c, v)
  +h12 = K.bool.and_l(Hp.V.Held(x, st, L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L), hn)
  +hcin = K.bool.and_r(Hp.V.Held(x, st, L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L), hn)
  +hheld = K.bool.and_l(Hp.V.Held(x, st, L, c, d, t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d), h12)
  +hrc = K.bool.and_r(Hp.V.Held(x, st, L, c, d, t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d), h12)
  +hin_c = K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.is(Hp.V.at(x, st, c, d), t), hheld)
  +hvis = K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.is(Hp.V.at(x, st, c, d), t), hheld)
  +hha = K.bool.and_i(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, d), hvis, hrc)
  +hmL = up.or_elim(K.Mem(L, c), Hp.V.img(x, m, c), {K.Mem(L, c) == True{} : Bool}, hin_c,
    hm => hm,
    himg => K.bool.tf2({K.Mem(L, c) == True{} : Bool}, Hp.Fl(m, c, Mc.F.static()),
      K.bool.and_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), himg), hns))
  +hlt25 = RP.pr.vis_elim(Hp.V.at(x, st, c, d), t, {U32.is_lt(Hp.Tg(m, c), 25) == True{} : Bool}, hvis,
    etm => RP.pr.vtm_tag_lt25(U32.to_nat(Lg.St.next(st)), x, m, c, d, t, etm))
  +einc = Equal.trans(Nat, U32.to_nat(v), U32.to_nat(U32.inc(Hp.Fd(1n, m, c))), 1n+U32.to_nat(Hp.Fd(1n, m, c)),
    Equal.cong(U32, Nat, z => U32.to_nat(z), v, U32.inc(Hp.Fd(1n, m, c)), RP.pr.u32_add_1(Hp.Fd(1n, m, c))),
    up.u32_inc_nat_lt_u32(Hp.Fd(1n, m, c), 4294967295, hlt_max))
  RP.pr.h_elim(x, st, L, rs, fs, chs, {Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool}, hs,
    hroom => hcnt => hclo => hrts => hfrs => hchs => hcov =>
      RP.pr.cov_elim(x, st, L, rs, fs, chs, {Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool}, hcov,
        hgo => hin_held => hstat => (
          +hlt_im_c = RP.pr.mem_L_gt_im(x, st, L, c, hroom, hmL)
          +hroom2 = K.bool.and_i(Hp.Part(x, st2, L), Hp.Fix(x, st2),
            RP.pr.inc_part_nonstatic(x, st, L, c, v, K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom), hmL),
            RP.pr.inc_fix_nonstatic(x, st, c, v, K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom), hlt_im_c))
          +hcnt2 = Equal.trans(Bool, Hp.Cnt(Lg.St.cells(st2), L, Con{Hp.Rt{c, d, t}, rs}),
            Hp.Cnt(m2, L, Con{Hp.Rt{c, d, t}, rs}), True{},
            Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Cnt(z, L, Con{Hp.Rt{c, d, t}, rs}), Lg.St.cells(st2), m2, ec),
            RP.pr.inc_cnt_nonstatic(L, L, m, rs, c, d, t, einc, hcnt))
          +hclo2 = Equal.trans(Bool, Hp.Clo(x, st2, L), Hp.Clo(x, st, L), True{}, RP.pr.store1_clo_go(L, x, st, L, c, v), hclo)
          +hrts_c = K.bool.and_i((Hp.V.own(x, st2, c) || Hp.V.img(x, Lg.St.cells(st2), c)) && Lg.St.is_cell(st2, c),
            Hp.V.held.at(x, st2, c, d, t),
            K.bool.and_i(Hp.V.own(x, st2, c) || Hp.V.img(x, Lg.St.cells(st2), c), Lg.St.is_cell(st2, c),
              RP.pr.in_to_own_or_img(x, st2, L, c, hroom2, Equal.trans(Bool, Hp.V.in(x, st2, L, c), Hp.V.in(x, st, L, c), True{}, RP.pr.store1_in(x, st, L, c, v, c), hin_c)),
              Equal.trans(Bool, Lg.St.is_cell(st2, c), Lg.St.is_cell(st, c), True{}, RP.pr.st_is_cell_store(st, 1n, c, v, c), RP.pr.in_is_cell(x, st, L, c, hroom, hin_c))),
            Equal.trans(Bool, Hp.V.held.at(x, st2, c, d, t), Hp.V.held.at(x, st, c, d, t), True{}, RP.pr.store1_held_at(x, st, c, v, c, d, t), hha))
          +hrts2 = K.bool.and_i((Hp.V.own(x, st2, c) || Hp.V.img(x, Lg.St.cells(st2), c)) && Lg.St.is_cell(st2, c) && Hp.V.held.at(x, st2, c, d, t),
            Hp.Rts(rs, x, st2), hrts_c,
            Equal.trans(Bool, Hp.Rts(rs, x, st2), Hp.Rts(rs, x, st), True{}, RP.pr.store1_rts(rs, x, st, c, v), hrts))
          +esp = RP.pr.st_store_reg(st, 1n, c, v, Mc.R.sp())
          +hfg = K.bool.and_l(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
          +hfnd = K.bool.and_r(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
          +hfg2 = Equal.trans(Bool, Hp.Frs.go(fs, x, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.go(fs, x, st2, Lg.St.reg(st, Mc.R.sp())), True{},
            Equal.cong(U32, Bool, z => Hp.Frs.go(fs, x, st2, z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
            RP.pr.store1_frs_go(fs, x, st, c, v, Lg.St.reg(st, Mc.R.sp()), hlt25, hfg))
          +hfnd2 = Equal.trans(Bool, Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp()))),
            Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z),
              Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp())),
              Equal.trans(List<&2, U32>, Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp())),
                Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st, Mc.R.sp())), Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp())),
                Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(fs, Lg.St.cells(st2), z), Lg.St.reg(st2, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp),
                RP.pr.store1_frs_nodes(fs, x, st, c, v, Lg.St.reg(st, Mc.R.sp()), hlt25, hfg))), hfnd)
          +hfrs2 = K.bool.and_i(Hp.Frs.go(fs, x, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.sp()))), hfg2, hfnd2)
          +hca = K.bool.and_l(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, m)), hchs)
          +hcnd = K.bool.and_r(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, m)), hchs)
          +hchs2 = K.bool.and_i(Hp.Chs.all(chs, x, st2), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st2))),
            RP.pr.store1_chs_all(chs, x, st, c, v, hlt25, hca),
            Equal.trans(Bool, Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st2))), Hp.V.nodup(Hp.Chs.nodes(chs, m)), True{},
              Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), Hp.Chs.nodes(chs, Lg.St.cells(st2)), Hp.Chs.nodes(chs, m),
                RP.pr.store1_chs_nodes(chs, x, st, c, v, hlt25, hca)), hcnd))
          +eheld2 = RP.pr.inc_held_nonstatic(x, st, rs, fs, chs, c, d, t, v, hlt25, hfg, hca)
          +vcs = Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c)
          +hgo2 = Equal.trans(Bool, Hp.Cov.go(L, Lg.St.cells(st2), Hp.V.held(st2, Con{Hp.Rt{c, d, t}, rs}, fs, chs)),
            Hp.Cov.go(L, m, List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs))), True{},
            Equal.trans(Bool, Hp.Cov.go(L, Lg.St.cells(st2), Hp.V.held(st2, Con{Hp.Rt{c, d, t}, rs}, fs, chs)),
              Hp.Cov.go(L, m2, List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs))),
              Hp.Cov.go(L, m, List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs))),
              {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m2, ec) :
                {Hp.Cov.go(L, _, Hp.V.held(st2, Con{Hp.Rt{c, d, t}, rs}, fs, chs)) == Hp.Cov.go(L, m2, List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs))) : Bool}
                Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(L, m2, z),
                  Hp.V.held(st2, Con{Hp.Rt{c, d, t}, rs}, fs, chs), List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs)), eheld2)) :
                {Hp.Cov.go(L, Lg.St.cells(st2), Hp.V.held(st2, Con{Hp.Rt{c, d, t}, rs}, fs, chs)) == Hp.Cov.go(L, m2, List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs))) : Bool}},
              RP.pr.store1_cov_go(L, m, c, v, List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs)))),
            RP.pr.inc_cov_go_app(L, m, vcs, Hp.V.held(st, rs, fs, chs), hgo))
          +hin2 = Equal.trans(Bool, Hp.V.all.in(Hp.V.held(st2, Con{Hp.Rt{c, d, t}, rs}, fs, chs), x, st2, L),
            Hp.V.all.in(List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs)), x, st, L), True{},
            Equal.trans(Bool, Hp.V.all.in(Hp.V.held(st2, Con{Hp.Rt{c, d, t}, rs}, fs, chs), x, st2, L),
              Hp.V.all.in(List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs)), x, st2, L),
              Hp.V.all.in(List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs)), x, st, L),
              Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st2, L),
                Hp.V.held(st2, Con{Hp.Rt{c, d, t}, rs}, fs, chs), List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs)), eheld2),
              RP.pr.store1_all_in(List.append(&2, U32, vcs, Hp.V.held(st, rs, fs, chs)), x, st, L, c, v)),
            RP.pr.all_in_app_i(vcs, Hp.V.held(st, rs, fs, chs), x, st, L, hcin, hin_held))
          +hstat2 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(L, Lg.St.cells(st2)), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), True{},
            Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(L, Lg.St.cells(st2)), Hp.V.stat(L, m),
              Equal.trans(Nat, Hp.V.stat(L, Lg.St.cells(st2)), Hp.V.stat(L, m2), Hp.V.stat(L, m),
                Equal.cong(Cr.Cir.Cells, Nat, z => Hp.V.stat(L, z), Lg.St.cells(st2), m2, ec), RP.pr.store1_vstat(L, m, c, v))), hstat)
          RP.pr.mk_h(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hroom2, hcnt2, hclo2, hrts2, hfrs2, hchs2,
            RP.pr.mk_cov(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hgo2, hin2, hstat2)))))

def up.in_ne_zero(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool}) -> {U32.is_zero(c) == False{} : Bool}:
  up.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {U32.is_zero(c) == False{} : Bool}, hin,
    hmL => (
      +hlt = RP.pr.mem_L_gt_im(x, st, L, c, hroom, hmL)
      +hn = Z.lt.of(Hp.Cx.im(x), c, hlt)
      K.bool.case(U32.is_zero(c), {U32.is_zero(c) == False{} : Bool},
        hz => (
          +ez = K.u32.is_zero_t(c, hz)
          Empty.absurd({U32.is_zero(c) == False{} : Bool},
            N.not_succ_le(0n, N.le_trans(1n, 1n+U32.to_nat(Hp.Cx.im(x)), 0n,
              N.le_zero(U32.to_nat(Hp.Cx.im(x))),
              N.le_rw_r(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(c), 0n,
                Equal.cong(U32, Nat, z => U32.to_nat(z), c, 0, ez), hn))))),
        hf => hf)),
    himg => K.bool.not_t(U32.is_zero(c),
      K.bool.and_l(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)),
        K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), himg))))

def up.inc_in.branch(is_st: Bool, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cst: Cr.Cir.State, +saved: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +ks: List<&2, U32>,
  +r: Nat, +c: U32, +t: Bk.Term, +b: Nat,
  +hr: {Lg.Reg(cst, r) == Some{c} : Maybe<&2, U32>},
  +hs: {Hp.H(x, R.Regs.with(cst, saved), L, rs, fs, chs) == True{} : Bool},
  +hn: {Hp.V.Held(x, R.Regs.with(cst, saved), L, c, 0n, t) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(R.Regs.with(cst, saved))), Lg.St.cells(R.Regs.with(cst, saved)), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(R.Regs.with(cst, saved))), Lg.St.cells(R.Regs.with(cst, saved)), c), x, R.Regs.with(cst, saved), L) == True{} : Bool},
  +hroom: {Hp.Room(x, R.Regs.with(cst, saved), L) == True{} : Bool},
  +hin_c: {Hp.V.in(x, R.Regs.with(cst, saved), L, c) == True{} : Bool},
  +hcell_c: {Lg.St.is_cell(cst, c) == True{} : Bool},
  +enot: {Cr.Cir.eval.in(True{}, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), cst) ==
    Some{Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(Lg.St.cells(cst), c, Mc.F.static()))))} : Maybe<&2, U32>},
  +est: {Hp.Fl(Lg.St.cells(cst), c, Mc.F.static()) == is_st : Bool},
  hlt_max: @+hns: {Hp.Fl(Lg.St.cells(cst), c, Mc.F.static()) == False{} : Bool} ->
    {U32.is_lt(Hp.Fd(1n, Lg.St.cells(cst), c), 4294967295) == True{} : Bool},
  -Q: Cr.Cir.State -> Type,
  cont: @+st2: Cr.Cir.State ->
    @+hs2: {Hp.H(x, R.Regs.with(st2, saved), L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs) == True{} : Bool} ->
    @+eregs: {Lg.St.regs(st2) == Lg.St.regs(cst) : List<&2, U32>} ->
    @+enx: {Lg.St.next(st2) == Lg.St.next(cst) : U32} ->
    @+hag: {Hp.Agree(L, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+hks: {Hp.Agree(ks, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+himg: {I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+hsame: {R.Same(R.Regs.with(cst, saved), R.Regs.with(st2, saved), []) == True{} : Bool} ->
    @+hstat: {R.Stat(R.Regs.with(st2, saved)) == R.Stat(R.Regs.with(cst, saved)) : Nat} ->
    @hf1_other: (@+q: U32 -> @+hne: {U32.is_eq(c, q) == False{} : Bool} -> {Hp.Fd(1n, Lg.St.cells(st2), q) == Hp.Fd(1n, Lg.St.cells(cst), q) : U32}) ->
    @+hf1_self: {Hp.Fd(1n, Lg.St.cells(st2), c) == Bool.pick(U32, Hp.Fl(Lg.St.cells(cst), c, Mc.F.static()), Hp.Fd(1n, Lg.St.cells(cst), c), U32.add(Hp.Fd(1n, Lg.St.cells(cst), c), 1)) : U32} ->
    @hf0_all: (@+q: U32 -> {Hp.Fd(0n, Lg.St.cells(st2), q) == Hp.Fd(0n, Lg.St.cells(cst), q) : U32}) ->
    Q(st2)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), cst, b, Q, Lg.No):
  match is_st:
    case True{}:
      match cst:
        case Cr.Cir.State{+cst_regs, +cst_cells, +cst_free, +cst_next, +cst_first, +cst_image, +cst_pages, +cst_limit, +cst_input, +cst_out, +cst_outn}:
          +cst = {Cr.Cir.State{cst_regs, cst_cells, cst_free, cst_next, cst_first, cst_image, cst_pages, cst_limit, cst_input, cst_out, cst_outn} : Cr.Cir.State}
          +sw = R.Regs.with(cst, saved)
          +m = Lg.St.cells(cst)
          +hz_not = {(%Equal.sym(Bool, Hp.Fl(m, c, Mc.F.static()), True{}, est) :
            {U32.is_zero(Bool.to_u32(U32.is_zero(Bool.to_u32(_)))) == True{} : Bool}; {==}) :
            {U32.is_zero(Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(m, c, Mc.F.static()))))) == True{} : Bool}}
          up.tot_if_f(funcs, True{}, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
            Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), Mc.M.nop(), cst, b, Q, Lg.No,
            Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(m, c, Mc.F.static())))), enot, hz_not,
            up.tot_nop(funcs, True{}, cst, b, Q, Lg.No,
              cont(cst, RP.pr.inc_h_static(x, sw, L, rs, fs, chs, c, 0n, t, hs, hn, est),
                {==}, {==}, Hp.agree.refl(L, m), Hp.agree.refl(ks, m), RP.pr.imgok_agree_refl(x, m), up.same_refl(sw, []), {==},
                q => hne => {==},
                {(%Equal.sym(Bool, Hp.Fl(m, c, Mc.F.static()), True{}, est) :
                  {Hp.Fd(1n, m, c) == Bool.pick(U32, _, Hp.Fd(1n, m, c), U32.add(Hp.Fd(1n, m, c), 1)) : U32}; {==}) :
                  {Hp.Fd(1n, m, c) == Bool.pick(U32, Hp.Fl(m, c, Mc.F.static()), Hp.Fd(1n, m, c), U32.add(Hp.Fd(1n, m, c), 1)) : U32}},
                q => {==})))
    case False{}:
      match cst:
        case Cr.Cir.State{+cst_regs, +cst_cells, +cst_free, +cst_next, +cst_first, +cst_image, +cst_pages, +cst_limit, +cst_input, +cst_out, +cst_outn}:
          +cst = {Cr.Cir.State{cst_regs, cst_cells, cst_free, cst_next, cst_first, cst_image, cst_pages, cst_limit, cst_input, cst_out, cst_outn} : Cr.Cir.State}
          +sw = R.Regs.with(cst, saved)
          +m = Lg.St.cells(cst)
          +hnz_not = {(%Equal.sym(Bool, Hp.Fl(m, c, Mc.F.static()), False{}, est) :
            {U32.is_zero(Bool.to_u32(U32.is_zero(Bool.to_u32(_)))) == False{} : Bool}; {==}) :
            {U32.is_zero(Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(m, c, Mc.F.static()))))) == False{} : Bool}}
          +v = U32.add(Hp.Fd(1n, m, c), 1)
          +ev = up.eval_op(True{}, Cr.Cir.Op.add{}, Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1), cst, Hp.Fd(1n, m, c), 1,
            up.eval_field(True{}, 1n, Cr.Cir.Expr.get{r}, cst, c, hr, hcell_c), {==})
          +st2 = Lg.St.store(cst, 1n, c, v)
          +sw2 = R.Regs.with(st2, saved)
          +esw = up.with_regs_store(cst, 1n, c, v, saved)
          +hs2 = Equal.trans(Bool, Hp.H(x, sw2, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs),
            Hp.H(x, Lg.St.store(sw, 1n, c, v), L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs), True{},
            Equal.cong(Cr.Cir.State, Bool, z => Hp.H(x, z, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs), sw2, Lg.St.store(sw, 1n, c, v), esw),
            up.inc_h_nonstatic_at(x, sw, L, rs, fs, chs, c, 0n, t, hs, hn, est, hlt_max(est)))
          +hmL = up.or_elim(K.Mem(L, c), Hp.V.img(x, m, c), {K.Mem(L, c) == True{} : Bool}, hin_c,
            hm => hm,
            himg => K.bool.tf2({K.Mem(L, c) == True{} : Bool}, Hp.Fl(m, c, Mc.F.static()),
              K.bool.and_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), himg), est))
          +hlt_im = RP.pr.mem_L_gt_im(x, sw, L, c, hroom, hmL)
          +ec = RP.pr.st_store_cells(cst, 1n, c, v)
          +hag = Equal.trans(Bool, Hp.Agree(L, m, Lg.St.cells(st2)), Hp.Agree(L, m, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v))), True{},
            Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(L, m, z), Lg.St.cells(st2), Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v)), ec),
            Hp.agree.store1(L, m, c, v))
          +hks = Equal.trans(Bool, Hp.Agree(ks, m, Lg.St.cells(st2)), Hp.Agree(ks, m, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v))), True{},
            Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Agree(ks, m, z), Lg.St.cells(st2), Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v)), ec),
            Hp.agree.store1(ks, m, c, v))
          +himg = Equal.trans(Bool, I.ImgOK.agree(x, m, Lg.St.cells(st2)), I.ImgOK.agree(x, m, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v))), True{},
            Equal.cong(Cr.Cir.Cells, Bool, z => I.ImgOK.agree(x, m, z), Lg.St.cells(st2), Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v)), ec),
            I.img.store(x, m, c, 1n, v, K.bool.or_l(U32.is_lt(Hp.Cx.im(x), c), Nat.is_eq(1n, 1n) && (U32.is_lt(c, Mc.I.table()) || U32.is_le(Mc.I.book(), c)), hlt_im)))
          +hsame = Equal.trans(Bool, R.Same(sw, sw2, []), R.Same(sw, Lg.St.store(sw, 1n, c, v), []), True{},
            Equal.cong(Cr.Cir.State, Bool, z => R.Same(sw, z, []), sw2, Lg.St.store(sw, 1n, c, v), esw), up.same_store(sw, 1n, c, v, []))
          +hstat = Equal.trans(Nat, R.Stat(sw2), R.Stat(Lg.St.store(sw, 1n, c, v)), R.Stat(sw),
            Equal.cong(Cr.Cir.State, Nat, z => R.Stat(z), sw2, Lg.St.store(sw, 1n, c, v), esw), up.stat_store_non0(sw, 1n, c, v, {==}, {==}))
          hf1_other = {(q => hne => Equal.trans(U32, Hp.Fd(1n, Lg.St.cells(st2), q), Hp.Fd(1n, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v)), q), Hp.Fd(1n, m, q),
            Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, q), Lg.St.cells(st2), Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v)), ec),
            RP.pr.store1_fd1_ne(m, c, v, q, hne))) :
            @+q: U32 -> @+hne: {U32.is_eq(c, q) == False{} : Bool} -> {Hp.Fd(1n, Lg.St.cells(st2), q) == Hp.Fd(1n, m, q) : U32}}
          +hf1_self = Equal.trans(U32, Hp.Fd(1n, Lg.St.cells(st2), c), v, Bool.pick(U32, Hp.Fl(m, c, Mc.F.static()), Hp.Fd(1n, m, c), v),
            Equal.trans(U32, Hp.Fd(1n, Lg.St.cells(st2), c), Hp.Fd(1n, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v)), c), v,
              Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, c), Lg.St.cells(st2), Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v)), ec),
              RP.pr.store1_fd1_same(m, c, v)),
            {(%Equal.sym(Bool, Hp.Fl(m, c, Mc.F.static()), False{}, est) : {v == Bool.pick(U32, _, Hp.Fd(1n, m, c), v) : U32}; {==}) :
              {v == Bool.pick(U32, Hp.Fl(m, c, Mc.F.static()), Hp.Fd(1n, m, c), v) : U32}})
          hf0_all = {(q => Equal.trans(U32, Hp.Fd(0n, Lg.St.cells(st2), q),
              Hp.Fd(0n, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v)), q), Hp.Fd(0n, m, q),
              Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(0n, z, q), Lg.St.cells(st2), Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v)), ec),
              RP.pr.store1_fd_ne(m, c, v, 0n, q, {==}))) :
            @+q: U32 -> {Hp.Fd(0n, Lg.St.cells(st2), q) == Hp.Fd(0n, Lg.St.cells(cst), q) : U32}}
          up.tot_if_t(funcs, True{}, Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
            Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), Mc.M.nop(), cst, b, Q, Lg.No,
            Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(m, c, Mc.F.static())))), enot, hnz_not,
            up.tot_store(funcs, True{}, 1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)), cst, b, Q, Lg.No, c, v, hr, ev, hcell_c,
              cont(st2, hs2, RP.pr.st_store_regs(cst, 1n, c, v), RP.pr.st_store_next(cst, 1n, c, v), hag, hks, himg, hsame, hstat, hf1_other, hf1_self, hf0_all)))

def up.inc_in(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cst: Cr.Cir.State, +saved: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +ks: List<&2, U32>,
  +r: Nat, +c: U32, +t: Bk.Term, +b: Nat,
  +hr: {Lg.Reg(cst, r) == Some{c} : Maybe<&2, U32>},
  +hs: {Hp.H(x, R.Regs.with(cst, saved), L, rs, fs, chs) == True{} : Bool},
  +hn: {Hp.V.Held(x, R.Regs.with(cst, saved), L, c, 0n, t) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(R.Regs.with(cst, saved))), Lg.St.cells(R.Regs.with(cst, saved)), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(R.Regs.with(cst, saved))), Lg.St.cells(R.Regs.with(cst, saved)), c), x, R.Regs.with(cst, saved), L) == True{} : Bool},
  hlt_max: @+hns: {Hp.Fl(Lg.St.cells(cst), c, Mc.F.static()) == False{} : Bool} ->
    {U32.is_lt(Hp.Fd(1n, Lg.St.cells(cst), c), 4294967295) == True{} : Bool},
  -Q: Cr.Cir.State -> Type,
  cont: @+st2: Cr.Cir.State ->
    @+hs2: {Hp.H(x, R.Regs.with(st2, saved), L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs) == True{} : Bool} ->
    @+eregs: {Lg.St.regs(st2) == Lg.St.regs(cst) : List<&2, U32>} ->
    @+enx: {Lg.St.next(st2) == Lg.St.next(cst) : U32} ->
    @+hag: {Hp.Agree(L, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+hks: {Hp.Agree(ks, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+himg: {I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+hsame: {R.Same(R.Regs.with(cst, saved), R.Regs.with(st2, saved), []) == True{} : Bool} ->
    @+hstat: {R.Stat(R.Regs.with(st2, saved)) == R.Stat(R.Regs.with(cst, saved)) : Nat} ->
    @hf1_other: (@+q: U32 -> @+hne: {U32.is_eq(c, q) == False{} : Bool} -> {Hp.Fd(1n, Lg.St.cells(st2), q) == Hp.Fd(1n, Lg.St.cells(cst), q) : U32}) ->
    @+hf1_self: {Hp.Fd(1n, Lg.St.cells(st2), c) == Bool.pick(U32, Hp.Fl(Lg.St.cells(cst), c, Mc.F.static()), Hp.Fd(1n, Lg.St.cells(cst), c), U32.add(Hp.Fd(1n, Lg.St.cells(cst), c), 1)) : U32} ->
    @hf0_all: (@+q: U32 -> {Hp.Fd(0n, Lg.St.cells(st2), q) == Hp.Fd(0n, Lg.St.cells(cst), q) : U32}) ->
    Q(st2)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.inc(r), cst, b, Q, Lg.No):
  match cst:
    case Cr.Cir.State{+cst_regs, +cst_cells, +cst_free, +cst_next, +cst_first, +cst_image, +cst_pages, +cst_limit, +cst_input, +cst_out, +cst_outn}:
      +cst = {Cr.Cir.State{cst_regs, cst_cells, cst_free, cst_next, cst_first, cst_image, cst_pages, cst_limit, cst_input, cst_out, cst_outn} : Cr.Cir.State}
      +sw = R.Regs.with(cst, saved)
      +m = Lg.St.cells(cst)
      +hroom = up.h_room(x, sw, L, rs, fs, chs, hs)
      +h12 = K.bool.and_l(Hp.V.Held(x, sw, L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(sw)), m, c, 0n),
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw)), m, c), x, sw, L), hn)
      +hheld = K.bool.and_l(Hp.V.Held(x, sw, L, c, 0n, t), Hp.V.rc(U32.to_nat(Lg.St.next(sw)), m, c, 0n), h12)
      +hin_c = K.bool.and_l(Hp.V.in(x, sw, L, c), Hp.V.is(Hp.V.at(x, sw, c, 0n), t), hheld)
      +hcell_sw = RP.pr.in_is_cell(x, sw, L, c, hroom, hin_c)
      +hcell_c = Equal.trans(Bool, Lg.St.is_cell(cst, c), Lg.St.is_cell(sw, c), True{},
        Equal.sym(Bool, Lg.St.is_cell(sw, c), Lg.St.is_cell(cst, c), up.with_regs_is_cell(cst, c, saved)), hcell_sw)
      +hc0 = up.in_ne_zero(x, sw, L, c, hroom, hin_c)
      +ec1 = up.eval_op(True{}, Cr.Cir.Op.ne{}, Cr.Cir.Expr.get{r}, Mc.M.c(0), cst, c, 0, hr, {==})
      +hne0 = {(%Equal.sym(Bool, U32.is_zero(c), False{}, hc0) : {U32.is_zero(Bool.to_u32(Bool.not(_))) == False{} : Bool}; {==}) :
        {U32.is_zero(Bool.to_u32(U32.is_ne(c, 0))) == False{} : Bool}}
      +efl = up.eval_flag(True{}, Cr.Cir.Expr.get{r}, Mc.F.static(), cst, c, hr, hcell_c)
      +enot = up.eval_eqz(True{}, Mc.M.flag(Cr.Cir.Expr.get{r}, Mc.F.static()), cst, Bool.to_u32(Hp.Fl(m, c, Mc.F.static())), efl)
      up.tot_if_t(funcs, True{}, Mc.M.ne(Mc.M.g(r), Mc.M.c(0)),
        Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))),
        Mc.M.nop(), cst, b, Q, Lg.No, Bool.to_u32(U32.is_ne(c, 0)), ec1, hne0,
        up.inc_in.branch(Hp.Fl(m, c, Mc.F.static()), funcs, x, cst, saved, L, rs, fs, chs, ks, r, c, t, b,
          hr, hs, hn, hroom, hin_c, hcell_c, enot, {==}, hlt_max, Q, cont))

def up.u32_lt_231_to_max(+a: U32, +h: {U32.is_lt(a, 2147483648) == True{} : Bool}) ->
  {U32.is_lt(a, 4294967295) == True{} : Bool}:
  up.u32_lt_le(a, 2147483648, 4294967295, h, {==})

def up.u32_lt_231_inc_to_max(+a: U32, +h: {U32.is_lt(a, 2147483648) == True{} : Bool}) ->
  {U32.is_lt(U32.add(a, 1), 4294967295) == True{} : Bool}:
  up.u32_lt_inc_lt(a, 2147483648, 4294967295, h, {==})

def up.held_count_lt_231(+x: Hp.Cx, +sw: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +t: Bk.Term,
  +hs: {Hp.H(x, sw, L, rs, fs, chs) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +hn: {Hp.V.Held(x, sw, L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(sw)), Lg.St.cells(sw), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw)), Lg.St.cells(sw), c), x, sw, L) == True{} : Bool},
  +hns: {Hp.Fl(Lg.St.cells(sw), c, Mc.F.static()) == False{} : Bool}) ->
  {U32.is_lt(Hp.Fd(1n, Lg.St.cells(sw), c), 2147483648) == True{} : Bool}:
  +m = Lg.St.cells(sw)
  +h12 = K.bool.and_l(Hp.V.Held(x, sw, L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(sw)), m, c, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw)), m, c), x, sw, L), hn)
  +hheld = K.bool.and_l(Hp.V.Held(x, sw, L, c, 0n, t), Hp.V.rc(U32.to_nat(Lg.St.next(sw)), m, c, 0n), h12)
  +hin_c = K.bool.and_l(Hp.V.in(x, sw, L, c), Hp.V.is(Hp.V.at(x, sw, c, 0n), t), hheld)
  +hvis = K.bool.and_r(Hp.V.in(x, sw, L, c), Hp.V.is(Hp.V.at(x, sw, c, 0n), t), hheld)
  +hmL = up.or_elim(K.Mem(L, c), Hp.V.img(x, m, c), {K.Mem(L, c) == True{} : Bool}, hin_c,
    hm => hm,
    himg => K.bool.tf2({K.Mem(L, c) == True{} : Bool}, Hp.Fl(m, c, Mc.F.static()),
      K.bool.and_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), himg), hns))
  +hlt25 = RP.pr.vis_elim(Hp.V.at(x, sw, c, 0n), t, {U32.is_lt(Hp.Tg(m, c), 25) == True{} : Bool}, hvis,
    etm => RP.pr.vtm_tag_lt25(U32.to_nat(Lg.St.next(sw)), x, m, c, 0n, t, etm))
  +hnb = RP.pr.vis_elim(Hp.V.at(x, sw, c, 0n), t, {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}, hvis,
    etm => RP.pr.vtm_not_build(U32.to_nat(Lg.St.next(sw)), x, m, c, 0n, t, etm))
  +hct = K.bool.and_i(U32.is_lt(Hp.Tg(m, c), 25) && Bool.not(Hp.Fl(m, c, Mc.F.static())), Bool.not(Hp.Fl(m, c, Mc.F.build())),
    K.bool.and_i(U32.is_lt(Hp.Tg(m, c), 25), Bool.not(Hp.Fl(m, c, Mc.F.static())), hlt25, K.bool.not_f(Hp.Fl(m, c, Mc.F.static()), hns)),
    K.bool.not_f(Hp.Fl(m, c, Mc.F.build()), hnb))
  Hp.h.count(x, sw, L, rs, fs, chs, c, hs, hb, K.bool.and_i(K.Mem(L, c), Hp.V.counted(m, c), hmL, hct))

def up.inc_in_64(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cst: Cr.Cir.State, +saved: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +c: U32, +t: Bk.Term, +b: Nat,
  +hr: {Lg.Reg(cst, r) == Some{c} : Maybe<&2, U32>},
  +hs: {Hp.H(x, R.Regs.with(cst, saved), L, rs, fs, chs) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +hn: {Hp.V.Held(x, R.Regs.with(cst, saved), L, c, 0n, t) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(R.Regs.with(cst, saved))), Lg.St.cells(R.Regs.with(cst, saved)), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(R.Regs.with(cst, saved))), Lg.St.cells(R.Regs.with(cst, saved)), c), x, R.Regs.with(cst, saved), L) == True{} : Bool},
  -Q: Cr.Cir.State -> Type,
  cont: @+st2: Cr.Cir.State ->
    @+hs2: {Hp.H(x, R.Regs.with(st2, saved), L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs) == True{} : Bool} ->
    @+eregs: {Lg.St.regs(st2) == Lg.St.regs(cst) : List<&2, U32>} ->
    @+enx: {Lg.St.next(st2) == Lg.St.next(cst) : U32} ->
    @+hag: {Hp.Agree(L, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+himg: {I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+hsame: {R.Same(R.Regs.with(cst, saved), R.Regs.with(st2, saved), []) == True{} : Bool} ->
    @+hstat: {R.Stat(R.Regs.with(st2, saved)) == R.Stat(R.Regs.with(cst, saved)) : Nat} ->
    Q(st2)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.inc(r), cst, b, Q, Lg.No):
  match cst:
    case Cr.Cir.State{+cst_regs, +cst_cells, +cst_free, +cst_next, +cst_first, +cst_image, +cst_pages, +cst_limit, +cst_input, +cst_out, +cst_outn}:
      +cst = {Cr.Cir.State{cst_regs, cst_cells, cst_free, cst_next, cst_first, cst_image, cst_pages, cst_limit, cst_input, cst_out, cst_outn} : Cr.Cir.State}
      +sw = R.Regs.with(cst, saved)
      up.inc_in(funcs, x, cst, saved, L, rs, fs, chs, [], r, c, t, b, hr, hs, hn,
        hns => up.u32_lt_231_to_max(Hp.Fd(1n, Lg.St.cells(sw), c), up.held_count_lt_231(x, sw, L, rs, fs, chs, c, t, hs, hb, hn, hns)),
        Q, st2 => hs2 => eregs => enx => hag => _ => himg => hsame => hstat => hf1_o => hf1_s => _ =>
          cont(st2, hs2, eregs, enx, hag, himg, hsame, hstat))

def up.in_after_same(+x: Hp.Cx, +sw: Cr.Cir.State, +sw2: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hsame: {Hp.V.same(Lg.St.cells(sw), Lg.St.cells(sw2), c) == True{} : Bool},
  +hin: {Hp.V.in(x, sw, L, c) == True{} : Bool}) ->
  {Hp.V.in(x, sw2, L, c) == True{} : Bool}:
  +m = Lg.St.cells(sw)
  +m2 = Lg.St.cells(sw2)
  up.or_elim(K.Mem(L, c), Hp.V.img(x, m, c), {Hp.V.in(x, sw2, L, c) == True{} : Bool}, hin,
    hmL => K.bool.or_l(K.Mem(L, c), Hp.V.img(x, m2, c), hmL),
    himgc => (
      +hin_img = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), himgc)
      +hst = K.bool.and_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), himgc)
      +ef0 = up.u32_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c),
        K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
          K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
            U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), hsame)))
      +hst2 = Equal.trans(Bool, Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), True{},
        Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0), hst)
      K.bool.or_r(K.Mem(L, c), Hp.V.img(x, m2, c), K.bool.and_i(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m2, c, Mc.F.static()), hin_img, hst2))))

def up.all_in_after_agree(cs: List<&2, U32>, +x: Hp.Cx, +sw: Cr.Cir.State, +sw2: Cr.Cir.State, +L: List<&2, U32>,
  +hag: {Hp.Agree(cs, Lg.St.cells(sw), Lg.St.cells(sw2)) == True{} : Bool},
  +hin: {Hp.V.all.in(cs, x, sw, L) == True{} : Bool}) ->
  {Hp.V.all.in(cs, x, sw2, L) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.in(x, sw2, L, c), Hp.V.all.in(rest, x, sw2, L),
        up.in_after_same(x, sw, sw2, L, c, K.bool.and_l(Hp.V.same(Lg.St.cells(sw), Lg.St.cells(sw2), c), Hp.Agree(rest, Lg.St.cells(sw), Lg.St.cells(sw2)), hag),
          K.bool.and_l(Hp.V.in(x, sw, L, c), Hp.V.all.in(rest, x, sw, L), hin)),
        up.all_in_after_agree(rest, x, sw, sw2, L, K.bool.and_r(Hp.V.same(Lg.St.cells(sw), Lg.St.cells(sw2), c), Hp.Agree(rest, Lg.St.cells(sw), Lg.St.cells(sw2)), hag), K.bool.and_r(Hp.V.in(x, sw, L, c), Hp.V.all.in(rest, x, sw, L), hin)))

def up.held_after_agree(+x: Hp.Cx, +sw: Cr.Cir.State, +sw2: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term,
  +enx: {Lg.St.next(sw2) == Lg.St.next(sw) : U32},
  +hagk: {Hp.Agree(Con{c, Hp.V.cells(U32.to_nat(Lg.St.next(sw)), Lg.St.cells(sw), c)}, Lg.St.cells(sw), Lg.St.cells(sw2)) == True{} : Bool},
  +hn: {Hp.V.Held(x, sw, L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(sw)), Lg.St.cells(sw), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw)), Lg.St.cells(sw), c), x, sw, L) == True{} : Bool}) ->
  {Hp.V.Held(x, sw2, L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(sw2)), Lg.St.cells(sw2), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw2)), Lg.St.cells(sw2), c), x, sw2, L) == True{} : Bool}:
  +m = Lg.St.cells(sw)
  +m2 = Lg.St.cells(sw2)
  +g = U32.to_nat(Lg.St.next(sw))
  +h12 = K.bool.and_l(Hp.V.Held(x, sw, L, c, 0n, t) && Hp.V.rc(g, m, c, 0n), Hp.V.all.in(Hp.V.cells(g, m, c), x, sw, L), hn)
  +hcin = K.bool.and_r(Hp.V.Held(x, sw, L, c, 0n, t) && Hp.V.rc(g, m, c, 0n), Hp.V.all.in(Hp.V.cells(g, m, c), x, sw, L), hn)
  +hheld = K.bool.and_l(Hp.V.Held(x, sw, L, c, 0n, t), Hp.V.rc(g, m, c, 0n), h12)
  +hrc = K.bool.and_r(Hp.V.Held(x, sw, L, c, 0n, t), Hp.V.rc(g, m, c, 0n), h12)
  +hin_c = K.bool.and_l(Hp.V.in(x, sw, L, c), Hp.V.is(Hp.V.at(x, sw, c, 0n), t), hheld)
  +hvis = K.bool.and_r(Hp.V.in(x, sw, L, c), Hp.V.is(Hp.V.at(x, sw, c, 0n), t), hheld)
  +hsame_c = K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(Hp.V.cells(g, m, c), m, m2), hagk)
  +hvc_ag = K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(Hp.V.cells(g, m, c), m, m2), hagk)
  +evc = Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(sw2)), m2, c), Hp.V.cells(g, m2, c), Hp.V.cells(g, m, c),
    Equal.cong(U32, List<&2, U32>, z => Hp.V.cells(U32.to_nat(z), m2, c), Lg.St.next(sw2), Lg.St.next(sw), enx),
    RP.pr.vcells_frame(g, m, m2, c, hvc_ag))
  +hvis2 = Equal.trans(Bool, Hp.V.is(Hp.V.tm(U32.to_nat(Lg.St.next(sw2)), x, m2, c, 0n), t), Hp.V.is(Hp.V.tm(g, x, m, c, 0n), t), True{},
    Equal.trans(Bool, Hp.V.is(Hp.V.tm(U32.to_nat(Lg.St.next(sw2)), x, m2, c, 0n), t),
      Hp.V.is(Hp.V.tm(g, x, m2, c, 0n), t), Hp.V.is(Hp.V.tm(g, x, m, c, 0n), t),
      Equal.cong(U32, Bool, z => Hp.V.is(Hp.V.tm(U32.to_nat(z), x, m2, c, 0n), t), Lg.St.next(sw2), Lg.St.next(sw), enx),
      Equal.cong(Maybe<&2, Bk.Term>, Bool, z => Hp.V.is(z, t), Hp.V.tm(g, x, m2, c, 0n), Hp.V.tm(g, x, m, c, 0n),
        Hp.view.frame(g, x, m, m2, c, 0n, hvc_ag))), hvis)
  +hrc2 = Equal.trans(Bool, Hp.V.rc(U32.to_nat(Lg.St.next(sw2)), m2, c, 0n), Hp.V.rc(g, m, c, 0n), True{},
    Equal.trans(Bool, Hp.V.rc(U32.to_nat(Lg.St.next(sw2)), m2, c, 0n), Hp.V.rc(g, m2, c, 0n), Hp.V.rc(g, m, c, 0n),
      Equal.cong(U32, Bool, z => Hp.V.rc(U32.to_nat(z), m2, c, 0n), Lg.St.next(sw2), Lg.St.next(sw), enx),
      Hp.view.rc_frame(g, m, m2, c, 0n, hvc_ag)), hrc)
  +hin_c2 = up.in_after_same(x, sw, sw2, L, c, hsame_c, hin_c)
  +hcin2 = Equal.trans(Bool, Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw2)), m2, c), x, sw2, L), Hp.V.all.in(Hp.V.cells(g, m, c), x, sw2, L), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, sw2, L), Hp.V.cells(U32.to_nat(Lg.St.next(sw2)), m2, c), Hp.V.cells(g, m, c), evc),
    up.all_in_after_agree(Hp.V.cells(g, m, c), x, sw, sw2, L, hvc_ag, hcin))
  K.bool.and_i(Hp.V.Held(x, sw2, L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(sw2)), m2, c, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw2)), m2, c), x, sw2, L),
    K.bool.and_i(Hp.V.Held(x, sw2, L, c, 0n, t), Hp.V.rc(U32.to_nat(Lg.St.next(sw2)), m2, c, 0n),
      K.bool.and_i(Hp.V.in(x, sw2, L, c), Hp.V.is(Hp.V.at(x, sw2, c, 0n), t), hin_c2, hvis2), hrc2), hcin2)

def up.inc_pair_in(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cst: Cr.Cir.State, +saved: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r1: Nat, +c1: U32, +t1: Bk.Term, +r2: Nat, +c2: U32, +t2: Bk.Term, +b: Nat,
  +hr1: {Lg.Reg(cst, r1) == Some{c1} : Maybe<&2, U32>},
  +hr2: {Lg.Reg(cst, r2) == Some{c2} : Maybe<&2, U32>},
  +hs: {Hp.H(x, R.Regs.with(cst, saved), L, rs, fs, chs) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +hn1: {Hp.V.Held(x, R.Regs.with(cst, saved), L, c1, 0n, t1) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(R.Regs.with(cst, saved))), Lg.St.cells(R.Regs.with(cst, saved)), c1, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(R.Regs.with(cst, saved))), Lg.St.cells(R.Regs.with(cst, saved)), c1), x, R.Regs.with(cst, saved), L) == True{} : Bool},
  +hn2: {Hp.V.Held(x, R.Regs.with(cst, saved), L, c2, 0n, t2) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(R.Regs.with(cst, saved))), Lg.St.cells(R.Regs.with(cst, saved)), c2, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(R.Regs.with(cst, saved))), Lg.St.cells(R.Regs.with(cst, saved)), c2), x, R.Regs.with(cst, saved), L) == True{} : Bool},
  -Q: Cr.Cir.State -> Type,
  cont: @+st2: Cr.Cir.State ->
    @+hs2: {Hp.H(x, R.Regs.with(st2, saved), L, Con{Hp.Rt{c2, 0n, t2}, Con{Hp.Rt{c1, 0n, t1}, rs}}, fs, chs) == True{} : Bool} ->
    @+eregs: {Lg.St.regs(st2) == Lg.St.regs(cst) : List<&2, U32>} ->
    @+enx: {Lg.St.next(st2) == Lg.St.next(cst) : U32} ->
    @+hag: {Hp.Agree(L, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+himg: {I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+hsame: {R.Same(R.Regs.with(cst, saved), R.Regs.with(st2, saved), []) == True{} : Bool} ->
    @+hstat: {R.Stat(R.Regs.with(st2, saved)) == R.Stat(R.Regs.with(cst, saved)) : Nat} ->
    Q(st2)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.inc(r1), Mc.M.inc(r2)}, cst, b, Q, Lg.No):
  match cst:
    case Cr.Cir.State{+cst_regs, +cst_cells, +cst_free, +cst_next, +cst_first, +cst_image, +cst_pages, +cst_limit, +cst_input, +cst_out, +cst_outn}:
      +cst = {Cr.Cir.State{cst_regs, cst_cells, cst_free, cst_next, cst_first, cst_image, cst_pages, cst_limit, cst_input, cst_out, cst_outn} : Cr.Cir.State}
      +sw = R.Regs.with(cst, saved)
      +m = Lg.St.cells(cst)
      +ks = {Con{c2, Hp.V.cells(U32.to_nat(Lg.St.next(sw)), m, c2)} : List<&2, U32>}
      Lg.tot.seq.go(funcs, True{}, Mc.M.inc(r1), Mc.M.inc(r2), cst, b, Q, Lg.No,
        up.inc_in(funcs, x, cst, saved, L, rs, fs, chs, ks, r1, c1, t1, b, hr1, hs, hn1,
          hns1 => up.u32_lt_231_to_max(Hp.Fd(1n, m, c1), up.held_count_lt_231(x, sw, L, rs, fs, chs, c1, t1, hs, hb, hn1, hns1)),
          st1 => Lg.Tot.go(funcs, True{}, Mc.M.inc(r2), st1, b, Q, Lg.No),
          st1 => hs1 => eregs1 => enx1 => hag1 => hks1 => himg1 => hsame1 => hstat1 => hf1_o => hf1_s => _ => (
            +sw1 = R.Regs.with(st1, saved)
            +m1 = Lg.St.cells(st1)
            +hr2_1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, r2), Lg.Reg(cst, r2), Some{c2},
              Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, r2), List.get(&2, U32, Lg.St.regs(st1), r2), Lg.Reg(cst, r2),
                up.reg_list_get(st1, r2),
                Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(st1), r2), List.get(&2, U32, Lg.St.regs(cst), r2), Lg.Reg(cst, r2),
                  Equal.cong(List<&2, U32>, Maybe<&2, U32>, z => List.get(&2, U32, z, r2), Lg.St.regs(st1), Lg.St.regs(cst), eregs1),
                  Equal.sym(Maybe<&2, U32>, Lg.Reg(cst, r2), List.get(&2, U32, Lg.St.regs(cst), r2), up.reg_list_get(cst, r2)))), hr2)
            +hks1_w = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(sw1), m1, up.with_regs_cells(st1, saved)) :
              {Hp.Agree(ks, m, _) == True{} : Bool}; hks1) : {Hp.Agree(ks, m, Lg.St.cells(sw1)) == True{} : Bool}}
            +enx1_w = Equal.trans(U32, Lg.St.next(sw1), Lg.St.next(st1), Lg.St.next(sw), up.with_regs_next(st1, saved), enx1)
            +hn2_1 = up.held_after_agree(x, sw, sw1, L, c2, t2, enx1_w, hks1_w, hn2)
            up.inc_in(funcs, x, st1, saved, L, Con{Hp.Rt{c1, 0n, t1}, rs}, fs, chs, [], r2, c2, t2, b, hr2_1, hs1, hn2_1,
              hns2_1 => (
                +h12 = K.bool.and_l(Hp.V.Held(x, sw, L, c2, 0n, t2) && Hp.V.rc(U32.to_nat(Lg.St.next(sw)), m, c2, 0n),
                  Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw)), m, c2), x, sw, L), hn2)
                +hin2 = K.bool.and_l(Hp.V.in(x, sw, L, c2), Hp.V.is(Hp.V.at(x, sw, c2, 0n), t2),
                  K.bool.and_l(Hp.V.Held(x, sw, L, c2, 0n, t2), Hp.V.rc(U32.to_nat(Lg.St.next(sw)), m, c2, 0n), h12))
                +hsame_c2 = K.bool.and_l(Hp.V.same(m, m1, c2), Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(sw)), m, c2), m, m1), hks1)
                +ef0_c2 = up.u32_eq_ok(Hp.Fd(0n, m1, c2), Hp.Fd(0n, m, c2),
                  K.bool.and_l(U32.is_eq(Hp.Fd(0n, m1, c2), Hp.Fd(0n, m, c2)), U32.is_eq(Hp.Fd(2n, m1, c2), Hp.Fd(2n, m, c2)),
                    K.bool.and_l(U32.is_eq(Hp.Fd(0n, m1, c2), Hp.Fd(0n, m, c2)) && U32.is_eq(Hp.Fd(2n, m1, c2), Hp.Fd(2n, m, c2)),
                      U32.is_eq(Hp.Fd(3n, m1, c2), Hp.Fd(3n, m, c2)), hsame_c2)))
                +hns2_0 = Equal.trans(Bool, Hp.Fl(m, c2, Mc.F.static()), Hp.Fl(m1, c2, Mc.F.static()), False{},
                  Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m, c2), Hp.Fd(0n, m1, c2),
                    Equal.sym(U32, Hp.Fd(0n, m1, c2), Hp.Fd(0n, m, c2), ef0_c2)), hns2_1)
                +hlt231 = up.held_count_lt_231(x, sw, L, rs, fs, chs, c2, t2, hs, hb, hn2, hns2_0)
                K.bool.case(U32.is_eq(c1, c2), {U32.is_lt(Hp.Fd(1n, m1, c2), 4294967295) == True{} : Bool},
                  heq => (
                    +ec12 = up.u32_eq_ok(c1, c2, heq)
                    +hns1_0 = Equal.trans(Bool, Hp.Fl(m, c1, Mc.F.static()), Hp.Fl(m, c2, Mc.F.static()), False{},
                      Equal.cong(U32, Bool, z => Hp.Fl(m, z, Mc.F.static()), c1, c2, ec12), hns2_0)
                    +ef1_eq = Equal.trans(U32, Hp.Fd(1n, m1, c2), Hp.Fd(1n, m1, c1), U32.add(Hp.Fd(1n, m, c2), 1),
                      Equal.cong(U32, U32, z => Hp.Fd(1n, m1, z), c2, c1, Equal.sym(U32, c1, c2, ec12)),
                      Equal.trans(U32, Hp.Fd(1n, m1, c1), U32.add(Hp.Fd(1n, m, c1), 1), U32.add(Hp.Fd(1n, m, c2), 1),
                        Equal.trans(U32, Hp.Fd(1n, m1, c1), Bool.pick(U32, Hp.Fl(m, c1, Mc.F.static()), Hp.Fd(1n, m, c1), U32.add(Hp.Fd(1n, m, c1), 1)),
                          U32.add(Hp.Fd(1n, m, c1), 1), hf1_s,
                          Equal.cong(Bool, U32, z => Bool.pick(U32, z, Hp.Fd(1n, m, c1), U32.add(Hp.Fd(1n, m, c1), 1)), Hp.Fl(m, c1, Mc.F.static()), False{}, hns1_0)),
                        Equal.cong(U32, U32, z => U32.add(Hp.Fd(1n, m, z), 1), c1, c2, ec12)))
                    Equal.trans(Bool, U32.is_lt(Hp.Fd(1n, m1, c2), 4294967295), U32.is_lt(U32.add(Hp.Fd(1n, m, c2), 1), 4294967295), True{},
                      Equal.cong(U32, Bool, z => U32.is_lt(z, 4294967295), Hp.Fd(1n, m1, c2), U32.add(Hp.Fd(1n, m, c2), 1), ef1_eq),
                      up.u32_lt_231_inc_to_max(Hp.Fd(1n, m, c2), hlt231))),
                  hne => Equal.trans(Bool, U32.is_lt(Hp.Fd(1n, m1, c2), 4294967295), U32.is_lt(Hp.Fd(1n, m, c2), 4294967295), True{},
                    Equal.cong(U32, Bool, z => U32.is_lt(z, 4294967295), Hp.Fd(1n, m1, c2), Hp.Fd(1n, m, c2), hf1_o(c2, hne)),
                    up.u32_lt_231_to_max(Hp.Fd(1n, m, c2), hlt231)))),
              Q, st2 => hs2 => eregs2 => enx2 => hag2 => _ => himg2 => hsame2 => hstat2 => _ => _ => _ =>
                cont(st2, hs2,
                  Equal.trans(List<&2, U32>, Lg.St.regs(st2), Lg.St.regs(st1), Lg.St.regs(cst), eregs2, eregs1),
                  Equal.trans(U32, Lg.St.next(st2), Lg.St.next(st1), Lg.St.next(cst), enx2, enx1),
                  Hp.agree.trans(L, m, m1, Lg.St.cells(st2), hag1, hag2),
                  up.imgok_agree_trans(x, m, m1, Lg.St.cells(st2), himg1, himg2),
                  up.same_trans(sw, sw1, R.Regs.with(st2, saved), [], hsame1, hsame2),
                  Equal.trans(Nat, R.Stat(R.Regs.with(st2, saved)), R.Stat(sw1), R.Stat(sw), hstat2, hstat1))))))


# =============================================================================
# Section 3B: kids of a read (from moves/call.bend, prefix up.cl_)
# =============================================================================

def up.cl_fromT(b: Bool, h: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, h)

def up.cl_or_elim_f(a: Bool, -b: Bool, +ha: {a == False{} : Bool}, +h: {Bool.or(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.bool.tf({b == True{} : Bool}, ha)

def up.cl_or_elim(a: Bool, b: Bool, -G: Type, +h: {Bool.or(a, b) == True{} : Bool},
  fa: @+ha: {a == True{} : Bool} -> G, fb: @+hb: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      fa({==})
    case False{}:
      fb(h)

def up.cl_none_ne_some(-A: Data, -G: Type, +a: A, +e: {None{} == Some{a} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%e : K.maybe.T(A, _); Unit{}))

def up.cl_le_trans(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool}, +h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(a, c) == True{} : Bool}:
  up.cl_fromT(Nat.is_le(a, c), N.le_trans(a, b, c, N.toLe(a, b, h1), N.toLe(b, c, h2)))

def up.cl_le_zero(+b: Nat) -> {Nat.is_le(0n, b) == True{} : Bool}:
  up.cl_fromT(Nat.is_le(0n, b), N.le_zero(b))

def up.cl_add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, N.add_zero(b))
    case 1n+p:
      %Equal.sym(Nat, Nat.add(p, b), Nat.add(b, p), up.cl_add_comm(p, b)) : {1n+_ == Nat.add(b, 1n+p) : Nat}
      Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), N.add_succ_r(b, p))

def up.cl_lt_of_le_succ(a: Nat, b: Nat, +h: {Nat.is_le(1n+a, b) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      h
    case 1n+p 1n+q:
      up.cl_lt_of_le_succ(p, q, h)

def up.cl_le_succ_of_lt(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(1n+a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      h
    case 0n 1n+q:
      up.cl_le_zero(q)
    case 1n+p 0n:
      h
    case 1n+p 1n+q:
      up.cl_le_succ_of_lt(p, q, h)

def up.cl_u32_eq_ok(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  up.u32_eq_ok(a, b, h)

def up.cl_word_cmp_refl(+n: Nat, +a: Word(n)) -> {Word.cmp(n, a, a) == EQ{} : Cmp}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          %Equal.sym(Cmp, Word.cmp(p, at, at), EQ{}, up.cl_word_cmp_refl(p, at)) :
            {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
          {==}
        case WCon{True{}, +at}:
          %Equal.sym(Cmp, Word.cmp(p, at, at), EQ{}, up.cl_word_cmp_refl(p, at)) :
            {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
          {==}

def up.cl_u32_eq_refl(+a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{+w}:
      Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, w, w), EQ{}, up.cl_word_cmp_refl(32n, w))

def up.cl_u32_eq_sym(+a: U32, +b: U32) -> {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool}:
  K.bool.case(U32.is_eq(a, b), {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool},
    +ht =>
      +e = up.cl_u32_eq_ok(a, b, ht)
      %e : {U32.is_eq(a, _) == U32.is_eq(_, a) : Bool}
      {==},
    +hf =>
      K.bool.case(U32.is_eq(b, a), {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool},
        +ht2 =>
          +e = up.cl_u32_eq_ok(b, a, ht2)
          +h1 = Equal.trans(Bool, True{}, U32.is_eq(b, b), U32.is_eq(a, b),
            Equal.sym(Bool, U32.is_eq(b, b), True{}, up.cl_u32_eq_refl(b)),
            Equal.cong(U32, Bool, z => U32.is_eq(z, b), b, a, e))
          K.bool.tf2({U32.is_eq(a, b) == U32.is_eq(b, a) : Bool}, U32.is_eq(a, b), Equal.sym(Bool, True{}, U32.is_eq(a, b), h1), hf),
        +hf2 =>
          Equal.trans(Bool, U32.is_eq(a, b), False{}, U32.is_eq(b, a), hf, Equal.sym(Bool, U32.is_eq(b, a), False{}, hf2))))

def up.cl_cmp_lt_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: N.T(Cmp.is_lt(c))) -> N.Le(1n+x, y):
  match c:
    case LT{}:
      h
    case EQ{}:
      Empty.absurd(N.Le(1n+x, y), e)
    case GT{}:
      Empty.absurd(N.Le(1n+x, y), e)

def up.cl_u32_lt_nat(+a: U32, +b: U32, +e: {U32.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  up.cl_lt_of_le_succ(U32.to_nat(a), U32.to_nat(b),
    up.cl_fromT(Nat.is_le(1n+U32.to_nat(a), U32.to_nat(b)),
      up.cl_cmp_lt_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_lt(a, b), e))))

def up.cl_u32_le_nat(+a: U32, +b: U32, +e: {U32.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  up.cl_fromT(Nat.is_le(U32.to_nat(a), U32.to_nat(b)),
    N.rel_le(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_le(a, b), e)))

def up.cl_cmp_of_le(c: Cmp, +x: Nat, +y: Nat, hr: N.Rel(c, x, y), hl: N.Le(x, y)) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, hr, hl)))

def up.cl_nat_le_u32(+a: U32, +b: U32, +h: {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_le(a, b) == True{} : Bool}:
  up.cl_cmp_of_le(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toLe(U32.to_nat(a), U32.to_nat(b), h))

def up.cl_cmp_of_lt(c: Cmp, +x: Nat, +y: Nat, hr: N.Rel(c, x, y), hl: N.Le(1n+x, y)) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, hr), hl)))
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, hr, N.weaken(x, y, hl))))

def up.cl_nat_lt_u32(+a: U32, +b: U32, +h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) ->
  {U32.is_lt(a, b) == True{} : Bool}:
  up.cl_cmp_of_lt(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toLe(1n+U32.to_nat(a), U32.to_nat(b), up.cl_le_succ_of_lt(U32.to_nat(a), U32.to_nat(b), h)))

def up.cl_u32_le_lt(+a: U32, +b: U32, +c: U32, +h1: {U32.is_le(a, b) == True{} : Bool}, +h2: {U32.is_lt(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  up.cl_nat_lt_u32(a, c, up.cl_lt_of_le_succ(U32.to_nat(a), U32.to_nat(c),
    up.cl_le_trans(1n+U32.to_nat(a), 1n+U32.to_nat(b), U32.to_nat(c), up.cl_u32_le_nat(a, b, h1),
      up.cl_le_succ_of_lt(U32.to_nat(b), U32.to_nat(c), up.cl_u32_lt_nat(b, c, h2)))))

def up.cl_word_ones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, up.cl_word_ones(p)}

def up.cl_cmp_lt_tt_inv(c: Cmp, +h: {Cmp.is_lt(Word.cmp.fin(True{}, True{}, c)) == True{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      h
    case GT{}:
      h

def up.cl_word_inc_nat_cmp(+n: Nat, +w: Word(n), +h: {Cmp.is_lt(Word.cmp(n, w, up.cl_word_ones(n))) == True{} : Bool}) ->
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
          +hp = up.cl_cmp_lt_tt_inv(Word.cmp(p, t, up.cl_word_ones(p)), h)
          %Equal.sym(Nat, Word.to_nat(p, Word.inc(p, t)), 1n+Word.to_nat(p, t), up.cl_word_inc_nat_cmp(p, t, hp)) :
            {Nat.double(_) == 1n+(1n+Nat.double(Word.to_nat(p, t))) : Nat}
          {==}

def up.cl_u32_inc_nat(+a: U32, +h: {U32.is_lt(a, 4294967295) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a:
    case U32{+w}:
      up.cl_word_inc_nat_cmp(32n, w, h)

def up.cl_u32_inc_nat_214(+a: U32, +h: {U32.is_le(a, 268435456) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  up.cl_u32_inc_nat(a, up.cl_u32_le_lt(a, 268435456, 4294967295, h, {==}))

def up.cl_and7_e(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool,
  +h: {a && b && c && d && e && f && g == True{} : Bool}, -G: Type,
  fn: @+ha: {a == True{} : Bool} -> @+hb: {b == True{} : Bool} -> @+hc: {c == True{} : Bool} ->
      @+hd: {d == True{} : Bool} -> @+he: {e == True{} : Bool} -> @+hf: {f == True{} : Bool} ->
      @+hg: {g == True{} : Bool} -> G) -> G:
  +h6 = K.bool.and_l(a && b && c && d && e && f, g, h)
  +hg = K.bool.and_r(a && b && c && d && e && f, g, h)
  +h5 = K.bool.and_l(a && b && c && d && e, f, h6)
  +hf = K.bool.and_r(a && b && c && d && e, f, h6)
  +h4 = K.bool.and_l(a && b && c && d, e, h5)
  +he = K.bool.and_r(a && b && c && d, e, h5)
  +h3 = K.bool.and_l(a && b && c, d, h4)
  +hd = K.bool.and_r(a && b && c, d, h4)
  +h2 = K.bool.and_l(a && b, c, h3)
  +hc = K.bool.and_r(a && b, c, h3)
  +ha = K.bool.and_l(a, b, h2)
  +hb = K.bool.and_r(a, b, h2)
  fn(ha, hb, hc, hd, he, hf, hg)

def up.cl_v_is_of_some(+r: Maybe<&2, Bk.Term>, +t: Bk.Term, +e: {r == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.is(r, t) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Bk.Term>, r, Some{t}, e) : {Hp.V.is(_, t) == True{} : Bool}
  C.term.is_eq_refl(t)

def up.cl_cmp_le_ne_lt(c: Cmp, +hle: {Cmp.is_le(c) == True{} : Bool}, +hne: {Cmp.is_eq(c) == False{} : Bool}) ->
  {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      K.bool.tf({False{} == True{} : Bool}, hne)
    case GT{}:
      hle

def up.cl_u32_le_ne_lt(+a: U32, +b: U32, +hle: {U32.is_le(a, b) == True{} : Bool}, +hne: {U32.is_eq(a, b) == False{} : Bool}) ->
  {U32.is_lt(a, b) == True{} : Bool}:
  up.cl_cmp_le_ne_lt(U32.cmp(a, b), hle, hne)

def up.cl_u32_lt_le_inc(+a: U32, +b: U32, +ha: {U32.is_le(a, 268435456) == True{} : Bool}, +hlt: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.is_le(U32.inc(a), b) == True{} : Bool}:
  up.cl_nat_le_u32(U32.inc(a), b,
    (%Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), up.cl_u32_inc_nat_214(a, ha)) :
      {Nat.is_le(_, U32.to_nat(b)) == True{} : Bool};
      up.cl_le_succ_of_lt(U32.to_nat(a), U32.to_nat(b), up.cl_u32_lt_nat(a, b, hlt))))

def up.cl_tg_19_21_mask0(+tg: U32, +h19: {U32.is_le(19, tg) == True{} : Bool}, +h22: {U32.is_le(tg, 22) == True{} : Bool},
  +hne: {U32.is_eq(tg, 22) == False{} : Bool}) -> {Hs.Tbl.mask(tg) == 0 : U32}:
  K.bool.case(U32.is_eq(tg, 19), {Hs.Tbl.mask(tg) == 0 : U32},
    +e19 => (%Equal.sym(U32, tg, 19, up.cl_u32_eq_ok(tg, 19, e19)) : {Hs.Tbl.mask(_) == 0 : U32}; {==}),
    +n19 => K.bool.case(U32.is_eq(tg, 20), {Hs.Tbl.mask(tg) == 0 : U32},
      +e20 => (%Equal.sym(U32, tg, 20, up.cl_u32_eq_ok(tg, 20, e20)) : {Hs.Tbl.mask(_) == 0 : U32}; {==}),
      +n20 => K.bool.case(U32.is_eq(tg, 21), {Hs.Tbl.mask(tg) == 0 : U32},
        +e21 => (%Equal.sym(U32, tg, 21, up.cl_u32_eq_ok(tg, 21, e21)) : {Hs.Tbl.mask(_) == 0 : U32}; {==}),
        +n21 =>
          +hgt19 = up.cl_u32_le_ne_lt(19, tg, h19, Equal.trans(Bool, U32.is_eq(19, tg), U32.is_eq(tg, 19), False{}, up.cl_u32_eq_sym(19, tg), n19))
          +hge20 = up.cl_u32_lt_le_inc(19, tg, {==}, hgt19)
          +hgt20 = up.cl_u32_le_ne_lt(20, tg, hge20, Equal.trans(Bool, U32.is_eq(20, tg), U32.is_eq(tg, 20), False{}, up.cl_u32_eq_sym(20, tg), n20))
          +hge21 = up.cl_u32_lt_le_inc(20, tg, {==}, hgt20)
          +hgt21 = up.cl_u32_le_ne_lt(21, tg, hge21, Equal.trans(Bool, U32.is_eq(21, tg), U32.is_eq(tg, 21), False{}, up.cl_u32_eq_sym(21, tg), n21))
          +hge22 = up.cl_u32_lt_le_inc(21, tg, {==}, hgt21)
          +hlt22 = up.cl_u32_le_ne_lt(tg, 22, h22, hne)
          K.bool.ff({Hs.Tbl.mask(tg) == 0 : U32}, up.cl_u32_le_lt(22, tg, 22, hge22, hlt22)))))

def up.cl_tg_has_aux_is_raw(+tg: U32, +ha: {Hp.V.has_aux(tg) == True{} : Bool}) -> {Hp.V.tag.of(tg) == tg : U32}:
  up.cl_or_elim(U32.is_eq(tg, 14) || U32.is_eq(tg, 16), U32.is_eq(tg, 18), {Hp.V.tag.of(tg) == tg : U32}, ha,
    +h1 => up.cl_or_elim(U32.is_eq(tg, 14), U32.is_eq(tg, 16), {Hp.V.tag.of(tg) == tg : U32}, h1,
      +e14 => (%Equal.sym(U32, tg, 14, up.cl_u32_eq_ok(tg, 14, e14)) : {Hp.V.tag.of(_) == _ : U32}; {==}),
      +e16 => (%Equal.sym(U32, tg, 16, up.cl_u32_eq_ok(tg, 16, e16)) : {Hp.V.tag.of(_) == _ : U32}; {==})),
    +e18 => (%Equal.sym(U32, tg, 18, up.cl_u32_eq_ok(tg, 18, e18)) : {Hp.V.tag.of(_) == _ : U32}; {==}))

def up.cl_vkid_some2(t: Bk.Term, +h: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 1)) == False{} : Bool}, -G: Type,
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

def up.cl_vkid_some3(t: Bk.Term, +h: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 2)) == False{} : Bool},
  +hna: {Hp.V.has_aux(Hp.V.tag(t)) == False{} : Bool}, -G: Type,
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
    case Bk.Term.Mat{_, _, _}:
      K.bool.tf(G, hna)
    case Bk.Term.Efq{}:
      K.bool.tf(G, h)
    case Bk.Term.Eql{_, _, _}:
      K.bool.tf(G, hna)
    case Bk.Term.Rfl{}:
      K.bool.tf(G, h)
    case Bk.Term.Rwt{_, _, _}:
      K.bool.tf(G, hna)

def up.cl_vaux_some(t: Bk.Term, +ha: {Hp.V.has_aux(Hp.V.tag(t)) == True{} : Bool}, -G: Type,
  fn: @+ua: Bk.Term -> @+ub: Bk.Term -> @+ea: {Hp.V.aux.a(t) == Some{ua} : Maybe<&2, Bk.Term>} ->
    @+eb: {Hp.V.aux.b(t) == Some{ub} : Maybe<&2, Bk.Term>} -> G) -> G:
  match t:
    case Bk.Term.Mat{_, +h, +m}:
      fn(h, m, {==}, {==})
    case Bk.Term.Eql{_, +b, +u}:
      fn(b, u, {==}, {==})
    case Bk.Term.Rwt{_, +P, +f}:
      fn(P, f, {==}, {==})
    case Bk.Term.Var{_}:
      K.bool.ff(G, ha)
    case Bk.Term.Ref{_}:
      K.bool.ff(G, ha)
    case Bk.Term.Ann{_, _}:
      K.bool.ff(G, ha)
    case Bk.Term.Let{_, _, _}:
      K.bool.ff(G, ha)
    case Bk.Term.Typ{_}:
      K.bool.ff(G, ha)
    case Bk.Term.Min{_, _}:
      K.bool.ff(G, ha)
    case Bk.Term.All{_, _, _}:
      K.bool.ff(G, ha)
    case Bk.Term.Lam{_, _}:
      K.bool.ff(G, ha)
    case Bk.Term.App{_, _, _}:
      K.bool.ff(G, ha)
    case Bk.Term.Sig{_, _, _}:
      K.bool.ff(G, ha)
    case Bk.Term.Tup{_, _, _}:
      K.bool.ff(G, ha)
    case Bk.Term.Prj{_}:
      K.bool.ff(G, ha)
    case Bk.Term.Enu{_}:
      K.bool.ff(G, ha)
    case Bk.Term.Lab{_}:
      K.bool.ff(G, ha)
    case Bk.Term.Efq{}:
      K.bool.ff(G, ha)
    case Bk.Term.Rfl{}:
      K.bool.ff(G, ha)

def up.cl_vaux_tag_lt25(t: Bk.Term) -> {U32.is_lt(Hp.V.aux.tag(t), 25) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ref{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.App{_, _, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

def up.cl_vaux_tag_mask3(t: Bk.Term) -> {Hs.Tbl.mask(Hp.V.aux.tag(t)) == 3 : U32}:
  match t:
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ref{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.App{_, _, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

def up.cl_chk_not_build(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  +c1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +c2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +c3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +c4 = Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())
  +c5 = Hp.V.q.ok(Hp.Qn(m, c), t)
  +c6 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +c7 = Hp.V.fv.ok(m, c)
  +c8 = Hp.V.st.ok(m, c)
  +h7 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, hc)
  up.cl_and7_e(c1, c2, c3, c4, c5, c6, c7, h7, {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
    +h1 => +_ => +_ => +_ => +_ => +_ => +_ => K.bool.not_t(Hp.Fl(m, c, Mc.F.build()), h1))

def up.cl_aux_chk_elim(+m: Cr.Cir.Cells, +p: U32, +tg: U32, +h: {Hp.V.aux.chk(m, p, tg) == True{} : Bool}, -G: Type,
  fn: @+hnz: {U32.is_zero(p) == False{} : Bool} -> @+etg: {Hp.Tg(m, p) == tg : U32} ->
    @+hnb: {Hp.Fl(m, p, Mc.F.build()) == False{} : Bool} -> @+hfv: {Hp.V.fv.ok(m, p) == True{} : Bool} ->
    @+hst: {Hp.V.st.ok(m, p) == True{} : Bool} -> G) -> G:
  +p1 = Bool.not(U32.is_zero(p))
  +p2 = U32.is_eq(Hp.Tg(m, p), tg)
  +p3 = Bool.not(Hp.Fl(m, p, Mc.F.build()))
  +p4 = Hp.V.fv.ok(m, p)
  +p5 = Hp.V.st.ok(m, p)
  +h14 = K.bool.and_l(p1 && p2 && p3 && p4, p5, h)
  +h5 = K.bool.and_r(p1 && p2 && p3 && p4, p5, h)
  +h13 = K.bool.and_l(p1 && p2 && p3, p4, h14)
  +h4 = K.bool.and_r(p1 && p2 && p3, p4, h14)
  +h12 = K.bool.and_l(p1 && p2, p3, h13)
  +h3 = K.bool.and_r(p1 && p2, p3, h13)
  +h1 = K.bool.and_l(p1, p2, h12)
  +h2 = K.bool.and_r(p1, p2, h12)
  fn(K.bool.not_t(U32.is_zero(p), h1), up.cl_u32_eq_ok(Hp.Tg(m, p), tg, h2), K.bool.not_t(Hp.Fl(m, p, Mc.F.build()), h3), h4, h5)

def up.cl_vmask_of_not_build(+m: Cr.Cir.Cells, +c: U32, +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}) ->
  {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}:
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}
  {==}

def up.cl_view_con_elim(-f: Nat, -x: Hp.Cx, -m: Cr.Cir.Cells, -c: U32, -d: Nat, -t: Bk.Term,
  p: (&h:Bk.Term -> &tl:Bk.Term ->
    {t == Hp.V.con(h, tl) : Bk.Term} &
    ({Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{h} : Maybe<&2, Bk.Term>} &
      {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>})),
  -G: Type,
  fn: @+h: Bk.Term -> @+tl: Bk.Term ->
    @+et: {t == Hp.V.con(h, tl) : Bk.Term} ->
    @+eh: {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{h} : Maybe<&2, Bk.Term>} ->
    @+etl: {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>} -> G) -> G:
  match p:
    case (+h, (+tl, (+et, (+eh, etl)))):
      fn(h, tl, et, eh, etl)

def up.cl_view_aux_elim(-f2: Nat, -x: Hp.Cx, -m: Cr.Cir.Cells, -c: U32, -d: Nat, -t: Bk.Term,
  p: {Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)) == True{} : Bool} &
    ({Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.aux.a(t) : Maybe<&2, Bk.Term>} &
      {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.aux.b(t) : Maybe<&2, Bk.Term>}),
  -G: Type,
  fn: @+hchk: {Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)) == True{} : Bool} ->
    @+ea: {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.aux.a(t) : Maybe<&2, Bk.Term>} ->
    @+eb: {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.aux.b(t) : Maybe<&2, Bk.Term>} -> G) -> G:
  match p:
    case (+hchk, (+ea, eb)):
      fn(hchk, ea, eb)

def up.cl_vtm_kid2(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hb2: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool}, -G: Type,
  fn: @+u: Bk.Term -> @+du: Nat -> @+eu: {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), du) == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G:
  +tg = Hp.Tg(m, c)
  K.bool.case(U32.is_eq(tg, 22),
    (@+u: Bk.Term -> @+du: Nat -> @+eu: {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), du) == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G,
    +h22 => k =>
      up.cl_view_con_elim(f, x, m, c, d, t, Hp.view.con(f, x, m, c, d, t, etm, up.cl_u32_eq_ok(tg, 22, h22)), G,
        +h => +_ => +_ => +eh => +_ => k(h, d, eh)),
    +hn22 => k =>
      K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22),
        (@+u: Bk.Term -> @+du: Nat -> @+eu: {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), du) == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G,
        +hcmp => k2 =>
          +em0 = up.cl_tg_19_21_mask0(tg, K.bool.and_l(U32.is_le(19, tg), U32.is_le(tg, 22), hcmp),
            K.bool.and_r(U32.is_le(19, tg), U32.is_le(tg, 22), hcmp), hn22)
          K.bool.tf((@+u: Bk.Term -> @+du: Nat -> @+eu: {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), du) == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G,
            (%em0 : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hb2))(k2),
        +hncmp => k2 =>
          +etg0 = Hp.view.tag(1n+f, x, m, c, d, t, etm)
          +etg = {(%hncmp : {Bool.pick(U32, _, 10, tg) == Hp.V.tag(t) : U32}; etg0) : {tg == Hp.V.tag(t) : U32}}
          +hd = K.bool.and_i(Bool.not(U32.is_eq(tg, 22)), Bool.not(False{} && Hp.V.has_aux(tg)),
            (%Equal.sym(Bool, U32.is_eq(tg, 22), False{}, hn22) : {Bool.not(_) == True{} : Bool}; {==}), {==})
          +hk2 = Hp.view.kid(f, x, m, c, d, 2n, t, etm, hb2, hd)
          +hb2t = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 1)), U32.is_zero(U32.and(Hs.Tbl.mask(tg), 1)), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 1)), Hp.V.tag(t), tg, Equal.sym(U32, tg, Hp.V.tag(t), etg)), hb2)
          up.cl_vkid_some2(t, hb2t, G, +u => +eu =>
            k2(u, Nat.add(d, Hs.Tbl.bind(tg, 2n)),
              Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(tg, 2n))),
                Hp.V.kid(t, 2n), Some{u}, hk2, eu))))(k))(fn)

def up.cl_vtm_kid3_direct(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hb3: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool},
  +hna: {Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool}, -G: Type,
  fn: @+u: Bk.Term -> @+du: Nat -> @+eu: {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), du) == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G:
  +tg = Hp.Tg(m, c)
  K.bool.case(U32.is_eq(tg, 22),
    (@+u: Bk.Term -> @+du: Nat -> @+eu: {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), du) == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G,
    +h22 => k =>
      up.cl_view_con_elim(f, x, m, c, d, t, Hp.view.con(f, x, m, c, d, t, etm, up.cl_u32_eq_ok(tg, 22, h22)), G,
        +_ => +tl => +_ => +_ => +etl => k(tl, d, etl)),
    +hn22 => k =>
      K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22),
        (@+u: Bk.Term -> @+du: Nat -> @+eu: {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), du) == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G,
        +hcmp => k2 =>
          +em0 = up.cl_tg_19_21_mask0(tg, K.bool.and_l(U32.is_le(19, tg), U32.is_le(tg, 22), hcmp),
            K.bool.and_r(U32.is_le(19, tg), U32.is_le(tg, 22), hcmp), hn22)
          K.bool.tf((@+u: Bk.Term -> @+du: Nat -> @+eu: {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), du) == Some{u} : Maybe<&2, Bk.Term>} -> G) -> G,
            (%em0 : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hb3))(k2),
        +hncmp => k2 =>
          +etg0 = Hp.view.tag(1n+f, x, m, c, d, t, etm)
          +etg = {(%hncmp : {Bool.pick(U32, _, 10, tg) == Hp.V.tag(t) : U32}; etg0) : {tg == Hp.V.tag(t) : U32}}
          +hd = K.bool.and_i(Bool.not(U32.is_eq(tg, 22)), Bool.not(True{} && Hp.V.has_aux(tg)),
            (%Equal.sym(Bool, U32.is_eq(tg, 22), False{}, hn22) : {Bool.not(_) == True{} : Bool}; {==}),
            (%Equal.sym(Bool, Hp.V.has_aux(tg), False{}, hna) : {Bool.not(_) == True{} : Bool}; {==}))
          +hk3 = Hp.view.kid(f, x, m, c, d, 3n, t, etm, hb3, hd)
          +hb3t = Equal.trans(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 2)), U32.is_zero(U32.and(Hs.Tbl.mask(tg), 2)), False{},
            Equal.cong(U32, Bool, z => U32.is_zero(U32.and(Hs.Tbl.mask(z), 2)), Hp.V.tag(t), tg, Equal.sym(U32, tg, Hp.V.tag(t), etg)), hb3)
          +hnat = Equal.trans(Bool, Hp.V.has_aux(Hp.V.tag(t)), Hp.V.has_aux(tg), False{},
            Equal.cong(U32, Bool, z => Hp.V.has_aux(z), Hp.V.tag(t), tg, Equal.sym(U32, tg, Hp.V.tag(t), etg)), hna)
          up.cl_vkid_some3(t, hb3t, hnat, G, +u => +eu =>
            k2(u, Nat.add(d, Hs.Tbl.bind(tg, 3n)),
              Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(tg, 3n))),
                Hp.V.kid(t, 3n), Some{u}, hk3, eu))))(k))(fn)

def up.cl_vtm_aux_kids(+f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(2n+f2, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +ha: {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool}, -G: Type,
  fn: @+p: U32 -> @+ep: {Hp.Fd(3n, m, c) == p : U32} ->
    @+hchk: {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool} ->
    @+emk: {Hp.V.mask(m, p) == 3 : U32} ->
    @+hlt: {U32.is_lt(Hp.Tg(m, p), 25) == True{} : Bool} ->
    @+ua: Bk.Term -> @+da: Nat -> @+eua: {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), da) == Some{ua} : Maybe<&2, Bk.Term>} ->
    @+ub: Bk.Term -> @+eub: {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d) == Some{ub} : Maybe<&2, Bk.Term>} -> G) -> G:
  +tg = Hp.Tg(m, c)
  +etg0 = Hp.view.tag(2n+f2, x, m, c, d, t, etm)
  +etg = Equal.trans(U32, tg, Hp.V.tag.of(tg), Hp.V.tag(t), Equal.sym(U32, Hp.V.tag.of(tg), tg, up.cl_tg_has_aux_is_raw(tg, ha)), etg0)
  +hat = Equal.trans(Bool, Hp.V.has_aux(Hp.V.tag(t)), Hp.V.has_aux(tg), True{},
    Equal.cong(U32, Bool, z => Hp.V.has_aux(z), Hp.V.tag(t), tg, Equal.sym(U32, tg, Hp.V.tag(t), etg)), ha)
  up.cl_view_aux_elim(f2, x, m, c, d, t, Hp.view.aux(f2, x, m, c, d, t, etm, ha), G,
    +hchk => +ea => +eb =>
      +p = Hp.Fd(3n, m, c)
      up.cl_aux_chk_elim(m, p, Hp.V.aux.tag(t), hchk, G, +_ => +etgp => +hnbp => +_ => +_ =>
        +emkp = Equal.trans(U32, Hp.V.mask(m, p), Hs.Tbl.mask(Hp.Tg(m, p)), 3,
          up.cl_vmask_of_not_build(m, p, hnbp),
          Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m, p)), Hs.Tbl.mask(Hp.V.aux.tag(t)), 3,
            Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, p), Hp.V.aux.tag(t), etgp), up.cl_vaux_tag_mask3(t)))
        +hltp = Equal.trans(Bool, U32.is_lt(Hp.Tg(m, p), 25), U32.is_lt(Hp.V.aux.tag(t), 25), True{},
          Equal.cong(U32, Bool, z => U32.is_lt(z, 25), Hp.Tg(m, p), Hp.V.aux.tag(t), etgp), up.cl_vaux_tag_lt25(t))
        up.cl_vaux_some(t, hat, G, +ua => +ub => +eua0 => +eub0 =>
          fn(p, {==}, hchk, emkp, hltp, ua, Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)),
            Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))),
              Hp.V.aux.a(t), Some{ua}, ea, eua0),
            ub, Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d), Hp.V.aux.b(t), Some{ub}, eb, eub0)))))

def up.cl_vcells_more(+g: Nat, +h: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.cells(Nat.add(g, h), m, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      up.cl_none_ne_some(Bk.Term, {Hp.V.cells(h, m, c) == [] : List<&2, U32>}, t, etm)
    case 1n:
      +hnb = up.cl_chk_not_build(x, m, c, d, t, Hp.view.chk(1n, x, m, c, d, t, etm))
      +emk = up.cl_vmask_of_not_build(m, c, hnb)
      +tmk = Hs.Tbl.mask(Hp.Tg(m, c))
      +hb1 : {U32.is_zero(U32.and(tmk, 1)) == True{} : Bool} =
        K.bool.case(U32.is_zero(U32.and(tmk, 1)), {U32.is_zero(U32.and(tmk, 1)) == True{} : Bool},
          +hz => hz,
          +hnz => up.cl_vtm_kid2(0n, x, m, c, d, t, etm, hnz, {U32.is_zero(U32.and(tmk, 1)) == True{} : Bool},
            +u => +_ => +eu => up.cl_none_ne_some(Bk.Term, {U32.is_zero(U32.and(tmk, 1)) == True{} : Bool}, u, eu)))
      +hb2 : {U32.is_zero(U32.and(tmk, 2)) == True{} : Bool} =
        K.bool.case(U32.is_zero(U32.and(tmk, 2)), {U32.is_zero(U32.and(tmk, 2)) == True{} : Bool},
          +hz => hz,
          +hnz => K.bool.case(Hp.V.has_aux(Hp.Tg(m, c)), {U32.is_zero(U32.and(tmk, 2)) == True{} : Bool},
            +ha => Empty.absurd({U32.is_zero(U32.and(tmk, 2)) == True{} : Bool}, Hp.view.aux_deep(x, m, c, d, t, etm, ha)),
            +hna => up.cl_vtm_kid3_direct(0n, x, m, c, d, t, etm, hnz, hna, {U32.is_zero(U32.and(tmk, 2)) == True{} : Bool},
              +u => +_ => +eu => up.cl_none_ne_some(Bk.Term, {U32.is_zero(U32.and(tmk, 2)) == True{} : Bool}, u, eu))))
      %Equal.sym(U32, Hp.V.mask(m, c), tmk, emk) :
        {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(h, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(h, m, Hp.Fd(3n, m, c)), []))} ==
         Con{c, Hp.V.app(U32.and(_, 1), [], Hp.V.app(U32.and(_, 2), [], []))} : List<&2, U32>}
      %Equal.sym(Bool, U32.is_zero(U32.and(tmk, 1)), True{}, hb1) :
        {Con{c, Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(tmk, 2), Hp.V.cells(h, m, Hp.Fd(3n, m, c)), []),
          List.append(&2, U32, Hp.V.cells(h, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(tmk, 2), Hp.V.cells(h, m, Hp.Fd(3n, m, c)), [])))} ==
         Con{c, Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(tmk, 2), [], []), Hp.V.app(U32.and(tmk, 2), [], []))} : List<&2, U32>}
      %Equal.sym(Bool, U32.is_zero(U32.and(tmk, 2)), True{}, hb2) :
        {Con{c, Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(h, m, Hp.Fd(3n, m, c)), []))} ==
         Con{c, Bool.pick(List<&2, U32>, _, [], [])} : List<&2, U32>}
      {==}
    case 2n+f2:
      +f : Nat = 1n+f2
      +hnb = up.cl_chk_not_build(x, m, c, d, t, Hp.view.chk(2n+f2, x, m, c, d, t, etm))
      +emk = up.cl_vmask_of_not_build(m, c, hnb)
      +tmk = Hs.Tbl.mask(Hp.Tg(m, c))
      +ec3 = K.bool.case(U32.is_zero(U32.and(tmk, 2)),
        {Hp.V.app(U32.and(tmk, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), []) == Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []) : List<&2, U32>},
        +hz =>
          %Equal.sym(Bool, U32.is_zero(U32.and(tmk, 2)), True{}, hz) :
            {Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), [])) ==
             Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])) : List<&2, U32>}
          {==},
        +hnz =>
          K.bool.case(Hp.V.has_aux(Hp.Tg(m, c)),
            {Hp.V.app(U32.and(tmk, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), []) == Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []) : List<&2, U32>},
            +ha =>
              up.cl_vtm_aux_kids(f2, x, m, c, d, t, etm, ha,
                {Hp.V.app(U32.and(tmk, 2), Hp.V.cells(Nat.add(1n+f2, h), m, Hp.Fd(3n, m, c)), []) == Hp.V.app(U32.and(tmk, 2), Hp.V.cells(1n+f2, m, Hp.Fd(3n, m, c)), []) : List<&2, U32>},
                +p => +ep => +_ => +emkp => +_ => +ua => +da => +eua => +ub => +eub =>
                  +eca = up.cl_vcells_more(f2, h, x, m, Hp.Fd(2n, m, p), da, ua, eua)
                  +ecb = up.cl_vcells_more(f2, h, x, m, Hp.Fd(3n, m, p), d, ub, eub)
                  +ep_eq = {(%Equal.sym(U32, Hp.V.mask(m, p), 3, emkp) :
                    {Con{p, Hp.V.app(U32.and(_, 1), Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(2n, m, p)),
                      Hp.V.app(U32.and(_, 2), Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(3n, m, p)), []))} ==
                     Con{p, Hp.V.app(U32.and(_, 1), Hp.V.cells(f2, m, Hp.Fd(2n, m, p)),
                      Hp.V.app(U32.and(_, 2), Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []))} : List<&2, U32>};
                    (%Equal.sym(List<&2, U32>, Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(2n, m, p)), Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), eca) :
                      {Con{p, List.append(&2, U32, _, List.append(&2, U32, Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(3n, m, p)), []))} ==
                       Con{p, List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []))} : List<&2, U32>};
                    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{p, List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), List.append(&2, U32, z, []))},
                      Hp.V.cells(Nat.add(f2, h), m, Hp.Fd(3n, m, p)), Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), ecb))) :
                    {Hp.V.cells(1n+Nat.add(f2, h), m, p) == Hp.V.cells(1n+f2, m, p) : List<&2, U32>}}
                  %Equal.sym(U32, Hp.Fd(3n, m, c), p, ep) :
                    {Hp.V.app(U32.and(tmk, 2), Hp.V.cells(1n+Nat.add(f2, h), m, _), []) == Hp.V.app(U32.and(tmk, 2), Hp.V.cells(1n+f2, m, _), []) : List<&2, U32>}
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(tmk, 2), z, []),
                    Hp.V.cells(1n+Nat.add(f2, h), m, p), Hp.V.cells(1n+f2, m, p), ep_eq)),
            +hna =>
              up.cl_vtm_kid3_direct(f, x, m, c, d, t, etm, hnz, hna,
                {Hp.V.app(U32.and(tmk, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), []) == Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []) : List<&2, U32>},
                +u => +du => +eu =>
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(tmk, 2), z, []),
                    Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
                    up.cl_vcells_more(1n+f2, h, x, m, Hp.Fd(3n, m, c), du, u, eu)))))
      +r3_a = Hp.V.app(U32.and(tmk, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), [])
      +r3_b = Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])
      +ec2 = K.bool.case(U32.is_zero(U32.and(tmk, 1)),
        {Hp.V.app(U32.and(tmk, 1), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)), r3_a) == Hp.V.app(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_b) : List<&2, U32>},
        +hz =>
          %Equal.sym(Bool, U32.is_zero(U32.and(tmk, 1)), True{}, hz) :
            {Bool.pick(List<&2, U32>, _, r3_a, List.append(&2, U32, Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)), r3_a)) ==
             Bool.pick(List<&2, U32>, _, r3_b, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_b)) : List<&2, U32>}
          ec3,
        +hnz =>
          up.cl_vtm_kid2(f, x, m, c, d, t, etm, hnz,
            {Hp.V.app(U32.and(tmk, 1), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)), r3_a) == Hp.V.app(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_b) : List<&2, U32>},
            +u => +du => +eu =>
              +ec = up.cl_vcells_more(1n+f2, h, x, m, Hp.Fd(2n, m, c), du, u, eu)
              %Equal.sym(List<&2, U32>, Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), ec) :
                {Hp.V.app(U32.and(tmk, 1), _, r3_a) == Hp.V.app(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_b) : List<&2, U32>}
              Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), z), r3_a, r3_b, ec3)))
      %Equal.sym(U32, Hp.V.mask(m, c), tmk, emk) :
        {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), []))} ==
         Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.V.app(U32.and(tmk, 1), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)), r3_a),
        Hp.V.app(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_b), ec2)

def up.cl_all_in_app_l(+xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(xs, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +ha = K.bool.and_l(Hp.V.in(x, st, L, a), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, a), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h)
      K.bool.and_i(Hp.V.in(x, st, L, a), Hp.V.all.in(rest, x, st, L), ha, up.cl_all_in_app_l(rest, ys, x, st, L, hr))

def up.cl_all_in_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(ys, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+a, +rest}:
      up.cl_all_in_app_r(rest, ys, x, st, L, K.bool.and_r(Hp.V.in(x, st, L, a), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h))

def up.cl_all_in_vapp_l(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hz: {U32.is_zero(b) == False{} : Bool},
  +h: {Hp.V.all.in(Hp.V.app(b, xs, rest), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(xs, x, st, L) == True{} : Bool}:
  +h2 = {(%hz : {Hp.V.all.in(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), x, st, L) == True{} : Bool}; h) :
    {Hp.V.all.in(List.append(&2, U32, xs, rest), x, st, L) == True{} : Bool}}
  up.cl_all_in_app_l(xs, rest, x, st, L, h2)

def up.cl_all_in_vapp_r(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(Hp.V.app(b, xs, rest), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(rest, x, st, L) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {Hp.V.all.in(rest, x, st, L) == True{} : Bool},
    hz => (%hz : {Hp.V.all.in(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), x, st, L) == True{} : Bool}; h),
    hnz =>
      +h2 = {(%hnz : {Hp.V.all.in(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), x, st, L) == True{} : Bool}; h) :
        {Hp.V.all.in(List.append(&2, U32, xs, rest), x, st, L) == True{} : Bool}}
      up.cl_all_in_app_r(xs, rest, x, st, L, h2))

def up.cl_vcells_head_in(g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hpos: {Nat.is_lt(0n, g) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.in(x, st, L, c) == True{} : Bool}:
  match g:
    case 0n:
      K.bool.ff({Hp.V.in(x, st, L, c) == True{} : Bool}, hpos)
    case 1n+f:
      +mk = Hp.V.mask(Lg.St.cells(st), c)
      K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), [])), x, st, L),
        hall)

def up.cl_kid_vcells_in.go(+g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +k: Nat,
  +hbit: {U32.is_zero(U32.and(Hp.V.mask(Lg.St.cells(st), c), Hp.V.bit(k))) == False{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(1n+g, Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  match k:
    case 2n:
      +m = Lg.St.cells(st)
      +mk = Hp.V.mask(m, c)
      +r2 = Hp.V.cells(g, m, Hp.Fd(2n, m, c))
      +r3 = Hp.V.cells(g, m, Hp.Fd(3n, m, c))
      +hrest = K.bool.and_r(Hp.V.in(x, st, L, c),
        Hp.V.all.in(Hp.V.app(U32.and(mk, 1), r2, Hp.V.app(U32.and(mk, 2), r3, [])), x, st, L), hall)
      up.cl_all_in_vapp_l(U32.and(mk, 1), r2, Hp.V.app(U32.and(mk, 2), r3, []), x, st, L, hbit, hrest)
    case 3n:
      +m = Lg.St.cells(st)
      +mk = Hp.V.mask(m, c)
      +r2 = Hp.V.cells(g, m, Hp.Fd(2n, m, c))
      +r3 = Hp.V.cells(g, m, Hp.Fd(3n, m, c))
      +hrest = K.bool.and_r(Hp.V.in(x, st, L, c),
        Hp.V.all.in(Hp.V.app(U32.and(mk, 1), r2, Hp.V.app(U32.and(mk, 2), r3, [])), x, st, L), hall)
      +h3 = up.cl_all_in_vapp_r(U32.and(mk, 1), r2, Hp.V.app(U32.and(mk, 2), r3, []), x, st, L, hrest)
      up.cl_all_in_vapp_l(U32.and(mk, 2), r3, [], x, st, L, hbit, h3)
    case 0n:
      +m = Lg.St.cells(st)
      +mk = Hp.V.mask(m, c)
      +hz0 = {(%Hs.mask.and_zero(mk) : {U32.is_zero(_) == False{} : Bool}; hbit) : {True{} == False{} : Bool}}
      K.bool.tf({Hp.V.all.in(Hp.V.cells(g, m, Hp.Fd(0n, m, c)), x, st, L) == True{} : Bool}, hz0)
    case 1n:
      +m = Lg.St.cells(st)
      +mk = Hp.V.mask(m, c)
      +hz1 = {(%Hs.mask.and_zero(mk) : {U32.is_zero(_) == False{} : Bool}; hbit) : {True{} == False{} : Bool}}
      K.bool.tf({Hp.V.all.in(Hp.V.cells(g, m, Hp.Fd(1n, m, c)), x, st, L) == True{} : Bool}, hz1)
    case 4n+p:
      +m = Lg.St.cells(st)
      +mk = Hp.V.mask(m, c)
      +hz4 = {(%Hs.mask.and_zero(mk) : {U32.is_zero(_) == False{} : Bool}; hbit) : {True{} == False{} : Bool}}
      K.bool.tf({Hp.V.all.in(Hp.V.cells(g, m, Hp.Fd(4n+p, m, c)), x, st, L) == True{} : Bool}, hz4)

def up.cl_kid_vrc.go(+g: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat,
  +htgnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
  +hbit: {U32.is_zero(U32.and(Hp.V.mask(m, c), Hp.V.bit(k))) == False{} : Bool},
  +hrc: {Hp.V.rc(1n+g, m, c, d) == True{} : Bool}) ->
  {Hp.V.rc(g, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == True{} : Bool}:
  match k:
    case 2n:
      +mk = Hp.V.mask(m, c)
      +p2 = Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(g, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))))
      +p3 = Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(g, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))
      +hbody = {(%htgnz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d), p2 && p3) == True{} : Bool}; hrc) :
        {p2 && p3 == True{} : Bool}}
      +hp2 = K.bool.and_l(p2, p3, hbody)
      up.cl_or_elim_f(U32.is_zero(U32.and(mk, 1)), Hp.V.rc(g, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), hbit, hp2)
    case 3n:
      +mk = Hp.V.mask(m, c)
      +p2 = Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(g, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))))
      +p3 = Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(g, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))
      +hbody = {(%htgnz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d), p2 && p3) == True{} : Bool}; hrc) :
        {p2 && p3 == True{} : Bool}}
      +hp3 = K.bool.and_r(p2, p3, hbody)
      up.cl_or_elim_f(U32.is_zero(U32.and(mk, 2)), Hp.V.rc(g, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), hbit, hp3)
    case 0n:
      +mk = Hp.V.mask(m, c)
      +hz0 = {(%Hs.mask.and_zero(mk) : {U32.is_zero(_) == False{} : Bool}; hbit) : {True{} == False{} : Bool}}
      K.bool.tf({Hp.V.rc(g, m, Hp.Fd(0n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 0n))) == True{} : Bool}, hz0)
    case 1n:
      +mk = Hp.V.mask(m, c)
      +hz1 = {(%Hs.mask.and_zero(mk) : {U32.is_zero(_) == False{} : Bool}; hbit) : {True{} == False{} : Bool}}
      K.bool.tf({Hp.V.rc(g, m, Hp.Fd(1n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 1n))) == True{} : Bool}, hz1)
    case 4n+p:
      +mk = Hp.V.mask(m, c)
      +hz4 = {(%Hs.mask.and_zero(mk) : {U32.is_zero(_) == False{} : Bool}; hbit) : {True{} == False{} : Bool}}
      K.bool.tf({Hp.V.rc(g, m, Hp.Fd(4n+p, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n+p))) == True{} : Bool}, hz4)

def up.cl_kid_held_rc.aux(g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term, +k: Nat, +u: Bk.Term, +dk: Nat,
  +eg: {U32.to_nat(Lg.St.next(st)) == g : Nat},
  +eat: {Hp.V.tm(g, x, Lg.St.cells(st), c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +hrc: {Hp.V.rc(g, Lg.St.cells(st), c, 0n) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(st), c) == Hp.V.tag(t) : U32},
  +htgnz: {U32.is_zero(Hp.V.tag(t)) == False{} : Bool},
  +hbit_t: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))) == False{} : Bool},
  +hd_t: {Bool.not(U32.is_eq(Hp.V.tag(t), Mc.T.con())) && Bool.not(Nat.is_eq(k, 3n) && Hp.V.has_aux(Hp.V.tag(t))) == True{} : Bool},
  +ekid: {Hp.V.kid(t, k) == Some{u} : Maybe<&2, Bk.Term>},
  +edk: {Hs.Tbl.bind(Hp.V.tag(t), k) == dk : Nat}) ->
  {Hp.V.Held(x, st, L, Hp.Fd(k, Lg.St.cells(st), c), dk, u) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c), dk) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  match g:
    case 0n:
      Empty.absurd(
        {Hp.V.Held(x, st, L, Hp.Fd(k, Lg.St.cells(st), c), dk, u) &&
          Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c), dk) &&
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c)), x, st, L) == True{} : Bool},
        (%eat : K.maybe.T(Bk.Term, _); Unit{}))
    case 1n++f:
      +m = Lg.St.cells(st)
      +kid = Hp.Fd(k, m, c)
      +hchk = Hp.view.chk(1n+f, x, m, c, 0n, t, eat)
      +hnb = up.cl_chk_not_build(x, m, c, 0n, t, hchk)
      +emk = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), Hs.Tbl.mask(Hp.V.tag(t)),
        up.cl_vmask_of_not_build(m, c, hnb), Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), Hp.V.tag(t), etg))
      +hbit_tg = {(%Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(_), Hp.V.bit(k))) == False{} : Bool}; hbit_t) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))) == False{} : Bool}}
      +hd_tg = {(%Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg) :
        {Bool.not(U32.is_eq(_, Mc.T.con())) && Bool.not(Nat.is_eq(k, 3n) && Hp.V.has_aux(_)) == True{} : Bool}; hd_t) :
        {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(k, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool}}
      +hbit_mk = {(%Equal.sym(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.V.tag(t)), emk) :
        {U32.is_zero(U32.and(_, Hp.V.bit(k))) == False{} : Bool}; hbit_t) :
        {U32.is_zero(U32.and(Hp.V.mask(m, c), Hp.V.bit(k))) == False{} : Bool}}
      +htgnz_c = {(%Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg) : {U32.is_zero(_) == False{} : Bool}; htgnz) :
        {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool}}
      +ebind = Equal.trans(Nat, Hs.Tbl.bind(Hp.Tg(m, c), k), Hs.Tbl.bind(Hp.V.tag(t), k), dk,
        Equal.cong(U32, Nat, z => Hs.Tbl.bind(z, k), Hp.Tg(m, c), Hp.V.tag(t), etg), edk)
      +ekid_f = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, kid, dk),
        Hp.V.tm(f, x, m, kid, Hs.Tbl.bind(Hp.Tg(m, c), k)), Some{u},
        Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(f, x, m, kid, z), dk, Hs.Tbl.bind(Hp.Tg(m, c), k),
          Equal.sym(Nat, Hs.Tbl.bind(Hp.Tg(m, c), k), dk, ebind)),
        Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, kid, Hs.Tbl.bind(Hp.Tg(m, c), k)), Hp.V.kid(t, k), Some{u},
          Hp.view.kid(f, x, m, c, 0n, k, t, eat, hbit_tg, hd_tg), ekid))
      +ef1 = up.cl_add_comm(f, 1n)
      +ekid_1 = {(%ef1 : {Hp.V.tm(_, x, m, kid, dk) == Some{u} : Maybe<&2, Bk.Term>};
        Hp.view.more(f, 1n, x, m, kid, dk, u, ekid_f)) : {Hp.V.tm(1n+f, x, m, kid, dk) == Some{u} : Maybe<&2, Bk.Term>}}
      +hrc_f = {(%ebind : {Hp.V.rc(f, m, kid, _) == True{} : Bool}; up.cl_kid_vrc.go(f, m, c, 0n, k, htgnz_c, hbit_mk, hrc)) :
        {Hp.V.rc(f, m, kid, dk) == True{} : Bool}}
      +hrc_1 = {(%ef1 : {Hp.V.rc(_, m, kid, dk) == True{} : Bool};
        Hp.view.rc_more(f, 1n, m, kid, dk, hrc_f)) : {Hp.V.rc(1n+f, m, kid, dk) == True{} : Bool}}
      +hcells_f = up.cl_kid_vcells_in.go(f, x, st, L, c, k, hbit_mk, hall)
      +ecells_1 = {(%ef1 : {Hp.V.cells(_, m, kid) == Hp.V.cells(f, m, kid) : List<&2, U32>};
        up.cl_vcells_more(f, 1n, x, m, kid, dk, u, ekid_f)) : {Hp.V.cells(1n+f, m, kid) == Hp.V.cells(f, m, kid) : List<&2, U32>}}
      +hcells_1 = {(%Equal.sym(List<&2, U32>, Hp.V.cells(1n+f, m, kid), Hp.V.cells(f, m, kid), ecells_1) :
        {Hp.V.all.in(_, x, st, L) == True{} : Bool}; hcells_f) :
        {Hp.V.all.in(Hp.V.cells(1n+f, m, kid), x, st, L) == True{} : Bool}}
      +hkin = up.cl_vcells_head_in(1n+f, x, st, L, kid, {==}, hcells_1)
      +his = up.cl_v_is_of_some(Hp.V.tm(1n+f, x, m, kid, dk), u, ekid_1)
      %Equal.sym(Nat, U32.to_nat(Lg.St.next(st)), 1n+f, eg) :
        {Hp.V.in(x, st, L, kid) && Hp.V.is(Hp.V.tm(_, x, m, kid, dk), u) && Hp.V.rc(_, m, kid, dk) &&
          Hp.V.all.in(Hp.V.cells(_, m, kid), x, st, L) == True{} : Bool}
      K.bool.and_i(Hp.V.in(x, st, L, kid) && Hp.V.is(Hp.V.tm(1n+f, x, m, kid, dk), u) && Hp.V.rc(1n+f, m, kid, dk),
        Hp.V.all.in(Hp.V.cells(1n+f, m, kid), x, st, L),
        K.bool.and_i(Hp.V.in(x, st, L, kid) && Hp.V.is(Hp.V.tm(1n+f, x, m, kid, dk), u), Hp.V.rc(1n+f, m, kid, dk),
          K.bool.and_i(Hp.V.in(x, st, L, kid), Hp.V.is(Hp.V.tm(1n+f, x, m, kid, dk), u), hkin, his), hrc_1), hcells_1)


# In-function states (from routines/walk.bend)


def up.wr_reg(M: Cr.Cir.State, +RS: List<&2, U32>, +k: Nat) -> {Lg.Reg(R.Regs.with(M, RS), k) == List.get(&2, U32, RS, k) : Maybe<&2, U32>}:
  match M:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.wr_g(+in_func: Bool, M: Cr.Cir.State, +RS: List<&2, U32>, +k: Nat) ->
  {Cr.Cir.eval.in(in_func, Mc.M.g(k), R.Regs.with(M, RS)) == List.get(&2, U32, RS, k) : Maybe<&2, U32>}:
  match M:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.wr_set(M: Cr.Cir.State, +RS: List<&2, U32>, +r: Nat, +v: U32) ->
  {Lg.St.set(R.Regs.with(M, RS), r, v) == R.Regs.with(M, List.set(&2, U32, RS, r, v)) : Cr.Cir.State}:
  match M:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.wr_nregs(M: Cr.Cir.State, +RS: List<&2, U32>) -> {Lg.St.nregs(R.Regs.with(M, RS)) == List.length(&2, U32, RS) : Nat}:
  match M:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.wr_regs(M: Cr.Cir.State, +RS: List<&2, U32>) -> {Lg.St.regs(R.Regs.with(M, RS)) == RS : List<&2, U32>}:
  match M:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.wr_store(M: Cr.Cir.State, +RS: List<&2, U32>, +k: Nat, +c: U32, +v: U32) ->
  {Lg.St.store(R.Regs.with(M, RS), k, c, v) == R.Regs.with(Lg.St.store(M, k, c, v), RS) : Cr.Cir.State}:
  match M:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.set_wr(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +r: Nat, +e: Cr.Cir.Expr, +rest: Cr.Cir.Stmt,
  M: Cr.Cir.State, +RS: List<&2, U32>, +b: Nat, -Q: Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval.in(in_func, e, R.Regs.with(M, RS)) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, List.length(&2, U32, RS)) == True{} : Bool},
  t: Lg.Tot.go(funcs, in_func, rest, R.Regs.with(M, List.set(&2, U32, RS, r, v)), b, Q, Lg.No)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{r, e}, rest}, R.Regs.with(M, RS), b, Q, Lg.No):
  match M:
    case Cr.Cir.State{_, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      up.tot_set_seq(funcs, in_func, r, e, rest, Cr.Cir.State{RS, cells, free, next, first, image, pages, limit, input, out, outn},
        b, Q, Lg.No, v, he, hr, t)

def up.many_cons(+in_func: Bool, +e: Cr.Cir.Expr, +rest: List<&2, Cr.Cir.Expr>, +st: Cr.Cir.State, +v: U32, +vs: List<&2, U32>,
  +he: {Cr.Cir.eval.in(in_func, e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Cr.Cir.eval.many(in_func, rest, st) == Some{vs} : Maybe<&2, List<&2, U32>>}) ->
  {Cr.Cir.eval.many(in_func, Con{e, rest}, st) == Some{Con{v, vs}} : Maybe<&2, List<&2, U32>>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, e, st), Some{v}, he) :
    {Cr.Cir.eval.many.cons(_, Cr.Cir.eval.many(in_func, rest, st)) == Some{Con{v, vs}} : Maybe<&2, List<&2, U32>>}
  %Equal.sym(Maybe<&2, List<&2, U32>>, Cr.Cir.eval.many(in_func, rest, st), Some{vs}, hr) :
    {Cr.Cir.eval.many.cons(Some{v}, _) == Some{Con{v, vs}} : Maybe<&2, List<&2, U32>>}
  {==}

def up.gss(+X: List<&2, U32>, +r: Nat, +v: U32, +hl: {List.length(&2, U32, X) == 55n : Nat}, +hr: {Nat.is_lt(r, 55n) == True{} : Bool}) ->
  {List.get(&2, U32, List.set(&2, U32, X, r, v), r) == Some{v} : Maybe<&2, U32>}:
  up.list_get_set_same(U32, X, r, v,
    (%Equal.sym(Nat, List.length(&2, U32, X), 55n, hl) : {Nat.is_lt(r, _) == True{} : Bool}; hr))

def up.gso(+X: List<&2, U32>, +r: Nat, +q: Nat, +v: U32, +y: Maybe<&2, U32>, +hn: {Nat.is_eq(r, q) == False{} : Bool},
  +h: {List.get(&2, U32, X, q) == y : Maybe<&2, U32>}) ->
  {List.get(&2, U32, List.set(&2, U32, X, r, v), q) == y : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, List.get(&2, U32, List.set(&2, U32, X, r, v), q), List.get(&2, U32, X, q), y,
    up.list_get_set_other(U32, X, r, q, v, hn), h)

def up.set_wr1(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +r: Nat, +e: Cr.Cir.Expr,
  M: Cr.Cir.State, +RS: List<&2, U32>, +b: Nat, -Q: Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval.in(in_func, e, R.Regs.with(M, RS)) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, List.length(&2, U32, RS)) == True{} : Bool},
  q: Q(R.Regs.with(M, List.set(&2, U32, RS, r, v)))) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.set{r, e}, R.Regs.with(M, RS), b, Q, Lg.No):
  match M:
    case Cr.Cir.State{_, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      up.tot_set(funcs, in_func, r, e, Cr.Cir.State{RS, cells, free, next, first, image, pages, limit, input, out, outn},
        b, Q, Lg.No, v, he, hr, q)

def up.wr_sreg(M: Cr.Cir.State, +RS: List<&2, U32>, +k: Nat) ->
  {Lg.St.reg(R.Regs.with(M, RS), k) == Maybe.default(&2, U32, List.get(&2, U32, RS, k), 0) : U32}:
  match M:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}


# =============================================================================
# Section 4: unpack.spec
# =============================================================================

# The function
# ------------

def up.fail() -> Cr.Cir.Stmt:
  Mc.M.set(1n, Mc.M.c(1))

def up.c_tup() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(2n, Mc.M.q(Mc.M.g(0n))),
    Mc.M.set(3n, Mc.M.f(2n, Mc.M.g(0n))),
    Mc.M.inc(3n),
    Mc.M.set(4n, Mc.M.f(3n, Mc.M.g(0n))),
    Mc.M.inc(4n),
    Mc.M.set(1n, Mc.M.c(2))])

def up.c_word() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(2n, Mc.M.c(1)),
    Mc.M.set(5n, Mc.M.f(2n, Mc.M.g(0n))),
    Mc.M.set(6n, Mc.M.f(3n, Mc.M.g(0n))),
    Mc.M.if(Mc.M.eq(Mc.M.g(5n), Mc.M.c(0)), Mc.M.do([
      Mc.M.set(3n, Mc.M.c(Mc.I.lab(Mc.N.wnil()))),
      Mc.M.set(4n, Mc.M.c(Mc.I.lab(Mc.N.unit())))]),
    Mc.M.do([
      Mc.M.set(3n, Mc.M.c(Mc.I.lab(Mc.N.wcon()))),
      Mc.M.set(5n, Mc.M.sub(Mc.M.g(5n), Mc.M.c(1))),
      Mc.M.if(Mc.M.eq(Mc.M.g(5n), Mc.M.c(0)), Mc.M.set(4n, Mc.M.c(Mc.I.wnil())),
        Mc.M.if(Mc.M.eq(Mc.M.g(5n), Mc.M.c(8)), Mc.M.set(4n, Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.shr(Mc.M.g(6n), Mc.M.c(1)))),
          Mc.M.make(4n, Mc.M.c(Mc.M.h.word()), Mc.M.g(5n), Mc.M.shr(Mc.M.g(6n), Mc.M.c(1))))),
      Mc.M.make(5n, Mc.M.c(842), Mc.M.g(4n), Mc.M.c(Mc.I.lab(Mc.N.unit()))),
      Mc.M.make(4n, Mc.M.c(842), Mc.M.pick(Mc.M.and(Mc.M.g(6n), Mc.M.c(1)), Mc.M.c(Mc.I.true()), Mc.M.c(Mc.I.false())), Mc.M.g(5n))])),
    Mc.M.set(1n, Mc.M.c(2))])

def up.c_u32() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(2n, Mc.M.c(1)),
    Mc.M.set(3n, Mc.M.c(Mc.I.lab(Mc.N.u32()))),
    Mc.M.make(5n, Mc.M.c(Mc.M.h.word()), Mc.M.c(32), Mc.M.f(2n, Mc.M.g(0n))),
    Mc.M.make(4n, Mc.M.c(842), Mc.M.g(5n), Mc.M.c(Mc.I.lab(Mc.N.unit()))),
    Mc.M.set(1n, Mc.M.c(2))])

def up.c_nat() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(2n, Mc.M.c(1)),
    Mc.M.set(5n, Mc.M.f(2n, Mc.M.g(0n))),
    Mc.M.if(Mc.M.eq(Mc.M.g(5n), Mc.M.c(0)), Mc.M.do([
      Mc.M.set(3n, Mc.M.c(Mc.I.lab(Mc.N.zero()))),
      Mc.M.set(4n, Mc.M.c(Mc.I.lab(Mc.N.unit())))]),
    Mc.M.do([
      Mc.M.set(3n, Mc.M.c(Mc.I.lab(Mc.N.succ()))),
      Mc.M.set(5n, Mc.M.sub(Mc.M.g(5n), Mc.M.c(1))),
      Mc.M.if(Mc.M.eq(Mc.M.g(5n), Mc.M.c(0)), Mc.M.set(6n, Mc.M.c(Mc.I.zero())),
        Mc.M.make(6n, Mc.M.c(Mc.M.h.nat()), Mc.M.g(5n), Mc.M.c(0))),
      Mc.M.make(4n, Mc.M.c(842), Mc.M.g(6n), Mc.M.c(Mc.I.lab(Mc.N.unit())))])),
    Mc.M.set(1n, Mc.M.c(2))])

def up.c_con() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(2n, Mc.M.c(1)),
    Mc.M.set(3n, Mc.M.c(Mc.I.lab(Mc.N.con()))),
    Mc.M.set(5n, Mc.M.f(2n, Mc.M.g(0n))),
    Mc.M.inc(5n),
    Mc.M.set(6n, Mc.M.f(3n, Mc.M.g(0n))),
    Mc.M.inc(6n),
    Mc.M.make(4n, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.and(Mc.M.f(0n, Mc.M.g(6n)), Mc.M.c(Mc.F.data()))),
      Mc.M.shl(Mc.M.fv(Mc.M.g(6n)), Mc.M.c(13))), Mc.M.g(6n), Mc.M.c(Mc.I.lab(Mc.N.unit()))),
    Mc.M.set(6n, Mc.M.g(4n)),
    Mc.M.make(4n, Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(5n), Mc.M.g(6n), Mc.M.c(1))),
      Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(5n)), Mc.M.fv(Mc.M.g(6n))), Mc.M.c(13))), Mc.M.g(5n), Mc.M.g(6n)),
    Mc.M.set(1n, Mc.M.c(2))])

def up.cases() -> List<&2, Cr.Cir.Stmt>:
  [up.c_tup(), up.fail(), up.fail(), up.fail(), up.fail(), up.fail(), up.fail(), up.fail(), up.fail(),
    up.c_word(), up.c_u32(), up.c_nat(), up.c_con()]

def up.body() -> Cr.Cir.Stmt:
  Mc.M.switch(Mc.M.sub(Mc.M.tag(Mc.M.g(0n)), Mc.M.c(10)), up.cases(), up.fail())

def up.ret() -> List<&2, Cr.Cir.Expr>:
  [Mc.M.g(1n), Mc.M.g(2n), Mc.M.g(3n), Mc.M.g(4n)]

def up.fn_get(+extra: List<&2, Cr.Cir.Func>) ->
  {List.get(&2, Cr.Cir.Func, R.Funcs(extra), U32.to_nat(Mc.FN.unpack_pair())) == Some{Cr.Cir.Func{1n, 7n, up.body(), up.ret(), [0, 0, 0, 0]}} : Maybe<&2, Cr.Cir.Func>}:
  {==}

# The body's end and the law's end
# --------------------------------

# the body's end: ok, wb, ra, rb in the registers 1 to 4 (of 7); H with the
# parts as roots; L keeps its fields; at most 3 more cells
def up.B(+x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>, +L: List<&2, U32>, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +t: Bk.Term, +s2: Cr.Cir.State) -> Bool:
  R.Unpack.res(Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), t) &&
    Hp.H(x, R.Regs.with(s2, sv), L2, R.Unpack.rts(t, Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n), rs), fs, chs) &&
    Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(s2)) && Nat.is_le(List.length(&2, U32, L2), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L))) &&
    R.Hw(st, s2, Hp.Cx.fi(x), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L))) && Nat.is_le(R.Stat(s2), R.Stat(st)) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)) && Nat.is_eq(Lg.St.nregs(s2), 7n)

def up.Qb(+x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +t: Bk.Term, +s2: Cr.Cir.State) -> Type:
  &L2:List<&2, U32> -> {up.B(x, st, sv, L, L2, rs, fs, chs, t, s2) == True{} : Bool} &
    ({Lg.St.fixed(s2) == Lg.St.fixed(st) : Lg.St.Fixed} &
     ({Lg.St.out(s2) == Lg.St.out(st) : List<&2, Word(8n)>} & {Lg.St.outn(s2) == Lg.St.outn(st) : U32}))

def up.Post(+x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>, +L: List<&2, U32>, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +o1: Nat, +o2: Nat, +o3: Nat, +o4: Nat,
  +t: Bk.Term, +st2: Cr.Cir.State) -> Bool:
  R.Unpack.res(Lg.St.reg(st2, o1), Lg.St.reg(st2, o2), t) &&
    Hp.H(x, R.Regs.with(st2, sv), L2, R.Unpack.rts(t, Lg.St.reg(st2, o3), Lg.St.reg(st2, o4), rs), fs, chs) &&
    R.Kept(st, st2, L, [o1, o2, o3, o4]) && Nat.is_le(List.length(&2, U32, L2), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L))) &&
    R.Hw(st, st2, Hp.Cx.fi(x), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L))) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2))

# Facts of Unpack.outs
# --------------------

def up.not_t(a: Bool, +h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.bool.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def up.or_ff_l(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      K.bool.tf({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def up.or_ff_r(a: Bool, b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      K.bool.tf({b == False{} : Bool}, h)
    case False{}:
      h

def up.o_lts(+o1: Nat, +o2: Nat, +o3: Nat, +o4: Nat, +n: Nat,
  +ho: {R.Unpack.outs(o1, o2, o3, o4, n) == True{} : Bool}) ->
  {Nat.is_lt(o1, n) && Nat.is_lt(o2, n) && Nat.is_lt(o3, n) && Nat.is_lt(o4, n) == True{} : Bool}:
  +a = Nat.is_lt(o1, n) && Nat.is_lt(o2, n) && Nat.is_lt(o3, n) && Nat.is_lt(o4, n)
  K.bool.and_l(a, Bool.not(K.Has([o2, o3, o4], o1)),
    K.bool.and_l(a && Bool.not(K.Has([o2, o3, o4], o1)), Bool.not(K.Has([o3, o4], o2)),
      K.bool.and_l(a && Bool.not(K.Has([o2, o3, o4], o1)) && Bool.not(K.Has([o3, o4], o2)), Bool.not(Nat.is_eq(o3, o4)), ho)))

def up.o_lt(+o1: Nat, +o2: Nat, +o3: Nat, +o4: Nat, +n: Nat,
  +ho: {R.Unpack.outs(o1, o2, o3, o4, n) == True{} : Bool}) ->
  {Nat.is_lt(o1, n) == True{} : Bool} & ({Nat.is_lt(o2, n) == True{} : Bool} &
    ({Nat.is_lt(o3, n) == True{} : Bool} & {Nat.is_lt(o4, n) == True{} : Bool})):
  +h = up.o_lts(o1, o2, o3, o4, n, ho)
  +h3 = K.bool.and_l(Nat.is_lt(o1, n) && Nat.is_lt(o2, n) && Nat.is_lt(o3, n), Nat.is_lt(o4, n), h)
  +h2 = K.bool.and_l(Nat.is_lt(o1, n) && Nat.is_lt(o2, n), Nat.is_lt(o3, n), h3)
  (K.bool.and_l(Nat.is_lt(o1, n), Nat.is_lt(o2, n), h2), (K.bool.and_r(Nat.is_lt(o1, n), Nat.is_lt(o2, n), h2),
    (K.bool.and_r(Nat.is_lt(o1, n) && Nat.is_lt(o2, n), Nat.is_lt(o3, n), h3),
     K.bool.and_r(Nat.is_lt(o1, n) && Nat.is_lt(o2, n) && Nat.is_lt(o3, n), Nat.is_lt(o4, n), h))))

# the six inequalities, as Nat.is_eq(a, b) == False with a written before b
def up.o_ne(+o1: Nat, +o2: Nat, +o3: Nat, +o4: Nat, +n: Nat,
  +ho: {R.Unpack.outs(o1, o2, o3, o4, n) == True{} : Bool}) ->
  {Nat.is_eq(o1, o2) == False{} : Bool} & ({Nat.is_eq(o1, o3) == False{} : Bool} & ({Nat.is_eq(o1, o4) == False{} : Bool} &
    ({Nat.is_eq(o2, o3) == False{} : Bool} & ({Nat.is_eq(o2, o4) == False{} : Bool} & {Nat.is_eq(o3, o4) == False{} : Bool})))):
  +a = Nat.is_lt(o1, n) && Nat.is_lt(o2, n) && Nat.is_lt(o3, n) && Nat.is_lt(o4, n)
  +b1 = Bool.not(K.Has([o2, o3, o4], o1))
  +b2 = Bool.not(K.Has([o3, o4], o2))
  +b3 = Bool.not(Nat.is_eq(o3, o4))
  +h12 = K.bool.and_l(a && b1 && b2, b3, ho)
  +h1 = K.bool.and_l(a && b1, b2, h12)
  +n1 = up.not_t(K.Has([o2, o3, o4], o1), K.bool.and_r(a, b1, h1))
  +n2 = up.not_t(K.Has([o3, o4], o2), K.bool.and_r(a && b1, b2, h12))
  +n3 = up.not_t(Nat.is_eq(o3, o4), K.bool.and_r(a && b1 && b2, b3, ho))
  +e21 = up.or_ff_l(Nat.is_eq(o2, o1), K.Has([o3, o4], o1), n1)
  +r1 = up.or_ff_r(Nat.is_eq(o2, o1), K.Has([o3, o4], o1), n1)
  +e31 = up.or_ff_l(Nat.is_eq(o3, o1), K.Has([o4], o1), r1)
  +e41 = up.or_ff_l(Nat.is_eq(o4, o1), False{}, up.or_ff_r(Nat.is_eq(o3, o1), K.Has([o4], o1), r1))
  +e32 = up.or_ff_l(Nat.is_eq(o3, o2), K.Has([o4], o2), n2)
  +e42 = up.or_ff_l(Nat.is_eq(o4, o2), False{}, up.or_ff_r(Nat.is_eq(o3, o2), K.Has([o4], o2), n2))
  (up.nat_is_eq_sym_f(o2, o1, e21), (up.nat_is_eq_sym_f(o3, o1, e31), (up.nat_is_eq_sym_f(o4, o1, e41),
    (up.nat_is_eq_sym_f(o3, o2, e32), (up.nat_is_eq_sym_f(o4, o2, e42), n3)))))

# The return
# ----------

def up.reg7(+s: Cr.Cir.State, +k: Nat, +hn: {Nat.is_eq(Lg.St.nregs(s), 7n) == True{} : Bool},
  +hk: {Nat.is_lt(k, 7n) == True{} : Bool}) -> {Lg.Reg(s, k) == Some{Lg.St.reg(s, k)} : Maybe<&2, U32>}:
  +e = K.nat.is_eq_ok(Lg.St.nregs(s), 7n, hn)
  Lg.reg.some(s, k, (%Equal.sym(Nat, Lg.St.nregs(s), 7n, e) : {Nat.is_lt(k, _) == True{} : Bool}; hk))

def up.many4(+s: Cr.Cir.State, +hn: {Nat.is_eq(Lg.St.nregs(s), 7n) == True{} : Bool}) ->
  {Cr.Cir.eval.many(True{}, up.ret(), s) ==
    Some{[Lg.St.reg(s, 1n), Lg.St.reg(s, 2n), Lg.St.reg(s, 3n), Lg.St.reg(s, 4n)]} : Maybe<&2, List<&2, U32>>}:
  +r1 = Lg.St.reg(s, 1n)
  +r2 = Lg.St.reg(s, 2n)
  +r3 = Lg.St.reg(s, 3n)
  +r4 = Lg.St.reg(s, 4n)
  +m4 = up.many_cons(True{}, Mc.M.g(4n), [], s, r4, [], up.reg7(s, 4n, hn, {==}), {==})
  +m3 = up.many_cons(True{}, Mc.M.g(3n), [Mc.M.g(4n)], s, r3, [r4], up.reg7(s, 3n, hn, {==}), m4)
  +m2 = up.many_cons(True{}, Mc.M.g(2n), [Mc.M.g(3n), Mc.M.g(4n)], s, r2, [r3, r4], up.reg7(s, 2n, hn, {==}), m3)
  up.many_cons(True{}, Mc.M.g(1n), [Mc.M.g(2n), Mc.M.g(3n), Mc.M.g(4n)], s, r1, [r2, r3, r4], up.reg7(s, 1n, hn, {==}), m2)

def up.rset_step(m: Maybe<&2, List<&2, U32>>, +X: List<&2, U32>, +r: Nat, +v: U32, +hm: {m == Some{X} : Maybe<&2, List<&2, U32>>},
  +hr: {Nat.is_lt(r, List.length(&2, U32, X)) == True{} : Bool}) ->
  {Cr.Cir.regs.set_many.then(m, r, v) == Some{List.set(&2, U32, X, r, v)} : Maybe<&2, List<&2, U32>>}:
  %Equal.sym(Maybe<&2, List<&2, U32>>, m, Some{X}, hm) :
    {Cr.Cir.regs.set_many.then(_, r, v) == Some{List.set(&2, U32, X, r, v)} : Maybe<&2, List<&2, U32>>}
  %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, X)), True{}, hr) :
    {Cr.Cir.regs.set.if(_, X, r, v) == Some{List.set(&2, U32, X, r, v)} : Maybe<&2, List<&2, U32>>}
  {==}

def up.lt_set(+X: List<&2, U32>, +r: Nat, +v: U32, +q: Nat, +h: {Nat.is_lt(q, List.length(&2, U32, X)) == True{} : Bool}) ->
  {Nat.is_lt(q, List.length(&2, U32, List.set(&2, U32, X, r, v))) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, U32, List.set(&2, U32, X, r, v)), List.length(&2, U32, X), up.list_len_set(U32, X, r, v)) :
    {Nat.is_lt(q, _) == True{} : Bool}
  h

def up.S4(+X: List<&2, U32>, +o1: Nat, +o2: Nat, +o3: Nat, +o4: Nat, +v1: U32, +v2: U32, +v3: U32, +v4: U32) -> List<&2, U32>:
  List.set(&2, U32, List.set(&2, U32, List.set(&2, U32, List.set(&2, U32, X, o4, v4), o3, v3), o2, v2), o1, v1)

def up.has0(+ws: List<&2, Nat>, +r: Nat, +h: {K.Has(ws, r) == True{} : Bool}) -> {K.Has(ws, Nat.add(0n, r)) == True{} : Bool}:
  h

def up.ret_regs(+X: List<&2, U32>, +o1: Nat, +o2: Nat, +o3: Nat, +o4: Nat, +v1: U32, +v2: U32, +v3: U32, +v4: U32,
  +ho: {R.Unpack.outs(o1, o2, o3, o4, List.length(&2, U32, X)) == True{} : Bool},
  plt: {Nat.is_lt(o1, List.length(&2, U32, X)) == True{} : Bool} & ({Nat.is_lt(o2, List.length(&2, U32, X)) == True{} : Bool} &
    ({Nat.is_lt(o3, List.length(&2, U32, X)) == True{} : Bool} & {Nat.is_lt(o4, List.length(&2, U32, X)) == True{} : Bool})),
  pne: {Nat.is_eq(o1, o2) == False{} : Bool} & ({Nat.is_eq(o1, o3) == False{} : Bool} & ({Nat.is_eq(o1, o4) == False{} : Bool} &
    ({Nat.is_eq(o2, o3) == False{} : Bool} & ({Nat.is_eq(o2, o4) == False{} : Bool} & {Nat.is_eq(o3, o4) == False{} : Bool}))))) ->
  {Cr.Cir.regs.set_many(X, [o1, o2, o3, o4], [v1, v2, v3, v4]) == Some{up.S4(X, o1, o2, o3, o4, v1, v2, v3, v4)} : Maybe<&2, List<&2, U32>>} &
  ({List.get(&2, U32, up.S4(X, o1, o2, o3, o4, v1, v2, v3, v4), o1) == Some{v1} : Maybe<&2, U32>} &
   ({List.get(&2, U32, up.S4(X, o1, o2, o3, o4, v1, v2, v3, v4), o2) == Some{v2} : Maybe<&2, U32>} &
    ({List.get(&2, U32, up.S4(X, o1, o2, o3, o4, v1, v2, v3, v4), o3) == Some{v3} : Maybe<&2, U32>} &
     ({List.get(&2, U32, up.S4(X, o1, o2, o3, o4, v1, v2, v3, v4), o4) == Some{v4} : Maybe<&2, U32>} &
      {Lg.Regs.kept(X, up.S4(X, o1, o2, o3, o4, v1, v2, v3, v4), [o1, o2, o3, o4], 0n) == True{} : Bool})))):
  match plt pne:
    case Tuple{l10, Tuple{l20, Tuple{l30, l40}}} Tuple{n120, Tuple{n130, Tuple{n140, Tuple{n230, Tuple{n240, n340}}}}}:
      +l1 = l10
      +l2 = l20
      +l3 = l30
      +l4 = {l40 : {Nat.is_lt(o4, List.length(&2, U32, X)) == True{} : Bool}}
      +n12 = n120
      +n13 = n130
      +n14 = n140
      +n23 = n230
      +n24 = n240
      +n34 = {n340 : {Nat.is_eq(o3, o4) == False{} : Bool}}
      +ws : List<&2, Nat> = [o1, o2, o3, o4]
      +X1 = List.set(&2, U32, X, o4, v4)
      +X2 = List.set(&2, U32, X1, o3, v3)
      +X3 = List.set(&2, U32, X2, o2, v2)
      +e1 = up.rset_step(Some{X}, X, o4, v4, {==}, l4)
      +e2 = up.rset_step(Cr.Cir.regs.set_many(X, [o4], [v4]), X1, o3, v3, e1, up.lt_set(X, o4, v4, o3, l3))
      +e3 = up.rset_step(Cr.Cir.regs.set_many(X, [o3, o4], [v3, v4]), X2, o2, v2, e2,
        up.lt_set(X1, o3, v3, o2, up.lt_set(X, o4, v4, o2, l2)))
      +e4 = up.rset_step(Cr.Cir.regs.set_many(X, [o2, o3, o4], [v2, v3, v4]), X3, o1, v1, e3,
        up.lt_set(X2, o2, v2, o1, up.lt_set(X1, o3, v3, o1, up.lt_set(X, o4, v4, o1, l1))))
      +g1 = up.list_get_set_same(U32, X3, o1, v1, up.lt_set(X2, o2, v2, o1, up.lt_set(X1, o3, v3, o1, up.lt_set(X, o4, v4, o1, l1))))
      +g2 = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, List.set(&2, U32, X3, o1, v1), o2), List.get(&2, U32, X3, o2), Some{v2},
        up.list_get_set_other(U32, X3, o1, o2, v1, n12),
        up.list_get_set_same(U32, X2, o2, v2, up.lt_set(X1, o3, v3, o2, up.lt_set(X, o4, v4, o2, l2))))
      +g3 = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, List.set(&2, U32, X3, o1, v1), o3), List.get(&2, U32, X3, o3), Some{v3},
        up.list_get_set_other(U32, X3, o1, o3, v1, n13),
        Equal.trans(Maybe<&2, U32>, List.get(&2, U32, X3, o3), List.get(&2, U32, X2, o3), Some{v3},
          up.list_get_set_other(U32, X2, o2, o3, v2, n23),
          up.list_get_set_same(U32, X1, o3, v3, up.lt_set(X, o4, v4, o3, l3))))
      +g4 = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, List.set(&2, U32, X3, o1, v1), o4), List.get(&2, U32, X3, o4), Some{v4},
        up.list_get_set_other(U32, X3, o1, o4, v1, n14),
        Equal.trans(Maybe<&2, U32>, List.get(&2, U32, X3, o4), List.get(&2, U32, X2, o4), Some{v4},
          up.list_get_set_other(U32, X2, o2, o4, v2, n24),
          Equal.trans(Maybe<&2, U32>, List.get(&2, U32, X2, o4), List.get(&2, U32, X1, o4), Some{v4},
            up.list_get_set_other(U32, X1, o3, o4, v3, n34),
            up.list_get_set_same(U32, X, o4, v4, l4))))
      +hw1 = up.has0(ws, o1, K.bool.or_l(Nat.is_eq(o1, o1), K.Has([o2, o3, o4], o1), K.nat.is_eq_refl(o1)))
      +hw2 = up.has0(ws, o2, K.bool.or_r(Nat.is_eq(o1, o2), K.Has([o2, o3, o4], o2),
        K.bool.or_l(Nat.is_eq(o2, o2), K.Has([o3, o4], o2), K.nat.is_eq_refl(o2))))
      +hw3 = up.has0(ws, o3, K.bool.or_r(Nat.is_eq(o1, o3), K.Has([o2, o3, o4], o3), K.bool.or_r(Nat.is_eq(o2, o3), K.Has([o3, o4], o3),
        K.bool.or_l(Nat.is_eq(o3, o3), K.Has([o4], o3), K.nat.is_eq_refl(o3)))))
      +hw4 = up.has0(ws, o4, K.bool.or_r(Nat.is_eq(o1, o4), K.Has([o2, o3, o4], o4), K.bool.or_r(Nat.is_eq(o2, o4), K.Has([o3, o4], o4),
        K.bool.or_r(Nat.is_eq(o3, o4), K.Has([o4], o4), K.bool.or_l(Nat.is_eq(o4, o4), False{}, K.nat.is_eq_refl(o4))))))
      +k1 = up.regs_kept_set(X, o4, v4, ws, 0n, hw4)
      +k2 = up.regs_kept_trans(X, X1, X2, ws, 0n, k1, up.regs_kept_set(X1, o3, v3, ws, 0n, hw3))
      +k3 = up.regs_kept_trans(X, X2, X3, ws, 0n, k2, up.regs_kept_set(X2, o2, v2, ws, 0n, hw2))
      +k4 = up.regs_kept_trans(X, X3, List.set(&2, U32, X3, o1, v1), ws, 0n, k3, up.regs_kept_set(X3, o1, v1, ws, 0n, hw1))
      (e4, (g1, (g2, (g3, (g4, k4)))))

# ok is 1 or 2: no OOM value
def up.res_nz(t: Bk.Term, +ok: U32, +wb: U32, +h: {R.Unpack.res(ok, wb, t) == True{} : Bool}) -> {U32.is_zero(ok) == False{} : Bool}:
  match t:
    case Bk.Term.Tup{+p, _, _}:
      +e = up.u32_eq_ok(ok, 2, K.bool.and_l(U32.is_eq(ok, 2), U32.is_eq(wb, Mc.Img.quan(p)), h))
      %Equal.sym(U32, ok, 2, e) : {U32.is_zero(_) == False{} : Bool}
      {==}
    case Bk.Term.Var{_}:
      %Equal.sym(U32, ok, 1, up.u32_eq_ok(ok, 1, h)) : {U32.is_zero(_) == False{} : Bool}
      {==}
    case Bk.Term.Ref{_}:
      %Equal.sym(U32, ok, 1, up.u32_eq_ok(ok, 1, h)) : {U32.is_zero(_) == False{} : Bool}
      {==}
    case Bk.Term.Ann{_, _}:
      %Equal.sym(U32, ok, 1, up.u32_eq_ok(ok, 1, h)) : {U32.is_zero(_) == False{} : Bool}
      {==}
    case Bk.Term.Let{_, _, _}:
      %Equal.sym(U32, ok, 1, up.u32_eq_ok(ok, 1, h)) : {U32.is_zero(_) == False{} : Bool}
      {==}
    case Bk.Term.Typ{_}:
      %Equal.sym(U32, ok, 1, up.u32_eq_ok(ok, 1, h)) : {U32.is_zero(_) == False{} : Bool}
      {==}
    case Bk.Term.Min{_, _}:
      %Equal.sym(U32, ok, 1, up.u32_eq_ok(ok, 1, h)) : {U32.is_zero(_) == False{} : Bool}
      {==}
    case Bk.Term.All{_, _, _}:
      %Equal.sym(U32, ok, 1, up.u32_eq_ok(ok, 1, h)) : {U32.is_zero(_) == False{} : Bool}
      {==}
    case Bk.Term.Lam{_, _}:
      %Equal.sym(U32, ok, 1, up.u32_eq_ok(ok, 1, h)) : {U32.is_zero(_) == False{} : Bool}
      {==}
    case Bk.Term.App{_, _, _}:
      %Equal.sym(U32, ok, 1, up.u32_eq_ok(ok, 1, h)) : {U32.is_zero(_) == False{} : Bool}
      {==}
    case Bk.Term.Sig{_, _, _}:
      %Equal.sym(U32, ok, 1, up.u32_eq_ok(ok, 1, h)) : {U32.is_zero(_) == False{} : Bool}
      {==}
    case Bk.Term.Prj{_}:
      %Equal.sym(U32, ok, 1, up.u32_eq_ok(ok, 1, h)) : {U32.is_zero(_) == False{} : Bool}
      {==}
    case Bk.Term.Enu{_}:
      %Equal.sym(U32, ok, 1, up.u32_eq_ok(ok, 1, h)) : {U32.is_zero(_) == False{} : Bool}
      {==}
    case Bk.Term.Lab{_}:
      %Equal.sym(U32, ok, 1, up.u32_eq_ok(ok, 1, h)) : {U32.is_zero(_) == False{} : Bool}
      {==}
    case Bk.Term.Mat{_, _, _}:
      %Equal.sym(U32, ok, 1, up.u32_eq_ok(ok, 1, h)) : {U32.is_zero(_) == False{} : Bool}
      {==}
    case Bk.Term.Efq{}:
      %Equal.sym(U32, ok, 1, up.u32_eq_ok(ok, 1, h)) : {U32.is_zero(_) == False{} : Bool}
      {==}
    case Bk.Term.Eql{_, _, _}:
      %Equal.sym(U32, ok, 1, up.u32_eq_ok(ok, 1, h)) : {U32.is_zero(_) == False{} : Bool}
      {==}
    case Bk.Term.Rfl{}:
      %Equal.sym(U32, ok, 1, up.u32_eq_ok(ok, 1, h)) : {U32.is_zero(_) == False{} : Bool}
      {==}
    case Bk.Term.Rwt{_, _, _}:
      %Equal.sym(U32, ok, 1, up.u32_eq_ok(ok, 1, h)) : {U32.is_zero(_) == False{} : Bool}
      {==}

def up.sreg_of(+F: Cr.Cir.State, +k: Nat, +v: U32, +e: {Lg.Reg(F, k) == Some{v} : Maybe<&2, U32>}) -> {Lg.St.reg(F, k) == v : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(F, k), Some{v}, e)

def up.ret_ok.go(+x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +o1: Nat, +o2: Nat, +o3: Nat, +o4: Nat, +t: Bk.Term,
  +ho: {R.Unpack.outs(o1, o2, o3, o4, Lg.St.nregs(st)) == True{} : Bool},
  +s2: Cr.Cir.State, q: up.Qb(x, st, sv, L, rs, fs, chs, t, s2),
  +esm: {Cr.Cir.regs.set_many(Lg.St.regs(st), [o1, o2, o3, o4], [Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n)]) == Some{up.S4(Lg.St.regs(st), o1, o2, o3, o4, Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n))} : Maybe<&2, List<&2, U32>>},
  +g1: {List.get(&2, U32, up.S4(Lg.St.regs(st), o1, o2, o3, o4, Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n)), o1) == Some{Lg.St.reg(s2, 1n)} : Maybe<&2, U32>},
  +g2: {List.get(&2, U32, up.S4(Lg.St.regs(st), o1, o2, o3, o4, Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n)), o2) == Some{Lg.St.reg(s2, 2n)} : Maybe<&2, U32>},
  +g3: {List.get(&2, U32, up.S4(Lg.St.regs(st), o1, o2, o3, o4, Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n)), o3) == Some{Lg.St.reg(s2, 3n)} : Maybe<&2, U32>},
  +g4: {List.get(&2, U32, up.S4(Lg.St.regs(st), o1, o2, o3, o4, Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n)), o4) == Some{Lg.St.reg(s2, 4n)} : Maybe<&2, U32>},
  +hk: {Lg.Regs.kept(Lg.St.regs(st), up.S4(Lg.St.regs(st), o1, o2, o3, o4, Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n)), [o1, o2, o3, o4], 0n) == True{} : Bool}) ->
  &vs:List<&2, U32> -> &regs2:List<&2, U32> ->
    {Cr.Cir.eval.many(True{}, up.ret(), s2) == Some{vs} : Maybe<&2, List<&2, U32>>} &
    ({Cr.Cir.regs.set_many(Lg.St.regs(st), [o1, o2, o3, o4], vs) == Some{regs2} : Maybe<&2, List<&2, U32>>} &
     ({Cr.Cir.call.is_oom_vals(True{}, vs) == False{} : Bool} &
      (&L2:List<&2, U32> -> {up.Post(x, st, sv, L, L2, rs, fs, chs, o1, o2, o3, o4, t, R.Regs.with(s2, regs2)) == True{} : Bool}))):
  match q:
    case Tuple{+L2, Tuple{hb0, Tuple{hfx0, Tuple{hout0, houtn0}}}}:
        +hb = hb0
        +hfx = hfx0
        +hout = hout0
        +houtn = {houtn0 : {Lg.St.outn(s2) == Lg.St.outn(st) : U32}}
        +X = Lg.St.regs(st)
        +m = Lg.St.cells(st)
        +m2 = Lg.St.cells(s2)
        +v1 = Lg.St.reg(s2, 1n)
        +v2 = Lg.St.reg(s2, 2n)
        +v3 = Lg.St.reg(s2, 3n)
        +v4 = Lg.St.reg(s2, 4n)
        +S = up.S4(X, o1, o2, o3, o4, v1, v2, v3, v4)
        +F = R.Regs.with(s2, S)
        +N3 = Nat.add(R.Unpack.cost(t), List.length(&2, U32, L))
        +B1 = R.Unpack.res(v1, v2, t)
        +B2 = Hp.H(x, R.Regs.with(s2, sv), L2, R.Unpack.rts(t, v3, v4, rs), fs, chs)
        +B3 = Hp.Agree(L, m, m2)
        +B4 = Nat.is_le(List.length(&2, U32, L2), N3)
        +B5 = R.Hw(st, s2, Hp.Cx.fi(x), N3)
        +B6 = Nat.is_le(R.Stat(s2), R.Stat(st))
        +B7 = I.ImgOK.agree(x, m, m2)
        +B8 = Nat.is_eq(Lg.St.nregs(s2), 7n)
        +p7 = K.bool.and_l(B1 && B2 && B3 && B4 && B5 && B6 && B7, B8, hb)
        +p6 = K.bool.and_l(B1 && B2 && B3 && B4 && B5 && B6, B7, p7)
        +p5 = K.bool.and_l(B1 && B2 && B3 && B4 && B5, B6, p6)
        +p4 = K.bool.and_l(B1 && B2 && B3 && B4, B5, p5)
        +p3 = K.bool.and_l(B1 && B2 && B3, B4, p4)
        +p2 = K.bool.and_l(B1 && B2, B3, p3)
        +h1 = K.bool.and_l(B1, B2, p2)
        +h2 = K.bool.and_r(B1, B2, p2)
        +h3 = K.bool.and_r(B1 && B2, B3, p3)
        +h4 = K.bool.and_r(B1 && B2 && B3, B4, p4)
        +h5 = K.bool.and_r(B1 && B2 && B3 && B4, B5, p5)
        +h6 = K.bool.and_r(B1 && B2 && B3 && B4 && B5, B6, p6)
        +h7 = K.bool.and_r(B1 && B2 && B3 && B4 && B5 && B6, B7, p7)
        +h8 = K.bool.and_r(B1 && B2 && B3 && B4 && B5 && B6 && B7, B8, hb)
        +f1 = up.sreg_of(F, o1, v1, Equal.trans(Maybe<&2, U32>, Lg.Reg(F, o1), List.get(&2, U32, S, o1), Some{v1}, up.wr_reg(s2, S, o1), g1))
        +f2 = up.sreg_of(F, o2, v2, Equal.trans(Maybe<&2, U32>, Lg.Reg(F, o2), List.get(&2, U32, S, o2), Some{v2}, up.wr_reg(s2, S, o2), g2))
        +f3 = up.sreg_of(F, o3, v3, Equal.trans(Maybe<&2, U32>, Lg.Reg(F, o3), List.get(&2, U32, S, o3), Some{v3}, up.wr_reg(s2, S, o3), g3))
        +f4 = up.sreg_of(F, o4, v4, Equal.trans(Maybe<&2, U32>, Lg.Reg(F, o4), List.get(&2, U32, S, o4), Some{v4}, up.wr_reg(s2, S, o4), g4))
        +c1 = {(%Equal.sym(U32, Lg.St.reg(F, o1), v1, f1) : {R.Unpack.res(_, Lg.St.reg(F, o2), t) == True{} : Bool};
      %Equal.sym(U32, Lg.St.reg(F, o2), v2, f2) : {R.Unpack.res(v1, _, t) == True{} : Bool}; h1) :
      {R.Unpack.res(Lg.St.reg(F, o1), Lg.St.reg(F, o2), t) == True{} : Bool}}
        +c2 = {(%Equal.sym(Cr.Cir.State, R.Regs.with(F, sv), R.Regs.with(s2, sv), up.with_regs_idem(s2, S, sv)) :
        {Hp.H(x, _, L2, R.Unpack.rts(t, Lg.St.reg(F, o3), Lg.St.reg(F, o4), rs), fs, chs) == True{} : Bool};
      %Equal.sym(U32, Lg.St.reg(F, o3), v3, f3) : {Hp.H(x, R.Regs.with(s2, sv), L2, R.Unpack.rts(t, _, Lg.St.reg(F, o4), rs), fs, chs) == True{} : Bool};
      %Equal.sym(U32, Lg.St.reg(F, o4), v4, f4) : {Hp.H(x, R.Regs.with(s2, sv), L2, R.Unpack.rts(t, v3, _, rs), fs, chs) == True{} : Bool};
      h2) : {Hp.H(x, R.Regs.with(F, sv), L2, R.Unpack.rts(t, Lg.St.reg(F, o3), Lg.St.reg(F, o4), rs), fs, chs) == True{} : Bool}}
        +ecF = up.with_regs_cells(s2, S)
        +hkF = {(%Equal.sym(List<&2, U32>, Lg.St.regs(F), S, up.wr_regs(s2, S)) : {Lg.Regs.kept(X, _, [o1, o2, o3, o4], 0n) == True{} : Bool}; hk) :
      {Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(F), [o1, o2, o3, o4], 0n) == True{} : Bool}}
        +hsame = up.same_of_regs_fixed(st, F, [o1, o2, o3, o4], hkF,
      Equal.trans(Lg.St.Fixed, Lg.St.fixed(F), Lg.St.fixed(s2), Lg.St.fixed(st), up.with_regs_fixed(s2, S), hfx),
      Equal.trans(List<&2, Word(8n)>, Lg.St.out(F), Lg.St.out(s2), Lg.St.out(st), up.with_regs_out(s2, S), hout),
      Equal.trans(U32, Lg.St.outn(F), Lg.St.outn(s2), Lg.St.outn(st), up.with_regs_outn(s2, S), houtn))
        +c3a = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(F), m2, ecF) : {Hp.Agree(L, m, _) == True{} : Bool}; h3) :
      {Hp.Agree(L, m, Lg.St.cells(F)) == True{} : Bool}}
        +c3 = K.bool.and_i(Hp.Agree(L, m, Lg.St.cells(F)), R.Same(st, F, [o1, o2, o3, o4]), c3a, hsame)
        +c5 = {(%Equal.sym(U32, Lg.St.next(F), Lg.St.next(s2), up.with_regs_next(s2, S)) :
        {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), N3))) == True{} : Bool};
      h5) : {R.Hw(st, F, Hp.Cx.fi(x), N3) == True{} : Bool}}
        +c6 = {(%Equal.sym(Nat, R.Stat(F), R.Stat(s2), up.with_regs_stat(s2, S)) : {Nat.is_le(_, R.Stat(st)) == True{} : Bool}; h6) :
      {Nat.is_le(R.Stat(F), R.Stat(st)) == True{} : Bool}}
        +c7 = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(F), m2, ecF) : {I.ImgOK.agree(x, m, _) == True{} : Bool}; h7) :
      {I.ImgOK.agree(x, m, Lg.St.cells(F)) == True{} : Bool}}
        +C1 = R.Unpack.res(Lg.St.reg(F, o1), Lg.St.reg(F, o2), t)
        +C2 = Hp.H(x, R.Regs.with(F, sv), L2, R.Unpack.rts(t, Lg.St.reg(F, o3), Lg.St.reg(F, o4), rs), fs, chs)
        +C3 = R.Kept(st, F, L, [o1, o2, o3, o4])
        +C4 = Nat.is_le(List.length(&2, U32, L2), N3)
        +C5 = R.Hw(st, F, Hp.Cx.fi(x), N3)
        +C6 = Nat.is_le(R.Stat(F), R.Stat(st))
        +C7 = I.ImgOK.agree(x, m, Lg.St.cells(F))
        +post = K.bool.and_i(C1 && C2 && C3 && C4 && C5 && C6, C7,
      K.bool.and_i(C1 && C2 && C3 && C4 && C5, C6,
        K.bool.and_i(C1 && C2 && C3 && C4, C5,
          K.bool.and_i(C1 && C2 && C3, C4,
            K.bool.and_i(C1 && C2, C3, K.bool.and_i(C1, C2, c1, c2), c3), h4), c5), c6), c7)
        ([v1, v2, v3, v4], (S, (up.many4(s2, h8), (esm, (up.res_nz(t, v1, v2, h1), (L2, post))))))

  # the law's end, from the body's end

def up.ret_ok.mid(+x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +o1: Nat, +o2: Nat, +o3: Nat, +o4: Nat, +t: Bk.Term,
  +ho: {R.Unpack.outs(o1, o2, o3, o4, Lg.St.nregs(st)) == True{} : Bool},
  +s2: Cr.Cir.State, q: up.Qb(x, st, sv, L, rs, fs, chs, t, s2),
  prr: {Cr.Cir.regs.set_many(Lg.St.regs(st), [o1, o2, o3, o4], [Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n)]) ==
      Some{up.S4(Lg.St.regs(st), o1, o2, o3, o4, Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n))} : Maybe<&2, List<&2, U32>>} &
  ({List.get(&2, U32, up.S4(Lg.St.regs(st), o1, o2, o3, o4, Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n)), o1) == Some{Lg.St.reg(s2, 1n)} : Maybe<&2, U32>} &
   ({List.get(&2, U32, up.S4(Lg.St.regs(st), o1, o2, o3, o4, Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n)), o2) == Some{Lg.St.reg(s2, 2n)} : Maybe<&2, U32>} &
    ({List.get(&2, U32, up.S4(Lg.St.regs(st), o1, o2, o3, o4, Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n)), o3) == Some{Lg.St.reg(s2, 3n)} : Maybe<&2, U32>} &
     ({List.get(&2, U32, up.S4(Lg.St.regs(st), o1, o2, o3, o4, Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n)), o4) == Some{Lg.St.reg(s2, 4n)} : Maybe<&2, U32>} &
      {Lg.Regs.kept(Lg.St.regs(st), up.S4(Lg.St.regs(st), o1, o2, o3, o4, Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n)), [o1, o2, o3, o4], 0n) == True{} : Bool}))))) ->
  &vs:List<&2, U32> -> &regs2:List<&2, U32> ->
    {Cr.Cir.eval.many(True{}, up.ret(), s2) == Some{vs} : Maybe<&2, List<&2, U32>>} &
    ({Cr.Cir.regs.set_many(Lg.St.regs(st), [o1, o2, o3, o4], vs) == Some{regs2} : Maybe<&2, List<&2, U32>>} &
     ({Cr.Cir.call.is_oom_vals(True{}, vs) == False{} : Bool} &
      (&L2:List<&2, U32> -> {up.Post(x, st, sv, L, L2, rs, fs, chs, o1, o2, o3, o4, t, R.Regs.with(s2, regs2)) == True{} : Bool}))):
  match prr:
    case Tuple{esm, Tuple{g1, Tuple{g2, Tuple{g3, Tuple{g4, hkk}}}}}:
      up.ret_ok.go(x, st, sv, L, rs, fs, chs, o1, o2, o3, o4, t, ho, s2, q, esm, g1, g2, g3, g4, hkk)

def up.ret_ok(+x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +o1: Nat, +o2: Nat, +o3: Nat, +o4: Nat, +t: Bk.Term,
  +ho: {R.Unpack.outs(o1, o2, o3, o4, Lg.St.nregs(st)) == True{} : Bool},
  +s2: Cr.Cir.State, q: up.Qb(x, st, sv, L, rs, fs, chs, t, s2)) ->
  &vs:List<&2, U32> -> &regs2:List<&2, U32> ->
    {Cr.Cir.eval.many(True{}, up.ret(), s2) == Some{vs} : Maybe<&2, List<&2, U32>>} &
    ({Cr.Cir.regs.set_many(Lg.St.regs(st), [o1, o2, o3, o4], vs) == Some{regs2} : Maybe<&2, List<&2, U32>>} &
     ({Cr.Cir.call.is_oom_vals(True{}, vs) == False{} : Bool} &
      (&L2:List<&2, U32> -> {up.Post(x, st, sv, L, L2, rs, fs, chs, o1, o2, o3, o4, t, R.Regs.with(s2, regs2)) == True{} : Bool}))):
  +X = Lg.St.regs(st)
  +ho2 = {ho : {R.Unpack.outs(o1, o2, o3, o4, List.length(&2, U32, X)) == True{} : Bool}}
  up.ret_ok.mid(x, st, sv, L, rs, fs, chs, o1, o2, o3, o4, t, ho, s2, q,
    up.ret_regs(X, o1, o2, o3, o4, Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n), ho2,
      up.o_lt(o1, o2, o3, o4, List.length(&2, U32, X), ho2), up.o_ne(o1, o2, o3, o4, List.length(&2, U32, X), ho2)))


def up.bytes_le(+fi: U32, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(I.Cells.bytes(fi, a), I.Cells.bytes(fi, b)) == True{} : Bool}:
  up.fromT(Nat.is_le(I.Cells.bytes(fi, a), I.Cells.bytes(fi, b)),
    up.nat_mul_le_r(16n, Nat.add(U32.to_nat(fi), a), Nat.add(U32.to_nat(fi), b),
      up.nat_add_le_r(U32.to_nat(fi), a, b, N.toLe(a, b, h))))

def up.tot_wk_b(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State,
  +b1: Nat, +b2: Nat, -Q: Cr.Cir.State -> Type, +hb: {Nat.is_le(b1, b2) == True{} : Bool},
  t: Lg.Tot.go(funcs, in_func, s, st, b1, Q, Lg.No)) ->
  Lg.Tot.go(funcs, in_func, s, st, b2, Q, Lg.No):
  Lg.tot.wk.go(funcs, in_func, s, st, b1, b2, Q, Q, Lg.No, Lg.No, hb, x => q => q, k => x => h => h, t)

def up.mk_Qb(+x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +t: Bk.Term,
  +s2: Cr.Cir.State, +L2: List<&2, U32>,
  +hres: {R.Unpack.res(Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), t) == True{} : Bool},
  +hH: {Hp.H(x, R.Regs.with(s2, sv), L2, R.Unpack.rts(t, Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n), rs), fs, chs) == True{} : Bool},
  +hag: {Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(s2)) == True{} : Bool},
  +hlen: {Nat.is_le(List.length(&2, U32, L2), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L))) == True{} : Bool},
  +hhw: {R.Hw(st, s2, Hp.Cx.fi(x), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L))) == True{} : Bool},
  +hstat: {Nat.is_le(R.Stat(s2), R.Stat(st)) == True{} : Bool},
  +himg: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)) == True{} : Bool},
  +hnr: {Nat.is_eq(Lg.St.nregs(s2), 7n) == True{} : Bool},
  +hfx: {Lg.St.fixed(s2) == Lg.St.fixed(st) : Lg.St.Fixed},
  +hout: {Lg.St.out(s2) == Lg.St.out(st) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(s2) == Lg.St.outn(st) : U32}) ->
  up.Qb(x, st, sv, L, rs, fs, chs, t, s2):
  +B1 = R.Unpack.res(Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), t)
  +B2 = Hp.H(x, R.Regs.with(s2, sv), L2, R.Unpack.rts(t, Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n), rs), fs, chs)
  +B3 = Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(s2))
  +B4 = Nat.is_le(List.length(&2, U32, L2), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L)))
  +B5 = R.Hw(st, s2, Hp.Cx.fi(x), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L)))
  +B6 = Nat.is_le(R.Stat(s2), R.Stat(st))
  +B7 = I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2))
  +B8 = Nat.is_eq(Lg.St.nregs(s2), 7n)
  +hb = K.bool.and_i(B1 && B2 && B3 && B4 && B5 && B6 && B7, B8,
    K.bool.and_i(B1 && B2 && B3 && B4 && B5 && B6, B7,
      K.bool.and_i(B1 && B2 && B3 && B4 && B5, B6,
        K.bool.and_i(B1 && B2 && B3 && B4, B5,
          K.bool.and_i(B1 && B2 && B3, B4,
            K.bool.and_i(B1 && B2, B3, K.bool.and_i(B1, B2, hres, hH), hag),
            hlen), hhw), hstat), himg), hnr)
  (L2, (hb, (hfx, (hout, houtn))))

def up.set_cells(+st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.cells(Lg.St.set(st, r, v)) == Lg.St.cells(st) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.set_next(+st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.next(Lg.St.set(st, r, v)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.set_fixed(+st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.fixed(Lg.St.set(st, r, v)) == Lg.St.fixed(st) : Lg.St.Fixed}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.set_out(+st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.out(Lg.St.set(st, r, v)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.set_outn(+st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.outn(Lg.St.set(st, r, v)) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.set_stat(+st: Cr.Cir.State, +r: Nat, +v: U32) -> {R.Stat(Lg.St.set(st, r, v)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.h_set_sv(+st: Cr.Cir.State, +r: Nat, +v: U32, +sv: List<&2, U32>,
  +x: Hp.Cx, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, R.Regs.with(st, sv), L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, R.Regs.with(Lg.St.set(st, r, v), sv), L, rs, fs, chs) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs0, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      hs

def up.held_set_sv(+st: Cr.Cir.State, +r: Nat, +v: U32, +sv: List<&2, U32>,
  +x: Hp.Cx, +L: List<&2, U32>, +c: U32, +d: Nat, +t: Bk.Term,
  +hn: {Hp.V.Held(x, R.Regs.with(st, sv), L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(R.Regs.with(st, sv))), Lg.St.cells(R.Regs.with(st, sv)), c, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(R.Regs.with(st, sv))), Lg.St.cells(R.Regs.with(st, sv)), c), x, R.Regs.with(st, sv), L) == True{} : Bool}) ->
  {Hp.V.Held(x, R.Regs.with(Lg.St.set(st, r, v), sv), L, c, d, t) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(R.Regs.with(Lg.St.set(st, r, v), sv))), Lg.St.cells(R.Regs.with(Lg.St.set(st, r, v), sv)), c, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(R.Regs.with(Lg.St.set(st, r, v), sv))), Lg.St.cells(R.Regs.with(Lg.St.set(st, r, v), sv)), c), x, R.Regs.with(Lg.St.set(st, r, v), sv), L) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs0, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      hn

def up.ureg_set_same(+st: Cr.Cir.State, +r: Nat, +v: U32,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.St.reg(Lg.St.set(st, r, v), r) == v : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0),
    Lg.Reg(Lg.St.set(st, r, v), r), Some{v}, up.reg_set_same(st, r, v, hr))

def up.ureg_set_ne(+st: Cr.Cir.State, +r: Nat, +v: U32, +q: Nat,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hne: {Nat.is_eq(r, q) == False{} : Bool}) ->
  {Lg.St.reg(Lg.St.set(st, r, v), q) == Lg.St.reg(st, q) : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0),
    Lg.Reg(Lg.St.set(st, r, v), q), Lg.Reg(st, q), up.reg_set_ne(st, r, v, q, hr, hne))

def up.ureg_store(+st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32, +q: Nat) ->
  {Lg.St.reg(Lg.St.store(st, k, c, v), q) == Lg.St.reg(st, q) : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0),
    Lg.Reg(Lg.St.store(st, k, c, v), q), Lg.Reg(st, q), Lg.reg.store(st, k, c, v, q))

def up.st_reg_set_same(+st: Cr.Cir.State, +r: Nat, +v: U32,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), r) == Some{v} : Maybe<&2, U32>}:
  up.reg_set_same(st, r, v, hr)

def up.st_reg_set_ne(+st: Cr.Cir.State, +r: Nat, +v: U32, +q: Nat,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hne: {Nat.is_eq(r, q) == False{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), q) == Lg.Reg(st, q) : Maybe<&2, U32>}:
  up.reg_set_ne(st, r, v, q, hr, hne)

def up.u32_lt_max_pick(b: Bool, +a: U32, +h: {U32.is_lt(a, 2147483648) == True{} : Bool}) ->
  {U32.is_lt(Bool.pick(U32, b, a, U32.add(a, 1)), 4294967295) == True{} : Bool}:
  K.bool.case(b, {U32.is_lt(Bool.pick(U32, b, a, U32.add(a, 1)), 4294967295) == True{} : Bool},
    ht => (
      %Equal.sym(Bool, b, True{}, ht) : {U32.is_lt(Bool.pick(U32, _, a, U32.add(a, 1)), 4294967295) == True{} : Bool}
      up.u32_lt_231_to_max(a, h)),
    hf => (
      %Equal.sym(Bool, b, False{}, hf) : {U32.is_lt(Bool.pick(U32, _, a, U32.add(a, 1)), 4294967295) == True{} : Bool}
      up.u32_lt_231_inc_to_max(a, h)))

def up.fd0_store1(+st: Cr.Cir.State, +o: U32, +v: U32, +q: U32) ->
  {Hp.Fd(0n, Lg.St.cells(Lg.St.store(st, 1n, o, v)), q) == Hp.Fd(0n, Lg.St.cells(st), q) : U32}:
  +ec = RP.pr.st_store_cells(st, 1n, o, v)
  Equal.trans(U32, Hp.Fd(0n, Lg.St.cells(Lg.St.store(st, 1n, o, v)), q),
    Hp.Fd(0n, Cr.Cir.Cells.set(Lg.St.cells(st), o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(st), o), v)), q),
    Hp.Fd(0n, Lg.St.cells(st), q),
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(0n, z, q), Lg.St.cells(Lg.St.store(st, 1n, o, v)),
      Cr.Cir.Cells.set(Lg.St.cells(st), o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(st), o), v)), ec),
    RP.pr.store1_fd_ne(Lg.St.cells(st), o, v, 0n, q, {==}))

def up.fl_store1(+st: Cr.Cir.State, +o: U32, +v: U32, +j: U32, +fl: U32) ->
  {Hp.Fl(Lg.St.cells(Lg.St.store(st, 1n, o, v)), j, fl) == Hp.Fl(Lg.St.cells(st), j, fl) : Bool}:
  +ec = RP.pr.st_store_cells(st, 1n, o, v)
  Equal.trans(Bool, Hp.Fl(Lg.St.cells(Lg.St.store(st, 1n, o, v)), j, fl),
    Hp.Fl(Cr.Cir.Cells.set(Lg.St.cells(st), o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(st), o), v)), j, fl),
    Hp.Fl(Lg.St.cells(st), j, fl),
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Fl(z, j, fl), Lg.St.cells(Lg.St.store(st, 1n, o, v)),
      Cr.Cir.Cells.set(Lg.St.cells(st), o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(st), o), v)), ec),
    RP.pr.store1_fl(Lg.St.cells(st), o, v, j, fl))

def up.tup_kid2(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +pq: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +hn: {Hp.V.Held(x, st, L, c, 0n, Bk.Term.Tup{pq, a, b}) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), c) == 10 : U32}) ->
  {Hp.V.Held(x, st, L, Hp.Fd(2n, Lg.St.cells(st), c), 0n, a) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c), 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  +h12 = K.bool.and_l(Hp.V.Held(x, st, L, c, 0n, Bk.Term.Tup{pq, a, b}) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L), hn)
  +hHeld = K.bool.and_l(Hp.V.Held(x, st, L, c, 0n, Bk.Term.Tup{pq, a, b}), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n), h12)
  +hvis = K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.is(Hp.V.at(x, st, c, 0n), Bk.Term.Tup{pq, a, b}), hHeld)
  +hall = K.bool.and_r(Hp.V.Held(x, st, L, c, 0n, Bk.Term.Tup{pq, a, b}) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L), hn)
  +hrc = K.bool.and_r(Hp.V.Held(x, st, L, c, 0n, Bk.Term.Tup{pq, a, b}), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n), h12)
  +etm = up.v_is_some(Hp.V.at(x, st, c, 0n), Bk.Term.Tup{pq, a, b}, hvis)
  +etg = Equal.trans(U32, Hp.Tg(Lg.St.cells(st), c), 10, Hp.V.tag(Bk.Term.Tup{pq, a, b}), htg, {==})
  up.cl_kid_held_rc.aux(U32.to_nat(Lg.St.next(st)), x, st, L, c, Bk.Term.Tup{pq, a, b}, 2n, a, 0n,
    {==}, etm, hrc, hall, etg, {==}, {==}, {==}, {==}, {==})

def up.tup_kid3(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +pq: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +hn: {Hp.V.Held(x, st, L, c, 0n, Bk.Term.Tup{pq, a, b}) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), c) == 10 : U32}) ->
  {Hp.V.Held(x, st, L, Hp.Fd(3n, Lg.St.cells(st), c), 0n, b) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c), 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  +h12 = K.bool.and_l(Hp.V.Held(x, st, L, c, 0n, Bk.Term.Tup{pq, a, b}) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L), hn)
  +hHeld = K.bool.and_l(Hp.V.Held(x, st, L, c, 0n, Bk.Term.Tup{pq, a, b}), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n), h12)
  +hvis = K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.is(Hp.V.at(x, st, c, 0n), Bk.Term.Tup{pq, a, b}), hHeld)
  +hall = K.bool.and_r(Hp.V.Held(x, st, L, c, 0n, Bk.Term.Tup{pq, a, b}) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L), hn)
  +hrc = K.bool.and_r(Hp.V.Held(x, st, L, c, 0n, Bk.Term.Tup{pq, a, b}), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n), h12)
  +etm = up.v_is_some(Hp.V.at(x, st, c, 0n), Bk.Term.Tup{pq, a, b}, hvis)
  +etg = Equal.trans(U32, Hp.Tg(Lg.St.cells(st), c), 10, Hp.V.tag(Bk.Term.Tup{pq, a, b}), htg, {==})
  up.cl_kid_held_rc.aux(U32.to_nat(Lg.St.next(st)), x, st, L, c, Bk.Term.Tup{pq, a, b}, 3n, b, 0n,
    {==}, etm, hrc, hall, etg, {==}, {==}, {==}, {==}, {==})

def up.len_rs0(+c: U32) -> {List.length(&2, U32, [c, 0, 0, 0, 0, 0, 0]) == 7n : Nat}:
  {==}

def up.wr_sv_set(+st: Cr.Cir.State, +r: Nat, +v: U32, +sv: List<&2, U32>) ->
  {R.Regs.with(Lg.St.set(st, r, v), sv) == R.Regs.with(st, sv) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.imgok_rw(+x: Hp.Cx, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m1p: Cr.Cir.Cells, +m2p: Cr.Cir.Cells,
  +e1: {m1 == m1p : Cr.Cir.Cells}, +e2: {m2 == m2p : Cr.Cir.Cells},
  +h: {I.ImgOK.agree(x, m1, m2) == True{} : Bool}) -> {I.ImgOK.agree(x, m1p, m2p) == True{} : Bool}:
  {(%e2 : {I.ImgOK.agree(x, m1p, _) == True{} : Bool}; %e1 : {I.ImgOK.agree(x, _, m2) == True{} : Bool}; h) :
    {I.ImgOK.agree(x, m1p, m2p) == True{} : Bool}}

def up.reg_rw_regs(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +q: Nat,
  +e: {Lg.St.regs(s1) == Lg.St.regs(s2) : List<&2, U32>}) ->
  {Lg.Reg(s1, q) == Lg.Reg(s2, q) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, q), List.get(&2, U32, Lg.St.regs(s1), q), Lg.Reg(s2, q),
    up.reg_list_get(s1, q),
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(s1), q), List.get(&2, U32, Lg.St.regs(s2), q), Lg.Reg(s2, q),
      Equal.cong(List<&2, U32>, Maybe<&2, U32>, z => List.get(&2, U32, z, q), Lg.St.regs(s1), Lg.St.regs(s2), e),
      Equal.sym(Maybe<&2, U32>, Lg.Reg(s2, q), List.get(&2, U32, Lg.St.regs(s2), q), up.reg_list_get(s2, q))))

def up.agree_rw(+ks: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m1p: Cr.Cir.Cells, +m2p: Cr.Cir.Cells,
  +e1: {m1 == m1p : Cr.Cir.Cells}, +e2: {m2 == m2p : Cr.Cir.Cells},
  +h: {Hp.Agree(ks, m1, m2) == True{} : Bool}) -> {Hp.Agree(ks, m1p, m2p) == True{} : Bool}:
  {(%e2 : {Hp.Agree(ks, m1p, _) == True{} : Bool}; %e1 : {Hp.Agree(ks, _, m2) == True{} : Bool}; h) : {Hp.Agree(ks, m1p, m2p) == True{} : Bool}}

def up.inc1_self_cong(+m0: Cr.Cir.Cells, +m1: Cr.Cir.Cells, +ca: U32, +cb: U32,
  +hf1_self: {Hp.Fd(1n, m1, ca) == Bool.pick(U32, Hp.Fl(m0, ca, Mc.F.static()), Hp.Fd(1n, m0, ca), U32.add(Hp.Fd(1n, m0, ca), 1)) : U32},
  +heq: {U32.is_eq(ca, cb) == True{} : Bool}) ->
  {Hp.Fd(1n, m1, cb) == Bool.pick(U32, Hp.Fl(m0, cb, Mc.F.static()), Hp.Fd(1n, m0, cb), U32.add(Hp.Fd(1n, m0, cb), 1)) : U32}:
  +ec = up.u32_eq_ok(ca, cb, heq)
  +hFl = Equal.cong(U32, Bool, z => Hp.Fl(m0, z, Mc.F.static()), ca, cb, ec)
  +hFd = Equal.cong(U32, U32, z => Hp.Fd(1n, m0, z), ca, cb, ec)
  +hFd1 = Equal.cong(U32, U32, z => Hp.Fd(1n, m1, z), ca, cb, ec)
  +A = Bool.pick(U32, Hp.Fl(m0, ca, Mc.F.static()), Hp.Fd(1n, m0, ca), U32.add(Hp.Fd(1n, m0, ca), 1))
  +B = Bool.pick(U32, Hp.Fl(m0, cb, Mc.F.static()), Hp.Fd(1n, m0, ca), U32.add(Hp.Fd(1n, m0, ca), 1))
  +C = Bool.pick(U32, Hp.Fl(m0, cb, Mc.F.static()), Hp.Fd(1n, m0, cb), U32.add(Hp.Fd(1n, m0, ca), 1))
  +D = Bool.pick(U32, Hp.Fl(m0, cb, Mc.F.static()), Hp.Fd(1n, m0, cb), U32.add(Hp.Fd(1n, m0, cb), 1))
  +ep1 = Equal.cong(Bool, U32, z => Bool.pick(U32, z, Hp.Fd(1n, m0, ca), U32.add(Hp.Fd(1n, m0, ca), 1)), Hp.Fl(m0, ca, Mc.F.static()), Hp.Fl(m0, cb, Mc.F.static()), hFl)
  +ep2 = Equal.cong(U32, U32, z => Bool.pick(U32, Hp.Fl(m0, cb, Mc.F.static()), z, U32.add(Hp.Fd(1n, m0, ca), 1)), Hp.Fd(1n, m0, ca), Hp.Fd(1n, m0, cb), hFd)
  +eadd = Equal.cong(U32, U32, z => U32.add(z, 1), Hp.Fd(1n, m0, ca), Hp.Fd(1n, m0, cb), hFd)
  +ep3 = Equal.cong(U32, U32, z => Bool.pick(U32, Hp.Fl(m0, cb, Mc.F.static()), Hp.Fd(1n, m0, cb), z), U32.add(Hp.Fd(1n, m0, ca), 1), U32.add(Hp.Fd(1n, m0, cb), 1), eadd)
  +ep = Equal.trans(U32, A, B, D, ep1, Equal.trans(U32, B, C, D, ep2, ep3))
  Equal.trans(U32, Hp.Fd(1n, m1, cb), Hp.Fd(1n, m1, ca), D,
    Equal.sym(U32, Hp.Fd(1n, m1, ca), Hp.Fd(1n, m1, cb), hFd1),
    Equal.trans(U32, Hp.Fd(1n, m1, ca), A, D, hf1_self, ep))

def up.make_next_pos(+x: Hp.Cx, +cst: Cr.Cir.State, +cregs: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.H(x, R.Regs.with(cst, cregs), L, rs, fs, chs) == True{} : Bool}) ->
  N.Le(1n, U32.to_nat(Lg.St.next(R.Make.st(cst, r, v)))):
  +sw = R.Regs.with(cst, cregs)
  +hfix = up.h_fix(x, sw, L, rs, fs, chs, hs)
  +hpos_sw = up.h_next_pos(x, sw, L, rs, fs, chs, hs)
  +hpos_c = N.le_rw_r(1n, U32.to_nat(Lg.St.next(sw)), U32.to_nat(Lg.St.next(cst)),
    Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(sw), Lg.St.next(cst), up.with_regs_next(cst, cregs)), hpos_sw)
  +hmon = up.make_st_next_le(x, cst, cregs, r, v, hfix)
  N.le_trans(1n, U32.to_nat(Lg.St.next(cst)), U32.to_nat(Lg.St.next(R.Make.st(cst, r, v))),
    hpos_c, Z.le.of(Lg.St.next(cst), Lg.St.next(R.Make.st(cst, r, v)), hmon))

def up.make_next_ge2(+x: Hp.Cx, +cst: Cr.Cir.State, +cregs: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.H(x, R.Regs.with(cst, cregs), L, rs, fs, chs) == True{} : Bool}) ->
  N.Le(2n, U32.to_nat(Lg.St.next(R.Make.st(cst, r, v)))):
  +sw = R.Regs.with(cst, cregs)
  +hfix = up.h_fix(x, sw, L, rs, fs, chs, hs)
  +h307 = Z.le.of(307, Hp.Cx.im(x), up.imgok_im_ge(x, Lg.St.cells(sw), up.fix_imgok(x, sw, hfix)))
  +hle1 = N.le_trans(2n, 308n, 1n+U32.to_nat(Hp.Cx.im(x)), Unit{}, h307)
  +hfi = N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(cst)),
    Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), up.fix_im_lt_fi(x, sw, hfix)),
    N.le_rw_r(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(sw)), U32.to_nat(Lg.St.next(cst)),
      Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(sw), Lg.St.next(cst), up.with_regs_next(cst, cregs)),
      Z.le.of(Hp.Cx.fi(x), Lg.St.next(sw), up.fix_fi_le_nx(x, sw, hfix))))
  +hle2 = N.le_trans(2n, U32.to_nat(Lg.St.next(cst)), U32.to_nat(Lg.St.next(R.Make.st(cst, r, v))),
    N.le_trans(2n, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(cst)), hle1, hfi),
    Z.le.of(Lg.St.next(cst), Lg.St.next(R.Make.st(cst, r, v)), up.make_st_next_le(x, cst, cregs, r, v, hfix)))
  hle2

def up.img_fixed_rw(+x: Hp.Cx, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +e: {m1 == m2 : Cr.Cir.Cells},
  +h: {Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m1) == True{} : Bool}) ->
  {Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m2) == True{} : Bool}:
  +ec = Equal.cong(Cr.Cir.Cells, Bool, z => Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, z), m1, m2, e)
  (%ec : {_ == True{} : Bool}; h)

def up.img_at_ready(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +t: Bk.Term,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hat: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st), c, t) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(st), c) && Hp.V.is(Hp.V.at(x, st, c, 0n), t) &&
    Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +im = Hp.Cx.im(x)
  +nim = U32.to_nat(im)
  +nnx = U32.to_nat(Lg.St.next(st))
  +h307 = up.imgok_im_ge(x, m, up.fix_imgok(x, st, hfix))
  +hle = N.le_trans(nim, U32.to_nat(Hp.Cx.fi(x)), nnx,
    N.le_trans(nim, 1n+nim, U32.to_nat(Hp.Cx.fi(x)), N.le_succ(nim, nim, N.le_refl(nim)),
      Z.lt.of(im, Hp.Cx.fi(x), up.fix_im_lt_fi(x, st, hfix))),
    Z.le.of(Hp.Cx.fi(x), Lg.St.next(st), up.fix_fi_le_nx(x, st, hfix)))
  +hvis0 = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t),
    K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(nim, m, c), x), hat))
  +etm0 = up.v_is_some(Hp.V.tm(nim, x, m, c, 0n), t, hvis0)
  +esum = Equal.trans(Nat, Nat.add(nim, Nat.sub(nnx, nim)), Nat.add(Nat.sub(nnx, nim), nim), nnx,
    Z.add.comm(nim, Nat.sub(nnx, nim)), Z.sub.add(nnx, nim, hle))
  +etm = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(nnx, x, m, c, 0n), Hp.V.tm(Nat.add(nim, Nat.sub(nnx, nim)), x, m, c, 0n), Some{t},
    Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m, c, 0n), nnx, Nat.add(nim, Nat.sub(nnx, nim)), Equal.sym(Nat, Nat.add(nim, Nat.sub(nnx, nim)), nnx, esum)),
    Hp.view.more(nim, Nat.sub(nnx, nim), x, m, c, 0n, t, etm0))
  +hvis = up.v_is_of(Hp.V.at(x, st, c, 0n), t, etm)
  +hfl = K.bool.and_l(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t),
    K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(nim, m, c), x), hat))
  +hwi0 = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(nim, m, c), x), hat)
  +hcin = up.img_keep_head_in(x, nim, m, c, hwi0,
    up.nat_case_pos(nim, &f:Nat -> {nim == 1n+f : Nat},
      ez => Empty.absurd(&f:Nat -> {nim == 1n+f : Nat}, up.none_some(Bk.Term, t, {(%ez : {Hp.V.tm(_, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}; etm0) : {None{} == Some{t} : Maybe<&2, Bk.Term>}})),
      f => ef => (f, ef)))
  +himg = K.bool.and_i(Bool.not(U32.is_zero(c)) && U32.is_le(c, im), Hp.Fl(m, c, Mc.F.static()),
    up.img_in_nz_le(x, c, h307, hcin), hfl)
  +ecells = RP.pr.vcells_le(nim, nnx, x, m, c, 0n, t, hle, etm0)
  +hwi = {(%Equal.sym(List<&2, U32>, Hp.V.cells(nnx, m, c), Hp.V.cells(nim, m, c), ecells) :
      {Hp.ImgOK.within(_, x) == True{} : Bool}; hwi0) :
    {Hp.ImgOK.within(Hp.V.cells(nnx, m, c), x) == True{} : Bool}}
  K.bool.and_i(Hp.V.img(x, m, c) && Hp.V.is(Hp.V.at(x, st, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(nnx, m, c), x),
    K.bool.and_i(Hp.V.img(x, m, c), Hp.V.is(Hp.V.at(x, st, c, 0n), t), himg, hvis), hwi)

def up.nat_le_const_add(+a: Nat, +b: Nat, +c: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, c), Nat.add(b, c)) == True{} : Bool}:
  up.fromT(Nat.is_le(Nat.add(a, c), Nat.add(b, c)), up.nat_add_le_l(a, b, c, N.toLe(a, b, h)))

def up.len_con2(+a: U32, +b: U32, +L: List<&2, U32>) ->
  {List.length(&2, U32, Con{a, Con{b, L}}) == Nat.add(2n, List.length(&2, U32, L)) : Nat}:
  {==}

def up.make_st_cell(+cst: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(cst, r, v)), R.Alloc.cell(cst)) == v : Cr.Cir.Cell}:
  +ec = up.make_st_cells(cst, r, v)
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(cst, r, v)), R.Alloc.cell(cst)),
    Cr.Cir.Cells.get(Cr.Cir.Cells.set(Lg.St.cells(cst), R.Alloc.cell(cst), v), R.Alloc.cell(cst)), v,
    Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, R.Alloc.cell(cst)),
      Lg.St.cells(R.Make.st(cst, r, v)), Cr.Cir.Cells.set(Lg.St.cells(cst), R.Alloc.cell(cst), v), ec),
    up.cells_get_set_same(Lg.St.cells(cst), R.Alloc.cell(cst), v))

def up.h_fixed(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st)) == True{} : Bool}:
  up.imgok_fixed(x, Lg.St.cells(st), up.fix_imgok(x, st, up.h_fix(x, st, L, rs, fs, chs, hs)))

def up.cregs_len55(+x: Hp.Cx, +cst: Cr.Cir.State, +cregs: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, R.Regs.with(cst, cregs), L, rs, fs, chs) == True{} : Bool}) ->
  {List.length(&2, U32, cregs) == 55n : Nat}:
  +sw = R.Regs.with(cst, cregs)
  +hfix = up.h_fix(x, sw, L, rs, fs, chs, hs)
  Equal.trans(Nat, List.length(&2, U32, cregs), Lg.St.nregs(sw), 55n,
    Equal.sym(Nat, Lg.St.nregs(sw), List.length(&2, U32, cregs), up.wr_nregs(cst, cregs)),
    up.fix_nregs(x, sw, hfix))

def up.alloc_nz(+x: Hp.Cx, +cst: Cr.Cir.State, +cregs: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, R.Regs.with(cst, cregs), L, rs, fs, chs) == True{} : Bool}) ->
  {U32.is_zero(R.Alloc.cell(cst)) == False{} : Bool}:
  +sw = R.Regs.with(cst, cregs)
  +hroom = up.h_room(x, sw, L, rs, fs, chs, hs)
  +eac = Equal.trans(U32, R.Alloc.cell(sw), R.Alloc.cell(cst), R.Alloc.cell(cst),
    Equal.trans(U32, Bool.pick(U32, U32.is_zero(Lg.St.free(sw)), Lg.St.next(sw), Lg.St.free(sw)),
      Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), Lg.St.next(sw), Lg.St.free(cst)),
      Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), Lg.St.next(cst), Lg.St.free(cst)),
      Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_zero(z), Lg.St.next(sw), z), Lg.St.free(sw), Lg.St.free(cst), up.with_regs_free(cst, cregs)),
      Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_zero(Lg.St.free(cst)), z, Lg.St.free(cst)), Lg.St.next(sw), Lg.St.next(cst), up.with_regs_next(cst, cregs))),
    {==})
  up.pair_elim({K.Mem(L, R.Alloc.cell(sw)) == False{} : Bool}, {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(sw)) == True{} : Bool},
    {U32.is_zero(R.Alloc.cell(cst)) == False{} : Bool}, up.alloc_not_in_L(x, sw, L, hroom),
    hnm => hgt => (
      +hgtc = {(%eac : {U32.is_lt(Hp.Cx.im(x), _) == True{} : Bool}; hgt) : {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(cst)) == True{} : Bool}}
      +hpos = Z.lt.of(Hp.Cx.im(x), R.Alloc.cell(cst), hgtc)
      K.bool.case(U32.is_zero(R.Alloc.cell(cst)), {U32.is_zero(R.Alloc.cell(cst)) == False{} : Bool},
        hz => (
          +ez = K.u32.is_zero_t(R.Alloc.cell(cst), hz)
          +hle = N.le_rw_r(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(R.Alloc.cell(cst)), 0n,
            Equal.cong(U32, Nat, z => U32.to_nat(z), R.Alloc.cell(cst), 0, ez), hpos)
          Empty.absurd({U32.is_zero(R.Alloc.cell(cst)) == False{} : Bool},
            N.not_succ_le(U32.to_nat(Hp.Cx.im(x)), N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), 0n, U32.to_nat(Hp.Cx.im(x)), hle, N.le_zero(U32.to_nat(Hp.Cx.im(x))))))),
        hf => hf)))

def up.img_at_tm_next(+x: Hp.Cx, +st: Cr.Cir.State,
  +hfix: {Hp.Fix(x, st) == True{} : Bool}, +c: U32, +t: Bk.Term,
  +hat: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st), c, t) == True{} : Bool}) ->
  {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n) == Some{t} : Maybe<&2, Bk.Term>}:
  +m = Lg.St.cells(st)
  +im = Hp.Cx.im(x)
  +nim = U32.to_nat(im)
  +nnx = U32.to_nat(Lg.St.next(st))
  +h307 = up.imgok_im_ge(x, m, up.fix_imgok(x, st, hfix))
  +hle = N.le_trans(nim, U32.to_nat(Hp.Cx.fi(x)), nnx,
    N.le_trans(nim, 1n+nim, U32.to_nat(Hp.Cx.fi(x)), N.le_succ(nim, nim, N.le_refl(nim)),
      Z.lt.of(im, Hp.Cx.fi(x), up.fix_im_lt_fi(x, st, hfix))),
    Z.le.of(Hp.Cx.fi(x), Lg.St.next(st), up.fix_fi_le_nx(x, st, hfix)))
  +hvis0 = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t),
    K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(nim, m, c), x), hat))
  +etm0 = up.v_is_some(Hp.V.tm(nim, x, m, c, 0n), t, hvis0)
  +esum = Equal.trans(Nat, Nat.add(nim, Nat.sub(nnx, nim)), Nat.add(Nat.sub(nnx, nim), nim), nnx,
    Z.add.comm(nim, Nat.sub(nnx, nim)), Z.sub.add(nnx, nim, hle))
  Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(nnx, x, m, c, 0n), Hp.V.tm(Nat.add(nim, Nat.sub(nnx, nim)), x, m, c, 0n), Some{t},
    Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m, c, 0n), nnx, Nat.add(nim, Nat.sub(nnx, nim)), Equal.sym(Nat, Nat.add(nim, Nat.sub(nnx, nim)), nnx, esum)),
    Hp.view.more(nim, Nat.sub(nnx, nim), x, m, c, 0n, t, etm0))

def up.held_rw_cell(+x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +c2: U32, +d: Nat, +t: Bk.Term,
  +e: {c == c2 : U32},
  +hn: {Hp.V.Held(x, s, L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c), x, s, L) == True{} : Bool}) ->
  {Hp.V.Held(x, s, L, c2, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c2, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), c2), x, s, L) == True{} : Bool}:
  +ec = Equal.cong(U32, Bool,
    z => Hp.V.Held(x, s, L, z, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), z, d) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), z), x, s, L), c, c2, e)
  (%ec : {_ == True{} : Bool}; hn)

def up.set_is_cell(+st: Cr.Cir.State, +r: Nat, +v: U32, +c: U32) ->
  {Lg.St.is_cell(Lg.St.set(st, r, v), c) == Lg.St.is_cell(st, c) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.cell_after_set(+st: Cr.Cir.State, +r: Nat, +v: U32, +c: U32,
  +h: {Lg.St.is_cell(st, c) == True{} : Bool}) -> {Lg.St.is_cell(Lg.St.set(st, r, v), c) == True{} : Bool}:
  {(%Equal.sym(Bool, Lg.St.is_cell(Lg.St.set(st, r, v), c), Lg.St.is_cell(st, c), up.set_is_cell(st, r, v, c)) :
    {_ == True{} : Bool}; h) : {Lg.St.is_cell(Lg.St.set(st, r, v), c) == True{} : Bool}}

def up.held_state_eq(+x: Hp.Cx, +L: List<&2, U32>, +c: U32, +d: Nat, +t: Bk.Term,
  +s1: Cr.Cir.State, +s2: Cr.Cir.State, +e: {s1 == s2 : Cr.Cir.State},
  +hn: {Hp.V.Held(x, s1, L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), c, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), c), x, s1, L) == True{} : Bool}) ->
  {Hp.V.Held(x, s2, L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), c, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s2)), Lg.St.cells(s2), c), x, s2, L) == True{} : Bool}:
  +ec = Equal.cong(Cr.Cir.State, Bool,
    z => Hp.V.Held(x, z, L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(z)), Lg.St.cells(z), c, d) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(z)), Lg.St.cells(z), c), x, z, L), s1, s2, e)
  (%ec : {_ == True{} : Bool}; hn)

def up.h_state_eq(+x: Hp.Cx, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +s1: Cr.Cir.State, +s2: Cr.Cir.State, +e: {s1 == s2 : Cr.Cir.State},
  +hs: {Hp.H(x, s1, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, s2, L, rs, fs, chs) == True{} : Bool}:
  +ec = Equal.cong(Cr.Cir.State, Bool, z => Hp.H(x, z, L, rs, fs, chs), s1, s2, e)
  (%ec : {_ == True{} : Bool}; hs)

def up.tot_tup_after_inc4(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st0: Cr.Cir.State, +sv: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +c: U32, +p: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ca: U32, +cb: U32, +qv: U32,
  +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +hs2: {Hp.H(x, R.Regs.with(st2, sv), L, Con{Hp.Rt{cb, 0n, b}, Con{Hp.Rt{ca, 0n, a}, rs}}, fs, chs) == True{} : Bool},
  +eregs2: {Lg.St.regs(st2) == Lg.St.regs(Lg.St.set(st1, 4n, cb)) : List<&2, U32>},
  +enx2: {Lg.St.next(st2) == Lg.St.next(Lg.St.set(st1, 4n, cb)) : U32},
  +hag2: {Hp.Agree(L, Lg.St.cells(Lg.St.set(st1, 4n, cb)), Lg.St.cells(st2)) == True{} : Bool},
  +himg2: {I.ImgOK.agree(x, Lg.St.cells(Lg.St.set(st1, 4n, cb)), Lg.St.cells(st2)) == True{} : Bool},
  +hsame2: {R.Same(R.Regs.with(Lg.St.set(st1, 4n, cb), sv), R.Regs.with(st2, sv), []) == True{} : Bool},
  +hstat2: {R.Stat(R.Regs.with(st2, sv)) == R.Stat(R.Regs.with(Lg.St.set(st1, 4n, cb), sv)) : Nat},
  +hnregs1: {Nat.is_eq(Lg.St.nregs(st1), 7n) == True{} : Bool},
  +hreg2_1: {Lg.Reg(st1, 2n) == Some{qv} : Maybe<&2, U32>},
  +hreg3_1: {Lg.Reg(st1, 3n) == Some{ca} : Maybe<&2, U32>},
  +hag1: {Hp.Agree(L, Lg.St.cells(st0), Lg.St.cells(st1)) == True{} : Bool},
  +himg1: {I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st1)) == True{} : Bool},
  +hstat1: {R.Stat(st1) == R.Stat(st0) : Nat},
  +hnx1: {Lg.St.next(st1) == Lg.St.next(st0) : U32},
  +hfx1: {Lg.St.fixed(st1) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout1: {Lg.St.out(st1) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn1: {Lg.St.outn(st1) == Lg.St.outn(st0) : U32},
  +hpq: {qv == Mc.Img.quan(p) : U32}) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.set(1n, Mc.M.c(2)), Cr.Cir.Stmt.nop{}}, st2,
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost_fst(a), List.length(&2, U32, L))),
    u => up.Qb(x, st0, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, u), Lg.No):
  +sw2 = R.Regs.with(st2, sv)
  +S4 = Lg.St.set(st1, 4n, cb)
  +swS4 = R.Regs.with(S4, sv)
  +sF = Lg.St.set(st2, 1n, 2)
  +swF = R.Regs.with(sF, sv)
  +b_budget = I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost_fst(a), List.length(&2, U32, L)))
  +m0 = Lg.St.cells(st0)
  +m1 = Lg.St.cells(st1)
  +m2 = Lg.St.cells(st2)
  +mF = Lg.St.cells(sF)
  +enr_h1 = K.nat.is_eq_ok(Lg.St.nregs(st1), 7n, hnregs1)
  +hr1_4 = {(%Equal.sym(Nat, Lg.St.nregs(st1), 7n, enr_h1) : {Nat.is_lt(4n, _) == True{} : Bool}; {==}) :
    {Nat.is_lt(4n, Lg.St.nregs(st1)) == True{} : Bool}}
  +enr2_0 = Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), Lg.St.regs(st2), Lg.St.regs(S4), eregs2)
  +enr2_1 = Equal.trans(Nat, Lg.St.nregs(S4), Lg.St.nregs(st1), 7n, Lg.nregs.set(st1, 4n, cb), enr_h1)
  +enr2 = Equal.trans(Nat, Lg.St.nregs(st2), Lg.St.nregs(S4), 7n, enr2_0, enr2_1)
  +hr2_1 = {(%Equal.sym(Nat, Lg.St.nregs(st2), 7n, enr2) : {Nat.is_lt(1n, _) == True{} : Bool}; {==}) :
    {Nat.is_lt(1n, Lg.St.nregs(st2)) == True{} : Bool}}
  +er1 = up.ureg_set_same(st2, 1n, 2, hr2_1)
  +er2_setne = up.ureg_set_ne(st2, 1n, 2, 2n, hr2_1, {==})
  +er2_regs = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, 2n), List.get(&2, U32, Lg.St.regs(st2), 2n), Lg.Reg(S4, 2n),
    up.reg_list_get(st2, 2n),
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(st2), 2n), List.get(&2, U32, Lg.St.regs(S4), 2n), Lg.Reg(S4, 2n),
      Equal.cong(List<&2, U32>, Maybe<&2, U32>, z => List.get(&2, U32, z, 2n), Lg.St.regs(st2), Lg.St.regs(S4), eregs2),
      Equal.sym(Maybe<&2, U32>, Lg.Reg(S4, 2n), List.get(&2, U32, Lg.St.regs(S4), 2n), up.reg_list_get(S4, 2n))))
  +er2_eq2 = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(st2, 2n), Lg.Reg(S4, 2n), er2_regs)
  +er2_set4 = up.ureg_set_ne(st1, 4n, cb, 2n, hr1_4, {==})
  +er2_1 = up.st_reg_of(st1, 2n, qv, hreg2_1)
  +er2 = Equal.trans(U32, Lg.St.reg(sF, 2n), Lg.St.reg(st2, 2n), qv,
    er2_setne, Equal.trans(U32, Lg.St.reg(st2, 2n), Lg.St.reg(S4, 2n), qv,
      er2_eq2, Equal.trans(U32, Lg.St.reg(S4, 2n), Lg.St.reg(st1, 2n), qv, er2_set4, er2_1)))
  +er3_setne = up.ureg_set_ne(st2, 1n, 2, 3n, hr2_1, {==})
  +er3_regs = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, 3n), List.get(&2, U32, Lg.St.regs(st2), 3n), Lg.Reg(S4, 3n),
    up.reg_list_get(st2, 3n),
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(st2), 3n), List.get(&2, U32, Lg.St.regs(S4), 3n), Lg.Reg(S4, 3n),
      Equal.cong(List<&2, U32>, Maybe<&2, U32>, z => List.get(&2, U32, z, 3n), Lg.St.regs(st2), Lg.St.regs(S4), eregs2),
      Equal.sym(Maybe<&2, U32>, Lg.Reg(S4, 3n), List.get(&2, U32, Lg.St.regs(S4), 3n), up.reg_list_get(S4, 3n))))
  +er3_eq2 = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(st2, 3n), Lg.Reg(S4, 3n), er3_regs)
  +er3_set4 = up.ureg_set_ne(st1, 4n, cb, 3n, hr1_4, {==})
  +er3_1 = up.st_reg_of(st1, 3n, ca, hreg3_1)
  +er3 = Equal.trans(U32, Lg.St.reg(sF, 3n), Lg.St.reg(st2, 3n), ca,
    er3_setne, Equal.trans(U32, Lg.St.reg(st2, 3n), Lg.St.reg(S4, 3n), ca,
      er3_eq2, Equal.trans(U32, Lg.St.reg(S4, 3n), Lg.St.reg(st1, 3n), ca, er3_set4, er3_1)))
  +er4_setne = up.ureg_set_ne(st2, 1n, 2, 4n, hr2_1, {==})
  +er4_regs = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, 4n), List.get(&2, U32, Lg.St.regs(st2), 4n), Lg.Reg(S4, 4n),
    up.reg_list_get(st2, 4n),
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(st2), 4n), List.get(&2, U32, Lg.St.regs(S4), 4n), Lg.Reg(S4, 4n),
      Equal.cong(List<&2, U32>, Maybe<&2, U32>, z => List.get(&2, U32, z, 4n), Lg.St.regs(st2), Lg.St.regs(S4), eregs2),
      Equal.sym(Maybe<&2, U32>, Lg.Reg(S4, 4n), List.get(&2, U32, Lg.St.regs(S4), 4n), up.reg_list_get(S4, 4n))))
  +er4_eq2 = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(st2, 4n), Lg.Reg(S4, 4n), er4_regs)
  +er4_same = up.ureg_set_same(st1, 4n, cb, hr1_4)
  +er4 = Equal.trans(U32, Lg.St.reg(sF, 4n), Lg.St.reg(st2, 4n), cb,
    er4_setne, Equal.trans(U32, Lg.St.reg(st2, 4n), Lg.St.reg(S4, 4n), cb,
      er4_eq2, er4_same))
  +hres = K.bool.and_i(U32.is_eq(Lg.St.reg(sF, 1n), 2), U32.is_eq(Lg.St.reg(sF, 2n), Mc.Img.quan(p)),
    (%Equal.sym(U32, Lg.St.reg(sF, 1n), 2, er1) : {U32.is_eq(_, 2) == True{} : Bool}; up.u32_eq_refl(2)),
    (%Equal.sym(U32, Lg.St.reg(sF, 2n), Mc.Img.quan(p), Equal.trans(U32, Lg.St.reg(sF, 2n), qv, Mc.Img.quan(p), er2, hpq)) :
      {U32.is_eq(_, Mc.Img.quan(p)) == True{} : Bool}; up.u32_eq_refl(Mc.Img.quan(p))))
  +hswap = Hp.h.rts_swap(x, sw2, L, [], Hp.Rt{cb, 0n, b}, Hp.Rt{ca, 0n, a}, rs, fs, chs, hs2)
  +rootsReg : List<&2, Hp.Rt> = Con{Hp.Rt{Lg.St.reg(sF, 3n), 0n, a}, Con{Hp.Rt{Lg.St.reg(sF, 4n), 0n, b}, rs}}
  +rootsCa : List<&2, Hp.Rt> = Con{Hp.Rt{ca, 0n, a}, Con{Hp.Rt{cb, 0n, b}, rs}}
  +eR3 = Equal.cong(U32, List<&2, Hp.Rt>, z => Con{Hp.Rt{z, 0n, a}, Con{Hp.Rt{Lg.St.reg(sF, 4n), 0n, b}, rs}},
    Lg.St.reg(sF, 3n), ca, er3)
  +eRoots = Equal.trans(List<&2, Hp.Rt>, rootsReg, Con{Hp.Rt{ca, 0n, a}, Con{Hp.Rt{Lg.St.reg(sF, 4n), 0n, b}, rs}}, rootsCa,
    eR3,
    Equal.cong(U32, List<&2, Hp.Rt>, z => Con{Hp.Rt{ca, 0n, a}, Con{Hp.Rt{z, 0n, b}, rs}},
      Lg.St.reg(sF, 4n), cb, er4))
  +hH_body = {(%Equal.sym(Cr.Cir.State, swF, sw2, up.wr_sv_set(st2, 1n, 2, sv)) :
    {Hp.H(x, _, L, rootsCa, fs, chs) == True{} : Bool}; hswap) :
    {Hp.H(x, swF, L, rootsCa, fs, chs) == True{} : Bool}}
  +hH = {(%Equal.sym(List<&2, Hp.Rt>, rootsReg, rootsCa, eRoots) :
    {Hp.H(x, swF, L, _, fs, chs) == True{} : Bool}; hH_body) :
    {Hp.H(x, swF, L, R.Unpack.rts(Bk.Term.Tup{p, a, b}, Lg.St.reg(sF, 3n), Lg.St.reg(sF, 4n), rs), fs, chs) == True{} : Bool}}
  +ecS4 = up.set_cells(st1, 4n, cb)
  +hag2_1 = {(%ecS4 : {Hp.Agree(L, _, Lg.St.cells(st2)) == True{} : Bool}; hag2) :
    {Hp.Agree(L, m1, Lg.St.cells(st2)) == True{} : Bool}}
  +hagF0 = Hp.agree.trans(L, m0, m1, m2, hag1, hag2_1)
  +ecF = up.set_cells(st2, 1n, 2)
  +hagF = {(%Equal.sym(Cr.Cir.Cells, mF, m2, ecF) : {Hp.Agree(L, m0, _) == True{} : Bool}; hagF0) :
    {Hp.Agree(L, m0, mF) == True{} : Bool}}
  +himg2_1 = {(%ecS4 : {I.ImgOK.agree(x, _, Lg.St.cells(st2)) == True{} : Bool}; himg2) :
    {I.ImgOK.agree(x, m1, Lg.St.cells(st2)) == True{} : Bool}}
  +himgF0 = up.imgok_agree_trans(x, m0, m1, m2, himg1, himg2_1)
  +himgF = {(%Equal.sym(Cr.Cir.Cells, mF, m2, ecF) : {I.ImgOK.agree(x, m0, _) == True{} : Bool}; himgF0) :
    {I.ImgOK.agree(x, m0, mF) == True{} : Bool}}
  +estat_a = Equal.sym(Nat, R.Stat(sw2), R.Stat(st2), up.with_regs_stat(st2, sv))
  +estat_b = Equal.trans(Nat, R.Stat(st2), R.Stat(sw2), R.Stat(st1),
    estat_a, Equal.trans(Nat, R.Stat(sw2), R.Stat(swS4), R.Stat(st1),
      hstat2, Equal.trans(Nat, R.Stat(swS4), R.Stat(S4), R.Stat(st1),
        up.with_regs_stat(S4, sv), up.set_stat(st1, 4n, cb))))
  +estat_c = Equal.trans(Nat, R.Stat(st2), R.Stat(st1), R.Stat(st0), estat_b, hstat1)
  +estatF = Equal.trans(Nat, R.Stat(sF), R.Stat(st2), R.Stat(st0), up.set_stat(st2, 1n, 2), estat_c)
  +hstatF = {(%Equal.sym(Nat, R.Stat(sF), R.Stat(st0), estatF) :
    {Nat.is_le(_, R.Stat(st0)) == True{} : Bool}; up.nat_le_refl(R.Stat(st0))) :
    {Nat.is_le(R.Stat(sF), R.Stat(st0)) == True{} : Bool}}
  +enxF_2 = up.set_next(st2, 1n, 2)
  +enx2_1 = Equal.trans(U32, Lg.St.next(st2), Lg.St.next(S4), Lg.St.next(st1),
    enx2, up.set_next(st1, 4n, cb))
  +enxF = Equal.trans(U32, Lg.St.next(sF), Lg.St.next(st2), Lg.St.next(st0),
    enxF_2, Equal.trans(U32, Lg.St.next(st2), Lg.St.next(st1), Lg.St.next(st0), enx2_1, hnx1))
  +hhwF = {(%Equal.sym(U32, Lg.St.next(sF), Lg.St.next(st0), enxF) :
    {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st0)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.add(R.Unpack.cost_fst(a), List.length(&2, U32, L))))) == True{} : Bool};
    up.hw_refl(st0, Hp.Cx.fi(x), Nat.add(R.Unpack.cost_fst(a), List.length(&2, U32, L)))) :
    {R.Hw(st0, sF, Hp.Cx.fi(x), Nat.add(R.Unpack.cost_fst(a), List.length(&2, U32, L))) == True{} : Bool}}
  +efx2 = up.same_fixed(swS4, sw2, [], hsame2)
  +efx2_1 = Equal.trans(Lg.St.Fixed, Lg.St.fixed(st2), Lg.St.fixed(S4), Lg.St.fixed(st1),
    Equal.trans(Lg.St.Fixed, Lg.St.fixed(st2), Lg.St.fixed(sw2), Lg.St.fixed(S4),
      Equal.sym(Lg.St.Fixed, Lg.St.fixed(sw2), Lg.St.fixed(st2), up.with_regs_fixed(st2, sv)),
      Equal.trans(Lg.St.Fixed, Lg.St.fixed(sw2), Lg.St.fixed(swS4), Lg.St.fixed(S4),
        efx2, up.with_regs_fixed(S4, sv))),
    up.set_fixed(st1, 4n, cb))
  +efxF = Equal.trans(Lg.St.Fixed, Lg.St.fixed(sF), Lg.St.fixed(st2), Lg.St.fixed(st0),
    up.set_fixed(st2, 1n, 2), Equal.trans(Lg.St.Fixed, Lg.St.fixed(st2), Lg.St.fixed(st1), Lg.St.fixed(st0), efx2_1, hfx1))
  +eout2 = up.same_out(swS4, sw2, [], hsame2)
  +eout2_1 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st2), Lg.St.out(S4), Lg.St.out(st1),
    Equal.trans(List<&2, Word(8n)>, Lg.St.out(st2), Lg.St.out(sw2), Lg.St.out(S4),
      Equal.sym(List<&2, Word(8n)>, Lg.St.out(sw2), Lg.St.out(st2), up.with_regs_out(st2, sv)),
      Equal.trans(List<&2, Word(8n)>, Lg.St.out(sw2), Lg.St.out(swS4), Lg.St.out(S4),
        eout2, up.with_regs_out(S4, sv))),
    up.set_out(st1, 4n, cb))
  +eoutF = Equal.trans(List<&2, Word(8n)>, Lg.St.out(sF), Lg.St.out(st2), Lg.St.out(st0),
    up.set_out(st2, 1n, 2), Equal.trans(List<&2, Word(8n)>, Lg.St.out(st2), Lg.St.out(st1), Lg.St.out(st0), eout2_1, hout1))
  +eoutn2 = up.same_outn(swS4, sw2, [], hsame2)
  +eoutn2_1 = Equal.trans(U32, Lg.St.outn(st2), Lg.St.outn(S4), Lg.St.outn(st1),
    Equal.trans(U32, Lg.St.outn(st2), Lg.St.outn(sw2), Lg.St.outn(S4),
      Equal.sym(U32, Lg.St.outn(sw2), Lg.St.outn(st2), up.with_regs_outn(st2, sv)),
      Equal.trans(U32, Lg.St.outn(sw2), Lg.St.outn(swS4), Lg.St.outn(S4),
        eoutn2, up.with_regs_outn(S4, sv))),
    up.set_outn(st1, 4n, cb))
  +eoutnF = Equal.trans(U32, Lg.St.outn(sF), Lg.St.outn(st2), Lg.St.outn(st0),
    up.set_outn(st2, 1n, 2), Equal.trans(U32, Lg.St.outn(st2), Lg.St.outn(st1), Lg.St.outn(st0), eoutn2_1, houtn1))
  +enrF = Equal.trans(Nat, Lg.St.nregs(sF), Lg.St.nregs(st2), 7n,
    Lg.nregs.set(st2, 1n, 2), enr2)
  +hnrF = {(%Equal.sym(Nat, Lg.St.nregs(sF), 7n, enrF) : {Nat.is_eq(_, 7n) == True{} : Bool}; {==}) :
    {Nat.is_eq(Lg.St.nregs(sF), 7n) == True{} : Bool}}
  q = up.mk_Qb(x, st0, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, sF, L,
    hres, hH, hagF, up.fromT(Nat.is_le(List.length(&2, U32, L), Nat.add(R.Unpack.cost_fst(a), List.length(&2, U32, L))), N.le_add_l(R.Unpack.cost_fst(a), List.length(&2, U32, L))),
    hhwF, hstatF, himgF, hnrF, efxF, eoutF, eoutnF)
  t_nop = up.tot_nop(funcs, True{}, sF, b_budget, u => up.Qb(x, st0, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, u), Lg.No, q)
  up.tot_set_seq(funcs, True{}, 1n, Mc.M.c(2), Cr.Cir.Stmt.nop{}, st2, b_budget,
    u => up.Qb(x, st0, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, u), Lg.No, 2, {==}, hr2_1, t_nop)

def up.tot_tup_after_inc3(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st0: Cr.Cir.State, +sv: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +c: U32, +p: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +ca: U32, +cb: U32, +qv: U32,
  +st1: Cr.Cir.State,
  +hs1: {Hp.H(x, R.Regs.with(st1, sv), L, Con{Hp.Rt{ca, 0n, a}, rs}, fs, chs) == True{} : Bool},
  +hn_par1: {Hp.V.Held(x, R.Regs.with(st1, sv), L, c, 0n, Bk.Term.Tup{p, a, b}) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(R.Regs.with(st1, sv))), Lg.St.cells(R.Regs.with(st1, sv)), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(R.Regs.with(st1, sv))), Lg.St.cells(R.Regs.with(st1, sv)), c), x, R.Regs.with(st1, sv), L) == True{} : Bool},
  +htg1: {Hp.Tg(Lg.St.cells(st1), c) == 10 : U32},
  +hca_eq: {Hp.Fd(2n, Lg.St.cells(st1), c) == ca : U32},
  +hcb_eq: {Hp.Fd(3n, Lg.St.cells(st1), c) == cb : U32},
  +hs0: {Hp.H(x, R.Regs.with(st0, sv), L, rs, fs, chs) == True{} : Bool},
  +hn_cb0: {Hp.V.Held(x, R.Regs.with(st0, sv), L, cb, 0n, b) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(R.Regs.with(st0, sv))), Lg.St.cells(R.Regs.with(st0, sv)), cb, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(R.Regs.with(st0, sv))), Lg.St.cells(R.Regs.with(st0, sv)), cb), x, R.Regs.with(st0, sv), L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  hf1_o: (@+q: U32 -> @+hne: {U32.is_eq(ca, q) == False{} : Bool} -> {Hp.Fd(1n, Lg.St.cells(st1), q) == Hp.Fd(1n, Lg.St.cells(st0), q) : U32}),
  +hf1_s: {Hp.Fd(1n, Lg.St.cells(st1), ca) == Bool.pick(U32, Hp.Fl(Lg.St.cells(st0), ca, Mc.F.static()), Hp.Fd(1n, Lg.St.cells(st0), ca), U32.add(Hp.Fd(1n, Lg.St.cells(st0), ca), 1)) : U32},
  +hag1: {Hp.Agree(L, Lg.St.cells(st0), Lg.St.cells(st1)) == True{} : Bool},
  +himg1: {I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st1)) == True{} : Bool},
  +hstat1: {R.Stat(st1) == R.Stat(st0) : Nat},
  +hnx1: {Lg.St.next(st1) == Lg.St.next(st0) : U32},
  +hfx1: {Lg.St.fixed(st1) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout1: {Lg.St.out(st1) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn1: {Lg.St.outn(st1) == Lg.St.outn(st0) : U32},
  +hnregs1: {Nat.is_eq(Lg.St.nregs(st1), 7n) == True{} : Bool},
  +hreg0_1: {Lg.Reg(st1, 0n) == Some{c} : Maybe<&2, U32>},
  +hreg2_1: {Lg.Reg(st1, 2n) == Some{qv} : Maybe<&2, U32>},
  +hreg3_1: {Lg.Reg(st1, 3n) == Some{ca} : Maybe<&2, U32>},
  +hpq: {qv == Mc.Img.quan(p) : U32}) ->
  Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.set(4n, Mc.M.f(3n, Mc.M.g(0n))), Mc.M.inc(4n), Mc.M.set(1n, Mc.M.c(2))]), st1,
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost_fst(a), List.length(&2, U32, L))),
    u => up.Qb(x, st0, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, u), Lg.No):
  +sw0 = R.Regs.with(st0, sv)
  +sw1 = R.Regs.with(st1, sv)
  +m0 = Lg.St.cells(st0)
  +m1 = Lg.St.cells(st1)
  +b_budget = I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost_fst(a), List.length(&2, U32, L)))
  +roots1 : List<&2, Hp.Rt> = Con{Hp.Rt{ca, 0n, a}, rs}
  +htg_sw1 = Equal.trans(U32, Hp.Tg(Lg.St.cells(sw1), c), Hp.Tg(m1, c), 10,
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Tg(z, c), Lg.St.cells(sw1), m1, up.with_regs_cells(st1, sv)), htg1)
  +hn_cb1raw = up.tup_kid3(x, sw1, L, c, p, a, b, hn_par1, htg_sw1)
  +e_cbsw = Equal.trans(U32, Hp.Fd(3n, Lg.St.cells(sw1), c), Hp.Fd(3n, m1, c), cb,
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(3n, z, c), Lg.St.cells(sw1), m1, up.with_regs_cells(st1, sv)), hcb_eq)
  +h12r = K.bool.and_l(Hp.V.Held(x, sw1, L, Hp.Fd(3n, Lg.St.cells(sw1), c), 0n, b) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), Hp.Fd(3n, Lg.St.cells(sw1), c), 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), Hp.Fd(3n, Lg.St.cells(sw1), c)), x, sw1, L), hn_cb1raw)
  +hHeldr = K.bool.and_l(Hp.V.Held(x, sw1, L, Hp.Fd(3n, Lg.St.cells(sw1), c), 0n, b),
    Hp.V.rc(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), Hp.Fd(3n, Lg.St.cells(sw1), c), 0n), h12r)
  +hrcr = K.bool.and_r(Hp.V.Held(x, sw1, L, Hp.Fd(3n, Lg.St.cells(sw1), c), 0n, b),
    Hp.V.rc(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), Hp.Fd(3n, Lg.St.cells(sw1), c), 0n), h12r)
  +hallr = K.bool.and_r(Hp.V.Held(x, sw1, L, Hp.Fd(3n, Lg.St.cells(sw1), c), 0n, b) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), Hp.Fd(3n, Lg.St.cells(sw1), c), 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), Hp.Fd(3n, Lg.St.cells(sw1), c)), x, sw1, L), hn_cb1raw)
  +hHeld_cb = {(%e_cbsw : {Hp.V.Held(x, sw1, L, _, 0n, b) == True{} : Bool}; hHeldr) :
    {Hp.V.Held(x, sw1, L, cb, 0n, b) == True{} : Bool}}
  +hrc_cb = {(%e_cbsw : {Hp.V.rc(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), _, 0n) == True{} : Bool}; hrcr) :
    {Hp.V.rc(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), cb, 0n) == True{} : Bool}}
  +hall_cb = {(%e_cbsw : {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), _), x, sw1, L) == True{} : Bool}; hallr) :
    {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), cb), x, sw1, L) == True{} : Bool}}
  +hn_cb1 = K.bool.and_i(Hp.V.Held(x, sw1, L, cb, 0n, b) && Hp.V.rc(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), cb, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), cb), x, sw1, L),
    K.bool.and_i(Hp.V.Held(x, sw1, L, cb, 0n, b), Hp.V.rc(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), cb, 0n), hHeld_cb, hrc_cb), hall_cb)
  +hroom1 = up.h_room(x, sw1, L, roots1, fs, chs, hs1)
  +h12_c = K.bool.and_l(Hp.V.Held(x, sw1, L, c, 0n, Bk.Term.Tup{p, a, b}) && Hp.V.rc(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), c, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), c), x, sw1, L), hn_par1)
  +hHeld_c = K.bool.and_l(Hp.V.Held(x, sw1, L, c, 0n, Bk.Term.Tup{p, a, b}), Hp.V.rc(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), c, 0n), h12_c)
  +hin_c1 = K.bool.and_l(Hp.V.in(x, sw1, L, c), Hp.V.is(Hp.V.at(x, sw1, c, 0n), Bk.Term.Tup{p, a, b}), hHeld_c)
  +hcell_sw1 = RP.pr.in_is_cell(x, sw1, L, c, hroom1, hin_c1)
  +hcell1 = {(%up.with_regs_is_cell(st1, c, sv) : {_ == True{} : Bool}; hcell_sw1) :
    {Lg.St.is_cell(st1, c) == True{} : Bool}}
  +he0 = {hreg0_1 : {Cr.Cir.eval.in(True{}, Mc.M.g(0n), st1) == Some{c} : Maybe<&2, U32>}}
  +he4raw = up.eval_field(True{}, 3n, Mc.M.g(0n), st1, c, he0, hcell1)
  +he4 = {(%hcb_eq : {Cr.Cir.eval.in(True{}, Mc.M.f(3n, Mc.M.g(0n)), st1) == Some{_} : Maybe<&2, U32>}; he4raw) :
    {Cr.Cir.eval.in(True{}, Mc.M.f(3n, Mc.M.g(0n)), st1) == Some{cb} : Maybe<&2, U32>}}
  +enr_h1 = K.nat.is_eq_ok(Lg.St.nregs(st1), 7n, hnregs1)
  +hr1_4 = {(%Equal.sym(Nat, Lg.St.nregs(st1), 7n, enr_h1) : {Nat.is_lt(4n, _) == True{} : Bool}; {==}) :
    {Nat.is_lt(4n, Lg.St.nregs(st1)) == True{} : Bool}}
  +S4 = Lg.St.set(st1, 4n, cb)
  +hr4 = up.st_reg_set_same(st1, 4n, cb, hr1_4)
  +hs4 = up.h_set_sv(st1, 4n, cb, sv, x, L, roots1, fs, chs, hs1)
  +hn_cb4 = up.held_set_sv(st1, 4n, cb, sv, x, L, cb, 0n, b, hn_cb1)
  # child cb V.in in sw1
  +h12_cb = K.bool.and_l(Hp.V.Held(x, sw1, L, cb, 0n, b) && Hp.V.rc(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), cb, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), cb), x, sw1, L), hn_cb1)
  +hHeld_cb = K.bool.and_l(Hp.V.Held(x, sw1, L, cb, 0n, b), Hp.V.rc(U32.to_nat(Lg.St.next(sw1)), Lg.St.cells(sw1), cb, 0n), h12_cb)
  +hin_cb1 = K.bool.and_l(Hp.V.in(x, sw1, L, cb), Hp.V.is(Hp.V.at(x, sw1, cb, 0n), b), hHeld_cb)
  +ecellsS4 = up.set_cells(st1, 4n, cb)
  t_inc4 = up.inc_in(funcs, x, S4, sv, L, roots1, fs, chs, [], 4n, cb, b, b_budget, hr4, hs4, hn_cb4,
    hns => (
      +hns1 = Equal.trans(Bool, Hp.Fl(m1, cb, Mc.F.static()), Hp.Fl(Lg.St.cells(S4), cb, Mc.F.static()), False{},
        Equal.sym(Bool, Hp.Fl(Lg.St.cells(S4), cb, Mc.F.static()), Hp.Fl(m1, cb, Mc.F.static()),
          Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Fl(z, cb, Mc.F.static()), Lg.St.cells(S4), m1, ecellsS4)), hns)
      +hmem_cb = up.or_elim(K.Mem(L, cb), Hp.V.img(x, Lg.St.cells(sw1), cb), {K.Mem(L, cb) == True{} : Bool}, hin_cb1,
        hm => hm,
        himg => (
          +hfl_true = K.bool.and_r(Bool.not(U32.is_zero(cb)) && U32.is_le(cb, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(sw1), cb, Mc.F.static()), himg)
          +hfl_false = Equal.trans(Bool, Hp.Fl(Lg.St.cells(sw1), cb, Mc.F.static()), Hp.Fl(m1, cb, Mc.F.static()), False{},
            Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Fl(z, cb, Mc.F.static()), Lg.St.cells(sw1), m1, up.with_regs_cells(st1, sv)), hns1)
          K.bool.ff({K.Mem(L, cb) == True{} : Bool},
            Equal.trans(Bool, False{}, Hp.Fl(Lg.St.cells(sw1), cb, Mc.F.static()), True{},
              Equal.sym(Bool, Hp.Fl(Lg.St.cells(sw1), cb, Mc.F.static()), False{}, hfl_false), hfl_true))))
      +hsame_cb = up.agree_mem(L, m0, m1, cb, hag1, hmem_cb)
      +ef0_cb = up.u32_eq_ok(Hp.Fd(0n, m1, cb), Hp.Fd(0n, m0, cb),
        K.bool.and_l(U32.is_eq(Hp.Fd(0n, m1, cb), Hp.Fd(0n, m0, cb)), U32.is_eq(Hp.Fd(2n, m1, cb), Hp.Fd(2n, m0, cb)),
          K.bool.and_l(U32.is_eq(Hp.Fd(0n, m1, cb), Hp.Fd(0n, m0, cb)) && U32.is_eq(Hp.Fd(2n, m1, cb), Hp.Fd(2n, m0, cb)),
            U32.is_eq(Hp.Fd(3n, m1, cb), Hp.Fd(3n, m0, cb)), hsame_cb)))
      +hns0 = Equal.trans(Bool, Hp.Fl(m0, cb, Mc.F.static()), Hp.Fl(m1, cb, Mc.F.static()), False{},
        Equal.sym(Bool, Hp.Fl(m1, cb, Mc.F.static()), Hp.Fl(m0, cb, Mc.F.static()),
          Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m1, cb), Hp.Fd(0n, m0, cb), ef0_cb)), hns1)
      +hns0_sw0 = Equal.trans(Bool, Hp.Fl(Lg.St.cells(sw0), cb, Mc.F.static()), Hp.Fl(m0, cb, Mc.F.static()), False{},
        Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Fl(z, cb, Mc.F.static()), Lg.St.cells(sw0), m0, up.with_regs_cells(st0, sv)), hns0)
      +hlt231cb0 = up.held_count_lt_231(x, sw0, L, rs, fs, chs, cb, b, hs0, hb, hn_cb0, hns0_sw0)
      +hlt231cb0_m0 = {(%Equal.cong(Cr.Cir.Cells, Bool, z => U32.is_lt(Hp.Fd(1n, z, cb), 2147483648),
          Lg.St.cells(sw0), m0, up.with_regs_cells(st0, sv)) : {_ == True{} : Bool}; hlt231cb0) :
        {U32.is_lt(Hp.Fd(1n, m0, cb), 2147483648) == True{} : Bool}}
      +hbound_m1 = K.bool.case(U32.is_eq(ca, cb), {U32.is_lt(Hp.Fd(1n, m1, cb), 4294967295) == True{} : Bool},
        heq => (
          +eself_cb = up.inc1_self_cong(m0, m1, ca, cb, hf1_s, heq)
          +hpick = up.u32_lt_max_pick(Hp.Fl(m0, cb, Mc.F.static()), Hp.Fd(1n, m0, cb), hlt231cb0_m0)
          (%Equal.sym(U32, Hp.Fd(1n, m1, cb),
              Bool.pick(U32, Hp.Fl(m0, cb, Mc.F.static()), Hp.Fd(1n, m0, cb), U32.add(Hp.Fd(1n, m0, cb), 1)), eself_cb) :
            {U32.is_lt(_, 4294967295) == True{} : Bool}; hpick)),
        hne => (
          +hunch = hf1_o(cb, hne)
          +hlt0 = up.u32_lt_231_to_max(Hp.Fd(1n, m0, cb), hlt231cb0_m0)
          (%Equal.sym(U32, Hp.Fd(1n, m1, cb), Hp.Fd(1n, m0, cb), hunch) :
            {U32.is_lt(_, 4294967295) == True{} : Bool}; hlt0)))
      (%Equal.sym(Bool, U32.is_lt(Hp.Fd(1n, Lg.St.cells(S4), cb), 4294967295), U32.is_lt(Hp.Fd(1n, m1, cb), 4294967295),
          Equal.cong(Cr.Cir.Cells, Bool, z => U32.is_lt(Hp.Fd(1n, z, cb), 4294967295), Lg.St.cells(S4), m1, ecellsS4)) :
        {_ == True{} : Bool}; hbound_m1)),
    st2 => Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.set(1n, Mc.M.c(2)), Cr.Cir.Stmt.nop{}}, st2, b_budget,
      u => up.Qb(x, st0, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, u), Lg.No),
    st2 => hs2 => eregs2 => enx2 => hag2 => hks2 => himg2 => hsame2 => hstat2 => hf1o2 => hf1s2 => hf0all2 =>
      up.tot_tup_after_inc4(funcs, x, st0, sv, L, rs, fs, chs, c, p, a, b, ca, cb, qv, st1, st2,
        hs2, eregs2, enx2, hag2, himg2, hsame2, hstat2, hnregs1, hreg2_1, hreg3_1,
        hag1, himg1, hstat1, hnx1, hfx1, hout1, houtn1, hpq))
  t_inc4_seq = Lg.tot.seq.go(funcs, True{}, Mc.M.inc(4n),
    Cr.Cir.Stmt.seq{Mc.M.set(1n, Mc.M.c(2)), Cr.Cir.Stmt.nop{}}, S4, b_budget,
    u => up.Qb(x, st0, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, u), Lg.No, t_inc4)
  up.tot_set_seq(funcs, True{}, 4n, Mc.M.f(3n, Mc.M.g(0n)),
    Mc.M.do([Mc.M.inc(4n), Mc.M.set(1n, Mc.M.c(2))]), st1, b_budget,
    u => up.Qb(x, st0, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, u), Lg.No, cb, he4, hr1_4, t_inc4_seq)

def up.inc1_other_rew(+m1: Cr.Cir.Cells, +ms: Cr.Cir.Cells, +m0: Cr.Cir.Cells, +e: {ms == m0 : Cr.Cir.Cells},
  +ca: U32, f: (@+q: U32 -> @+hne: {U32.is_eq(ca, q) == False{} : Bool} -> {Hp.Fd(1n, m1, q) == Hp.Fd(1n, ms, q) : U32}),
  +q: U32, +hne: {U32.is_eq(ca, q) == False{} : Bool}) ->
  {Hp.Fd(1n, m1, q) == Hp.Fd(1n, m0, q) : U32}:
  Equal.trans(U32, Hp.Fd(1n, m1, q), Hp.Fd(1n, ms, q), Hp.Fd(1n, m0, q),
    f(q, hne), Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, q), ms, m0, e))

def up.tot_tup_case(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st0: Cr.Cir.State, +sv: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +c: U32, +p: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +hs0: {Hp.H(x, R.Regs.with(st0, sv), L, rs, fs, chs) == True{} : Bool},
  +hn0: {Hp.V.Held(x, R.Regs.with(st0, sv), L, c, 0n, Bk.Term.Tup{p, a, b}) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(R.Regs.with(st0, sv))), Lg.St.cells(R.Regs.with(st0, sv)), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(R.Regs.with(st0, sv))), Lg.St.cells(R.Regs.with(st0, sv)), c), x, R.Regs.with(st0, sv), L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +htg0: {Hp.Tg(Lg.St.cells(st0), c) == 10 : U32},
  +hpq: {Hp.Qn(Lg.St.cells(st0), c) == Mc.Img.quan(p) : U32}) ->
  Lg.Tot.go(funcs, True{}, up.c_tup(), R.Regs.with(st0, [c, 0, 0, 0, 0, 0, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost_fst(a), List.length(&2, U32, L))),
    u => up.Qb(x, st0, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, u), Lg.No):
  +RS0 : List<&2, U32> = [c, 0, 0, 0, 0, 0, 0]
  +cur0 = R.Regs.with(st0, RS0)
  +sw0 = R.Regs.with(st0, sv)
  +m0 = Lg.St.cells(st0)
  +qv = Hp.Qn(m0, c)
  +ca = Hp.Fd(2n, m0, c)
  +cb = Hp.Fd(3n, m0, c)
  +b_budget = I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost_fst(a), List.length(&2, U32, L)))
  +htg_sw0 = Equal.trans(U32, Hp.Tg(Lg.St.cells(sw0), c), Hp.Tg(m0, c), 10,
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Tg(z, c), Lg.St.cells(sw0), m0, up.with_regs_cells(st0, sv)), htg0)
  +hroom0 = up.h_room(x, sw0, L, rs, fs, chs, hs0)
  +h12_0 = K.bool.and_l(Hp.V.Held(x, sw0, L, c, 0n, Bk.Term.Tup{p, a, b}) && Hp.V.rc(U32.to_nat(Lg.St.next(sw0)), Lg.St.cells(sw0), c, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw0)), Lg.St.cells(sw0), c), x, sw0, L), hn0)
  +hHeld_0 = K.bool.and_l(Hp.V.Held(x, sw0, L, c, 0n, Bk.Term.Tup{p, a, b}), Hp.V.rc(U32.to_nat(Lg.St.next(sw0)), Lg.St.cells(sw0), c, 0n), h12_0)
  +hin_c0 = K.bool.and_l(Hp.V.in(x, sw0, L, c), Hp.V.is(Hp.V.at(x, sw0, c, 0n), Bk.Term.Tup{p, a, b}), hHeld_0)
  +hcell_sw0 = RP.pr.in_is_cell(x, sw0, L, c, hroom0, hin_c0)
  +hcell_st0 = {(%up.with_regs_is_cell(st0, c, sv) : {_ == True{} : Bool}; hcell_sw0) :
    {Lg.St.is_cell(st0, c) == True{} : Bool}}
  # children of c in state st0
  +hn_ca0raw = up.tup_kid2(x, sw0, L, c, p, a, b, hn0, htg_sw0)
  +e_ca_sw = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(sw0), c), Hp.Fd(2n, m0, c), ca,
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, c), Lg.St.cells(sw0), m0, up.with_regs_cells(st0, sv)), {==})
  +hn_ca0 = up.held_rw_cell(x, sw0, L, Hp.Fd(2n, Lg.St.cells(sw0), c), ca, 0n, a, e_ca_sw, hn_ca0raw)
  +hn_cb0raw = up.tup_kid3(x, sw0, L, c, p, a, b, hn0, htg_sw0)
  +e_cb_sw = Equal.trans(U32, Hp.Fd(3n, Lg.St.cells(sw0), c), Hp.Fd(3n, m0, c), cb,
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(3n, z, c), Lg.St.cells(sw0), m0, up.with_regs_cells(st0, sv)), {==})
  +hn_cb0 = up.held_rw_cell(x, sw0, L, Hp.Fd(3n, Lg.St.cells(sw0), c), cb, 0n, b, e_cb_sw, hn_cb0raw)
  # register and cell facts of cur0
  +hreg0_cur0 = Equal.trans(Maybe<&2, U32>, Lg.Reg(cur0, 0n), List.get(&2, U32, Lg.St.regs(cur0), 0n), Some{c},
    up.reg_list_get(cur0, 0n),
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(cur0), 0n), List.get(&2, U32, RS0, 0n), Some{c},
      Equal.cong(List<&2, U32>, Maybe<&2, U32>, z => List.get(&2, U32, z, 0n), Lg.St.regs(cur0), RS0, up.with_regs_regs(st0, RS0)), {==}))
  +elen_cur0 = Equal.trans(Nat, List.length(&2, U32, Lg.St.regs(cur0)), List.length(&2, U32, RS0), 7n,
    Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), Lg.St.regs(cur0), RS0, up.with_regs_regs(st0, RS0)),
    up.len_rs0(c))
  +enr_cur0 = Equal.trans(Nat, Lg.St.nregs(cur0), List.length(&2, U32, RS0), 7n, up.wr_nregs(st0, RS0), up.len_rs0(c))
  +hr1_2 = {(%Equal.sym(Nat, Lg.St.nregs(cur0), 7n, enr_cur0) : {Nat.is_lt(2n, _) == True{} : Bool}; {==}) :
    {Nat.is_lt(2n, Lg.St.nregs(cur0)) == True{} : Bool}}
  +hcell_cur0 = {(%Equal.sym(Bool, Lg.St.is_cell(cur0, c), Lg.St.is_cell(st0, c),
      up.with_regs_is_cell(st0, c, RS0)) : {_ == True{} : Bool}; hcell_st0) :
    {Lg.St.is_cell(cur0, c) == True{} : Bool}}
  +he0cur = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.g(0n), cur0), List.get(&2, U32, RS0, 0n), Some{c},
    up.wr_g(True{}, st0, RS0, 0n), {==})
  +heqraw = up.eval_q(True{}, Mc.M.g(0n), cur0, c, he0cur, hcell_cur0)
  +esq = Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Qn(z, c)}, Lg.St.cells(cur0), m0, up.with_regs_cells(st0, RS0))
  +heq0 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.q(Mc.M.g(0n)), cur0), Some{Hp.Qn(Lg.St.cells(cur0), c)}, Some{qv}, heqraw, esq)
  # state after set2
  +S1 = Lg.St.set(cur0, 2n, qv)
  +hreg0_S1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S1, 0n), Lg.Reg(cur0, 0n), Some{c},
    up.reg_set_ne(cur0, 2n, qv, 0n, hr1_2, {==}), hreg0_cur0)
  +hcell_S1 = up.cell_after_set(cur0, 2n, qv, c, hcell_cur0)
  +he3raw = up.eval_field(True{}, 2n, Mc.M.g(0n), S1, c, hreg0_S1, hcell_S1)
  +e_cS1_m0 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(S1), Lg.St.cells(cur0), m0,
    up.set_cells(cur0, 2n, qv), up.with_regs_cells(st0, RS0))
  +he3 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(0n)), S1), Some{Hp.Fd(2n, Lg.St.cells(S1), c)}, Some{ca},
    he3raw,
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(2n, z, c)}, Lg.St.cells(S1), m0, e_cS1_m0))
  +enr_S1 = Equal.trans(Nat, Lg.St.nregs(S1), Lg.St.nregs(cur0), 7n, Lg.nregs.set(cur0, 2n, qv), enr_cur0)
  +hr3_S1 = {(%Equal.sym(Nat, Lg.St.nregs(S1), 7n, enr_S1) : {Nat.is_lt(3n, _) == True{} : Bool}; {==}) :
    {Nat.is_lt(3n, Lg.St.nregs(S1)) == True{} : Bool}}
  +S2 = Lg.St.set(S1, 3n, ca)
  +e_cS2_m0 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(S2), Lg.St.cells(S1), m0,
    up.set_cells(S1, 3n, ca), e_cS1_m0)
  +e_cS2_sw0 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(S2), m0, Lg.St.cells(sw0),
    e_cS2_m0, Equal.sym(Cr.Cir.Cells, Lg.St.cells(sw0), m0, up.with_regs_cells(st0, sv)))
  +swS1 = R.Regs.with(S1, sv)
  +swS2 = R.Regs.with(S2, sv)
  +e_swS1_sw0 = Equal.trans(Cr.Cir.State, swS1, R.Regs.with(cur0, sv), sw0,
    up.wr_sv_set(cur0, 2n, qv, sv), up.with_regs_idem(st0, RS0, sv))
  +e_swS2_sw0 = Equal.trans(Cr.Cir.State, swS2, swS1, sw0, up.wr_sv_set(S1, 3n, ca, sv), e_swS1_sw0)
  +hs2 = up.h_state_eq(x, L, rs, fs, chs, sw0, swS2,
    Equal.sym(Cr.Cir.State, swS2, sw0, e_swS2_sw0), hs0)
  +hn_ca2 = up.held_state_eq(x, L, ca, 0n, a, sw0, swS2, Equal.sym(Cr.Cir.State, swS2, sw0, e_swS2_sw0), hn_ca0)
  # registers at S2
  +hreg0_S2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S2, 0n), Lg.Reg(S1, 0n), Some{c},
    up.reg_set_ne(S1, 3n, ca, 0n, hr3_S1, {==}), hreg0_S1)
  +hreg2_S1 = up.reg_set_same(cur0, 2n, qv, hr1_2)
  +hreg2_S2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S2, 2n), Lg.Reg(S1, 2n), Some{qv},
    up.reg_set_ne(S1, 3n, ca, 2n, hr3_S1, {==}), hreg2_S1)
  +hreg3_S2 = up.reg_set_same(S1, 3n, ca, hr3_S1)
  +hr3_S2lt = {(%Equal.sym(Nat, Lg.St.nregs(S2), 7n,
      Equal.trans(Nat, Lg.St.nregs(S2), Lg.St.nregs(S1), 7n, Lg.nregs.set(S1, 3n, ca), enr_S1)) :
      {Nat.is_lt(3n, _) == True{} : Bool}; {==}) :
    {Nat.is_lt(3n, Lg.St.nregs(S2)) == True{} : Bool}}
  +hr3 = up.st_reg_set_same(S1, 3n, ca, hr3_S1)
  # inc3 hlt bound
  +ks : List<&2, U32> = Con{c, Hp.V.cells(U32.to_nat(Lg.St.next(sw0)), Lg.St.cells(sw0), c)}
  t_inc3 = up.inc_in(funcs, x, S2, sv, L, rs, fs, chs, ks, 3n, ca, a, b_budget, hr3, hs2, hn_ca2,
    hns => (
      +hns_sw0 = Equal.trans(Bool, Hp.Fl(Lg.St.cells(sw0), ca, Mc.F.static()), Hp.Fl(Lg.St.cells(S2), ca, Mc.F.static()), False{},
        Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Fl(z, ca, Mc.F.static()), Lg.St.cells(sw0), Lg.St.cells(S2),
          Equal.sym(Cr.Cir.Cells, Lg.St.cells(S2), Lg.St.cells(sw0), e_cS2_sw0)), hns)
      +hlt231 = up.held_count_lt_231(x, sw0, L, rs, fs, chs, ca, a, hs0, hb, hn_ca0, hns_sw0)
      +hlt231_S2 = {(%Equal.cong(Cr.Cir.Cells, Bool, z => U32.is_lt(Hp.Fd(1n, z, ca), 2147483648),
          Lg.St.cells(sw0), Lg.St.cells(S2), Equal.sym(Cr.Cir.Cells, Lg.St.cells(S2), Lg.St.cells(sw0), e_cS2_sw0)) :
          {_ == True{} : Bool}; hlt231) :
        {U32.is_lt(Hp.Fd(1n, Lg.St.cells(S2), ca), 2147483648) == True{} : Bool}}
      up.u32_lt_231_to_max(Hp.Fd(1n, Lg.St.cells(S2), ca), hlt231_S2)),
    st1 => Lg.Tot.go(funcs, True{}, Mc.M.do([Mc.M.set(4n, Mc.M.f(3n, Mc.M.g(0n))), Mc.M.inc(4n), Mc.M.set(1n, Mc.M.c(2))]), st1,
      b_budget, u => up.Qb(x, st0, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, u), Lg.No),
    st1 => hs1 => eregs1 => enx1 => hag1S2 => hks1 => himg1S2 => hsame1 => hstat1raw => hf1_o_raw => hf1_s_raw => hf0_all =>
      (
        +sw1 = R.Regs.with(st1, sv)
        +m1 = Lg.St.cells(st1)
        # state links
        +e_sw1_sw0_next = Equal.trans(U32, Lg.St.next(sw1), Lg.St.next(st1), Lg.St.next(sw0),
          up.with_regs_next(st1, sv),
          Equal.trans(U32, Lg.St.next(st1), Lg.St.next(S2), Lg.St.next(sw0),
            enx1,
            Equal.trans(U32, Lg.St.next(S2), Lg.St.next(S1), Lg.St.next(sw0),
              up.set_next(S1, 3n, ca),
              Equal.trans(U32, Lg.St.next(S1), Lg.St.next(cur0), Lg.St.next(sw0),
                up.set_next(cur0, 2n, qv),
                Equal.trans(U32, Lg.St.next(cur0), Lg.St.next(st0), Lg.St.next(sw0),
                  up.with_regs_next(st0, RS0),
                  Equal.sym(U32, Lg.St.next(sw0), Lg.St.next(st0), up.with_regs_next(st0, sv)))))))
        # hks converted
        +hks_sw = up.agree_rw(ks, Lg.St.cells(S2), Lg.St.cells(st1), Lg.St.cells(sw0), Lg.St.cells(sw1),
          e_cS2_sw0, Equal.sym(Cr.Cir.Cells, Lg.St.cells(sw1), Lg.St.cells(st1), up.with_regs_cells(st1, sv)), hks1)
        +hn_par1 = up.held_after_agree(x, sw0, sw1, L, c, Bk.Term.Tup{p, a, b}, e_sw1_sw0_next, hks_sw, hn0)
        # hf1_o/s to st0
        +epick0 = Equal.cong(Cr.Cir.Cells, U32,
          z => Bool.pick(U32, Hp.Fl(z, ca, Mc.F.static()), Hp.Fd(1n, z, ca), U32.add(Hp.Fd(1n, z, ca), 1)),
          Lg.St.cells(S2), m0, e_cS2_m0)
        +hf1_s0 = Equal.trans(U32, Hp.Fd(1n, m1, ca),
          Bool.pick(U32, Hp.Fl(Lg.St.cells(S2), ca, Mc.F.static()), Hp.Fd(1n, Lg.St.cells(S2), ca), U32.add(Hp.Fd(1n, Lg.St.cells(S2), ca), 1)),
          Bool.pick(U32, Hp.Fl(m0, ca, Mc.F.static()), Hp.Fd(1n, m0, ca), U32.add(Hp.Fd(1n, m0, ca), 1)), hf1_s_raw, epick0)
        # tag of c at st1
        +efd0_1_0 = Equal.trans(U32, Hp.Fd(0n, m1, c), Hp.Fd(0n, Lg.St.cells(S2), c), Hp.Fd(0n, m0, c),
          hf0_all(c), Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(0n, z, c), Lg.St.cells(S2), m0, e_cS2_m0))
        +htg1 = Equal.trans(U32, Hp.Tg(m1, c), Hp.Tg(m0, c), 10,
          Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m1, c), Hp.Fd(0n, m0, c), efd0_1_0), htg0)
        # agreement facts
        +hag1 = up.agree_rw(L, Lg.St.cells(S2), Lg.St.cells(st1), m0, m1, e_cS2_m0, {==}, hag1S2)
        +himg1 = up.imgok_rw(x, Lg.St.cells(S2), Lg.St.cells(st1), m0, m1, e_cS2_m0, {==}, himg1S2)
        # hks same cell fields
        +hks_m = up.agree_rw(ks, Lg.St.cells(S2), Lg.St.cells(st1), m0, m1, e_cS2_m0, {==}, hks1)
        +hsame_c = K.bool.and_l(Hp.V.same(m0, m1, c),
          Hp.Agree(Hp.V.cells(U32.to_nat(Lg.St.next(sw0)), Lg.St.cells(sw0), c), m0, m1), hks_m)
        +hf02 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m1, c), Hp.Fd(0n, m0, c)) && U32.is_eq(Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c)),
          U32.is_eq(Hp.Fd(3n, m1, c), Hp.Fd(3n, m0, c)), hsame_c)
        +hFd0eq = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m1, c), Hp.Fd(0n, m0, c)), U32.is_eq(Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c)), hf02)
        +hca_eq = up.u32_eq_ok(Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c),
          K.bool.and_r(U32.is_eq(Hp.Fd(0n, m1, c), Hp.Fd(0n, m0, c)), U32.is_eq(Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c)), hf02))
        +hcb_eq = up.u32_eq_ok(Hp.Fd(3n, m1, c), Hp.Fd(3n, m0, c),
          K.bool.and_r(U32.is_eq(Hp.Fd(0n, m1, c), Hp.Fd(0n, m0, c)) && U32.is_eq(Hp.Fd(2n, m1, c), Hp.Fd(2n, m0, c)),
            U32.is_eq(Hp.Fd(3n, m1, c), Hp.Fd(3n, m0, c)), hsame_c))
        # stat/next/fixed/out/outn
        +hstat1 = Equal.trans(Nat, R.Stat(st1), R.Stat(sw1), R.Stat(st0),
          Equal.sym(Nat, R.Stat(sw1), R.Stat(st1), up.with_regs_stat(st1, sv)),
          Equal.trans(Nat, R.Stat(sw1), R.Stat(swS2), R.Stat(st0),
            hstat1raw,
            Equal.trans(Nat, R.Stat(swS2), R.Stat(S2), R.Stat(st0),
              up.with_regs_stat(S2, sv),
              Equal.trans(Nat, R.Stat(S2), R.Stat(S1), R.Stat(st0),
                up.set_stat(S1, 3n, ca),
                Equal.trans(Nat, R.Stat(S1), R.Stat(cur0), R.Stat(st0),
                  up.set_stat(cur0, 2n, qv),
                  up.with_regs_stat(st0, RS0))))))
        +hnx1 = Equal.trans(U32, Lg.St.next(st1), Lg.St.next(S2), Lg.St.next(st0), enx1,
          Equal.trans(U32, Lg.St.next(S2), Lg.St.next(S1), Lg.St.next(st0),
            up.set_next(S1, 3n, ca),
            Equal.trans(U32, Lg.St.next(S1), Lg.St.next(cur0), Lg.St.next(st0),
              up.set_next(cur0, 2n, qv), up.with_regs_next(st0, RS0))))
        +efx2 = up.same_fixed(swS2, sw1, [], hsame1)
        +hfx1 = Equal.trans(Lg.St.Fixed, Lg.St.fixed(st1), Lg.St.fixed(sw1), Lg.St.fixed(st0),
          Equal.sym(Lg.St.Fixed, Lg.St.fixed(sw1), Lg.St.fixed(st1), up.with_regs_fixed(st1, sv)),
          Equal.trans(Lg.St.Fixed, Lg.St.fixed(sw1), Lg.St.fixed(swS2), Lg.St.fixed(st0),
            efx2,
            Equal.trans(Lg.St.Fixed, Lg.St.fixed(swS2), Lg.St.fixed(S2), Lg.St.fixed(st0),
              up.with_regs_fixed(S2, sv),
              Equal.trans(Lg.St.Fixed, Lg.St.fixed(S2), Lg.St.fixed(S1), Lg.St.fixed(st0),
                up.set_fixed(S1, 3n, ca),
                Equal.trans(Lg.St.Fixed, Lg.St.fixed(S1), Lg.St.fixed(cur0), Lg.St.fixed(st0),
                  up.set_fixed(cur0, 2n, qv), up.with_regs_fixed(st0, RS0))))))
        +eo2 = up.same_out(swS2, sw1, [], hsame1)
        +hout1 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st1), Lg.St.out(sw1), Lg.St.out(st0),
          Equal.sym(List<&2, Word(8n)>, Lg.St.out(sw1), Lg.St.out(st1), up.with_regs_out(st1, sv)),
          Equal.trans(List<&2, Word(8n)>, Lg.St.out(sw1), Lg.St.out(swS2), Lg.St.out(st0),
            eo2,
            Equal.trans(List<&2, Word(8n)>, Lg.St.out(swS2), Lg.St.out(S2), Lg.St.out(st0),
              up.with_regs_out(S2, sv),
              Equal.trans(List<&2, Word(8n)>, Lg.St.out(S2), Lg.St.out(S1), Lg.St.out(st0),
                up.set_out(S1, 3n, ca),
                Equal.trans(List<&2, Word(8n)>, Lg.St.out(S1), Lg.St.out(cur0), Lg.St.out(st0),
                  up.set_out(cur0, 2n, qv), up.with_regs_out(st0, RS0))))))
        +eon2 = up.same_outn(swS2, sw1, [], hsame1)
        +houtn1 = Equal.trans(U32, Lg.St.outn(st1), Lg.St.outn(sw1), Lg.St.outn(st0),
          Equal.sym(U32, Lg.St.outn(sw1), Lg.St.outn(st1), up.with_regs_outn(st1, sv)),
          Equal.trans(U32, Lg.St.outn(sw1), Lg.St.outn(swS2), Lg.St.outn(st0),
            eon2,
            Equal.trans(U32, Lg.St.outn(swS2), Lg.St.outn(S2), Lg.St.outn(st0),
              up.with_regs_outn(S2, sv),
              Equal.trans(U32, Lg.St.outn(S2), Lg.St.outn(S1), Lg.St.outn(st0),
                up.set_outn(S1, 3n, ca),
                Equal.trans(U32, Lg.St.outn(S1), Lg.St.outn(cur0), Lg.St.outn(st0),
                  up.set_outn(cur0, 2n, qv), up.with_regs_outn(st0, RS0))))))
        # nregs and registers at st1
        +enrS2 = Equal.trans(Nat, Lg.St.nregs(S2), Lg.St.nregs(S1), 7n, Lg.nregs.set(S1, 3n, ca), enr_S1)
        +enr1 = Equal.trans(Nat, Lg.St.nregs(st1), Lg.St.nregs(S2), 7n,
          Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), Lg.St.regs(st1), Lg.St.regs(S2), eregs1), enrS2)
        +hnregs1 = {(%Equal.sym(Nat, Lg.St.nregs(st1), 7n, enr1) : {Nat.is_eq(_, 7n) == True{} : Bool}; {==}) :
          {Nat.is_eq(Lg.St.nregs(st1), 7n) == True{} : Bool}}
        +hreg0_1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, 0n), Lg.Reg(S2, 0n), Some{c},
          up.reg_rw_regs(st1, S2, 0n, eregs1), hreg0_S2)
        +hreg2_1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, 2n), Lg.Reg(S2, 2n), Some{qv},
          up.reg_rw_regs(st1, S2, 2n, eregs1), hreg2_S2)
        +hreg3_1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, 3n), Lg.Reg(S2, 3n), Some{ca},
          up.reg_rw_regs(st1, S2, 3n, eregs1), hreg3_S2)
        up.tot_tup_after_inc3(funcs, x, st0, sv, L, rs, fs, chs, c, p, a, b, ca, cb, qv, st1,
          hs1, hn_par1, htg1, hca_eq, hcb_eq, hs0, hn_cb0, hb,
          (q => hne => up.inc1_other_rew(m1, Lg.St.cells(S2), m0, e_cS2_m0, ca, hf1_o_raw, q, hne)), hf1_s0,
          hag1, himg1, hstat1, hnx1, hfx1, hout1, houtn1, hnregs1, hreg0_1, hreg2_1, hreg3_1, hpq)))
  t_inc3_seq = Lg.tot.seq.go(funcs, True{}, Mc.M.inc(3n),
    Mc.M.do([Mc.M.set(4n, Mc.M.f(3n, Mc.M.g(0n))), Mc.M.inc(4n), Mc.M.set(1n, Mc.M.c(2))]), S2, b_budget,
    u => up.Qb(x, st0, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, u), Lg.No, t_inc3)
  t_set3 = up.tot_set_seq(funcs, True{}, 3n, Mc.M.f(2n, Mc.M.g(0n)),
    Mc.M.do([Mc.M.inc(3n), Mc.M.set(4n, Mc.M.f(3n, Mc.M.g(0n))), Mc.M.inc(4n), Mc.M.set(1n, Mc.M.c(2))]), S1, b_budget,
    u => up.Qb(x, st0, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, u), Lg.No, ca, he3, hr3_S1, t_inc3_seq)
  up.tot_set_seq(funcs, True{}, 2n, Mc.M.q(Mc.M.g(0n)),
    Mc.M.do([Mc.M.set(3n, Mc.M.f(2n, Mc.M.g(0n))), Mc.M.inc(3n), Mc.M.set(4n, Mc.M.f(3n, Mc.M.g(0n))),
      Mc.M.inc(4n), Mc.M.set(1n, Mc.M.c(2))]), cur0, b_budget,
    u => up.Qb(x, st0, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, u), Lg.No, qv, heq0, hr1_2, t_set3)

def up.tot_u32_after_make4(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st0: Cr.Cir.State, +sv: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +c: U32, +v: U32, +st4: Cr.Cir.State, +alloc4: U32, +alloc5: U32, +labu: U32,
  +L4: List<&2, U32>,
  +hs4: {Hp.H(x, R.Regs.with(st4, sv), L4, Con{Hp.Rt{alloc4, 0n, Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(32n, v), Bk.Term.Lab{Pg.Program.name.unit()}}}, rs}, fs, chs) == True{} : Bool},
  +hL4: {L4 == Con{alloc4, Con{alloc5, L}} : List<&2, U32>},
  +hreg2_4: {Lg.Reg(st4, 2n) == Some{1} : Maybe<&2, U32>},
  +hreg3_4: {Lg.Reg(st4, 3n) == Some{labu} : Maybe<&2, U32>},
  +hreg4_4: {Lg.Reg(st4, 4n) == Some{alloc4} : Maybe<&2, U32>},
  +hnregs4: {Nat.is_eq(Lg.St.nregs(st4), 7n) == True{} : Bool},
  +hlen4: {Nat.is_le(List.length(&2, U32, Con{alloc4, Con{alloc5, L}}), Nat.add(3n, List.length(&2, U32, L))) == True{} : Bool},
  +hhw4: {R.Hw(st0, st4, Hp.Cx.fi(x), Nat.add(3n, List.length(&2, U32, L))) == True{} : Bool},
  +hstat4: {Nat.is_le(R.Stat(st4), R.Stat(st0)) == True{} : Bool},
  +hagg4: {Hp.Agree(L, Lg.St.cells(st0), Lg.St.cells(st4)) == True{} : Bool},
  +himg4: {I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st4)) == True{} : Bool},
  +hfx4: {Lg.St.fixed(st4) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout4: {Lg.St.out(st4) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn4: {Lg.St.outn(st4) == Lg.St.outn(st0) : U32},
  +hlabu_eq: {labu == Mc.I.lab(Mc.N.u32()) : U32}) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.set(1n, Mc.M.c(2)), Cr.Cir.Stmt.nop{}}, st4,
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(3n, List.length(&2, U32, L))),
    u => up.Qb(x, st0, sv, L, rs, fs, chs, Hp.V.u32(v), u), Lg.No):
  +sw4 = R.Regs.with(st4, sv)
  +sF = Lg.St.set(st4, 1n, 2)
  +swF = R.Regs.with(sF, sv)
  +b_budget = I.Cells.bytes(Hp.Cx.fi(x), Nat.add(3n, List.length(&2, U32, L)))
  +t4 : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, Hp.V.word(32n, v), Bk.Term.Lab{Pg.Program.name.unit()}}
  +m0 = Lg.St.cells(st0)
  +m4 = Lg.St.cells(st4)
  +mF = Lg.St.cells(sF)
  # final register facts
  +enr_h4 = K.nat.is_eq_ok(Lg.St.nregs(st4), 7n, hnregs4)
  +hr1_4 = {(%Equal.sym(Nat, Lg.St.nregs(st4), 7n, enr_h4) : {Nat.is_lt(1n, _) == True{} : Bool}; {==}) :
    {Nat.is_lt(1n, Lg.St.nregs(st4)) == True{} : Bool}}
  +er1 = up.ureg_set_same(st4, 1n, 2, hr1_4)
  +er2s = up.ureg_set_ne(st4, 1n, 2, 2n, hr1_4, {==})
  +er2_4 = up.st_reg_of(st4, 2n, 1, hreg2_4)
  +er2 = Equal.trans(U32, Lg.St.reg(sF, 2n), Lg.St.reg(st4, 2n), 1, er2s, er2_4)
  +er3s = up.ureg_set_ne(st4, 1n, 2, 3n, hr1_4, {==})
  +er3_4 = up.st_reg_of(st4, 3n, labu, hreg3_4)
  +er3 = Equal.trans(U32, Lg.St.reg(sF, 3n), Lg.St.reg(st4, 3n), labu, er3s, er3_4)
  +er4s = up.ureg_set_ne(st4, 1n, 2, 4n, hr1_4, {==})
  +er4_4 = up.st_reg_of(st4, 4n, alloc4, hreg4_4)
  +er4 = Equal.trans(U32, Lg.St.reg(sF, 4n), Lg.St.reg(st4, 4n), alloc4, er4s, er4_4)
  # result
  +hres = K.bool.and_i(U32.is_eq(Lg.St.reg(sF, 1n), 2), U32.is_eq(Lg.St.reg(sF, 2n), 1),
    (%Equal.sym(U32, Lg.St.reg(sF, 1n), 2, er1) : {U32.is_eq(_, 2) == True{} : Bool}; up.u32_eq_refl(2)),
    (%Equal.sym(U32, Lg.St.reg(sF, 2n), 1, er2) : {U32.is_eq(_, 1) == True{} : Bool}; up.u32_eq_refl(1)))
  # label u32 root
  +hfxd4 = up.h_fixed(x, sw4, L4, Con{Hp.Rt{alloc4, 0n, t4}, rs}, fs, chs, hs4)
  +hlabu = up.fix_lab_u32(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(sw4), hfxd4)
  +hroot5 = up.img_lab_root(x, sw4, L4, Con{Hp.Rt{alloc4, 0n, t4}, rs}, fs, chs, Mc.N.u32(), Mc.Img.name.u32(), hs4, hlabu)
  +eState = Equal.sym(Cr.Cir.State, swF, sw4, up.wr_sv_set(st4, 1n, 2, sv))
  +hHstate = up.h_state_eq(x, L4, Con{Hp.Rt{Mc.I.lab(Mc.N.u32()), 0n, Bk.Term.Lab{Mc.Img.name.u32()}}, Con{Hp.Rt{alloc4, 0n, t4}, rs}}, fs, chs,
    sw4, swF, eState, hroot5)
  +rootsReg : List<&2, Hp.Rt> = Con{Hp.Rt{Lg.St.reg(sF, 3n), 0n, Bk.Term.Lab{Mc.Img.name.u32()}}, Con{Hp.Rt{Lg.St.reg(sF, 4n), 0n, t4}, rs}}
  +rootsFix : List<&2, Hp.Rt> = Con{Hp.Rt{Mc.I.lab(Mc.N.u32()), 0n, Bk.Term.Lab{Mc.Img.name.u32()}}, Con{Hp.Rt{alloc4, 0n, t4}, rs}}
  +er3c = Equal.trans(U32, Lg.St.reg(sF, 3n), labu, Mc.I.lab(Mc.N.u32()), er3, hlabu_eq)
  +eR3 = Equal.cong(U32, List<&2, Hp.Rt>, z => Con{Hp.Rt{z, 0n, Bk.Term.Lab{Mc.Img.name.u32()}}, Con{Hp.Rt{Lg.St.reg(sF, 4n), 0n, t4}, rs}},
    Lg.St.reg(sF, 3n), Mc.I.lab(Mc.N.u32()), er3c)
  +eRoots = Equal.trans(List<&2, Hp.Rt>, rootsReg, Con{Hp.Rt{Mc.I.lab(Mc.N.u32()), 0n, Bk.Term.Lab{Mc.Img.name.u32()}}, Con{Hp.Rt{Lg.St.reg(sF, 4n), 0n, t4}, rs}}, rootsFix,
    eR3,
    Equal.cong(U32, List<&2, Hp.Rt>, z => Con{Hp.Rt{Mc.I.lab(Mc.N.u32()), 0n, Bk.Term.Lab{Mc.Img.name.u32()}}, Con{Hp.Rt{z, 0n, t4}, rs}},
      Lg.St.reg(sF, 4n), alloc4, er4))
  +hH = {(%Equal.sym(List<&2, Hp.Rt>, rootsReg, rootsFix, eRoots) :
      {Hp.H(x, swF, L4, _, fs, chs) == True{} : Bool}; hHstate) :
    {Hp.H(x, swF, L4, R.Unpack.rts(Hp.V.u32(v), Lg.St.reg(sF, 3n), Lg.St.reg(sF, 4n), rs), fs, chs) == True{} : Bool}}
  # other invariants
  +ecF = up.set_cells(st4, 1n, 2)
  +haggF = {(%Equal.sym(Cr.Cir.Cells, mF, m4, ecF) : {Hp.Agree(L, m0, _) == True{} : Bool}; hagg4) :
    {Hp.Agree(L, m0, mF) == True{} : Bool}}
  +himgF = {(%Equal.sym(Cr.Cir.Cells, mF, m4, ecF) : {I.ImgOK.agree(x, m0, _) == True{} : Bool}; himg4) :
    {I.ImgOK.agree(x, m0, mF) == True{} : Bool}}
  +enxF = up.set_next(st4, 1n, 2)
  +hhwF = {(%Equal.sym(U32, Lg.St.next(sF), Lg.St.next(st4), enxF) :
      {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st0)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.add(3n, List.length(&2, U32, L))))) == True{} : Bool};
      hhw4) : {R.Hw(st0, sF, Hp.Cx.fi(x), Nat.add(3n, List.length(&2, U32, L))) == True{} : Bool}}
  +estatF = up.set_stat(st4, 1n, 2)
  +hstatF = {(%Equal.sym(Nat, R.Stat(sF), R.Stat(st4), estatF) : {Nat.is_le(_, R.Stat(st0)) == True{} : Bool}; hstat4) :
    {Nat.is_le(R.Stat(sF), R.Stat(st0)) == True{} : Bool}}
  +efxF = Equal.trans(Lg.St.Fixed, Lg.St.fixed(sF), Lg.St.fixed(st4), Lg.St.fixed(st0), up.set_fixed(st4, 1n, 2), hfx4)
  +eoutF = Equal.trans(List<&2, Word(8n)>, Lg.St.out(sF), Lg.St.out(st4), Lg.St.out(st0), up.set_out(st4, 1n, 2), hout4)
  +eoutnF = Equal.trans(U32, Lg.St.outn(sF), Lg.St.outn(st4), Lg.St.outn(st0), up.set_outn(st4, 1n, 2), houtn4)
  +enrF = Equal.trans(Nat, Lg.St.nregs(sF), Lg.St.nregs(st4), 7n, Lg.nregs.set(st4, 1n, 2), enr_h4)
  +hnrF = {(%Equal.sym(Nat, Lg.St.nregs(sF), 7n, enrF) : {Nat.is_eq(_, 7n) == True{} : Bool}; {==}) :
    {Nat.is_eq(Lg.St.nregs(sF), 7n) == True{} : Bool}}
  +elenF = Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), L4, Con{alloc4, Con{alloc5, L}}, hL4)
  +hlenF = {(%Equal.sym(Nat, List.length(&2, U32, L4), List.length(&2, U32, Con{alloc4, Con{alloc5, L}}), elenF) :
      {Nat.is_le(_, Nat.add(3n, List.length(&2, U32, L))) == True{} : Bool}; hlen4) :
    {Nat.is_le(List.length(&2, U32, L4), Nat.add(3n, List.length(&2, U32, L))) == True{} : Bool}}
  q = up.mk_Qb(x, st0, sv, L, rs, fs, chs, Hp.V.u32(v), sF, L4,
    hres, hH, haggF, hlenF, hhwF, hstatF, himgF, hnrF, efxF, eoutF, eoutnF)
  t_nop = up.tot_nop(funcs, True{}, sF, b_budget, u => up.Qb(x, st0, sv, L, rs, fs, chs, Hp.V.u32(v), u), Lg.No, q)
  up.tot_set_seq(funcs, True{}, 1n, Mc.M.c(2), Cr.Cir.Stmt.nop{}, st4, b_budget,
    u => up.Qb(x, st0, sv, L, rs, fs, chs, Hp.V.u32(v), u), Lg.No, 2, {==}, hr1_4, t_nop)

def up.tot_pair_tail(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st0: Cr.Cir.State, +sv: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +id: U32, +k: List<&2, Word(8n)>, +t4: Bk.Term, +st4: Cr.Cir.State, +alloc4: U32, +labu: U32,
  +L4: List<&2, U32>,
  +hs4: {Hp.H(x, R.Regs.with(st4, sv), L4, Con{Hp.Rt{alloc4, 0n, t4}, rs}, fs, chs) == True{} : Bool},
  +hreg2_4: {Lg.Reg(st4, 2n) == Some{1} : Maybe<&2, U32>},
  +hreg3_4: {Lg.Reg(st4, 3n) == Some{labu} : Maybe<&2, U32>},
  +hreg4_4: {Lg.Reg(st4, 4n) == Some{alloc4} : Maybe<&2, U32>},
  +hnregs4: {Nat.is_eq(Lg.St.nregs(st4), 7n) == True{} : Bool},
  +hlen4: {Nat.is_le(List.length(&2, U32, L4), Nat.add(3n, List.length(&2, U32, L))) == True{} : Bool},
  +hhw4: {R.Hw(st0, st4, Hp.Cx.fi(x), Nat.add(3n, List.length(&2, U32, L))) == True{} : Bool},
  +hstat4: {Nat.is_le(R.Stat(st4), R.Stat(st0)) == True{} : Bool},
  +hagg4: {Hp.Agree(L, Lg.St.cells(st0), Lg.St.cells(st4)) == True{} : Bool},
  +himg4: {I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st4)) == True{} : Bool},
  +hfx4: {Lg.St.fixed(st4) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout4: {Lg.St.out(st4) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn4: {Lg.St.outn(st4) == Lg.St.outn(st0) : U32},
  +hlabu_eq: {labu == Mc.I.lab(id) : U32},
  hlabf: @+m: Cr.Cir.Cells -> @+hf: {Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) == True{} : Bool} ->
    {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, id, k) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.seq{Mc.M.set(1n, Mc.M.c(2)), Cr.Cir.Stmt.nop{}}, st4,
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(3n, List.length(&2, U32, L))),
    u => up.Qb(x, st0, sv, L, rs, fs, chs, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, t4}, u), Lg.No):
  +sw4 = R.Regs.with(st4, sv)
  +sF = Lg.St.set(st4, 1n, 2)
  +swF = R.Regs.with(sF, sv)
  +b_budget = I.Cells.bytes(Hp.Cx.fi(x), Nat.add(3n, List.length(&2, U32, L)))
  +m0 = Lg.St.cells(st0)
  +m4 = Lg.St.cells(st4)
  +mF = Lg.St.cells(sF)
  # final register facts
  +enr_h4 = K.nat.is_eq_ok(Lg.St.nregs(st4), 7n, hnregs4)
  +hr1_4 = {(%Equal.sym(Nat, Lg.St.nregs(st4), 7n, enr_h4) : {Nat.is_lt(1n, _) == True{} : Bool}; {==}) :
    {Nat.is_lt(1n, Lg.St.nregs(st4)) == True{} : Bool}}
  +er1 = up.ureg_set_same(st4, 1n, 2, hr1_4)
  +er2s = up.ureg_set_ne(st4, 1n, 2, 2n, hr1_4, {==})
  +er2_4 = up.st_reg_of(st4, 2n, 1, hreg2_4)
  +er2 = Equal.trans(U32, Lg.St.reg(sF, 2n), Lg.St.reg(st4, 2n), 1, er2s, er2_4)
  +er3s = up.ureg_set_ne(st4, 1n, 2, 3n, hr1_4, {==})
  +er3_4 = up.st_reg_of(st4, 3n, labu, hreg3_4)
  +er3 = Equal.trans(U32, Lg.St.reg(sF, 3n), Lg.St.reg(st4, 3n), labu, er3s, er3_4)
  +er4s = up.ureg_set_ne(st4, 1n, 2, 4n, hr1_4, {==})
  +er4_4 = up.st_reg_of(st4, 4n, alloc4, hreg4_4)
  +er4 = Equal.trans(U32, Lg.St.reg(sF, 4n), Lg.St.reg(st4, 4n), alloc4, er4s, er4_4)
  # result
  +hres = K.bool.and_i(U32.is_eq(Lg.St.reg(sF, 1n), 2), U32.is_eq(Lg.St.reg(sF, 2n), 1),
    (%Equal.sym(U32, Lg.St.reg(sF, 1n), 2, er1) : {U32.is_eq(_, 2) == True{} : Bool}; up.u32_eq_refl(2)),
    (%Equal.sym(U32, Lg.St.reg(sF, 2n), 1, er2) : {U32.is_eq(_, 1) == True{} : Bool}; up.u32_eq_refl(1)))
  # label root
  +hfxd4 = up.h_fixed(x, sw4, L4, Con{Hp.Rt{alloc4, 0n, t4}, rs}, fs, chs, hs4)
  +hlabu = hlabf(Lg.St.cells(sw4), hfxd4)
  +hroot5 = up.img_lab_root(x, sw4, L4, Con{Hp.Rt{alloc4, 0n, t4}, rs}, fs, chs, id, k, hs4, hlabu)
  +eState = Equal.sym(Cr.Cir.State, swF, sw4, up.wr_sv_set(st4, 1n, 2, sv))
  +hHstate = up.h_state_eq(x, L4, Con{Hp.Rt{Mc.I.lab(id), 0n, Bk.Term.Lab{k}}, Con{Hp.Rt{alloc4, 0n, t4}, rs}}, fs, chs,
    sw4, swF, eState, hroot5)
  +rootsReg : List<&2, Hp.Rt> = Con{Hp.Rt{Lg.St.reg(sF, 3n), 0n, Bk.Term.Lab{k}}, Con{Hp.Rt{Lg.St.reg(sF, 4n), 0n, t4}, rs}}
  +rootsFix : List<&2, Hp.Rt> = Con{Hp.Rt{Mc.I.lab(id), 0n, Bk.Term.Lab{k}}, Con{Hp.Rt{alloc4, 0n, t4}, rs}}
  +er3c = Equal.trans(U32, Lg.St.reg(sF, 3n), labu, Mc.I.lab(id), er3, hlabu_eq)
  +eR3 = Equal.cong(U32, List<&2, Hp.Rt>, z => Con{Hp.Rt{z, 0n, Bk.Term.Lab{k}}, Con{Hp.Rt{Lg.St.reg(sF, 4n), 0n, t4}, rs}},
    Lg.St.reg(sF, 3n), Mc.I.lab(id), er3c)
  +eRoots = Equal.trans(List<&2, Hp.Rt>, rootsReg, Con{Hp.Rt{Mc.I.lab(id), 0n, Bk.Term.Lab{k}}, Con{Hp.Rt{Lg.St.reg(sF, 4n), 0n, t4}, rs}}, rootsFix,
    eR3,
    Equal.cong(U32, List<&2, Hp.Rt>, z => Con{Hp.Rt{Mc.I.lab(id), 0n, Bk.Term.Lab{k}}, Con{Hp.Rt{z, 0n, t4}, rs}},
      Lg.St.reg(sF, 4n), alloc4, er4))
  +hH = {(%Equal.sym(List<&2, Hp.Rt>, rootsReg, rootsFix, eRoots) :
      {Hp.H(x, swF, L4, _, fs, chs) == True{} : Bool}; hHstate) :
    {Hp.H(x, swF, L4, R.Unpack.rts(Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, t4}, Lg.St.reg(sF, 3n), Lg.St.reg(sF, 4n), rs), fs, chs) == True{} : Bool}}
  # other invariants
  +ecF = up.set_cells(st4, 1n, 2)
  +haggF = {(%Equal.sym(Cr.Cir.Cells, mF, m4, ecF) : {Hp.Agree(L, m0, _) == True{} : Bool}; hagg4) :
    {Hp.Agree(L, m0, mF) == True{} : Bool}}
  +himgF = {(%Equal.sym(Cr.Cir.Cells, mF, m4, ecF) : {I.ImgOK.agree(x, m0, _) == True{} : Bool}; himg4) :
    {I.ImgOK.agree(x, m0, mF) == True{} : Bool}}
  +enxF = up.set_next(st4, 1n, 2)
  +hhwF = {(%Equal.sym(U32, Lg.St.next(sF), Lg.St.next(st4), enxF) :
      {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st0)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.add(3n, List.length(&2, U32, L))))) == True{} : Bool};
      hhw4) : {R.Hw(st0, sF, Hp.Cx.fi(x), Nat.add(3n, List.length(&2, U32, L))) == True{} : Bool}}
  +estatF = up.set_stat(st4, 1n, 2)
  +hstatF = {(%Equal.sym(Nat, R.Stat(sF), R.Stat(st4), estatF) : {Nat.is_le(_, R.Stat(st0)) == True{} : Bool}; hstat4) :
    {Nat.is_le(R.Stat(sF), R.Stat(st0)) == True{} : Bool}}
  +efxF = Equal.trans(Lg.St.Fixed, Lg.St.fixed(sF), Lg.St.fixed(st4), Lg.St.fixed(st0), up.set_fixed(st4, 1n, 2), hfx4)
  +eoutF = Equal.trans(List<&2, Word(8n)>, Lg.St.out(sF), Lg.St.out(st4), Lg.St.out(st0), up.set_out(st4, 1n, 2), hout4)
  +eoutnF = Equal.trans(U32, Lg.St.outn(sF), Lg.St.outn(st4), Lg.St.outn(st0), up.set_outn(st4, 1n, 2), houtn4)
  +enrF = Equal.trans(Nat, Lg.St.nregs(sF), Lg.St.nregs(st4), 7n, Lg.nregs.set(st4, 1n, 2), enr_h4)
  +hnrF = {(%Equal.sym(Nat, Lg.St.nregs(sF), 7n, enrF) : {Nat.is_eq(_, 7n) == True{} : Bool}; {==}) :
    {Nat.is_eq(Lg.St.nregs(sF), 7n) == True{} : Bool}}
  +hlenF = hlen4
  q = up.mk_Qb(x, st0, sv, L, rs, fs, chs, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, t4}, sF, L4,
    hres, hH, haggF, hlenF, hhwF, hstatF, himgF, hnrF, efxF, eoutF, eoutnF)
  t_nop = up.tot_nop(funcs, True{}, sF, b_budget, u => up.Qb(x, st0, sv, L, rs, fs, chs, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, t4}, u), Lg.No, q)
  up.tot_set_seq(funcs, True{}, 1n, Mc.M.c(2), Cr.Cir.Stmt.nop{}, st4, b_budget,
    u => up.Qb(x, st0, sv, L, rs, fs, chs, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k}, t4}, u), Lg.No, 2, {==}, hr1_4, t_nop)

def up.tot_fail_case(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +c: U32, +t: Bk.Term,
  +hs: {Hp.H(x, R.Regs.with(st, sv), L, rs, fs, chs) == True{} : Bool},
  +hres: {R.Unpack.res(Lg.St.reg(R.Regs.with(st, List.set(&2, U32, [c, 0, 0, 0, 0, 0, 0], 1n, 1)), 1n),
    Lg.St.reg(R.Regs.with(st, List.set(&2, U32, [c, 0, 0, 0, 0, 0, 0], 1n, 1)), 2n), t) == True{} : Bool},
  +hrt: {R.Unpack.rts(t, Lg.St.reg(R.Regs.with(st, List.set(&2, U32, [c, 0, 0, 0, 0, 0, 0], 1n, 1)), 3n),
    Lg.St.reg(R.Regs.with(st, List.set(&2, U32, [c, 0, 0, 0, 0, 0, 0], 1n, 1)), 4n), rs) == rs : List<&2, Hp.Rt>}) ->
  Lg.Tot.go(funcs, True{}, up.fail(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L))),
    u => up.Qb(x, st, sv, L, rs, fs, chs, t, u), Lg.No):
  +RS0 : List<&2, U32> = [c, 0, 0, 0, 0, 0, 0]
  +RS2 : List<&2, U32> = List.set(&2, U32, RS0, 1n, 1)
  +s2 = R.Regs.with(st, RS2)
  +b = I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L)))
  +esv = up.with_regs_idem(st, RS2, sv)
  +hH0 = {(%Equal.sym(Cr.Cir.State, R.Regs.with(s2, sv), R.Regs.with(st, sv), esv) :
    {Hp.H(x, _, L, rs, fs, chs) == True{} : Bool}; hs) :
    {Hp.H(x, R.Regs.with(s2, sv), L, rs, fs, chs) == True{} : Bool}}
  +hH = {(%Equal.sym(List<&2, Hp.Rt>, R.Unpack.rts(t, Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n), rs), rs, hrt) :
    {Hp.H(x, R.Regs.with(s2, sv), L, _, fs, chs) == True{} : Bool}; hH0) :
    {Hp.H(x, R.Regs.with(s2, sv), L, R.Unpack.rts(t, Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n), rs), fs, chs) == True{} : Bool}}
  +ecells2 = up.with_regs_cells(st, RS2)
  +hag = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(st), ecells2) :
    {Hp.Agree(L, Lg.St.cells(st), _) == True{} : Bool}; Hp.agree.refl(L, Lg.St.cells(st))) :
    {Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(s2)) == True{} : Bool}}
  +himg = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(st), ecells2) :
    {I.ImgOK.agree(x, Lg.St.cells(st), _) == True{} : Bool}; RP.pr.imgok_agree_refl(x, Lg.St.cells(st))) :
    {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s2)) == True{} : Bool}}
  +enx = up.with_regs_next(st, RS2)
  +hhw = {(%Equal.sym(U32, Lg.St.next(s2), Lg.St.next(st), enx) :
    {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L))))) == True{} : Bool};
    up.hw_refl(st, Hp.Cx.fi(x), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L)))) :
    {R.Hw(st, s2, Hp.Cx.fi(x), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L))) == True{} : Bool}}
  +estat = up.with_regs_stat(st, RS2)
  +hstat = {(%Equal.sym(Nat, R.Stat(s2), R.Stat(st), estat) :
    {Nat.is_le(_, R.Stat(st)) == True{} : Bool}; up.nat_le_refl(R.Stat(st))) :
    {Nat.is_le(R.Stat(s2), R.Stat(st)) == True{} : Bool}}
  +efix = up.with_regs_fixed(st, RS2)
  +eout = up.with_regs_out(st, RS2)
  +eoutn = up.with_regs_outn(st, RS2)
  +eadd = Equal.trans(Nat, List.length(&2, U32, RS2), List.length(&2, U32, RS0), 7n,
    up.list_len_set(U32, RS0, 1n, 1), up.len_rs0(c))
  +enr = Equal.trans(Nat, Lg.St.nregs(s2), List.length(&2, U32, RS2), 7n,
    up.wr_nregs(st, RS2), eadd)
  +hnr = {(%Equal.sym(Nat, Lg.St.nregs(s2), 7n, enr) : {Nat.is_eq(_, 7n) == True{} : Bool}; {==}) :
    {Nat.is_eq(Lg.St.nregs(s2), 7n) == True{} : Bool}}
  q = up.mk_Qb(x, st, sv, L, rs, fs, chs, t, s2, L,
    hres, hH, hag, up.fromT(Nat.is_le(List.length(&2, U32, L), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L))), N.le_add_l(R.Unpack.cost(t), List.length(&2, U32, L))),
    hhw, hstat, himg, hnr, efix, eout, eoutn)
  +hr1 = {(%Equal.sym(Nat, List.length(&2, U32, RS0), 7n, up.len_rs0(c)) : {Nat.is_lt(1n, _) == True{} : Bool}; {==}) :
    {Nat.is_lt(1n, List.length(&2, U32, RS0)) == True{} : Bool}}
  up.set_wr1(funcs, True{}, 1n, Mc.M.c(1), st, RS0, b,
    u => up.Qb(x, st, sv, L, rs, fs, chs, t, u), 1, {==}, hr1, q)

def up.hw_n_le(+s1: Cr.Cir.State, +s2: Cr.Cir.State, +fi: U32, +n1: Nat, +n2: Nat,
  +h: {R.Hw(s1, s2, fi, n1) == True{} : Bool}, hn: N.Le(n1, n2)) -> {R.Hw(s1, s2, fi, n2) == True{} : Bool}:
  up.hw_trans(s1, s2, s2, fi, n1, 0n, n2, h, up.hw_refl(s2, fi, 0n), hn, N.le_zero(n2))

def up.counted_set_hdr(+m: Cr.Cir.Cells, +n: U32, +v: Cr.Cir.Cell, +h0: U32,
  +e0: {Cr.Cir.Cell.get(0n, v) == h0 : U32},
  +h25: {U32.is_lt(U32.and(h0, 63), 25) == True{} : Bool},
  +hst: {U32.is_ne(U32.and(h0, Mc.F.static()), 0) == False{} : Bool},
  +hbld: {U32.is_ne(U32.and(h0, Mc.F.build()), 0) == False{} : Bool}) ->
  {Hp.V.counted(Cr.Cir.Cells.set(m, n, v), n) == True{} : Bool}:
  +m2 = Cr.Cir.Cells.set(m, n, v)
  +efd0 = Equal.trans(U32, Hp.Fd(0n, m2, n), Cr.Cir.Cell.get(0n, v), h0,
    Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, n), v, up.cells_get_set_same(m, n, v)), e0)
  +etg = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, n), h0, efd0)
  +hlt = {(%Equal.sym(U32, Hp.Fd(0n, m2, n), h0, efd0) : {U32.is_lt(U32.and(_, 63), 25) == True{} : Bool}; h25) : {U32.is_lt(Hp.Tg(m2, n), 25) == True{} : Bool}}
  +efls = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.static()), U32.is_ne(U32.and(h0, Mc.F.static()), 0), False{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, n), h0, efd0), hst)
  +eflb = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.build()), U32.is_ne(U32.and(h0, Mc.F.build()), 0), False{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m2, n), h0, efd0), hbld)
  K.bool.and_i(U32.is_lt(Hp.Tg(m2, n), 25) && Bool.not(Hp.Fl(m2, n, Mc.F.static())), Bool.not(Hp.Fl(m2, n, Mc.F.build())),
    K.bool.and_i(U32.is_lt(Hp.Tg(m2, n), 25), Bool.not(Hp.Fl(m2, n, Mc.F.static())), hlt,
      K.bool.not_f(Hp.Fl(m2, n, Mc.F.static()), efls)),
    K.bool.not_f(Hp.Fl(m2, n, Mc.F.build()), eflb))

def up.test_hdr851() -> {U32.is_lt(U32.and(851, 63), 25) == True{} : Bool}:
  {==}

def up.test_hdr851s() -> {U32.is_ne(U32.and(851, Mc.F.static()), 0) == False{} : Bool}:
  {==}

def up.tot_make_step_in(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cst: Cr.Cir.State, +saved: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat,
  +f0: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, +t: Bk.Term, +ps: List<&2, Hp.Rt>,
  +hs: {Hp.H(x, R.Regs.with(cst, saved), L, List.append(&2, Hp.Rt, ps, rs), fs, chs) == True{} : Bool},
  +hr: {Nat.is_lt(r, Lg.St.nregs(cst)) == True{} : Bool},
  +hdx: {Nat.is_lt(Mc.R.dx(), List.length(&2, U32, saved)) == True{} : Bool},
  +h0: {Cr.Cir.eval.in(True{}, f0, cst) == Some{v0} : Maybe<&2, U32>},
  +h1: {Cr.Cir.eval.in(True{}, f1, cst) == Some{v1} : Maybe<&2, U32>},
  +h2: {Cr.Cir.eval.in(True{}, f2, cst) == Some{v2} : Maybe<&2, U32>},
  +h3: {Cr.Cir.eval.in(True{}, f3, cst) == Some{v3} : Maybe<&2, U32>},
  +hnode: {U32.is_eq(Cr.Cir.Cell.get(1n, Cr.Cir.Cell{v0, v1, v2, v3}), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(cst), R.Alloc.cell(cst), Cr.Cir.Cell{v0, v1, v2, v3}), R.Alloc.cell(cst)) &&
    R.Node.ok(x, R.Make.st(R.Regs.with(cst, saved), Mc.R.dx(), Cr.Cir.Cell{v0, v1, v2, v3}), R.Alloc.cell(cst), ps, t) == True{} : Bool},
  +hstatns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, Cr.Cir.Cell{v0, v1, v2, v3}), Mc.F.static()), 0) == False{} : Bool},
  +b: Nat, +hble: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), b) == True{} : Bool},
  -Q: Cr.Cir.State -> Type,
  cont: @+st2: Cr.Cir.State ->
    @+hs2: {Hp.H(x, R.Regs.with(st2, saved), Con{R.Alloc.cell(cst), L}, Con{Hp.Rt{R.Alloc.cell(cst), 0n, t}, rs}, fs, chs) == True{} : Bool} ->
    @+hag: {Hp.Agree(L, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+himg: {I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+hstat: {Nat.is_le(R.Stat(st2), R.Stat(cst)) == True{} : Bool} ->
    @+hhw: {R.Hw(cst, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    @+hfx: {Lg.St.fixed(st2) == Lg.St.fixed(cst) : Lg.St.Fixed} ->
    @+hout: {Lg.St.out(st2) == Lg.St.out(cst) : List<&2, Word(8n)>} ->
    @+houtn: {Lg.St.outn(st2) == Lg.St.outn(cst) : U32} ->
    @+hnr: {Lg.St.nregs(st2) == Lg.St.nregs(cst) : Nat} ->
    @+est: {st2 == R.Make.st(cst, r, Cr.Cir.Cell{v0, v1, v2, v3}) : Cr.Cir.State} ->
    Q(st2)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, cst, b, Q, Lg.No):
  +vcell = {Cr.Cir.Cell{v0, v1, v2, v3} : Cr.Cir.Cell}
  +sw = R.Regs.with(cst, saved)
  +hroom = up.h_room(x, sw, L, List.append(&2, Hp.Rt, ps, rs), fs, chs, hs)
  +hfix = up.h_fix(x, sw, L, List.append(&2, Hp.Rt, ps, rs), fs, chs, hs)
  tm8 = up.make4_in(funcs, True{}, x, cst, saved, L, r, f0, f1, f2, f3, v0, v1, v2, v3, Q,
    hroom, hr, h0, h1, h2, h3, hcap => (
    +st2 = {R.Make.st(cst, r, vcell) : Cr.Cir.State}
    +hfx = up.make_st_fixed(cst, r, vcell)
    +hout = up.make_st_out(cst, r, vcell)
    +houtn = up.make_st_outn(cst, r, vcell)
    +hnr = up.make_st_nregs(cst, r, vcell)
    +hstat = up.stat_make_in(x, cst, saved, r, vcell, hfix, hstatns)
    +hhw = up.hw_make_in(x, cst, saved, L, r, vcell, hroom)
    +hs2 = up.h_node_in(x, cst, saved, L, ps, rs, fs, chs, r, vcell, t, hs, hcap, hnode)
    up.pair_tt_elim({Hp.Agree(L, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool},
      {I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool}, Q(st2),
      up.agree_make_in(x, cst, saved, L, r, vcell, hroom),
      hag => himg => cont(st2, hs2, hag, himg, hstat, hhw, hfx, hout, houtn, hnr, {==}))))
  up.tot_wk_b(funcs, True{}, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, cst,
    I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), b, Q, hble, tm8)

def up.alloc_with_regs(st: Cr.Cir.State, +regs: List<&2, U32>) ->
  {R.Alloc.cell(R.Regs.with(st, regs)) == R.Alloc.cell(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def up.h_with_regs_idem(+x: Hp.Cx, +st: Cr.Cir.State, +saved: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, R.Regs.with(st, saved), L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, R.Regs.with(R.Regs.with(st, saved), saved), L, rs, fs, chs) == True{} : Bool}:
  up.h_state_eq(x, L, rs, fs, chs, R.Regs.with(st, saved), R.Regs.with(R.Regs.with(st, saved), saved),
    Equal.sym(Cr.Cir.State, R.Regs.with(R.Regs.with(st, saved), saved), R.Regs.with(st, saved),
      up.with_regs_idem(st, saved, saved)), hs)

def up.tot_make_word_in(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cst: Cr.Cir.State, +saved: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat,
  +fw: Cr.Cir.Expr, +fb: Cr.Cir.Expr, +w: U32, +bits: U32,
  +hs: {Hp.H(x, R.Regs.with(cst, saved), L, rs, fs, chs) == True{} : Bool},
  +hr: {Nat.is_lt(r, Lg.St.nregs(cst)) == True{} : Bool},
  +hdx: {Nat.is_lt(Mc.R.dx(), List.length(&2, U32, saved)) == True{} : Bool},
  +he2: {Cr.Cir.eval.in(True{}, fw, cst) == Some{w} : Maybe<&2, U32>},
  +he3: {Cr.Cir.eval.in(True{}, fb, cst) == Some{bits} : Maybe<&2, U32>},
  +hwok: {Hp.V.word.ok(w, bits) == True{} : Bool},
  +b: Nat, +hble: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), b) == True{} : Bool},
  -Q: Cr.Cir.State -> Type,
  cont: @+st2: Cr.Cir.State ->
    @+hs2: {Hp.H(x, R.Regs.with(st2, saved), Con{R.Alloc.cell(cst), L}, Con{Hp.Rt{R.Alloc.cell(cst), 0n, Hp.V.word(U32.to_nat(w), bits)}, rs}, fs, chs) == True{} : Bool} ->
    @+hag: {Hp.Agree(L, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+himg: {I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+hstat: {Nat.is_le(R.Stat(st2), R.Stat(cst)) == True{} : Bool} ->
    @+hhw: {R.Hw(cst, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    @+hfx: {Lg.St.fixed(st2) == Lg.St.fixed(cst) : Lg.St.Fixed} ->
    @+hout: {Lg.St.out(st2) == Lg.St.out(cst) : List<&2, Word(8n)>} ->
    @+houtn: {Lg.St.outn(st2) == Lg.St.outn(cst) : U32} ->
    @+hnr: {Lg.St.nregs(st2) == Lg.St.nregs(cst) : Nat} ->
    @+est: {st2 == R.Make.st(cst, r, Cr.Cir.Cell{Mc.M.h.word(), 1, w, bits}) : Cr.Cir.State} ->
    Q(st2)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.make{r, Mc.M.c(Mc.M.h.word()), Mc.M.c(1), fw, fb}, cst, b, Q, Lg.No):
  +sw = {R.Regs.with(cst, saved) : Cr.Cir.State}
  +cell = {Cr.Cir.Cell{Mc.M.h.word(), 1, w, bits} : Cr.Cir.Cell}
  +st2sw = {R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State}
  +hsw = up.h_with_regs_idem(x, cst, saved, L, rs, fs, chs, hs)
  +hn0 = up.alloc_nz(x, cst, saved, L, rs, fs, chs, hs)
  +hnpos = up.make_next_pos(x, sw, saved, L, rs, fs, chs, Mc.R.dx(), cell, hsw)
  +eac = up.alloc_with_regs(cst, saved)
  +hraw = RP.pr.fresh_get_self(sw, Mc.R.dx(), cell)
  +hc = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(st2sw), R.Alloc.cell(cst)),
    Cr.Cir.Cells.get(Lg.St.cells(st2sw), R.Alloc.cell(sw)), cell,
    Equal.cong(U32, Cr.Cir.Cell, z => Cr.Cir.Cells.get(Lg.St.cells(st2sw), z), R.Alloc.cell(cst), R.Alloc.cell(sw),
      Equal.sym(U32, R.Alloc.cell(sw), R.Alloc.cell(cst), eac)), hraw)
  +hword = up.node_word(x, st2sw, R.Alloc.cell(cst), w, bits, hn0, hnpos, hc, hwok)
  +hcount = up.counted_set_hdr(Lg.St.cells(cst), R.Alloc.cell(cst), cell, Mc.M.h.word(),
    {==}, {==}, {==}, {==})
  +hnode = K.bool.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, cell), 1) && Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(cst), R.Alloc.cell(cst), cell), R.Alloc.cell(cst)),
    R.Node.ok(x, st2sw, R.Alloc.cell(cst), [], Hp.V.word(U32.to_nat(w), bits)),
    K.bool.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, cell), 1), Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(cst), R.Alloc.cell(cst), cell), R.Alloc.cell(cst)),
      {==}, hcount), hword)
  up.tot_make_step_in(funcs, x, cst, saved, L, rs, fs, chs, r,
    Mc.M.c(Mc.M.h.word()), Mc.M.c(1), fw, fb, Mc.M.h.word(), 1, w, bits,
    Hp.V.word(U32.to_nat(w), bits), [], hs, hr, hdx, {==}, {==}, he2, he3, hnode, {==}, b, hble, Q, cont)

def up.tot_make_nat_in(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cst: Cr.Cir.State, +saved: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat,
  +fk: Cr.Cir.Expr, +k: U32,
  +hs: {Hp.H(x, R.Regs.with(cst, saved), L, rs, fs, chs) == True{} : Bool},
  +hr: {Nat.is_lt(r, Lg.St.nregs(cst)) == True{} : Bool},
  +hdx: {Nat.is_lt(Mc.R.dx(), List.length(&2, U32, saved)) == True{} : Bool},
  +he2: {Cr.Cir.eval.in(True{}, fk, cst) == Some{k} : Maybe<&2, U32>},
  +b: Nat, +hble: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), b) == True{} : Bool},
  -Q: Cr.Cir.State -> Type,
  cont: @+st2: Cr.Cir.State ->
    @+hs2: {Hp.H(x, R.Regs.with(st2, saved), Con{R.Alloc.cell(cst), L}, Con{Hp.Rt{R.Alloc.cell(cst), 0n, Hp.V.nat(U32.to_nat(k))}, rs}, fs, chs) == True{} : Bool} ->
    @+hag: {Hp.Agree(L, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+himg: {I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+hstat: {Nat.is_le(R.Stat(st2), R.Stat(cst)) == True{} : Bool} ->
    @+hhw: {R.Hw(cst, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    @+hfx: {Lg.St.fixed(st2) == Lg.St.fixed(cst) : Lg.St.Fixed} ->
    @+hout: {Lg.St.out(st2) == Lg.St.out(cst) : List<&2, Word(8n)>} ->
    @+houtn: {Lg.St.outn(st2) == Lg.St.outn(cst) : U32} ->
    @+hnr: {Lg.St.nregs(st2) == Lg.St.nregs(cst) : Nat} ->
    @+est: {st2 == R.Make.st(cst, r, Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0}) : Cr.Cir.State} ->
    Q(st2)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.make{r, Mc.M.c(Mc.M.h.nat()), Mc.M.c(1), fk, Mc.M.c(0)}, cst, b, Q, Lg.No):
  +sw = {R.Regs.with(cst, saved) : Cr.Cir.State}
  +cell = {Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0} : Cr.Cir.Cell}
  +st2sw = {R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State}
  +hsw = up.h_with_regs_idem(x, cst, saved, L, rs, fs, chs, hs)
  +hn0 = up.alloc_nz(x, cst, saved, L, rs, fs, chs, hs)
  +hnpos = up.make_next_pos(x, sw, saved, L, rs, fs, chs, Mc.R.dx(), cell, hsw)
  +eac = up.alloc_with_regs(cst, saved)
  +hraw = RP.pr.fresh_get_self(sw, Mc.R.dx(), cell)
  +hc = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(st2sw), R.Alloc.cell(cst)),
    Cr.Cir.Cells.get(Lg.St.cells(st2sw), R.Alloc.cell(sw)), cell,
    Equal.cong(U32, Cr.Cir.Cell, z => Cr.Cir.Cells.get(Lg.St.cells(st2sw), z), R.Alloc.cell(cst), R.Alloc.cell(sw),
      Equal.sym(U32, R.Alloc.cell(sw), R.Alloc.cell(cst), eac)), hraw)
  +hnat = up.node_nat(x, st2sw, R.Alloc.cell(cst), k, hn0, hnpos, hc)
  +hcount = up.counted_set_hdr(Lg.St.cells(cst), R.Alloc.cell(cst), cell, Mc.M.h.nat(),
    {==}, {==}, {==}, {==})
  +hnode = K.bool.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, cell), 1) && Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(cst), R.Alloc.cell(cst), cell), R.Alloc.cell(cst)),
    R.Node.ok(x, st2sw, R.Alloc.cell(cst), [], Hp.V.nat(U32.to_nat(k))),
    K.bool.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, cell), 1), Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(cst), R.Alloc.cell(cst), cell), R.Alloc.cell(cst)),
      {==}, hcount), hnat)
  up.tot_make_step_in(funcs, x, cst, saved, L, rs, fs, chs, r,
    Mc.M.c(Mc.M.h.nat()), Mc.M.c(1), fk, Mc.M.c(0), Mc.M.h.nat(), 1, k, 0,
    Hp.V.nat(U32.to_nat(k)), [], hs, hr, hdx, {==}, {==}, he2, {==}, hnode, {==}, b, hble, Q, cont)

def up.test_hdr842() -> {Mc.Img.header(Mc.T.tup(), 1, Bool.pick(U32, True{}, 768, 256), 0) == 842 : U32}:
  {==}

def up.tot_make_tup842_in(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cst: Cr.Cir.State, +saved: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat,
  +fca: Cr.Cir.Expr, +fcb: Cr.Cir.Expr, +ca: U32, +cb: U32, +ta: Bk.Term, +tb: Bk.Term,
  +hs: {Hp.H(x, R.Regs.with(cst, saved), L, Con{Hp.Rt{ca, 0n, ta}, Con{Hp.Rt{cb, 0n, tb}, rs}}, fs, chs) == True{} : Bool},
  +hr: {Nat.is_lt(r, Lg.St.nregs(cst)) == True{} : Bool},
  +hdx: {Nat.is_lt(Mc.R.dx(), List.length(&2, U32, saved)) == True{} : Bool},
  +hca: {Cr.Cir.eval.in(True{}, fca, cst) == Some{ca} : Maybe<&2, U32>},
  +hcb: {Cr.Cir.eval.in(True{}, fcb, cst) == Some{cb} : Maybe<&2, U32>},
  +hfv_eq: {0 == U32.max(Hp.Fv(Lg.St.cells(R.Make.st(R.Regs.with(cst, saved), Mc.R.dx(), Cr.Cir.Cell{842, 1, ca, cb})), ca),
    Hp.Fv(Lg.St.cells(R.Make.st(R.Regs.with(cst, saved), Mc.R.dx(), Cr.Cir.Cell{842, 1, ca, cb})), cb)) : U32},
  +hd_eq: {True{} == (El.Term.is_data(ta) && El.Term.is_data(tb)) : Bool},
  +hva: {El.Eval.vals(Hp.Cx.ds(x), ta, False{}) == True{} : Bool},
  +hvb: {El.Eval.vals(Hp.Cx.ds(x), tb, False{}) == True{} : Bool},
  +ha_tm: {Hp.V.tm(Nat.sub(U32.to_nat(Lg.St.next(R.Make.st(R.Regs.with(cst, saved), Mc.R.dx(), Cr.Cir.Cell{842, 1, ca, cb}))), 1n),
    x, Lg.St.cells(R.Make.st(R.Regs.with(cst, saved), Mc.R.dx(), Cr.Cir.Cell{842, 1, ca, cb})), ca, 0n) == Some{ta} : Maybe<&2, Bk.Term>},
  +hb_tm: {Hp.V.tm(Nat.sub(U32.to_nat(Lg.St.next(R.Make.st(R.Regs.with(cst, saved), Mc.R.dx(), Cr.Cir.Cell{842, 1, ca, cb}))), 1n),
    x, Lg.St.cells(R.Make.st(R.Regs.with(cst, saved), Mc.R.dx(), Cr.Cir.Cell{842, 1, ca, cb})), cb, 0n) == Some{tb} : Maybe<&2, Bk.Term>},
  +ha_rc: {Hp.V.rc(Nat.sub(U32.to_nat(Lg.St.next(R.Make.st(R.Regs.with(cst, saved), Mc.R.dx(), Cr.Cir.Cell{842, 1, ca, cb}))), 1n),
    Lg.St.cells(R.Make.st(R.Regs.with(cst, saved), Mc.R.dx(), Cr.Cir.Cell{842, 1, ca, cb})), ca, 0n) == True{} : Bool},
  +hb_rc: {Hp.V.rc(Nat.sub(U32.to_nat(Lg.St.next(R.Make.st(R.Regs.with(cst, saved), Mc.R.dx(), Cr.Cir.Cell{842, 1, ca, cb}))), 1n),
    Lg.St.cells(R.Make.st(R.Regs.with(cst, saved), Mc.R.dx(), Cr.Cir.Cell{842, 1, ca, cb})), cb, 0n) == True{} : Bool},
  +b: Nat, +hble: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), b) == True{} : Bool},
  -Q: Cr.Cir.State -> Type,
  cont: @+st2: Cr.Cir.State ->
    @+hs2: {Hp.H(x, R.Regs.with(st2, saved), Con{R.Alloc.cell(cst), L}, Con{Hp.Rt{R.Alloc.cell(cst), 0n, Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb}}, rs}, fs, chs) == True{} : Bool} ->
    @+hag: {Hp.Agree(L, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+himg: {I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+hstat: {Nat.is_le(R.Stat(st2), R.Stat(cst)) == True{} : Bool} ->
    @+hhw: {R.Hw(cst, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    @+hfx: {Lg.St.fixed(st2) == Lg.St.fixed(cst) : Lg.St.Fixed} ->
    @+hout: {Lg.St.out(st2) == Lg.St.out(cst) : List<&2, Word(8n)>} ->
    @+houtn: {Lg.St.outn(st2) == Lg.St.outn(cst) : U32} ->
    @+hnr: {Lg.St.nregs(st2) == Lg.St.nregs(cst) : Nat} ->
    @+est: {st2 == R.Make.st(cst, r, Cr.Cir.Cell{842, 1, ca, cb}) : Cr.Cir.State} ->
    Q(st2)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.make{r, Mc.M.c(842), Mc.M.c(1), fca, fcb}, cst, b, Q, Lg.No):
  +sw = {R.Regs.with(cst, saved) : Cr.Cir.State}
  +cell = {Cr.Cir.Cell{842, 1, ca, cb} : Cr.Cir.Cell}
  +st2sw = {R.Make.st(sw, Mc.R.dx(), cell) : Cr.Cir.State}
  +ps_sub : List<&2, Hp.Rt> = [Hp.Rt{ca, 0n, ta}, Hp.Rt{cb, 0n, tb}]
  +roots_full : List<&2, Hp.Rt> = Con{Hp.Rt{ca, 0n, ta}, Con{Hp.Rt{cb, 0n, tb}, rs}}
  +hsw = up.h_with_regs_idem(x, cst, saved, L, roots_full, fs, chs, hs)
  +hn0 = up.alloc_nz(x, cst, saved, L, roots_full, fs, chs, hs)
  +hnpos = up.make_next_pos(x, sw, saved, L, roots_full, fs, chs, Mc.R.dx(), cell, hsw)
  +hnge2 = up.make_next_ge2(x, sw, saved, L, roots_full, fs, chs, Mc.R.dx(), cell, hsw)
  +eac = up.alloc_with_regs(cst, saved)
  +hraw = RP.pr.fresh_get_self(sw, Mc.R.dx(), cell)
  +hc = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(st2sw), R.Alloc.cell(cst)),
    Cr.Cir.Cells.get(Lg.St.cells(st2sw), R.Alloc.cell(sw)), cell,
    Equal.cong(U32, Cr.Cir.Cell, z => Cr.Cir.Cells.get(Lg.St.cells(st2sw), z), R.Alloc.cell(cst), R.Alloc.cell(sw),
      Equal.sym(U32, R.Alloc.cell(sw), R.Alloc.cell(cst), eac)), hraw)
  +htup = up.node_tup_val(x, st2sw, R.Alloc.cell(cst), ca, cb, ta, tb, True{}, 0, hn0, hnge2, hc, {==}, hfv_eq, hd_eq, hva, hvb, ha_tm, hb_tm, ha_rc, hb_rc)
  +hcount = up.counted_set_hdr(Lg.St.cells(cst), R.Alloc.cell(cst), cell, 842, {==}, {==}, {==}, {==})
  +hnode = K.bool.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, cell), 1) && Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(cst), R.Alloc.cell(cst), cell), R.Alloc.cell(cst)),
    R.Node.ok(x, st2sw, R.Alloc.cell(cst), ps_sub, Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb}),
    K.bool.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, cell), 1), Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(cst), R.Alloc.cell(cst), cell), R.Alloc.cell(cst)),
      {==}, hcount), htup)
  up.tot_make_step_in(funcs, x, cst, saved, L, rs, fs, chs, r,
    Mc.M.c(842), Mc.M.c(1), fca, fcb, 842, 1, ca, cb,
    Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb}, ps_sub, hs, hr, hdx, {==}, {==}, hca, hcb, hnode, {==}, b, hble, Q, cont)

def up.nat_sub_zero_r(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

# a make of the pair cell 842 (Tup Q1, no free variable) over two roots ca, cb:
# the kid reads after the make come from the roots (SP.sp.make_kid_ready)
def up.tot_make_pair_in(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cst: Cr.Cir.State, +saved: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat,
  +fca: Cr.Cir.Expr, +fcb: Cr.Cir.Expr, +ca: U32, +cb: U32, +ta: Bk.Term, +tb: Bk.Term,
  +hs: {Hp.H(x, R.Regs.with(cst, saved), L, Con{Hp.Rt{ca, 0n, ta}, Con{Hp.Rt{cb, 0n, tb}, rs}}, fs, chs) == True{} : Bool},
  +hr: {Nat.is_lt(r, Lg.St.nregs(cst)) == True{} : Bool},
  +hdx: {Nat.is_lt(Mc.R.dx(), List.length(&2, U32, saved)) == True{} : Bool},
  +hca: {Cr.Cir.eval.in(True{}, fca, cst) == Some{ca} : Maybe<&2, U32>},
  +hcb: {Cr.Cir.eval.in(True{}, fcb, cst) == Some{cb} : Maybe<&2, U32>},
  +hfva: {Hp.Fv(Lg.St.cells(R.Regs.with(cst, saved)), ca) == 0 : U32},
  +hfvb: {Hp.Fv(Lg.St.cells(R.Regs.with(cst, saved)), cb) == 0 : U32},
  +hda: {El.Term.is_data(ta) == True{} : Bool},
  +hdb: {El.Term.is_data(tb) == True{} : Bool},
  +hva: {El.Eval.vals(Hp.Cx.ds(x), ta, False{}) == True{} : Bool},
  +hvb: {El.Eval.vals(Hp.Cx.ds(x), tb, False{}) == True{} : Bool},
  +b: Nat, +hble: {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), b) == True{} : Bool},
  -Q: Cr.Cir.State -> Type,
  cont: @+st2: Cr.Cir.State ->
    @+hs2: {Hp.H(x, R.Regs.with(st2, saved), Con{R.Alloc.cell(cst), L}, Con{Hp.Rt{R.Alloc.cell(cst), 0n, Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb}}, rs}, fs, chs) == True{} : Bool} ->
    @+hag: {Hp.Agree(L, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+himg: {I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(st2)) == True{} : Bool} ->
    @+hstat: {Nat.is_le(R.Stat(st2), R.Stat(cst)) == True{} : Bool} ->
    @+hhw: {R.Hw(cst, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool} ->
    @+hfx: {Lg.St.fixed(st2) == Lg.St.fixed(cst) : Lg.St.Fixed} ->
    @+hout: {Lg.St.out(st2) == Lg.St.out(cst) : List<&2, Word(8n)>} ->
    @+houtn: {Lg.St.outn(st2) == Lg.St.outn(cst) : U32} ->
    @+hnr: {Lg.St.nregs(st2) == Lg.St.nregs(cst) : Nat} ->
    @+est: {st2 == R.Make.st(cst, r, Cr.Cir.Cell{842, 1, ca, cb}) : Cr.Cir.State} ->
    Q(st2)) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.make{r, Mc.M.c(842), Mc.M.c(1), fca, fcb}, cst, b, Q, Lg.No):
  -G = Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.make{r, Mc.M.c(842), Mc.M.c(1), fca, fcb}, cst, b, Q, Lg.No)
  +sw = R.Regs.with(cst, saved)
  +cell = {Cr.Cir.Cell{842, 1, ca, cb} : Cr.Cir.Cell}
  +st2 = R.Make.st(sw, Mc.R.dx(), cell)
  +m = Lg.St.cells(sw)
  +m2 = Lg.St.cells(st2)
  +rts = {Con{Hp.Rt{ca, 0n, ta}, Con{Hp.Rt{cb, 0n, tb}, rs}} : List<&2, Hp.Rt>}
  +hroom = up.h_room(x, sw, L, rts, fs, chs, hs)
  +hfix = up.h_fix(x, sw, L, rts, fs, chs, hs)
  +hs_sw = Hp.h.rts_swap(x, sw, L, [], Hp.Rt{ca, 0n, ta}, Hp.Rt{cb, 0n, tb}, rs, fs, chs, hs)
  +hnext_pos = RP.pr.next_pos(x, sw, hfix)
  SP.sp.p_elim({Hp.V.held.at(x, sw, ca, 0n, ta) == True{} : Bool}, {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw)), m, ca), x, sw, L) == True{} : Bool}, G,
    SP.sp.h_rts_head_in(x, sw, L, ca, ta, Con{Hp.Rt{cb, 0n, tb}, rs}, fs, chs, hs), +ha_held => +ha_in =>
  SP.sp.p_elim({Hp.V.held.at(x, sw, cb, 0n, tb) == True{} : Bool}, {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw)), m, cb), x, sw, L) == True{} : Bool}, G,
    SP.sp.h_rts_head_in(x, sw, L, cb, tb, Con{Hp.Rt{ca, 0n, ta}, rs}, fs, chs, hs_sw), +hb_held => +hb_in =>
  SP.sp.p_elim({Hp.V.tm(U32.to_nat(Lg.St.next(sw)), x, m, ca, 0n) == Some{ta} : Maybe<&2, Bk.Term>}, {Hp.V.rc(U32.to_nat(Lg.St.next(sw)), m, ca, 0n) == True{} : Bool}, G,
    SP.sp.v_held_at_parts(x, sw, ca, ta, ha_held), +ha_tm0 => +ha_rc0 =>
  SP.sp.p_elim({Hp.V.tm(U32.to_nat(Lg.St.next(sw)), x, m, cb, 0n) == Some{tb} : Maybe<&2, Bk.Term>}, {Hp.V.rc(U32.to_nat(Lg.St.next(sw)), m, cb, 0n) == True{} : Bool}, G,
    SP.sp.v_held_at_parts(x, sw, cb, tb, hb_held), +hb_tm0 => +hb_rc0 =>
  SP.sp.elim(Nat, f => Pair({U32.to_nat(Lg.St.next(st2)) == 1n+f : Nat}, N.Le(List.length(&2, U32, SP.sp.S_of(x, L)), f)), G,
    SP.sp.make_next_succ(x, sw, L, Mc.R.dx(), cell, hroom), +f => pf =>
  SP.sp.p_elim({U32.to_nat(Lg.St.next(st2)) == 1n+f : Nat}, N.Le(List.length(&2, U32, SP.sp.S_of(x, L)), f), G, pf, +ef => +hle =>
  +hin_a = RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(sw)), m, ca), x, sw, L, ca, ha_in, RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(sw)), m, ca, hnext_pos))
  +hin_b = RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(sw)), m, cb), x, sw, L, cb, hb_in, RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(sw)), m, cb, hnext_pos))
  +hne_a = RP.pr.in_ne_fresh(x, sw, L, ca, hroom, hin_a)
  +hne_b = RP.pr.in_ne_fresh(x, sw, L, cb, hroom, hin_b)
  +efva : {Hp.Fv(m2, ca) == Hp.Fv(m, ca) : U32} =
    Equal.cong(Cr.Cir.Cell, U32, z => Hs.Hd.fv(Cr.Cir.Cell.get(0n, z)), Cr.Cir.Cells.get(m2, ca), Cr.Cir.Cells.get(m, ca), RP.pr.fresh_get_ne(sw, Mc.R.dx(), cell, ca, hne_a))
  +efvb : {Hp.Fv(m2, cb) == Hp.Fv(m, cb) : U32} =
    Equal.cong(Cr.Cir.Cell, U32, z => Hs.Hd.fv(Cr.Cir.Cell.get(0n, z)), Cr.Cir.Cells.get(m2, cb), Cr.Cir.Cells.get(m, cb), RP.pr.fresh_get_ne(sw, Mc.R.dx(), cell, cb, hne_b))
  +hfv_eq : {0 == U32.max(Hp.Fv(m2, ca), Hp.Fv(m2, cb)) : U32} =
    %Equal.sym(U32, Hp.Fv(m2, ca), Hp.Fv(m, ca), efva) : {0 == U32.max(_, Hp.Fv(m2, cb)) : U32}
    %Equal.sym(U32, Hp.Fv(m2, cb), Hp.Fv(m, cb), efvb) : {0 == U32.max(Hp.Fv(m, ca), _) : U32}
    %Equal.sym(U32, Hp.Fv(m, ca), 0, hfva) : {0 == U32.max(_, Hp.Fv(m, cb)) : U32}
    %Equal.sym(U32, Hp.Fv(m, cb), 0, hfvb) : {0 == U32.max(0, _) : U32}
    {==}
  +hd_eq = Equal.sym(Bool, El.Term.is_data(ta) && El.Term.is_data(tb), True{}, K.bool.and_i(El.Term.is_data(ta), El.Term.is_data(tb), hda, hdb))
  SP.sp.p_elim({Hp.V.tm(f, x, m2, ca, 0n) == Some{ta} : Maybe<&2, Bk.Term>}, {Hp.V.rc(f, m2, ca, 0n) == True{} : Bool}, G,
    SP.sp.make_kid_ready(x, sw, L, Mc.R.dx(), cell, f, ca, ta, hroom, hle, ha_tm0, ha_rc0, ha_in), +ha_tm => +ha_rc =>
  SP.sp.p_elim({Hp.V.tm(f, x, m2, cb, 0n) == Some{tb} : Maybe<&2, Bk.Term>}, {Hp.V.rc(f, m2, cb, 0n) == True{} : Bool}, G,
    SP.sp.make_kid_ready(x, sw, L, Mc.R.dx(), cell, f, cb, tb, hroom, hle, hb_tm0, hb_rc0, hb_in), +hb_tm => +hb_rc =>
  +ef1 = Equal.sym(Nat, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), f,
    Equal.trans(Nat, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), Nat.sub(1n+f, 1n), f,
      Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), U32.to_nat(Lg.St.next(st2)), 1n+f, ef), up.nat_sub_zero_r(f)))
  up.tot_make_tup842_in(funcs, x, cst, saved, L, rs, fs, chs, r, fca, fcb, ca, cb, ta, tb, hs, hr, hdx, hca, hcb,
    hfv_eq, hd_eq, hva, hvb,
    (%ef1 : {Hp.V.tm(_, x, m2, ca, 0n) == Some{ta} : Maybe<&2, Bk.Term>}; ha_tm),
    (%ef1 : {Hp.V.tm(_, x, m2, cb, 0n) == Some{tb} : Maybe<&2, Bk.Term>}; hb_tm),
    (%ef1 : {Hp.V.rc(_, m2, ca, 0n) == True{} : Bool}; ha_rc),
    (%ef1 : {Hp.V.rc(_, m2, cb, 0n) == True{} : Bool}; hb_rc),
    b, hble, Q, cont)))))))))


def up.agree_make_only(+x: Hp.Cx, +cst: Cr.Cir.State, +cregs: List<&2, U32>, +L: List<&2, U32>,
  +r: Nat, +v: Cr.Cir.Cell, +hroom: {Hp.Room(x, R.Regs.with(cst, cregs), L) == True{} : Bool}) ->
  {Hp.Agree(L, Lg.St.cells(cst), Lg.St.cells(R.Make.st(cst, r, v))) == True{} : Bool}:
  up.pair_tt_elim({Hp.Agree(L, Lg.St.cells(cst), Lg.St.cells(R.Make.st(cst, r, v))) == True{} : Bool},
    {I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(R.Make.st(cst, r, v))) == True{} : Bool},
    {Hp.Agree(L, Lg.St.cells(cst), Lg.St.cells(R.Make.st(cst, r, v))) == True{} : Bool},
    up.agree_make_in(x, cst, cregs, L, r, v, hroom), hag => himg => hag)

def up.imgok_make_only(+x: Hp.Cx, +cst: Cr.Cir.State, +cregs: List<&2, U32>, +L: List<&2, U32>,
  +r: Nat, +v: Cr.Cir.Cell, +hroom: {Hp.Room(x, R.Regs.with(cst, cregs), L) == True{} : Bool}) ->
  {I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(R.Make.st(cst, r, v))) == True{} : Bool}:
  up.pair_tt_elim({Hp.Agree(L, Lg.St.cells(cst), Lg.St.cells(R.Make.st(cst, r, v))) == True{} : Bool},
    {I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(R.Make.st(cst, r, v))) == True{} : Bool},
    {I.ImgOK.agree(x, Lg.St.cells(cst), Lg.St.cells(R.Make.st(cst, r, v))) == True{} : Bool},
    up.agree_make_in(x, cst, cregs, L, r, v, hroom), hag => himg => himg)

def up.test_u32_nat32() -> {U32.to_nat(32) == 32n : Nat}:
  {==}

# The dispatch of the body on the source's tag
# ----------------------------------------------

def up.pick_fail(t: Bk.Term, +tg: U32, +e: {tg == Hp.V.tag(t) : U32}, +hk: {U32.is_eq(Hp.V.tag(t), 10) == False{} : Bool}) ->
  {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(tg, 10), 0n)) == up.fail() : Cr.Cir.Stmt}:
  match t:
    case Bk.Term.Tup{_, _, _}:
      K.bool.tf({up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(tg, 10), 0n)) == up.fail() : Cr.Cir.Stmt}, hk)
    case Bk.Term.Var{+i}:
      %Equal.sym(U32, tg, 0, e) : {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == up.fail() : Cr.Cir.Stmt}
      {==}
    case Bk.Term.Ref{+k}:
      %Equal.sym(U32, tg, 1, e) : {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == up.fail() : Cr.Cir.Stmt}
      {==}
    case Bk.Term.Ann{+a, +b}:
      %Equal.sym(U32, tg, 2, e) : {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == up.fail() : Cr.Cir.Stmt}
      {==}
    case Bk.Term.Let{+q, +a, +b}:
      %Equal.sym(U32, tg, 3, e) : {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == up.fail() : Cr.Cir.Stmt}
      {==}
    case Bk.Term.Typ{+a}:
      %Equal.sym(U32, tg, 4, e) : {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == up.fail() : Cr.Cir.Stmt}
      {==}
    case Bk.Term.Min{+a, +b}:
      %Equal.sym(U32, tg, 5, e) : {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == up.fail() : Cr.Cir.Stmt}
      {==}
    case Bk.Term.All{+q, +a, +b}:
      %Equal.sym(U32, tg, 6, e) : {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == up.fail() : Cr.Cir.Stmt}
      {==}
    case Bk.Term.Lam{+q, +a}:
      %Equal.sym(U32, tg, 7, e) : {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == up.fail() : Cr.Cir.Stmt}
      {==}
    case Bk.Term.App{+q, +a, +b}:
      %Equal.sym(U32, tg, 8, e) : {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == up.fail() : Cr.Cir.Stmt}
      {==}
    case Bk.Term.Sig{+q, +a, +b}:
      %Equal.sym(U32, tg, 9, e) : {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == up.fail() : Cr.Cir.Stmt}
      {==}
    case Bk.Term.Prj{+a}:
      %Equal.sym(U32, tg, 11, e) : {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == up.fail() : Cr.Cir.Stmt}
      {==}
    case Bk.Term.Enu{+ks}:
      %Equal.sym(U32, tg, 12, e) : {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == up.fail() : Cr.Cir.Stmt}
      {==}
    case Bk.Term.Lab{+k}:
      %Equal.sym(U32, tg, 13, e) : {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == up.fail() : Cr.Cir.Stmt}
      {==}
    case Bk.Term.Mat{+k, +h, +ml}:
      %Equal.sym(U32, tg, 14, e) : {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == up.fail() : Cr.Cir.Stmt}
      {==}
    case Bk.Term.Efq{}:
      %Equal.sym(U32, tg, 15, e) : {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == up.fail() : Cr.Cir.Stmt}
      {==}
    case Bk.Term.Eql{+a, +b, +u}:
      %Equal.sym(U32, tg, 16, e) : {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == up.fail() : Cr.Cir.Stmt}
      {==}
    case Bk.Term.Rfl{}:
      %Equal.sym(U32, tg, 17, e) : {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == up.fail() : Cr.Cir.Stmt}
      {==}
    case Bk.Term.Rwt{+re, +rP, +rf}:
      %Equal.sym(U32, tg, 18, e) : {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == up.fail() : Cr.Cir.Stmt}
      {==}

def up.res_fail(t: Bk.Term, +ok: U32, +wb: U32, +hk: {U32.is_eq(Hp.V.tag(t), 10) == False{} : Bool},
  +h1: {U32.is_eq(ok, 1) == True{} : Bool}) -> {R.Unpack.res(ok, wb, t) == True{} : Bool}:
  match t:
    case Bk.Term.Tup{+p, +a, +b}:
      K.bool.tf({R.Unpack.res(ok, wb, Bk.Term.Tup{p, a, b}) == True{} : Bool}, hk)
    case Bk.Term.Var{+i}:
      h1
    case Bk.Term.Ref{+k}:
      h1
    case Bk.Term.Ann{+a, +b}:
      h1
    case Bk.Term.Let{+q, +a, +b}:
      h1
    case Bk.Term.Typ{+a}:
      h1
    case Bk.Term.Min{+a, +b}:
      h1
    case Bk.Term.All{+q, +a, +b}:
      h1
    case Bk.Term.Lam{+q, +a}:
      h1
    case Bk.Term.App{+q, +a, +b}:
      h1
    case Bk.Term.Sig{+q, +a, +b}:
      h1
    case Bk.Term.Prj{+a}:
      h1
    case Bk.Term.Enu{+ks}:
      h1
    case Bk.Term.Lab{+k}:
      h1
    case Bk.Term.Mat{+k, +h, +ml}:
      h1
    case Bk.Term.Efq{}:
      h1
    case Bk.Term.Eql{+a, +b, +u}:
      h1
    case Bk.Term.Rfl{}:
      h1
    case Bk.Term.Rwt{+re, +rP, +rf}:
      h1

def up.rts_fail(t: Bk.Term, +ra: U32, +rb: U32, +rs: List<&2, Hp.Rt>, +hk: {U32.is_eq(Hp.V.tag(t), 10) == False{} : Bool}) ->
  {R.Unpack.rts(t, ra, rb, rs) == rs : List<&2, Hp.Rt>}:
  match t:
    case Bk.Term.Tup{+p, +a, +b}:
      K.bool.tf({R.Unpack.rts(Bk.Term.Tup{p, a, b}, ra, rb, rs) == rs : List<&2, Hp.Rt>}, hk)
    case Bk.Term.Var{+i}:
      {==}
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+a, +b}:
      {==}
    case Bk.Term.Let{+q, +a, +b}:
      {==}
    case Bk.Term.Typ{+a}:
      {==}
    case Bk.Term.Min{+a, +b}:
      {==}
    case Bk.Term.All{+q, +a, +b}:
      {==}
    case Bk.Term.Lam{+q, +a}:
      {==}
    case Bk.Term.App{+q, +a, +b}:
      {==}
    case Bk.Term.Sig{+q, +a, +b}:
      {==}
    case Bk.Term.Prj{+a}:
      {==}
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +h, +ml}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +u}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+re, +rP, +rf}:
      {==}

def up.tup_split(t: Bk.Term, -G: Bk.Term -> Type, +ht: {U32.is_eq(Hp.V.tag(t), 10) == True{} : Bool},
  k: @+p: Bk.Quan -> @+a: Bk.Term -> @+b: Bk.Term -> G(Bk.Term.Tup{p, a, b})) -> G(t):
  match t:
    case Bk.Term.Tup{+p, +a, +b}:
      k(p, a, b)
    case Bk.Term.Var{+i}:
      K.bool.ff(G(Bk.Term.Var{i}), ht)
    case Bk.Term.Ref{+k}:
      K.bool.ff(G(Bk.Term.Ref{k}), ht)
    case Bk.Term.Ann{+a, +b}:
      K.bool.ff(G(Bk.Term.Ann{a, b}), ht)
    case Bk.Term.Let{+q, +a, +b}:
      K.bool.ff(G(Bk.Term.Let{q, a, b}), ht)
    case Bk.Term.Typ{+a}:
      K.bool.ff(G(Bk.Term.Typ{a}), ht)
    case Bk.Term.Min{+a, +b}:
      K.bool.ff(G(Bk.Term.Min{a, b}), ht)
    case Bk.Term.All{+q, +a, +b}:
      K.bool.ff(G(Bk.Term.All{q, a, b}), ht)
    case Bk.Term.Lam{+q, +a}:
      K.bool.ff(G(Bk.Term.Lam{q, a}), ht)
    case Bk.Term.App{+q, +a, +b}:
      K.bool.ff(G(Bk.Term.App{q, a, b}), ht)
    case Bk.Term.Sig{+q, +a, +b}:
      K.bool.ff(G(Bk.Term.Sig{q, a, b}), ht)
    case Bk.Term.Prj{+a}:
      K.bool.ff(G(Bk.Term.Prj{a}), ht)
    case Bk.Term.Enu{+ks}:
      K.bool.ff(G(Bk.Term.Enu{ks}), ht)
    case Bk.Term.Lab{+k}:
      K.bool.ff(G(Bk.Term.Lab{k}), ht)
    case Bk.Term.Mat{+k, +h, +ml}:
      K.bool.ff(G(Bk.Term.Mat{k, h, ml}), ht)
    case Bk.Term.Efq{}:
      K.bool.ff(G(Bk.Term.Efq{}), ht)
    case Bk.Term.Eql{+a, +b, +u}:
      K.bool.ff(G(Bk.Term.Eql{a, b, u}), ht)
    case Bk.Term.Rfl{}:
      K.bool.ff(G(Bk.Term.Rfl{}), ht)
    case Bk.Term.Rwt{+re, +rP, +rf}:
      K.bool.ff(G(Bk.Term.Rwt{re, rP, rf}), ht)

# the switch's value: the source's tag less 10
def up.eval_sw(+st: Cr.Cir.State, +c: U32, +hcell: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.sub(Mc.M.tag(Mc.M.g(0n)), Mc.M.c(10)), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0])) ==
    Some{U32.sub(Hp.Tg(Lg.St.cells(st), c), 10)} : Maybe<&2, U32>}:
  +RS0 : List<&2, U32> = [c, 0, 0, 0, 0, 0, 0]
  +cur0 = R.Regs.with(st, RS0)
  +he0 = up.wr_g(True{}, st, RS0, 0n)
  +hcell0 = {(%Equal.sym(Bool, Lg.St.is_cell(cur0, c), Lg.St.is_cell(st, c), up.with_regs_is_cell(st, c, RS0)) : {_ == True{} : Bool}; hcell) :
    {Lg.St.is_cell(cur0, c) == True{} : Bool}}
  +etag0 = up.eval_tag(True{}, Mc.M.g(0n), cur0, c, he0, hcell0)
  +etag = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.tag(Mc.M.g(0n)), cur0), Some{Hp.Tg(Lg.St.cells(cur0), c)},
    Some{Hp.Tg(Lg.St.cells(st), c)}, etag0,
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Tg(z, c)}, Lg.St.cells(cur0), Lg.St.cells(st), up.with_regs_cells(st, RS0)))
  up.eval_op(True{}, Cr.Cir.Op.sub{}, Mc.M.tag(Mc.M.g(0n)), Mc.M.c(10), cur0, Hp.Tg(Lg.St.cells(st), c), 10, etag, {==})

# a source that is no pair: ok is 1, no new root
def up.body_fail(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +t: Bk.Term,
  +hs: {Hp.H(x, R.Regs.with(st, sv), L, rs, fs, chs) == True{} : Bool},
  +hk: {U32.is_eq(Hp.V.tag(t), 10) == False{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, up.fail(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L))),
    u => up.Qb(x, st, sv, L, rs, fs, chs, t, u), Lg.No):
  +RS2 : List<&2, U32> = List.set(&2, U32, [c, 0, 0, 0, 0, 0, 0], 1n, 1)
  +s2 = R.Regs.with(st, RS2)
  +e1 = up.sreg_of(s2, 1n, 1, up.wr_reg(st, RS2, 1n))
  +h1 = {(%Equal.sym(U32, Lg.St.reg(s2, 1n), 1, e1) : {U32.is_eq(_, 1) == True{} : Bool}; {==}) :
    {U32.is_eq(Lg.St.reg(s2, 1n), 1) == True{} : Bool}}
  up.tot_fail_case(funcs, x, st, sv, L, rs, fs, chs, c, t, hs,
    up.res_fail(t, Lg.St.reg(s2, 1n), Lg.St.reg(s2, 2n), hk, h1), up.rts_fail(t, Lg.St.reg(s2, 3n), Lg.St.reg(s2, 4n), rs, hk))

# the word arm (tag 19): a compact value read as the pair Tup{p, a, b}
def up.tot_word_case(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32,
  +p: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +hs: {Hp.H(x, R.Regs.with(st, sv), L, rs, fs, chs) == True{} : Bool},
  +hn: {Hp.V.Held(x, R.Regs.with(st, sv), L, c, 0n, Bk.Term.Tup{p, a, b}) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(R.Regs.with(st, sv))), Lg.St.cells(R.Regs.with(st, sv)), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(R.Regs.with(st, sv))), Lg.St.cells(R.Regs.with(st, sv)), c), x, R.Regs.with(st, sv), L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), c) == 19 : U32}) ->
  Lg.Tot.go(funcs, True{}, up.c_word(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost_fst(a), List.length(&2, U32, L))),
    u => up.Qb(x, st, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, u), Lg.No):
  ?TODO

# the dx register is below the caller's register count (H fixes nregs)
def up.hdx_of(+x: Hp.Cx, +cst: Cr.Cir.State, +saved: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, R.Regs.with(cst, saved), L, rs, fs, chs) == True{} : Bool}) ->
  {Nat.is_lt(Mc.R.dx(), List.length(&2, U32, saved)) == True{} : Bool}:
  +sw = R.Regs.with(cst, saved)
  +hnr = up.fix_nregs(x, sw, up.h_fix(x, sw, L, rs, fs, chs, hs))
  +e = Equal.trans(Nat, List.length(&2, U32, saved), Lg.St.nregs(sw), Mc.Mach.regs(),
    Equal.sym(Nat, Lg.St.nregs(sw), List.length(&2, U32, saved), up.wr_nregs(cst, saved)), hnr)
  (%Equal.sym(Nat, List.length(&2, U32, saved), Mc.Mach.regs(), e) : {Nat.is_lt(Mc.R.dx(), _) == True{} : Bool}; {==})

# the head root's read
def up.root_head_tm(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hH: {Hp.H(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs) == True{} : Bool}) ->
  {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n) == Some{t} : Maybe<&2, Bk.Term>}:
  -G = {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n) == Some{t} : Maybe<&2, Bk.Term>}
  SP.sp.p_elim({Hp.V.held.at(x, st, c, 0n, t) == True{} : Bool}, {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}, G,
    SP.sp.h_rts_head_in(x, st, L, c, t, rs, fs, chs, hH), +hh => +_ =>
  SP.sp.p_elim(G, {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) == True{} : Bool}, G,
    SP.sp.v_held_at_parts(x, st, c, t, hh), +htm => +_ => htm))

# the u32 arm, run on its value V.u32(v): word cell, pair cell over (word, ()), then the tail
def up.tot_u32_run(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32,
  +hs: {Hp.H(x, R.Regs.with(st, sv), L, rs, fs, chs) == True{} : Bool},
  +hcell_st0: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, up.c_u32(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(3n, List.length(&2, U32, L))),
    u => up.Qb(x, st, sv, L, rs, fs, chs, Hp.V.u32(Hp.Fd(2n, Lg.St.cells(st), c)), u), Lg.No):
  +RS0 : List<&2, U32> = [c, 0, 0, 0, 0, 0, 0]
  +cur0 = R.Regs.with(st, RS0)
  +sw0 = R.Regs.with(st, sv)
  +m0 = Lg.St.cells(st)
  +v = Hp.Fd(2n, m0, c)
  +fi = Hp.Cx.fi(x)
  +labu = Mc.I.lab(Mc.N.u32())
  +lun = Mc.I.lab(Mc.N.unit())
  +B = I.Cells.bytes(fi, Nat.add(3n, List.length(&2, U32, L)))
  -Qf = {u => up.Qb(x, st, sv, L, rs, fs, chs, Hp.V.u32(v), u) : Cr.Cir.State -> Type}
  +mk4 = Mc.M.make(4n, Mc.M.c(842), Mc.M.g(5n), Mc.M.c(lun))
  +mk5 = Mc.M.make(5n, Mc.M.c(Mc.M.h.word()), Mc.M.c(32), Mc.M.f(2n, Mc.M.g(0n)))
  +rest4 = Mc.M.do([Mc.M.set(1n, Mc.M.c(2))])
  +rest5 = Mc.M.do([mk4, Mc.M.set(1n, Mc.M.c(2))])
  +cell5 = {Cr.Cir.Cell{Mc.M.h.word(), 1, 32, v} : Cr.Cir.Cell}
  # registers and nregs
  +enr_cur0 = Equal.trans(Nat, Lg.St.nregs(cur0), List.length(&2, U32, RS0), 7n, up.wr_nregs(st, RS0), up.len_rs0(c))
  +hr2 = {(%Equal.sym(Nat, Lg.St.nregs(cur0), 7n, enr_cur0) : {Nat.is_lt(2n, _) == True{} : Bool}; {==}) :
    {Nat.is_lt(2n, Lg.St.nregs(cur0)) == True{} : Bool}}
  +S1 = Lg.St.set(cur0, 2n, 1)
  +enr_S1 = Equal.trans(Nat, Lg.St.nregs(S1), Lg.St.nregs(cur0), 7n, Lg.nregs.set(cur0, 2n, 1), enr_cur0)
  +hr3 = {(%Equal.sym(Nat, Lg.St.nregs(S1), 7n, enr_S1) : {Nat.is_lt(3n, _) == True{} : Bool}; {==}) :
    {Nat.is_lt(3n, Lg.St.nregs(S1)) == True{} : Bool}}
  +S2 = Lg.St.set(S1, 3n, labu)
  +enr_S2 = Equal.trans(Nat, Lg.St.nregs(S2), Lg.St.nregs(S1), 7n, Lg.nregs.set(S1, 3n, labu), enr_S1)
  +hr5 = {(%Equal.sym(Nat, Lg.St.nregs(S2), 7n, enr_S2) : {Nat.is_lt(5n, _) == True{} : Bool}; {==}) :
    {Nat.is_lt(5n, Lg.St.nregs(S2)) == True{} : Bool}}
  +hreg0_cur0 = Equal.trans(Maybe<&2, U32>, Lg.Reg(cur0, 0n), List.get(&2, U32, Lg.St.regs(cur0), 0n), Some{c},
    up.reg_list_get(cur0, 0n),
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(cur0), 0n), List.get(&2, U32, RS0, 0n), Some{c},
      Equal.cong(List<&2, U32>, Maybe<&2, U32>, z => List.get(&2, U32, z, 0n), Lg.St.regs(cur0), RS0, up.with_regs_regs(st, RS0)), {==}))
  +hreg0_S2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S2, 0n), Lg.Reg(cur0, 0n), Some{c},
    Equal.trans(Maybe<&2, U32>, Lg.Reg(S2, 0n), Lg.Reg(S1, 0n), Lg.Reg(cur0, 0n),
      up.reg_set_ne(S1, 3n, labu, 0n, hr3, {==}), up.reg_set_ne(cur0, 2n, 1, 0n, hr2, {==})), hreg0_cur0)
  +hreg2_S2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(S2, 2n), Lg.Reg(S1, 2n), Some{1},
    up.reg_set_ne(S1, 3n, labu, 2n, hr3, {==}), up.reg_set_same(cur0, 2n, 1, hr2))
  +hreg3_S2 = up.reg_set_same(S1, 3n, labu, hr3)
  # cells
  +e_cS2_m0 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(S2), Lg.St.cells(S1), m0, up.set_cells(S1, 3n, labu),
    Equal.trans(Cr.Cir.Cells, Lg.St.cells(S1), Lg.St.cells(cur0), m0, up.set_cells(cur0, 2n, 1), up.with_regs_cells(st, RS0)))
  +hcell_cur0 = {(%Equal.sym(Bool, Lg.St.is_cell(cur0, c), Lg.St.is_cell(st, c),
      up.with_regs_is_cell(st, c, RS0)) : {_ == True{} : Bool}; hcell_st0) :
    {Lg.St.is_cell(cur0, c) == True{} : Bool}}
  +hcell_S2 = up.cell_after_set(S1, 3n, labu, c, up.cell_after_set(cur0, 2n, 1, c, hcell_cur0))
  +he_f2raw = up.eval_field(True{}, 2n, Mc.M.g(0n), S2, c, hreg0_S2, hcell_S2)
  +he_f2 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(0n)), S2), Some{Hp.Fd(2n, Lg.St.cells(S2), c)}, Some{v},
    he_f2raw, Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(2n, z, c)}, Lg.St.cells(S2), m0, e_cS2_m0))
  # the state links of S2
  +e_swS2_sw0 = Equal.trans(Cr.Cir.State, R.Regs.with(S2, sv), R.Regs.with(S1, sv), sw0, up.wr_sv_set(S1, 3n, labu, sv),
    Equal.trans(Cr.Cir.State, R.Regs.with(S1, sv), R.Regs.with(cur0, sv), sw0, up.wr_sv_set(cur0, 2n, 1, sv), up.with_regs_idem(st, RS0, sv)))
  +hs2 = up.h_state_eq(x, L, rs, fs, chs, sw0, R.Regs.with(S2, sv), Equal.sym(Cr.Cir.State, R.Regs.with(S2, sv), sw0, e_swS2_sw0), hs)
  +hdx = up.hdx_of(x, S2, sv, L, rs, fs, chs, hs2)
  +enx_S2 = Equal.trans(U32, Lg.St.next(S2), Lg.St.next(S1), Lg.St.next(st), up.set_next(S1, 3n, labu),
    Equal.trans(U32, Lg.St.next(S1), Lg.St.next(cur0), Lg.St.next(st), up.set_next(cur0, 2n, 1), up.with_regs_next(st, RS0)))
  +estat_S2 = Equal.trans(Nat, R.Stat(S2), R.Stat(S1), R.Stat(st), up.set_stat(S1, 3n, labu),
    Equal.trans(Nat, R.Stat(S1), R.Stat(cur0), R.Stat(st), up.set_stat(cur0, 2n, 1), up.with_regs_stat(st, RS0)))
  +efx_S2 = Equal.trans(Lg.St.Fixed, Lg.St.fixed(S2), Lg.St.fixed(S1), Lg.St.fixed(st), up.set_fixed(S1, 3n, labu),
    Equal.trans(Lg.St.Fixed, Lg.St.fixed(S1), Lg.St.fixed(cur0), Lg.St.fixed(st), up.set_fixed(cur0, 2n, 1), up.with_regs_fixed(st, RS0)))
  +eout_S2 = Equal.trans(List<&2, Word(8n)>, Lg.St.out(S2), Lg.St.out(S1), Lg.St.out(st), up.set_out(S1, 3n, labu),
    Equal.trans(List<&2, Word(8n)>, Lg.St.out(S1), Lg.St.out(cur0), Lg.St.out(st), up.set_out(cur0, 2n, 1), up.with_regs_out(st, RS0)))
  +eoutn_S2 = Equal.trans(U32, Lg.St.outn(S2), Lg.St.outn(S1), Lg.St.outn(st), up.set_outn(S1, 3n, labu),
    Equal.trans(U32, Lg.St.outn(S1), Lg.St.outn(cur0), Lg.St.outn(st), up.set_outn(cur0, 2n, 1), up.with_regs_outn(st, RS0)))
  +hble5 = up.bytes_le(fi, 1n+List.length(&2, U32, L), Nat.add(3n, List.length(&2, U32, L)), up.nat_le_const_add(1n, 3n, List.length(&2, U32, L), {==}))
  tmake5 = up.tot_make_word_in(funcs, x, S2, sv, L, rs, fs, chs, 5n, Mc.M.c(32), Mc.M.f(2n, Mc.M.g(0n)), 32, v,
    hs2, hr5, hdx, {==}, he_f2, up.word_ok_32(v), B, hble5,
    st5 => Lg.Tot.go(funcs, True{}, rest5, st5, B, Qf, Lg.No),
    +st5 => +hs5 => +hag5 => +himg5 => +hstat5 => +hhw5 => +hfx5 => +hout5 => +houtn5 => +hnr5 => +est5 => (
      +a5 = R.Alloc.cell(S2)
      +tw = Hp.V.word(U32.to_nat(32), v)
      +tu = {Bk.Term.Lab{Pg.Program.name.unit()} : Bk.Term}
      +sw5 = R.Regs.with(st5, sv)
      +L5 = {Con{a5, L} : List<&2, U32>}
      +cell4 = {Cr.Cir.Cell{842, 1, a5, lun} : Cr.Cir.Cell}
      +hfxd5 = up.h_fixed(x, sw5, L5, Con{Hp.Rt{a5, 0n, tw}, rs}, fs, chs, hs5)
      +hlab = up.fix_lab_unit(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(sw5), hfxd5)
      +hroot = up.img_lab_root(x, sw5, L5, Con{Hp.Rt{a5, 0n, tw}, rs}, fs, chs, Mc.N.unit(), Pg.Program.name.unit(), hs5, hlab)
      +hs5p = Hp.h.rts_swap(x, sw5, L5, [], Hp.Rt{lun, 0n, tu}, Hp.Rt{a5, 0n, tw}, rs, fs, chs, hroot)
      +enr5 = Equal.trans(Nat, Lg.St.nregs(st5), Lg.St.nregs(S2), 7n, hnr5, enr_S2)
      +hr4 = {(%Equal.sym(Nat, Lg.St.nregs(st5), 7n, enr5) : {Nat.is_lt(4n, _) == True{} : Bool}; {==}) :
        {Nat.is_lt(4n, Lg.St.nregs(st5)) == True{} : Bool}}
      +hdx5 = up.hdx_of(x, st5, sv, L5, Con{Hp.Rt{a5, 0n, tw}, rs}, fs, chs, hs5)
      +hca : {Lg.Reg(st5, 5n) == Some{a5} : Maybe<&2, U32>} =
        (%Equal.sym(Cr.Cir.State, st5, R.Make.st(S2, 5n, cell5), est5) : {Lg.Reg(_, 5n) == Some{a5} : Maybe<&2, U32>};
          up.reg_make_same(S2, 5n, cell5, hr5))
      +hfva : {Hp.Fv(Lg.St.cells(sw5), a5) == 0 : U32} =
        (%Equal.sym(Cr.Cir.Cells, Lg.St.cells(sw5), Lg.St.cells(st5), up.with_regs_cells(st5, sv)) : {Hp.Fv(_, a5) == 0 : U32};
          %Equal.sym(Cr.Cir.State, st5, R.Make.st(S2, 5n, cell5), est5) : {Hp.Fv(Lg.St.cells(_), a5) == 0 : U32}
          %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(S2, 5n, cell5)), a5), cell5, up.make_st_cell(S2, 5n, cell5)) :
            {Hs.Hd.fv(Cr.Cir.Cell.get(0n, _)) == 0 : U32}
          {==})
      +htm_u = up.root_head_tm(x, sw5, L5, lun, tu, Con{Hp.Rt{a5, 0n, tw}, rs}, fs, chs, hroot)
      +hfvb = up.fv_zero_lab(x, Lg.St.cells(sw5), lun, U32.to_nat(Lg.St.next(sw5)), Pg.Program.name.unit(), htm_u)
      +hble4 = up.bytes_le(fi, 1n+List.length(&2, U32, L5), Nat.add(3n, List.length(&2, U32, L)), up.nat_le_const_add(2n, 3n, List.length(&2, U32, L), {==}))
      tmake4 = up.tot_make_pair_in(funcs, x, st5, sv, L5, rs, fs, chs, 4n, Mc.M.g(5n), Mc.M.c(lun), a5, lun, tw, tu,
        hs5p, hr4, hdx5, hca, {==}, hfva, hfvb, up.word_is_data(U32.to_nat(32), v), {==},
        up.word_vals(Hp.Cx.ds(x), U32.to_nat(32), v), {==}, B, hble4,
        st4 => Lg.Tot.go(funcs, True{}, rest4, st4, B, Qf, Lg.No),
        +st4 => +hs4 => +hag4 => +himg4 => +hstat4 => +hhw4 => +hfx4 => +hout4 => +houtn4 => +hnr4 => +est4 => (
          +a4 = R.Alloc.cell(st5)
          +hreg2_5 : {Lg.Reg(st5, 2n) == Some{1} : Maybe<&2, U32>} =
            (%Equal.sym(Cr.Cir.State, st5, R.Make.st(S2, 5n, cell5), est5) : {Lg.Reg(_, 2n) == Some{1} : Maybe<&2, U32>};
              Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(S2, 5n, cell5), 2n), Lg.Reg(S2, 2n), Some{1}, up.reg_make_ne(S2, 5n, cell5, 2n, hr5, {==}), hreg2_S2))
          +hreg3_5 : {Lg.Reg(st5, 3n) == Some{labu} : Maybe<&2, U32>} =
            (%Equal.sym(Cr.Cir.State, st5, R.Make.st(S2, 5n, cell5), est5) : {Lg.Reg(_, 3n) == Some{labu} : Maybe<&2, U32>};
              Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(S2, 5n, cell5), 3n), Lg.Reg(S2, 3n), Some{labu}, up.reg_make_ne(S2, 5n, cell5, 3n, hr5, {==}), hreg3_S2))
          +hreg2_4 : {Lg.Reg(st4, 2n) == Some{1} : Maybe<&2, U32>} =
            (%Equal.sym(Cr.Cir.State, st4, R.Make.st(st5, 4n, cell4), est4) : {Lg.Reg(_, 2n) == Some{1} : Maybe<&2, U32>};
              Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(st5, 4n, cell4), 2n), Lg.Reg(st5, 2n), Some{1}, up.reg_make_ne(st5, 4n, cell4, 2n, hr4, {==}), hreg2_5))
          +hreg3_4 : {Lg.Reg(st4, 3n) == Some{labu} : Maybe<&2, U32>} =
            (%Equal.sym(Cr.Cir.State, st4, R.Make.st(st5, 4n, cell4), est4) : {Lg.Reg(_, 3n) == Some{labu} : Maybe<&2, U32>};
              Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(st5, 4n, cell4), 3n), Lg.Reg(st5, 3n), Some{labu}, up.reg_make_ne(st5, 4n, cell4, 3n, hr4, {==}), hreg3_5))
          +hreg4_4 : {Lg.Reg(st4, 4n) == Some{a4} : Maybe<&2, U32>} =
            (%Equal.sym(Cr.Cir.State, st4, R.Make.st(st5, 4n, cell4), est4) : {Lg.Reg(_, 4n) == Some{a4} : Maybe<&2, U32>};
              up.reg_make_same(st5, 4n, cell4, hr4))
          +enr4 = Equal.trans(Nat, Lg.St.nregs(st4), Lg.St.nregs(st5), 7n, hnr4, enr5)
          +hnregs4 = {(%Equal.sym(Nat, Lg.St.nregs(st4), 7n, enr4) : {Nat.is_eq(_, 7n) == True{} : Bool}; {==}) :
            {Nat.is_eq(Lg.St.nregs(st4), 7n) == True{} : Bool}}
          +hlen4 = up.nat_le_const_add(2n, 3n, List.length(&2, U32, L), {==})
          +hhw24 = up.hw_trans(S2, st5, st4, fi, 1n+List.length(&2, U32, L), 1n+List.length(&2, U32, L5), Nat.add(3n, List.length(&2, U32, L)),
            hhw5, hhw4,
            N.toLe(1n+List.length(&2, U32, L), Nat.add(3n, List.length(&2, U32, L)), up.nat_le_const_add(1n, 3n, List.length(&2, U32, L), {==})),
            N.toLe(1n+List.length(&2, U32, L5), Nat.add(3n, List.length(&2, U32, L)), up.nat_le_const_add(2n, 3n, List.length(&2, U32, L), {==})))
          +hhw4p : {R.Hw(st, st4, fi, Nat.add(3n, List.length(&2, U32, L))) == True{} : Bool} =
            (%enx_S2 : {Nat.is_le(U32.to_nat(Lg.St.next(st4)), Nat.max(U32.to_nat(_), Nat.add(U32.to_nat(fi), Nat.add(3n, List.length(&2, U32, L))))) == True{} : Bool};
              hhw24)
          +hstat5p : {Nat.is_le(R.Stat(st5), R.Stat(st)) == True{} : Bool} = (%estat_S2 : {Nat.is_le(R.Stat(st5), _) == True{} : Bool}; hstat5)
          +hstat4p = up.nat_le_trans(R.Stat(st4), R.Stat(st5), R.Stat(st), hstat4, hstat5p)
          +hagL5 : {Hp.Agree(L, m0, Lg.St.cells(st5)) == True{} : Bool} = (%e_cS2_m0 : {Hp.Agree(L, _, Lg.St.cells(st5)) == True{} : Bool}; hag5)
          +hagL4 = K.bool.and_r(Hp.V.same(Lg.St.cells(st5), Lg.St.cells(st4), a5), Hp.Agree(L, Lg.St.cells(st5), Lg.St.cells(st4)), hag4)
          +hagg4p = Hp.agree.trans(L, m0, Lg.St.cells(st5), Lg.St.cells(st4), hagL5, hagL4)
          +himg5p : {I.ImgOK.agree(x, m0, Lg.St.cells(st5)) == True{} : Bool} = (%e_cS2_m0 : {I.ImgOK.agree(x, _, Lg.St.cells(st5)) == True{} : Bool}; himg5)
          +himg4p = up.imgok_agree_trans(x, m0, Lg.St.cells(st5), Lg.St.cells(st4), himg5p, himg4)
          +hfx4p = Equal.trans(Lg.St.Fixed, Lg.St.fixed(st4), Lg.St.fixed(st5), Lg.St.fixed(st), hfx4,
            Equal.trans(Lg.St.Fixed, Lg.St.fixed(st5), Lg.St.fixed(S2), Lg.St.fixed(st), hfx5, efx_S2))
          +hout4p = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st4), Lg.St.out(st5), Lg.St.out(st), hout4,
            Equal.trans(List<&2, Word(8n)>, Lg.St.out(st5), Lg.St.out(S2), Lg.St.out(st), hout5, eout_S2))
          +houtn4p = Equal.trans(U32, Lg.St.outn(st4), Lg.St.outn(st5), Lg.St.outn(st), houtn4,
            Equal.trans(U32, Lg.St.outn(st5), Lg.St.outn(S2), Lg.St.outn(st), houtn5, eoutn_S2))
          up.tot_u32_after_make4(funcs, x, st, sv, L, rs, fs, chs, c, v, st4, a4, a5, labu, Con{a4, L5},
            hs4, {==}, hreg2_4, hreg3_4, hreg4_4, hnregs4, hlen4, hhw4p, hstat4p, hagg4p, himg4p, hfx4p, hout4p, houtn4p, {==})))
      Lg.tot.seq.go(funcs, True{}, mk4, rest4, st5, B, Qf, Lg.No, tmake4)))
  t_mk5 = Lg.tot.seq.go(funcs, True{}, mk5, rest5, S2, B, Qf, Lg.No, tmake5)
  t_set3 = up.tot_set_seq(funcs, True{}, 3n, Mc.M.c(labu), Mc.M.do([mk5, mk4, Mc.M.set(1n, Mc.M.c(2))]), S1, B, Qf, Lg.No, labu, {==}, hr3, t_mk5)
  up.tot_set_seq(funcs, True{}, 2n, Mc.M.c(1), Mc.M.do([Mc.M.set(3n, Mc.M.c(labu)), mk5, mk4, Mc.M.set(1n, Mc.M.c(2))]), cur0, B, Qf, Lg.No, 1, {==}, hr2, t_set3)

# the u32 arm (tag 20): a compact value read as the pair Tup{p, a, b}
def up.tot_u32_case(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32,
  +p: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +hs: {Hp.H(x, R.Regs.with(st, sv), L, rs, fs, chs) == True{} : Bool},
  +hn: {Hp.V.Held(x, R.Regs.with(st, sv), L, c, 0n, Bk.Term.Tup{p, a, b}) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(R.Regs.with(st, sv))), Lg.St.cells(R.Regs.with(st, sv)), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(R.Regs.with(st, sv))), Lg.St.cells(R.Regs.with(st, sv)), c), x, R.Regs.with(st, sv), L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), c) == 20 : U32}) ->
  Lg.Tot.go(funcs, True{}, up.c_u32(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost_fst(a), List.length(&2, U32, L))),
    u => up.Qb(x, st, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, u), Lg.No):
  +sw0 = R.Regs.with(st, sv)
  +m0 = Lg.St.cells(st)
  +t = {Bk.Term.Tup{p, a, b} : Bk.Term}
  +ecs = up.with_regs_cells(st, sv)
  +htg_sw0 = Equal.trans(U32, Hp.Tg(Lg.St.cells(sw0), c), Hp.Tg(m0, c), 20,
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Tg(z, c), Lg.St.cells(sw0), m0, ecs), htg)
  +h12_0 = K.bool.and_l(Hp.V.Held(x, sw0, L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(sw0)), Lg.St.cells(sw0), c, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw0)), Lg.St.cells(sw0), c), x, sw0, L), hn)
  +hHeld_0 = K.bool.and_l(Hp.V.Held(x, sw0, L, c, 0n, t), Hp.V.rc(U32.to_nat(Lg.St.next(sw0)), Lg.St.cells(sw0), c, 0n), h12_0)
  +hin_c0 = K.bool.and_l(Hp.V.in(x, sw0, L, c), Hp.V.is(Hp.V.at(x, sw0, c, 0n), t), hHeld_0)
  +his = K.bool.and_r(Hp.V.in(x, sw0, L, c), Hp.V.is(Hp.V.at(x, sw0, c, 0n), t), hHeld_0)
  +hroom0 = up.h_room(x, sw0, L, rs, fs, chs, hs)
  +hcell_sw0 = RP.pr.in_is_cell(x, sw0, L, c, hroom0, hin_c0)
  +hcell_st0 = {(%up.with_regs_is_cell(st, c, sv) : {_ == True{} : Bool}; hcell_sw0) :
    {Lg.St.is_cell(st, c) == True{} : Bool}}
  +etm = up.v_is_some(Hp.V.at(x, sw0, c, 0n), t, his)
  +ev0 = Hp.view.u32(U32.to_nat(Lg.St.next(sw0)), x, Lg.St.cells(sw0), c, 0n, t, etm, htg_sw0)
  +ev = Equal.trans(Bk.Term, t, Hp.V.u32(Hp.Fd(2n, Lg.St.cells(sw0), c)), Hp.V.u32(Hp.Fd(2n, m0, c)), ev0,
    Equal.cong(Cr.Cir.Cells, Bk.Term, z => Hp.V.u32(Hp.Fd(2n, z, c)), Lg.St.cells(sw0), m0, ecs))
  %Equal.sym(Bk.Term, t, Hp.V.u32(Hp.Fd(2n, m0, c)), ev) :
    Lg.Tot.go(funcs, True{}, up.c_u32(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]),
      I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost(_), List.length(&2, U32, L))),
      u => up.Qb(x, st, sv, L, rs, fs, chs, _, u), Lg.No)
  up.tot_u32_run(funcs, x, st, sv, L, rs, fs, chs, c, hs, hcell_st0)

# the nat arm (tag 21): a compact value read as the pair Tup{p, a, b}
def up.tot_nat_case(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32,
  +p: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +hs: {Hp.H(x, R.Regs.with(st, sv), L, rs, fs, chs) == True{} : Bool},
  +hn: {Hp.V.Held(x, R.Regs.with(st, sv), L, c, 0n, Bk.Term.Tup{p, a, b}) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(R.Regs.with(st, sv))), Lg.St.cells(R.Regs.with(st, sv)), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(R.Regs.with(st, sv))), Lg.St.cells(R.Regs.with(st, sv)), c), x, R.Regs.with(st, sv), L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), c) == 21 : U32}) ->
  Lg.Tot.go(funcs, True{}, up.c_nat(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost_fst(a), List.length(&2, U32, L))),
    u => up.Qb(x, st, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, u), Lg.No):
  ?TODO

# the con arm (tag 22): a compact value read as the pair Tup{p, a, b}
def up.tot_con_case(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32,
  +p: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +hs: {Hp.H(x, R.Regs.with(st, sv), L, rs, fs, chs) == True{} : Bool},
  +hn: {Hp.V.Held(x, R.Regs.with(st, sv), L, c, 0n, Bk.Term.Tup{p, a, b}) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(R.Regs.with(st, sv))), Lg.St.cells(R.Regs.with(st, sv)), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(R.Regs.with(st, sv))), Lg.St.cells(R.Regs.with(st, sv)), c), x, R.Regs.with(st, sv), L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), c) == 22 : U32}) ->
  Lg.Tot.go(funcs, True{}, up.c_con(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost_fst(a), List.length(&2, U32, L))),
    u => up.Qb(x, st, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, u), Lg.No):
  ?TODO

# a switch arm: the tag k picks the statement s
def up.body_arm(+funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State, +c: U32, +bud: Nat, -Q: Cr.Cir.State -> Type,
  +s: Cr.Cir.Stmt, +k: U32, +hcell: {Lg.St.is_cell(st, c) == True{} : Bool},
  +e: {Hp.Tg(Lg.St.cells(st), c) == k : U32},
  +epk: {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(k, 10), 0n)) == s : Cr.Cir.Stmt},
  t: Lg.Tot.go(funcs, True{}, s, R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]), bud, Q, Lg.No)) ->
  Lg.Tot.go(funcs, True{}, up.body(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]), bud, Q, Lg.No):
  +cur0 = R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0])
  +tg = Hp.Tg(Lg.St.cells(st), c)
  +epick = {(%Equal.sym(U32, tg, k, e) :
      {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(_, 10), 0n)) == s : Cr.Cir.Stmt}; epk) :
    {up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(tg, 10), 0n)) == s : Cr.Cir.Stmt}}
  tcase = {(%Equal.sym(Cr.Cir.Stmt, up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(tg, 10), 0n)), s, epick) :
      Lg.Tot.go(funcs, True{}, _, cur0, bud, Q, Lg.No); t) :
    Lg.Tot.go(funcs, True{}, up.switch_pick(up.cases(), up.fail(), Cr.Cir.br_table.target(13n, U32.sub(tg, 10), 0n)), cur0, bud, Q, Lg.No)}
  up.tot_switch(funcs, True{}, Mc.M.sub(Mc.M.tag(Mc.M.g(0n)), Mc.M.c(10)), up.cases(), up.fail(), cur0, bud, Q,
    U32.sub(tg, 10), up.eval_sw(st, c, hcell), tcase)

# the hypothesis on c, with next and cells of the state under the registers sv
def up.hn_sw(+x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>, +L: List<&2, U32>, +c: U32, +t: Bk.Term,
  +hn: {Hp.V.Held(x, R.Regs.with(st, sv), L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, R.Regs.with(st, sv), L) == True{} : Bool}) ->
  {Hp.V.Held(x, R.Regs.with(st, sv), L, c, 0n, t) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(R.Regs.with(st, sv))), Lg.St.cells(R.Regs.with(st, sv)), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(R.Regs.with(st, sv))), Lg.St.cells(R.Regs.with(st, sv)), c), x, R.Regs.with(st, sv), L) == True{} : Bool}:
  +sw = R.Regs.with(st, sv)
  %Equal.sym(U32, Lg.St.next(sw), Lg.St.next(st), up.with_regs_next(st, sv)) :
    {Hp.V.Held(x, sw, L, c, 0n, t) && Hp.V.rc(U32.to_nat(_), Lg.St.cells(sw), c, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(_), Lg.St.cells(sw), c), x, sw, L) == True{} : Bool}
  %Equal.sym(Cr.Cir.Cells, Lg.St.cells(sw), Lg.St.cells(st), up.with_regs_cells(st, sv)) :
    {Hp.V.Held(x, sw, L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), _, c, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), _, c), x, sw, L) == True{} : Bool}
  hn

# a pair source: a T.tup cell (tag 10) or a compact value (tags 19 to 22)
def up.body_tup(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32,
  +p: Bk.Quan, +a: Bk.Term, +b: Bk.Term,
  +hs: {Hp.H(x, R.Regs.with(st, sv), L, rs, fs, chs) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +hcell: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hn: {Hp.V.Held(x, R.Regs.with(st, sv), L, c, 0n, Bk.Term.Tup{p, a, b}) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, R.Regs.with(st, sv), L) == True{} : Bool},
  +etg: {Hp.V.tag.of(Hp.Tg(Lg.St.cells(st), c)) == 10 : U32}) ->
  Lg.Tot.go(funcs, True{}, up.body(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost_fst(a), List.length(&2, U32, L))),
    u => up.Qb(x, st, sv, L, rs, fs, chs, Bk.Term.Tup{p, a, b}, u), Lg.No):
  +RS0 : List<&2, U32> = [c, 0, 0, 0, 0, 0, 0]
  +cur0 = R.Regs.with(st, RS0)
  +sw = R.Regs.with(st, sv)
  +tt : Bk.Term = Bk.Term.Tup{p, a, b}
  +tg = Hp.Tg(Lg.St.cells(st), c)
  +bud = I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost_fst(a), List.length(&2, U32, L)))
  +hnsw = up.hn_sw(x, st, sv, L, c, tt, hn)
  +h12 = K.bool.and_l(Hp.V.Held(x, sw, L, c, 0n, tt) && Hp.V.rc(U32.to_nat(Lg.St.next(sw)), Lg.St.cells(sw), c, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw)), Lg.St.cells(sw), c), x, sw, L), hnsw)
  +hHeld = K.bool.and_l(Hp.V.Held(x, sw, L, c, 0n, tt), Hp.V.rc(U32.to_nat(Lg.St.next(sw)), Lg.St.cells(sw), c, 0n), h12)
  +hvis = K.bool.and_r(Hp.V.in(x, sw, L, c), Hp.V.is(Hp.V.at(x, sw, c, 0n), tt), hHeld)
  +etm = up.v_is_some(Hp.V.at(x, sw, c, 0n), tt, hvis)
  +hq0 = up.chk_q(x, Lg.St.cells(sw), c, 0n, tt, Hp.view.chk(U32.to_nat(Lg.St.next(sw)), x, Lg.St.cells(sw), c, 0n, tt, etm))
  +eq0 = up.u32_eq_ok(Hp.Qn(Lg.St.cells(sw), c), Mc.Img.quan(p), hq0)
  +hpq = Equal.trans(U32, Hp.Qn(Lg.St.cells(st), c), Hp.Qn(Lg.St.cells(sw), c), Mc.Img.quan(p),
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Qn(z, c), Lg.St.cells(st), Lg.St.cells(sw),
      Equal.sym(Cr.Cir.Cells, Lg.St.cells(sw), Lg.St.cells(st), up.with_regs_cells(st, sv))), eq0)
  Q = {u => up.Qb(x, st, sv, L, rs, fs, chs, tt, u) : Cr.Cir.State -> Type}
  +esw = up.eval_sw(st, c, hcell)
  K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22), Lg.Tot.go(funcs, True{}, up.body(), cur0, bud, Q, Lg.No),
    hin => (
      K.bool.case(U32.is_eq(tg, 19), Lg.Tot.go(funcs, True{}, up.body(), cur0, bud, Q, Lg.No),
        h19 => up.body_arm(funcs, st, c, bud, Q, up.c_word(), 19, hcell, up.u32_eq_ok(tg, 19, h19), {==},
          up.tot_word_case(funcs, x, st, sv, L, rs, fs, chs, c, p, a, b, hs, hnsw, hb, up.u32_eq_ok(tg, 19, h19))),
        hn19 => K.bool.case(U32.is_eq(tg, 20), Lg.Tot.go(funcs, True{}, up.body(), cur0, bud, Q, Lg.No),
          h20 => up.body_arm(funcs, st, c, bud, Q, up.c_u32(), 20, hcell, up.u32_eq_ok(tg, 20, h20), {==},
            up.tot_u32_case(funcs, x, st, sv, L, rs, fs, chs, c, p, a, b, hs, hnsw, hb, up.u32_eq_ok(tg, 20, h20))),
          hn20 => K.bool.case(U32.is_eq(tg, 21), Lg.Tot.go(funcs, True{}, up.body(), cur0, bud, Q, Lg.No),
            h21 => up.body_arm(funcs, st, c, bud, Q, up.c_nat(), 21, hcell, up.u32_eq_ok(tg, 21, h21), {==},
              up.tot_nat_case(funcs, x, st, sv, L, rs, fs, chs, c, p, a, b, hs, hnsw, hb, up.u32_eq_ok(tg, 21, h21))),
            hn21 => K.bool.case(U32.is_eq(tg, 22), Lg.Tot.go(funcs, True{}, up.body(), cur0, bud, Q, Lg.No),
              h22 => up.body_arm(funcs, st, c, bud, Q, up.c_con(), 22, hcell, up.u32_eq_ok(tg, 22, h22), {==},
                up.tot_con_case(funcs, x, st, sv, L, rs, fs, chs, c, p, a, b, hs, hnsw, hb, up.u32_eq_ok(tg, 22, h22))),
              hn22 => Empty.absurd(Lg.Tot.go(funcs, True{}, up.body(), cur0, bud, Q, Lg.No),
                up.u32_not_19_22(tg, hin, hn19, hn20, hn21, hn22))))))),
    hout => (
      +e10 = {(%hout : {Bool.pick(U32, _, 10, tg) == 10 : U32}; etg) : {tg == 10 : U32}}
      up.body_arm(funcs, st, c, bud, Q, up.c_tup(), 10, hcell, e10, {==},
        up.tot_tup_case(funcs, x, st, sv, L, rs, fs, chs, c, p, a, b, hs, hnsw, hb, e10, hpq))))

# the body, from H and the hypothesis on the source c
def up.body_ok(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +sv: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +t: Bk.Term,
  +hs: {Hp.H(x, R.Regs.with(st, sv), L, rs, fs, chs) == True{} : Bool},
  +hn: {Hp.V.Held(x, R.Regs.with(st, sv), L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, R.Regs.with(st, sv), L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, up.body(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]),
    I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L))),
    u => up.Qb(x, st, sv, L, rs, fs, chs, t, u), Lg.No):
  +sw = R.Regs.with(st, sv)
  +hnsw = up.hn_sw(x, st, sv, L, c, t, hn)
  +h12 = K.bool.and_l(Hp.V.Held(x, sw, L, c, 0n, t) && Hp.V.rc(U32.to_nat(Lg.St.next(sw)), Lg.St.cells(sw), c, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw)), Lg.St.cells(sw), c), x, sw, L), hnsw)
  +hHeld = K.bool.and_l(Hp.V.Held(x, sw, L, c, 0n, t), Hp.V.rc(U32.to_nat(Lg.St.next(sw)), Lg.St.cells(sw), c, 0n), h12)
  +hin_c = K.bool.and_l(Hp.V.in(x, sw, L, c), Hp.V.is(Hp.V.at(x, sw, c, 0n), t), hHeld)
  +hvis = K.bool.and_r(Hp.V.in(x, sw, L, c), Hp.V.is(Hp.V.at(x, sw, c, 0n), t), hHeld)
  +hcell_sw = RP.pr.in_is_cell(x, sw, L, c, up.h_room(x, sw, L, rs, fs, chs, hs), hin_c)
  +hcell = {(%up.with_regs_is_cell(st, c, sv) : {_ == True{} : Bool}; hcell_sw) : {Lg.St.is_cell(st, c) == True{} : Bool}}
  +etm = up.v_is_some(Hp.V.at(x, sw, c, 0n), t, hvis)
  +etg_sw = Hp.view.tag(U32.to_nat(Lg.St.next(sw)), x, Lg.St.cells(sw), c, 0n, t, etm)
  +etg = {(%up.with_regs_cells(st, sv) : {Hp.V.tag.of(Hp.Tg(_, c)) == Hp.V.tag(t) : U32}; etg_sw) :
    {Hp.V.tag.of(Hp.Tg(Lg.St.cells(st), c)) == Hp.V.tag(t) : U32}}
  K.bool.case(U32.is_eq(Hp.V.tag(t), 10),
    Lg.Tot.go(funcs, True{}, up.body(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]),
      I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L))),
      u => up.Qb(x, st, sv, L, rs, fs, chs, t, u), Lg.No),
    ht => up.tup_split(t,
      tt => (@+hn2: {Hp.V.Held(x, R.Regs.with(st, sv), L, c, 0n, tt) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) &&
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, R.Regs.with(st, sv), L) == True{} : Bool} ->
        @+etg2: {Hp.V.tag.of(Hp.Tg(Lg.St.cells(st), c)) == Hp.V.tag(tt) : U32} ->
        Lg.Tot.go(funcs, True{}, up.body(), R.Regs.with(st, [c, 0, 0, 0, 0, 0, 0]),
          I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost(tt), List.length(&2, U32, L))),
          u => up.Qb(x, st, sv, L, rs, fs, chs, tt, u), Lg.No)),
      ht, p => a => b => hn2 => etg2 => up.body_tup(funcs, x, st, sv, L, rs, fs, chs, c, p, a, b, hs, hb, hcell, hn2, etg2))(hn, etg),
    hf => up.body_arm(funcs, st, c, I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L))),
      u => up.Qb(x, st, sv, L, rs, fs, chs, t, u), up.fail(), Hp.V.tag(t), hcell,
      up.v_tag_of_eq(Hp.Tg(Lg.St.cells(st), c), Hp.V.tag(t), hf, etg), up.pick_fail(t, Hp.V.tag(t), {==}, hf),
      up.body_fail(funcs, x, st, sv, L, rs, fs, chs, c, t, hs, hf)))

def up.all_in4(+o1: Nat, +o2: Nat, +o3: Nat, +o4: Nat, +n: Nat,
  p: {Nat.is_lt(o1, n) == True{} : Bool} & ({Nat.is_lt(o2, n) == True{} : Bool} &
    ({Nat.is_lt(o3, n) == True{} : Bool} & {Nat.is_lt(o4, n) == True{} : Bool}))) ->
  {Cr.Cir.regs.all_in(n, [o1, o2, o3, o4]) == True{} : Bool}:
  match p:
    case Tuple{l1, Tuple{l2, Tuple{l3, l4}}}:
      K.bool.and_i(Nat.is_lt(o1, n), Cr.Cir.regs.all_in(n, [o2, o3, o4]), l1,
        K.bool.and_i(Nat.is_lt(o2, n), Cr.Cir.regs.all_in(n, [o3, o4]), l2,
          K.bool.and_i(Nat.is_lt(o3, n), Cr.Cir.regs.all_in(n, [o4]), l3,
            K.bool.and_i(Nat.is_lt(o4, n), Cr.Cir.regs.all_in(n, []), l4, {==}))))

def R.unpack.spec(extra, in_func, x, st, sv, L, rs, fs, chs, s, o1, o2, o3, o4, c, t, hs, hr, hn, ho, hb):
  +funcs = R.Funcs(extra)
  +bud = I.Cells.bytes(Hp.Cx.fi(x), Nat.add(R.Unpack.cost(t), List.length(&2, U32, L)))
  up.tot_call(funcs, in_func, Mc.FN.unpack_pair(), [Mc.M.g(s)], [o1, o2, o3, o4], True{}, st, bud,
    1n, 7n, up.body(), up.ret(), [0, 0, 0, 0], [c],
    u => up.Qb(x, st, sv, L, rs, fs, chs, t, u),
    st2 => &L2:List<&2, U32> -> {up.Post(x, st, sv, L, L2, rs, fs, chs, o1, o2, o3, o4, t, st2) == True{} : Bool},
    up.fn_get(extra), up.many_cons(in_func, Mc.M.g(s), [], st, c, [], hr, {==}), {==},
    up.all_in4(o1, o2, o3, o4, Lg.St.nregs(st), up.o_lt(o1, o2, o3, o4, Lg.St.nregs(st), ho)),
    up.body_ok(funcs, x, st, sv, L, rs, fs, chs, c, t, hs, hn, hb),
    st2 => q => up.ret_ok(x, st, sv, L, rs, fs, chs, o1, o2, o3, o4, t, ho, st2, q))
