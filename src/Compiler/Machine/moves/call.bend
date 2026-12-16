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
import ../logic/impl.bend as LgP
import ../header/impl.bend as HsP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../heap/view.bend as HpV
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

# TEMP_STUBS_START
def Hp.h.set(x, st, L, rs, fs, chs, r, v, h, hr): ?TODO
def Hp.h.live(x, st, L, rs, fs, chs, h): ?TODO
def Hp.h.rts_swap(x, st, L, pre, a, b, rs, fs, chs, h): ?TODO
def Hp.h.chs_swap(x, st, L, rs, fs, pre, a, b, chs, h): ?TODO
def I.img.frame(x, m, m2, h, a): ?TODO
def I.img.store(x, m, o, k, v, n): ?TODO
def I.img.put(x, m, o, v, n): ?TODO
def I.img.table(x, m, t, h, ht): ?TODO
def I.img.ref(x, m, k, h): ?TODO
def R.alloc.spec(x, st, L, r, hs, hr): ?TODO
def R.alloc.regs(st, r, q, hr): ?TODO
def R.alloc.cell(x, st, L, r, hs, hr): ?TODO
def R.make.spec(x, st, L, r, h, a, b, c, hv, av, bv, cv, hs, hr, he): ?TODO
def R.make.regs(st, r, v, q, hr): ?TODO
def R.release.spec(st, r, c, hr, hc): ?TODO
def R.inc.spec(x, st, L, rs, fs, chs, r, c, d, t, hs, hr, hn, hb): ?TODO
def R.dec.spec(x, st, L, rs, fs, chs, r, c, d, t, hs, hr, hw): ?TODO
def R.push.spec(x, st, L, rs, fs, chs, fr, h, a, b, ca, cb, hs, he): ?TODO
def R.pop.spec(x, st, L, rs, fr, fs, chs, hs): ?TODO
def R.one.spec(x, st, L, rs, fs, chs, r, c, t, hs, hr, hw): ?TODO
def R.release_arg.spec(x, st, L, rs, fs, chs, a, c, ag, as, hs, hr, hw): ?TODO
def R.release_all.spec(x, st, L, rs, fs, chs, l, c, as, hs, hr, hw): ?TODO
def R.copy.spec(x, st, L, rs, fs, chs, wt, c, t, ce, es, hs, hc, he, hb): ?TODO
def R.walk.spec(x, st, L, rs, fs, chs, tc, tt, ca, xs, hs, hw, hb): ?TODO
def R.h.node(x, st, L, rs, fs, chs, r, v, ps, t, hs, hr, hn, hc): ?TODO
def R.h.arg(x, st, L, rs, fs, chs, r, ag, c, ln, as, hs, hr, hn): ?TODO
def Me.live.le(x, st, s, iv): ?TODO
# TEMP_STUBS_END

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

def cl.disj_u32_nil_r(xs: List<&2, U32>) -> {cl.disj_u32(xs, []) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      cl.disj_u32_nil_r(rest)

def cl.disj_u32_cons_r(+xs: List<&2, U32>, +y: U32, +ys: List<&2, U32>,
  +hny: {K.Mem(xs, y) == False{} : Bool}, +hd: {cl.disj_u32(xs, ys) == True{} : Bool}) ->
  {cl.disj_u32(xs, Con{y, ys}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hxy = cl.or_fl(U32.is_eq(x, y), K.Mem(rest, y), hny)
      +hry = cl.or_fr(U32.is_eq(x, y), K.Mem(rest, y), hny)
      +hyx = Equal.trans(Bool, U32.is_eq(y, x), U32.is_eq(x, y), False{}, cl.u32_eq_sym(y, x), hxy)
      +hmx = K.bool.not_t(K.Mem(ys, x), K.bool.and_l(Bool.not(K.Mem(ys, x)), cl.disj_u32(rest, ys), hd))
      +hdr = K.bool.and_r(Bool.not(K.Mem(ys, x)), cl.disj_u32(rest, ys), hd)
      K.bool.and_i(Bool.not(Bool.or(U32.is_eq(y, x), K.Mem(ys, x))), cl.disj_u32(rest, Con{y, ys}),
        K.bool.not_f(Bool.or(U32.is_eq(y, x), K.Mem(ys, x)), K.bool.or_f(U32.is_eq(y, x), K.Mem(ys, x), hyx, hmx)),
        cl.disj_u32_cons_r(rest, y, ys, hry, hdr))

def cl.disj_u32_tail_r(+xs: List<&2, U32>, +y: U32, +ys: List<&2, U32>,
  +hd: {cl.disj_u32(xs, Con{y, ys}) == True{} : Bool}) ->
  {cl.disj_u32(xs, ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hmx = K.bool.not_t(Bool.or(U32.is_eq(y, x), K.Mem(ys, x)),
        K.bool.and_l(Bool.not(Bool.or(U32.is_eq(y, x), K.Mem(ys, x))), cl.disj_u32(rest, Con{y, ys}), hd))
      +hdr = K.bool.and_r(Bool.not(Bool.or(U32.is_eq(y, x), K.Mem(ys, x))), cl.disj_u32(rest, Con{y, ys}), hd)
      K.bool.and_i(Bool.not(K.Mem(ys, x)), cl.disj_u32(rest, ys),
        K.bool.not_f(K.Mem(ys, x), cl.or_fr(U32.is_eq(y, x), K.Mem(ys, x), hmx)),
        cl.disj_u32_tail_r(rest, y, ys, hdr))

def cl.disj_u32_remove_l(+xs: List<&2, U32>, +c: U32, +ys: List<&2, U32>,
  +hd: {cl.disj_u32(xs, ys) == True{} : Bool}) ->
  {cl.disj_u32(cl.remove(xs, c), ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hx = K.bool.and_l(Bool.not(K.Mem(ys, x)), cl.disj_u32(rest, ys), hd)
      +hdr = K.bool.and_r(Bool.not(K.Mem(ys, x)), cl.disj_u32(rest, ys), hd)
      K.bool.case(U32.is_eq(x, c), {cl.disj_u32(Bool.pick(List<&2, U32>, U32.is_eq(x, c), rest, Con{x, cl.remove(rest, c)}), ys) == True{} : Bool},
        +he =>
          %Equal.sym(Bool, U32.is_eq(x, c), True{}, he) : {cl.disj_u32(Bool.pick(List<&2, U32>, _, rest, Con{x, cl.remove(rest, c)}), ys) == True{} : Bool}
          hdr,
        +hf =>
          %Equal.sym(Bool, U32.is_eq(x, c), False{}, hf) : {cl.disj_u32(Bool.pick(List<&2, U32>, _, rest, Con{x, cl.remove(rest, c)}), ys) == True{} : Bool}
          K.bool.and_i(Bool.not(K.Mem(ys, x)), cl.disj_u32(cl.remove(rest, c), ys), hx, cl.disj_u32_remove_l(rest, c, ys, hdr)))

def cl.disj_u32_of_nodup_app(+xs: List<&2, U32>, +ys: List<&2, U32>,
  +hnd: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}) ->
  {cl.disj_u32(xs, ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +hm = K.bool.not_t(K.Mem(List.append(&2, U32, rest, ys), x),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), hnd))
      +hr = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), hnd)
      +hmy = cl.or_fr(K.Mem(rest, x), K.Mem(ys, x),
        Equal.trans(Bool, Bool.or(K.Mem(rest, x), K.Mem(ys, x)), K.Mem(List.append(&2, U32, rest, ys), x), False{},
          Equal.sym(Bool, K.Mem(List.append(&2, U32, rest, ys), x), Bool.or(K.Mem(rest, x), K.Mem(ys, x)), cl.mem_app(rest, ys, x)), hm))
      K.bool.and_i(Bool.not(K.Mem(ys, x)), cl.disj_u32(rest, ys),
        K.bool.not_f(K.Mem(ys, x), hmy),
        cl.disj_u32_of_nodup_app(rest, ys, hr))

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
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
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

def cl.and7_i(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool,
  +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}, +hc: {c == True{} : Bool}, +hd: {d == True{} : Bool},
  +he: {e == True{} : Bool}, +hf: {f == True{} : Bool}, +hg: {g == True{} : Bool}) ->
  {a && b && c && d && e && f && g == True{} : Bool}:
  +h2 = K.bool.and_i(a, b, ha, hb)
  +h3 = K.bool.and_i(a && b, c, h2, hc)
  +h4 = K.bool.and_i(a && b && c, d, h3, hd)
  +h5 = K.bool.and_i(a && b && c && d, e, h4, he)
  +h6 = K.bool.and_i(a && b && c && d && e, f, h5, hf)
  K.bool.and_i(a && b && c && d && e && f, g, h6, hg)

def cl.and7_e(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool, +f: Bool, +g: Bool,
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

def cl.same_refl(+st: Cr.Cir.State, +ws: List<&2, Nat>) -> {R.Same(st, st, ws) == True{} : Bool}:
  cl.and7_i(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st), ws, 0n), U32.is_eq(Lg.St.limit(st), Lg.St.limit(st)),
    Sd.Name.is_eq(Lg.St.input(st), Lg.St.input(st)), U32.is_eq(Lg.St.first(st), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(st), Lg.St.image(st)), U32.is_eq(Lg.St.outn(st), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st), Lg.St.out(st)),
    cl.regs_kept_refl(Lg.St.regs(st), ws, 0n), cl.u32_eq_refl(Lg.St.limit(st)), cl.name_eq_refl(Lg.St.input(st)),
    cl.u32_eq_refl(Lg.St.first(st)), cl.u32_eq_refl(Lg.St.image(st)), cl.u32_eq_refl(Lg.St.outn(st)),
    cl.name_eq_refl(Lg.St.out(st)))

def cl.same_trans(+st1: Cr.Cir.State, +st2: Cr.Cir.State, +st3: Cr.Cir.State, +ws: List<&2, Nat>,
  +h12: {R.Same(st1, st2, ws) == True{} : Bool},
  +h23: {R.Same(st2, st3, ws) == True{} : Bool}) -> {R.Same(st1, st3, ws) == True{} : Bool}:
  cl.and7_e(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st2), ws, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st1)),
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st1)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st1)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st1)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st1)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st1)), h12, {R.Same(st1, st3, ws) == True{} : Bool},
    +rk12 => +hlm12 => +hin12 => +hfi12 => +him12 => +hon12 => +ho12 =>
      cl.and7_e(Lg.Regs.kept(Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n), U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st2)),
        Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st2)), U32.is_eq(Lg.St.first(st3), Lg.St.first(st2)),
        U32.is_eq(Lg.St.image(st3), Lg.St.image(st2)), U32.is_eq(Lg.St.outn(st3), Lg.St.outn(st2)),
        Sd.Name.is_eq(Lg.St.out(st3), Lg.St.out(st2)), h23, {R.Same(st1, st3, ws) == True{} : Bool},
        +rk23 => +hlm23 => +hin23 => +hfi23 => +him23 => +hon23 => +ho23 =>
          +hlm = Equal.trans(U32, Lg.St.limit(st3), Lg.St.limit(st2), Lg.St.limit(st1), cl.u32_eq_ok(Lg.St.limit(st3), Lg.St.limit(st2), hlm23), cl.u32_eq_ok(Lg.St.limit(st2), Lg.St.limit(st1), hlm12))
          +hin = Equal.trans(List<&2, Word(8n)>, Lg.St.input(st3), Lg.St.input(st2), Lg.St.input(st1), cl.name_eq_ok(Lg.St.input(st3), Lg.St.input(st2), hin23), cl.name_eq_ok(Lg.St.input(st2), Lg.St.input(st1), hin12))
          +hfi = Equal.trans(U32, Lg.St.first(st3), Lg.St.first(st2), Lg.St.first(st1), cl.u32_eq_ok(Lg.St.first(st3), Lg.St.first(st2), hfi23), cl.u32_eq_ok(Lg.St.first(st2), Lg.St.first(st1), hfi12))
          +him = Equal.trans(U32, Lg.St.image(st3), Lg.St.image(st2), Lg.St.image(st1), cl.u32_eq_ok(Lg.St.image(st3), Lg.St.image(st2), him23), cl.u32_eq_ok(Lg.St.image(st2), Lg.St.image(st1), him12))
          +hon = Equal.trans(U32, Lg.St.outn(st3), Lg.St.outn(st2), Lg.St.outn(st1), cl.u32_eq_ok(Lg.St.outn(st3), Lg.St.outn(st2), hon23), cl.u32_eq_ok(Lg.St.outn(st2), Lg.St.outn(st1), hon12))
          +ho = Equal.trans(List<&2, Word(8n)>, Lg.St.out(st3), Lg.St.out(st2), Lg.St.out(st1), cl.name_eq_ok(Lg.St.out(st3), Lg.St.out(st2), ho23), cl.name_eq_ok(Lg.St.out(st2), Lg.St.out(st1), ho12))
          cl.and7_i(Lg.Regs.kept(Lg.St.regs(st1), Lg.St.regs(st3), ws, 0n), U32.is_eq(Lg.St.limit(st3), Lg.St.limit(st1)),
            Sd.Name.is_eq(Lg.St.input(st3), Lg.St.input(st1)), U32.is_eq(Lg.St.first(st3), Lg.St.first(st1)),
            U32.is_eq(Lg.St.image(st3), Lg.St.image(st1)), U32.is_eq(Lg.St.outn(st3), Lg.St.outn(st1)),
            Sd.Name.is_eq(Lg.St.out(st3), Lg.St.out(st1)),
            cl.regs_kept_trans(Lg.St.regs(st1), Lg.St.regs(st2), Lg.St.regs(st3), ws, 0n, rk12, rk23),
            (%hlm : {U32.is_eq(Lg.St.limit(st3), _) == True{} : Bool}; cl.u32_eq_refl(Lg.St.limit(st3))),
            (%hin : {Sd.Name.is_eq(Lg.St.input(st3), _) == True{} : Bool}; cl.name_eq_refl(Lg.St.input(st3))),
            (%hfi : {U32.is_eq(Lg.St.first(st3), _) == True{} : Bool}; cl.u32_eq_refl(Lg.St.first(st3))),
            (%him : {U32.is_eq(Lg.St.image(st3), _) == True{} : Bool}; cl.u32_eq_refl(Lg.St.image(st3))),
            (%hon : {U32.is_eq(Lg.St.outn(st3), _) == True{} : Bool}; cl.u32_eq_refl(Lg.St.outn(st3))),
            (%ho : {Sd.Name.is_eq(Lg.St.out(st3), _) == True{} : Bool}; cl.name_eq_refl(Lg.St.out(st3))))))

def cl.same_set(+st: Cr.Cir.State, +r: Nat, +v: U32, +ws: List<&2, Nat>, +hw: {K.Has(ws, r) == True{} : Bool}) ->
  {R.Same(st, Lg.St.set(st, r, v), ws) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      cl.and7_i(Lg.Regs.kept(regs, List.set(&2, U32, regs, r, v), ws, 0n), U32.is_eq(limit, limit),
        Sd.Name.is_eq(input, input), U32.is_eq(first, first), U32.is_eq(image, image), U32.is_eq(outn, outn),
        Sd.Name.is_eq(out, out),
        cl.regs_kept_set(regs, r, v, ws, 0n, hw), cl.u32_eq_refl(limit), cl.name_eq_refl(input),
        cl.u32_eq_refl(first), cl.u32_eq_refl(image), cl.u32_eq_refl(outn), cl.name_eq_refl(out))

def cl.same_store(+st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32, +ws: List<&2, Nat>) ->
  {R.Same(st, Lg.St.store(st, k, c, v), ws) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      cl.and7_i(Lg.Regs.kept(regs, regs, ws, 0n), U32.is_eq(limit, limit),
        Sd.Name.is_eq(input, input), U32.is_eq(first, first), U32.is_eq(image, image), U32.is_eq(outn, outn),
        Sd.Name.is_eq(out, out),
        cl.regs_kept_refl(regs, ws, 0n), cl.u32_eq_refl(limit), cl.name_eq_refl(input),
        cl.u32_eq_refl(first), cl.u32_eq_refl(image), cl.u32_eq_refl(outn), cl.name_eq_refl(out))

def cl.same_put(+st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell, +ws: List<&2, Nat>) ->
  {R.Same(st, R.Alloc.put(st, c, v), ws) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      cl.and7_i(Lg.Regs.kept(regs, regs, ws, 0n), U32.is_eq(limit, limit),
        Sd.Name.is_eq(input, input), U32.is_eq(first, first), U32.is_eq(image, image), U32.is_eq(outn, outn),
        Sd.Name.is_eq(out, out),
        cl.regs_kept_refl(regs, ws, 0n), cl.u32_eq_refl(limit), cl.name_eq_refl(input),
        cl.u32_eq_refl(first), cl.u32_eq_refl(image), cl.u32_eq_refl(outn), cl.name_eq_refl(out))

def cl.same_alloc_raw(+st: Cr.Cir.State, +r: Nat, +p: U32, +ws: List<&2, Nat>, +hr: {K.Has(ws, r) == True{} : Bool}) ->
  {R.Same(st, Lg.St.alloc(st, r, p), ws) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      cl.and7_i(Lg.Regs.kept(regs, List.set(&2, U32, regs, r, next), ws, 0n), U32.is_eq(limit, limit),
        Sd.Name.is_eq(input, input), U32.is_eq(first, first), U32.is_eq(image, image), U32.is_eq(outn, outn),
        Sd.Name.is_eq(out, out),
        cl.regs_kept_set(regs, r, next, ws, 0n, hr), cl.u32_eq_refl(limit), cl.name_eq_refl(input),
        cl.u32_eq_refl(first), cl.u32_eq_refl(image), cl.u32_eq_refl(outn), cl.name_eq_refl(out))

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

def cl.stat_go_set_nonstat(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +o: U32, +v: Cr.Cir.Cell,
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
  cl.and7_e(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
    Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}),
    Hp.V.q.ok(Hp.Qn(m, c), t), Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t),
    Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), hc, {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
    +h1 => +_ => +_ => +_ => +_ => +_ => +_ => K.bool.not_t(Hp.Fl(m, c, Mc.F.build()), h1))

def cl.chk_st_ok(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Hp.V.st.ok(m, c) == True{} : Bool}:
  cl.and7_e(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
    Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}),
    Hp.V.q.ok(Hp.Qn(m, c), t), Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t),
    Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), hc, {Hp.V.st.ok(m, c) == True{} : Bool},
    +_ => +_ => +_ => +_ => +_ => +_ => +h7 => h7)

def cl.vmask_of_not_build(+m: Cr.Cir.Cells, +c: U32, +hb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}) ->
  {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}:
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 57344), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}
  {==}

def cl.vapp_mem.go(z: Bool, +b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +q: U32,
  +ez: {U32.is_zero(b) == z : Bool},
  +h: {K.Mem(Bool.pick(List<&2, U32>, z, rest, List.append(&2, U32, xs, rest)), q) == True{} : Bool}, -G: Type,
  fx: @+hz: {U32.is_zero(b) == False{} : Bool} -> @+hm: {K.Mem(xs, q) == True{} : Bool} -> G,
  fr: @+hm: {K.Mem(rest, q) == True{} : Bool} -> G) -> G:
  match z:
    case True{}:
      fr(h)
    case False{}:
      +h2 = Equal.trans(Bool, Bool.or(K.Mem(xs, q), K.Mem(rest, q)), K.Mem(List.append(&2, U32, xs, rest), q), True{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, xs, rest), q), Bool.or(K.Mem(xs, q), K.Mem(rest, q)), cl.mem_app(xs, rest, q)), h)
      cl.or_elim(K.Mem(xs, q), K.Mem(rest, q), G, h2, +hx => fx(ez, hx), fr)

def cl.vapp_mem(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +q: U32,
  +h: {K.Mem(Hp.V.app(b, xs, rest), q) == True{} : Bool}, -G: Type,
  fx: @+hz: {U32.is_zero(b) == False{} : Bool} -> @+hm: {K.Mem(xs, q) == True{} : Bool} -> G,
  fr: @+hm: {K.Mem(rest, q) == True{} : Bool} -> G) -> G:
  cl.vapp_mem.go(U32.is_zero(b), b, xs, rest, q, {==}, h, G, fx, fr)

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
              %Equal.sym(List<&2, U32>, Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), ec) :
                {Hp.V.app(U32.and(tmk, 2), _, r4_a) == Hp.V.app(U32.and(tmk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_b) : List<&2, U32>}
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
              %Equal.sym(List<&2, U32>, Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), ec) :
                {Hp.V.app(U32.and(tmk, 1), _, r3_a) == Hp.V.app(U32.and(tmk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_b) : List<&2, U32>}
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
      %hz : {Hp.Agree(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), m, m2) == True{} : Bool}
      h,
    +hnz =>
      +h1 = {(%hnz :
        {Hp.Agree(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), m, m2) == True{} : Bool}; h) :
        {Hp.Agree(List.append(&2, U32, xs, rest), m, m2) == True{} : Bool}}
      cl.agree_app_r(xs, rest, m, m2, h1))

def cl.agree_vapp_l(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hz: {U32.is_zero(b) == False{} : Bool}, +h: {Hp.Agree(Hp.V.app(b, xs, rest), m, m2) == True{} : Bool}) ->
  {Hp.Agree(xs, m, m2) == True{} : Bool}:
  +h1 = {(%hz :
    {Hp.Agree(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), m, m2) == True{} : Bool}; h) :
    {Hp.Agree(List.append(&2, U32, xs, rest), m, m2) == True{} : Bool}}
  cl.agree_app_l(xs, rest, m, m2, h1)

def cl.vsame_f0(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m, c) : U32}:
  +p3 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) && U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h)
  +p2 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), p3)
  cl.u32_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), p2))

def cl.vsame_f2(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m, c) : U32}:
  +p3 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) && U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h)
  +p2 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), p3)
  cl.u32_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), p2))

def cl.vsame_f3(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m, c) : U32}:
  +p3 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) && U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h)
  cl.u32_eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), p3))

def cl.vsame_f4(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.Fd(4n, m2, c) == Hp.Fd(4n, m, c) : U32}:
  cl.u32_eq_ok(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) && U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), h))

def cl.vsame_mask(+m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m, m2, c) == True{} : Bool}) ->
  {Hp.V.mask(m2, c) == Hp.V.mask(m, c) : U32}:
  +ef0 = cl.vsame_f0(m, m2, c, h)
  %Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0) : {Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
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
          %Equal.sym(List<&2, U32>, Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), e3) :
            {Hp.V.app(U32.and(mk, 2), _, a4) == Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), b4) : List<&2, U32>}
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
          %Equal.sym(List<&2, U32>, Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), e2) :
            {Hp.V.app(U32.and(mk, 1), _, a3) == Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), b3) : List<&2, U32>}
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), z), a3, b3, ec3))
      %Equal.sym(U32, Hp.V.mask(m2, c), mk, emk) : {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, c)),
        Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)),
          Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} ==
        Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), b3)} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), ef2) : {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, _),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} ==
        Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), b3)} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), ef3) : {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, _),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} ==
        Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), b3)} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), ef4) : {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)),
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
      +hall = K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m, c), m), Bool.or(Bool.not(U32.is_zero(Hp.Tg(m, c))), Bool.not(U32.is_zero(Hp.Fv(m, c)))),
        {(%hst :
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
def cl.vopt_mem_elim.go(z: Bool, +b: U32, +v: U32, +rest: List<&2, U32>, +p: U32,
  +ez: {U32.is_zero(b) == z : Bool},
  +hm: {K.Mem(Bool.pick(List<&2, U32>, z, rest, Con{v, rest}), p) == True{} : Bool}, -G: Type,
  fv: @+hz: {U32.is_zero(b) == False{} : Bool} -> @+he: {v == p : U32} -> G,
  fr: @+hr: {K.Mem(rest, p) == True{} : Bool} -> G) -> G:
  match z:
    case True{}:
      fr(hm)
    case False{}:
      cl.or_elim(U32.is_eq(v, p), K.Mem(rest, p), G, hm, +he => fv(ez, cl.u32_eq_ok(v, p, he)), fr)

def cl.vopt_mem_elim(+b: U32, +v: U32, +rest: List<&2, U32>, +p: U32,
  +hm: {K.Mem(Hp.V.opt(b, v, rest), p) == True{} : Bool}, -G: Type,
  fv: @+hz: {U32.is_zero(b) == False{} : Bool} -> @+he: {v == p : U32} -> G,
  fr: @+hr: {K.Mem(rest, p) == True{} : Bool} -> G) -> G:
  cl.vopt_mem_elim.go(U32.is_zero(b), b, v, rest, p, {==}, hm, G, fv, fr)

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

def cl.free_list_set(+n: Nat, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, +f: U32, +F: List<&2, U32>,
  +hf: {Hp.Free.list(n, m, f) == Some{F} : Maybe<&2, List<&2, U32>>},
  +hnm: {K.Mem(F, o) == False{} : Bool}) ->
  {Hp.Free.list(n, Cr.Cir.Cells.set(m, o, v), f) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      +m2 = Cr.Cir.Cells.set(m, o, v)
      K.bool.case(U32.is_zero(f), {Hp.Free.list(0n, m2, f) == Some{F} : Maybe<&2, List<&2, U32>>},
        +hz =>
          +e0 = {(%hz : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) : {Some{[]} == Some{F} : Maybe<&2, List<&2, U32>>}}
          %Equal.sym(Bool, U32.is_zero(f), True{}, hz) : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}
          e0,
        +hnz =>
          +e0 = {(%hnz : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) : {None{} == Some{F} : Maybe<&2, List<&2, U32>>}}
          cl.none_ne_some(List<&2, U32>, {Hp.Free.list(0n, m2, f) == Some{F} : Maybe<&2, List<&2, U32>>}, F, e0))
    case 1n+k:
      +m2 = Cr.Cir.Cells.set(m, o, v)
      K.bool.case(U32.is_zero(f), {Hp.Free.list(1n+k, m2, f) == Some{F} : Maybe<&2, List<&2, U32>>},
        +hz =>
          +e0 = {(%hz :
            {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
            {Some{[]} == Some{F} : Maybe<&2, List<&2, U32>>}}
          %Equal.sym(Bool, U32.is_zero(f), True{}, hz) :
            {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m2, f), Mc.K.free()), f, Hp.Free.list(k, m2, Hp.Fd(1n, m2, f))) == Some{F} : Maybe<&2, List<&2, U32>>}
          e0,
        +hnz =>
          +hf1 = {(%hnz :
            {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
            {Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))) == Some{F} : Maybe<&2, List<&2, U32>>}}
          K.bool.case(U32.is_eq(Hp.Tg(m, f), Mc.K.free()), {Hp.Free.list(1n+k, m2, f) == Some{F} : Maybe<&2, List<&2, U32>>},
            +htg =>
              +hf2 = {(%htg :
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
                  %Equal.sym(U32, Hp.Fd(1n, m2, f), Hp.Fd(1n, m, f), ef1) : {Hp.V.cons(f, Hp.Free.list(k, m2, _)) == Some{F} : Maybe<&2, List<&2, U32>>}
                  %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(k, m2, Hp.Fd(1n, m, f)), Some{F1}, erec) :
                    {Hp.V.cons(f, _) == Some{F} : Maybe<&2, List<&2, U32>>}
                  Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, Con{f, F1}, F, eF)),
            +hftg =>
              +hf2 = {(%hftg :
                {Hp.V.free.step(False{}, _, f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf1) :
                {None{} == Some{F} : Maybe<&2, List<&2, U32>>}}
              cl.none_ne_some(List<&2, U32>, {Hp.Free.list(1n+k, m2, f) == Some{F} : Maybe<&2, List<&2, U32>>}, F, hf2)))

# =============================================================================
# Section 4: Common Combinators, H/Fix Extractors, and Mv.call.frames
# =============================================================================

# State duplication, existential elimination, and Tot sequencing
# --------------------------------------------------------------

def cl.dup_st(st: Cr.Cir.State, -G: Cr.Cir.State -> Type, fn: @+s: Cr.Cir.State -> G(s)) -> G(st):
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      fn({Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State})

def cl.ex_elim(-A: Data, -P: A -> Type, -G: Type, p: &a:A -> P(a), fn: @+a: A -> P(a) -> G) -> G:
  match p:
    case Tuple{+a, b}:
      fn(a, b)

def cl.pair_elim(-A: Type, -B: Type, -G: Type, p: A & B, fn: A -> B -> G) -> G:
  match p:
    case Tuple{a, b}:
      fn(a, b)

def cl.tot_bind_dup(+a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b1: Nat, +b: Nat,
  -P: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hb: {Nat.is_le(b1, b) == True{} : Bool},
  ta: Lg.Tot(a, st, b1, P, Lg.No),
  tc: @+x: Cr.Cir.State -> P(x) -> Lg.Tot(c, x, b, Q, H)) -> Lg.Tot(Cr.Cir.Stmt.seq{a, c}, st, b, Q, H):
  cl.tot_bind_no(a, c, st, b1, b, P, Q, H, hb, ta,
    x => px => cl.dup_st(x, s => P(s) -> Lg.Tot(c, s, b, Q, H), +s => ps => tc(s, ps), px))

def cl.tot_seq_set(+r: Nat, +e: Cr.Cir.Expr, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>}, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  tc: Lg.Tot(c, Lg.St.set(st, r, v), b, Q, H)) -> Lg.Tot(Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{r, e}, c}, st, b, Q, H):
  Lg.tot.seq(Cr.Cir.Stmt.set{r, e}, c, st, b, Q, H,
    cl.tot_set(r, e, st, b, x => Lg.Tot(c, x, b, Q, H), H, v, he, hr, tc))

def cl.tot_seq_store(+k: Nat, +ce: Cr.Cir.Expr, +ve: Cr.Cir.Expr, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +i: U32, +v: U32, +hc: {Cr.Cir.eval(ce, st) == Some{i} : Maybe<&2, U32>}, +hv: {Cr.Cir.eval(ve, st) == Some{v} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool},
  tc: Lg.Tot(c, Lg.St.store(st, k, i, v), b, Q, H)) -> Lg.Tot(Cr.Cir.Stmt.seq{Cr.Cir.Stmt.store{k, ce, ve}, c}, st, b, Q, H):
  Lg.tot.seq(Cr.Cir.Stmt.store{k, ce, ve}, c, st, b, Q, H,
    cl.tot_store(k, ce, ve, st, b, x => Lg.Tot(c, x, b, Q, H), H, i, v, hc, hv, hi, tc))

def cl.tot_seq_nop(+a: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ta: Lg.Tot(a, st, b, Q, H)) -> Lg.Tot(Cr.Cir.Stmt.seq{a, Cr.Cir.Stmt.nop{}}, st, b, Q, H):
  Lg.tot.seq(a, Cr.Cir.Stmt.nop{}, st, b, Q, H,
    Lg.tot.wk(a, st, b, b, Q, x => Lg.Tot(Cr.Cir.Stmt.nop{}, x, b, Q, H), H, H, cl.le_refl(b),
      x => qx => cl.dup_st(x, s => Q(s) -> Lg.Tot(Cr.Cir.Stmt.nop{}, s, b, Q, H),
        +s => qs => cl.tot_nop(s, b, Q, H, qs), qx),
      k => x => hx => hx, ta))

def cl.tot_wk_no(+s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b1: Nat, +b: Nat,
  -P: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hb: {Nat.is_le(b1, b) == True{} : Bool},
  ts: Lg.Tot(s, st, b1, P, Lg.No),
  hq: @+x: Cr.Cir.State -> P(x) -> Q(x)) -> Lg.Tot(s, st, b, Q, H):
  Lg.tot.wk(s, st, b1, b, P, Q, Lg.No, H, hb,
    x => px => cl.dup_st(x, s0 => P(s0) -> Q(s0), +s0 => ps0 => hq(s0, ps0), px),
    k => x => e => Empty.absurd(H(k, x), e), ts)

# State accessors & U32 helpers
# -----------------------------

def cl.reg_val(+st: Cr.Cir.State, +r: Nat, +v: U32, +h: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {Lg.St.reg(st, r) == v : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(st, r), Some{v}, h)

def cl.reg_of_mb(+st: Cr.Cir.State, +r: Nat, +v: U32, +h: {I.Mb.is(Lg.Reg(st, r), v) == True{} : Bool}) ->
  {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}:
  cl.mb_eq(Lg.Reg(st, r), v, h)

def cl.st_first_set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.first(Lg.St.set(st, r, v)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def cl.st_image_set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.image(Lg.St.set(st, r, v)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def cl.st_is_cell_set(st: Cr.Cir.State, +r: Nat, +v: U32, +c: U32) ->
  {Lg.St.is_cell(Lg.St.set(st, r, v), c) == Lg.St.is_cell(st, c) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def cl.st_stat_set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {R.Stat(Lg.St.set(st, r, v)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def cl.st_is_cell_store(st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32, +c: U32) ->
  {Lg.St.is_cell(Lg.St.store(st, k, o, v), c) == Lg.St.is_cell(st, c) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def cl.st_nregs_store(st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32) ->
  {Lg.St.nregs(Lg.St.store(st, k, o, v)) == Lg.St.nregs(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def cl.st_first_store(st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32) ->
  {Lg.St.first(Lg.St.store(st, k, o, v)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def cl.st_image_store(st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32) ->
  {Lg.St.image(Lg.St.store(st, k, o, v)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def cl.st_outn_store(st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32) ->
  {Lg.St.outn(Lg.St.store(st, k, o, v)) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def cl.st_out_store(st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32) ->
  {Lg.St.out(Lg.St.store(st, k, o, v)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def cl.reg_set_eq(+st: Cr.Cir.State, +r: Nat, +v: U32, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), r) == Some{v} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, v), r),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, r), Some{v}, Lg.Reg(st, r)), Some{v},
    Lg.reg.set(st, r, v, r, hr),
    Equal.cong(Bool, Maybe<&2, U32>, b => Bool.pick(Maybe<&2, U32>, b, Some{v}, Lg.Reg(st, r)),
      Nat.is_eq(r, r), True{}, K.nat.is_eq_refl(r)))

def cl.reg_set_ne(+st: Cr.Cir.State, +r: Nat, +v: U32, +q: Nat,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}, +hne: {Nat.is_eq(r, q) == False{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), q) == Lg.Reg(st, q) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, v), q),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{v}, Lg.Reg(st, q)), Lg.Reg(st, q),
    Lg.reg.set(st, r, v, q, hr),
    Equal.cong(Bool, Maybe<&2, U32>, b => Bool.pick(Maybe<&2, U32>, b, Some{v}, Lg.Reg(st, q)),
      Nat.is_eq(r, q), False{}, hne))

def cl.regs_kept_get(rs: List<&2, U32>, rs2: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat, r: Nat,
  +hk: {Lg.Regs.kept(rs, rs2, ws, i) == True{} : Bool},
  +hw: {K.Has(ws, Nat.add(i, r)) == False{} : Bool}) ->
  {List.get(&2, U32, rs2, r) == List.get(&2, U32, rs, r) : Maybe<&2, U32>}:
  match rs rs2 r:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{_, _} _:
      K.bool.ff({List.get(&2, U32, rs2, r) == List.get(&2, U32, Nil{}, r) : Maybe<&2, U32>}, hk)
    case Con{_, _} Nil{} _:
      K.bool.ff({List.get(&2, U32, Nil{}, r) == List.get(&2, U32, rs, r) : Maybe<&2, U32>}, hk)
    case Con{+x, +xr} Con{+y, +yr} 0n:
      +hxy = K.bool.and_l(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), hk)
      +hwi = Equal.trans(Bool, K.Has(ws, i), K.Has(ws, Nat.add(i, 0n)), False{},
        Equal.cong(Nat, Bool, z => K.Has(ws, z), i, Nat.add(i, 0n), Equal.sym(Nat, Nat.add(i, 0n), i, N.add_zero(i))), hw)
      +eqxy = cl.or_elim_f(K.Has(ws, i), U32.is_eq(x, y), hwi, hxy)
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, y, x, Equal.sym(U32, x, y, cl.u32_eq_ok(x, y, eqxy)))
    case Con{+x, +xr} Con{+y, +yr} 1n++p:
      +hrst = K.bool.and_r(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), hk)
      +hw2 = Equal.trans(Bool, K.Has(ws, 1n+Nat.add(i, p)), K.Has(ws, Nat.add(i, 1n+p)), False{},
        Equal.cong(Nat, Bool, z => K.Has(ws, z), 1n+Nat.add(i, p), Nat.add(i, 1n+p),
          Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), N.add_succ_r(i, p))), hw)
      cl.regs_kept_get(xr, yr, ws, 1n+i, p, hrst, hw2)

def cl.reg_eval_get(st: Cr.Cir.State, +r: Nat) -> {Lg.Reg(st, r) == List.get(&2, U32, Lg.St.regs(st), r) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def cl.same_reg(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>, +r: Nat,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}, +hw: {K.Has(ws, r) == False{} : Bool}) ->
  {Lg.Reg(st2, r) == Lg.Reg(st, r) : Maybe<&2, U32>}:
  cl.and7_e(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)),
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), hs, {Lg.Reg(st2, r) == Lg.Reg(st, r) : Maybe<&2, U32>},
    +hrk => +_ => +_ => +_ => +_ => +_ => +_ =>
      Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, r), List.get(&2, U32, Lg.St.regs(st2), r), Lg.Reg(st, r),
        cl.reg_eval_get(st2, r),
        Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(st2), r), List.get(&2, U32, Lg.St.regs(st), r), Lg.Reg(st, r),
          cl.regs_kept_get(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n, r, hrk, hw),
          Equal.sym(Maybe<&2, U32>, Lg.Reg(st, r), List.get(&2, U32, Lg.St.regs(st), r), cl.reg_eval_get(st, r)))))

def cl.same_first(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}) -> {Lg.St.first(st2) == Lg.St.first(st) : U32}:
  cl.and7_e(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)),
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), hs, {Lg.St.first(st2) == Lg.St.first(st) : U32},
    +_ => +_ => +_ => +hfi => +_ => +_ => +_ => cl.u32_eq_ok(Lg.St.first(st2), Lg.St.first(st), hfi))

def cl.u32_nz_of_lt(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.is_zero(b) == False{} : Bool}:
  K.bool.case(U32.is_zero(b), {U32.is_zero(b) == False{} : Bool},
    +hz =>
      +eb = K.u32.is_zero_t(b, hz)
      +h0 = Equal.trans(Nat, U32.to_nat(b), 0n, 0n, Equal.cong(U32, Nat, z => U32.to_nat(z), b, 0, eb), {==})
      +hl = cl.le_succ_of_lt(U32.to_nat(a), U32.to_nat(b), cl.u32_lt_nat(a, b, h))
      +hbad = Equal.trans(Bool, Nat.is_le(1n+U32.to_nat(a), 0n), Nat.is_le(1n+U32.to_nat(a), U32.to_nat(b)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(1n+U32.to_nat(a), z), 0n, U32.to_nat(b), Equal.sym(Nat, U32.to_nat(b), 0n, h0)), hl)
      K.bool.ff({U32.is_zero(b) == False{} : Bool}, hbad),
    +hf => hf)

# H and Fix extractors
# --------------------

def cl.h_elim(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}, -G: Type,
  fn: @+hr: {Hp.Room(x, st, L) == True{} : Bool} -> @+hcnt: {Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool} ->
      @+hclo: {Hp.Clo(x, st, L) == True{} : Bool} -> @+hrts: {Hp.Rts(rs, x, st) == True{} : Bool} ->
      @+hfrs: {Hp.Frs(fs, x, st) == True{} : Bool} -> @+hchs: {Hp.Chs(chs, x, st) == True{} : Bool} ->
      @+hcov: {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool} -> G) -> G:
  cl.and7_e(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), Hp.Rts(rs, x, st),
    Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h, G, fn)

def cl.h_intro(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>,
  +hr: {Hp.Room(x, st, L) == True{} : Bool}, +hcnt: {Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool},
  +hclo: {Hp.Clo(x, st, L) == True{} : Bool}, +hrts: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hfrs: {Hp.Frs(fs, x, st) == True{} : Bool}, +hchs: {Hp.Chs(chs, x, st) == True{} : Bool},
  +hcov: {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}:
  cl.and7_i(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), Hp.Rts(rs, x, st),
    Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), hr, hcnt, hclo, hrts, hfrs, hchs, hcov)

def cl.h_room(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Room(x, st, L) == True{} : Bool}:
  cl.h_elim(x, st, L, rs, fs, chs, h, {Hp.Room(x, st, L) == True{} : Bool}, +hr => +_ => +_ => +_ => +_ => +_ => +_ => hr)

def cl.h_fix(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Fix(x, st) == True{} : Bool}:
  K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), cl.h_room(x, st, L, rs, fs, chs, h))

def cl.fix_elim(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}, -G: Type,
  fn: @+himg: {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool} ->
      @+eim: {Hp.Cx.im(x) == Lg.St.image(st) : U32} ->
      @+efi: {Hp.Cx.fi(x) == Lg.St.first(st) : U32} ->
      @+himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool} ->
      @+hfinx: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool} ->
      @+hnxle: {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool} ->
      @+enr: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat} ->
      @+hon: {U32.is_zero(Lg.St.outn(st)) == True{} : Bool} ->
      @+hout: {Hp.V.no_out(Lg.St.out(st)) == True{} : Bool} ->
      @+hfr: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Lg.St.is_cell(st, Lg.St.reg(st, Mc.R.free())) == True{} : Bool} -> G) -> G:
  +p1 = Hp.ImgOK(x, Lg.St.cells(st))
  +p2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +p3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +p4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +p5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +p6 = U32.is_le(Lg.St.next(st), 214748364)
  +p7 = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +p8 = U32.is_zero(Lg.St.outn(st))
  +p9 = Hp.V.no_out(Lg.St.out(st))
  +p10 = U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Lg.St.is_cell(st, Lg.St.reg(st, Mc.R.free()))
  +a9 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8 && p9, p10, hf)
  +h10 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8 && p9, p10, hf)
  +a8 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8, p9, a9)
  +h9 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8, p9, a9)
  +a7 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, a8)
  +h8 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, a8)
  cl.and7_e(p1, p2, p3, p4, p5, p6, p7, a7, G,
    +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 =>
      fn(h1, cl.u32_eq_ok(Hp.Cx.im(x), Lg.St.image(st), h2), cl.u32_eq_ok(Hp.Cx.fi(x), Lg.St.first(st), h3),
        h4, h5, h6, K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(), h7), h8, h9, h10))

def cl.fix_intro(+x: Hp.Cx, +st: Cr.Cir.State,
  +himg: {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool},
  +eim: {Hp.Cx.im(x) == Lg.St.image(st) : U32},
  +efi: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfinx: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +hnxle: {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool},
  +enr: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +hon: {U32.is_zero(Lg.St.outn(st)) == True{} : Bool},
  +hout: {Hp.V.no_out(Lg.St.out(st)) == True{} : Bool},
  +hfr: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Lg.St.is_cell(st, Lg.St.reg(st, Mc.R.free())) == True{} : Bool}) ->
  {Hp.Fix(x, st) == True{} : Bool}:
  +p1 = Hp.ImgOK(x, Lg.St.cells(st))
  +p2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +p3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +p4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +p5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +p6 = U32.is_le(Lg.St.next(st), 214748364)
  +p7 = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +p8 = U32.is_zero(Lg.St.outn(st))
  +p9 = Hp.V.no_out(Lg.St.out(st))
  +p10 = U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Lg.St.is_cell(st, Lg.St.reg(st, Mc.R.free()))
  +h2 = {(%eim : {U32.is_eq(Hp.Cx.im(x), _) == True{} : Bool}; cl.u32_eq_refl(Hp.Cx.im(x))) : {p2 == True{} : Bool}}
  +h3 = {(%efi : {U32.is_eq(Hp.Cx.fi(x), _) == True{} : Bool}; cl.u32_eq_refl(Hp.Cx.fi(x))) : {p3 == True{} : Bool}}
  +h7 = {(%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), enr) : {Nat.is_eq(_, Mc.Mach.regs()) == True{} : Bool}; {==}) : {p7 == True{} : Bool}}
  +a7 = cl.and7_i(p1, p2, p3, p4, p5, p6, p7, himg, h2, h3, himfi, hfinx, hnxle, h7)
  +a8 = K.bool.and_i(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, a7, hon)
  +a9 = K.bool.and_i(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8, p9, a8, hout)
  K.bool.and_i(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8 && p9, p10, a9, hfr)

def cl.fix_nregs(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}:
  cl.fix_elim(x, st, hf, {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}, +_ => +_ => +_ => +_ => +_ => +_ => +enr => +_ => +_ => +_ => enr)

def cl.reg_lt(+x: Hp.Cx, +st: Cr.Cir.State, +r: Nat, +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool}) -> {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}:
  %Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), cl.fix_nregs(x, st, hf)) : {Nat.is_lt(r, _) == True{} : Bool}
  hr

# Drop an empty chain from H (for Call.frames base case)
# ------------------------------------------------------

def cl.h_drop_empty_ch(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +c: U32,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{c, []}, chs}) == True{} : Bool}) ->
  {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}:
  cl.h_elim(x, st, L, rs, fs, Con{Hp.Ch{c, []}, chs}, hs, {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
    +hroom => +hcnt => +hclo => +hrts => +hfrs => +hchs => +hcov =>
      +hall = K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{c, []}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{c, []}, chs}, Lg.St.cells(st))), hchs)
      +hnd = K.bool.and_r(Hp.Chs.all(Con{Hp.Ch{c, []}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{c, []}, chs}, Lg.St.cells(st))), hchs)
      +hall2 = K.bool.and_r(U32.is_zero(c), Hp.Chs.all(chs, x, st), hall)
      cl.h_intro(x, st, L, rs, fs, chs, hroom, hcnt, hclo, hrts, hfrs,
        K.bool.and_i(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st))), hall2, hnd), hcov))

# Extract head argument info from Chs
# -----------------------------------

def cl.chs_head_elim(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +q: Bk.Quan, +k: Bool, +t: Bk.Term,
  +rest: List<&2, A.Ag>, +chs: List<&2, Hp.Ch>,
  +hchs: {Hp.Chs(Con{Hp.Ch{c, Con{A.Ag{q, k, t}, rest}}, chs}, x, st) == True{} : Bool}, -G: Type,
  fn: @+hown: {Hp.V.own(x, st, c) == True{} : Bool} ->
      @+hcell: {Lg.St.is_cell(st, c) == True{} : Bool} ->
      @+hns: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == False{} : Bool} ->
      @+etg: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32} ->
      @+eqn: {Hp.Qn(Lg.St.cells(st), c) == Mc.Img.quan(q) : U32} ->
      @+ekn: {Hp.Fl(Lg.St.cells(st), c, Mc.F.known()) == k : Bool} ->
      @+hheld: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), 0n, t) == True{} : Bool} ->
      @+hrest: {Hp.Chs(Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st), c), rest}, chs}, x, st) == True{} : Bool} ->
      @+hnc: {K.Mem(Hp.Chs.nodes(Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st), c), rest}, chs}, Lg.St.cells(st)), c) == False{} : Bool} -> G) -> G:
  +m = Lg.St.cells(st)
  +ag = {A.Ag{q, k, t} : A.Ag}
  +hall = K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{c, Con{ag, rest}}, chs}, x, st),
    Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{c, Con{ag, rest}}, chs}, m)), hchs)
  +hnd = K.bool.and_r(Hp.Chs.all(Con{Hp.Ch{c, Con{ag, rest}}, chs}, x, st),
    Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{c, Con{ag, rest}}, chs}, m)), hchs)
  +hgo = K.bool.and_l(Hp.Chs.go(Con{ag, rest}, x, st, c), Hp.Chs.all(chs, x, st), hall)
  +htail_all = K.bool.and_r(Hp.Chs.go(Con{ag, rest}, x, st, c), Hp.Chs.all(chs, x, st), hall)
  +p1 = Hp.V.own(x, st, c)
  +p2 = Lg.St.is_cell(st, c)
  +p3 = Bool.not(Hp.Fl(m, c, Mc.F.static()))
  +p4 = U32.is_eq(Hp.Tg(m, c), Mc.K.arg())
  +p5 = U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q))
  +p6 = Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k)
  +p7 = Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, t)
  +p8 = Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c))
  +a7 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, hgo)
  +h8 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, hgo)
  +nodes_tail = Hp.Chs.nodes(Con{Hp.Ch{Hp.Fd(1n, m, c), rest}, chs}, m)
  +hnc = K.bool.not_t(K.Mem(nodes_tail, c), K.bool.and_l(Bool.not(K.Mem(nodes_tail, c)), Hp.V.nodup(nodes_tail), hnd))
  +hnd_tail = K.bool.and_r(Bool.not(K.Mem(nodes_tail, c)), Hp.V.nodup(nodes_tail), hnd)
  +hrest = K.bool.and_i(Hp.Chs.all(Con{Hp.Ch{Hp.Fd(1n, m, c), rest}, chs}, x, st), Hp.V.nodup(nodes_tail),
    K.bool.and_i(p8, Hp.Chs.all(chs, x, st), h8, htail_all), hnd_tail)
  cl.and7_e(p1, p2, p3, p4, p5, p6, p7, a7, G,
    +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 =>
      fn(h1, h2, K.bool.not_t(Hp.Fl(m, c, Mc.F.static()), h3),
        cl.u32_eq_ok(Hp.Tg(m, c), Mc.K.arg(), h4),
        cl.u32_eq_ok(Hp.Qn(m, c), Mc.Img.quan(q), h5),
        cl.beq_eq(Hp.Fl(m, c, Mc.F.known()), k, h6), h7, hrest, hnc))

# Call.frames one-step exact state
# --------------------------------

def cl.cf_st2(+st: Cr.Cir.State, +c: U32) -> Cr.Cir.State:
  Lg.St.set(Lg.St.set(st, Mc.R.wa(), c), Mc.R.wh(), Hp.Fd(1n, Lg.St.cells(st), c))

def cl.cf_st3(+st: Cr.Cir.State, +c: U32) -> Cr.Cir.State:
  R.Alloc.st(cl.cf_st2(st, c), Mc.R.fr())

def cl.cf_st_end(+st: Cr.Cir.State, +c: U32, +hfr: U32, +t_c: U32) -> Cr.Cir.State:
  +s3 = cl.cf_st3(st, c)
  +p = R.Alloc.cell(cl.cf_st2(st, c))
  +sp = Lg.St.reg(st, Mc.R.sp())
  +s4 = Lg.St.store(s3, 0n, p, hfr)
  +s5 = Lg.St.store(s4, 1n, p, sp)
  +s6 = Lg.St.store(s5, 2n, p, t_c)
  +s7 = Lg.St.store(s6, 3n, p, 0)
  +s8 = Lg.St.set(s7, Mc.R.sp(), p)
  R.Release.st(s8, c)

# Alloc.st accessors
# ------------------

def cl.alloc_st_cells(+st: Cr.Cir.State, +r: Nat) ->
  {Lg.St.cells(R.Alloc.st(st, r)) == Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), Cr.Cir.Cell.zero()) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(Lg.St.reg(s0, Mc.R.free())),
        {Lg.St.cells(R.Alloc.st.of(U32.is_zero(Lg.St.reg(s0, Mc.R.free())), s0, r)) ==
          Cr.Cir.Cells.set(cells, Bool.pick(U32, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), next, Lg.St.reg(s0, Mc.R.free())), Cr.Cir.Cell.zero()) : Cr.Cir.Cells},
        +hz =>
          %Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), True{}, hz) :
            {Lg.St.cells(R.Alloc.st.of(_, s0, r)) ==
              Cr.Cir.Cells.set(cells, Bool.pick(U32, _, next, Lg.St.reg(s0, Mc.R.free())), Cr.Cir.Cell.zero()) : Cr.Cir.Cells}
          {==},
        +hnz =>
          %Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), False{}, hnz) :
            {Lg.St.cells(R.Alloc.st.of(_, s0, r)) ==
              Cr.Cir.Cells.set(cells, Bool.pick(U32, _, next, Lg.St.reg(s0, Mc.R.free())), Cr.Cir.Cell.zero()) : Cr.Cir.Cells}
          {==})

def cl.alloc_st_next(+st: Cr.Cir.State, +r: Nat) ->
  {Lg.St.next(R.Alloc.st(st, r)) == Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(st)), Lg.St.next(st)) : U32}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(Lg.St.reg(s0, Mc.R.free())),
        {Lg.St.next(R.Alloc.st.of(U32.is_zero(Lg.St.reg(s0, Mc.R.free())), s0, r)) ==
          Bool.pick(U32, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), U32.inc(next), next) : U32},
        +hz =>
          %Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), True{}, hz) :
            {Lg.St.next(R.Alloc.st.of(_, s0, r)) == Bool.pick(U32, _, U32.inc(next), next) : U32}
          {==},
        +hnz =>
          %Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), False{}, hnz) :
            {Lg.St.next(R.Alloc.st.of(_, s0, r)) == Bool.pick(U32, _, U32.inc(next), next) : U32}
          {==})

def cl.alloc_st_first(+st: Cr.Cir.State, +r: Nat) -> {Lg.St.first(R.Alloc.st(st, r)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(Lg.St.reg(s0, Mc.R.free())), {Lg.St.first(R.Alloc.st.of(U32.is_zero(Lg.St.reg(s0, Mc.R.free())), s0, r)) == first : U32},
        +hz => (%Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), True{}, hz) : {Lg.St.first(R.Alloc.st.of(_, s0, r)) == first : U32}; {==}),
        +hnz => (%Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), False{}, hnz) : {Lg.St.first(R.Alloc.st.of(_, s0, r)) == first : U32}; {==}))

def cl.alloc_st_image(+st: Cr.Cir.State, +r: Nat) -> {Lg.St.image(R.Alloc.st(st, r)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(Lg.St.reg(s0, Mc.R.free())), {Lg.St.image(R.Alloc.st.of(U32.is_zero(Lg.St.reg(s0, Mc.R.free())), s0, r)) == image : U32},
        +hz => (%Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), True{}, hz) : {Lg.St.image(R.Alloc.st.of(_, s0, r)) == image : U32}; {==}),
        +hnz => (%Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), False{}, hnz) : {Lg.St.image(R.Alloc.st.of(_, s0, r)) == image : U32}; {==}))

def cl.alloc_st_outn(+st: Cr.Cir.State, +r: Nat) -> {Lg.St.outn(R.Alloc.st(st, r)) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(Lg.St.reg(s0, Mc.R.free())), {Lg.St.outn(R.Alloc.st.of(U32.is_zero(Lg.St.reg(s0, Mc.R.free())), s0, r)) == outn : U32},
        +hz => (%Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), True{}, hz) : {Lg.St.outn(R.Alloc.st.of(_, s0, r)) == outn : U32}; {==}),
        +hnz => (%Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), False{}, hnz) : {Lg.St.outn(R.Alloc.st.of(_, s0, r)) == outn : U32}; {==}))

def cl.alloc_st_out(+st: Cr.Cir.State, +r: Nat) -> {Lg.St.out(R.Alloc.st(st, r)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(Lg.St.reg(s0, Mc.R.free())), {Lg.St.out(R.Alloc.st.of(U32.is_zero(Lg.St.reg(s0, Mc.R.free())), s0, r)) == out : List<&2, Word(8n)>},
        +hz => (%Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), True{}, hz) : {Lg.St.out(R.Alloc.st.of(_, s0, r)) == out : List<&2, Word(8n)>}; {==}),
        +hnz => (%Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), False{}, hnz) : {Lg.St.out(R.Alloc.st.of(_, s0, r)) == out : List<&2, Word(8n)>}; {==}))

def cl.list_set_len(-A: Data, xs: List<&2, A>, i: Nat, v: A) ->
  {List.length(&2, A, List.set(&2, A, xs, i, v)) == List.length(&2, A, xs) : Nat}:
  match xs i:
    case Nil{} _:
      {==}
    case Con{_, rest} 0n:
      {==}
    case Con{_, rest} 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.set(&2, A, rest, p, v)), List.length(&2, A, rest), cl.list_set_len(A, rest, p, v))

def cl.alloc_st_nregs(+st: Cr.Cir.State, +r: Nat) -> {Lg.St.nregs(R.Alloc.st(st, r)) == Lg.St.nregs(st) : Nat}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(Lg.St.reg(s0, Mc.R.free())), {Lg.St.nregs(R.Alloc.st.of(U32.is_zero(Lg.St.reg(s0, Mc.R.free())), s0, r)) == List.length(&2, U32, regs) : Nat},
        +hz =>
          %Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), True{}, hz) :
            {Lg.St.nregs(R.Alloc.st.of(_, s0, r)) == List.length(&2, U32, regs) : Nat}
          cl.list_set_len(U32, regs, r, next),
        +hnz =>
          %Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), False{}, hnz) :
            {Lg.St.nregs(R.Alloc.st.of(_, s0, r)) == List.length(&2, U32, regs) : Nat}
          +f = Lg.St.reg(s0, Mc.R.free())
          Equal.trans(Nat, List.length(&2, U32, List.set(&2, U32, List.set(&2, U32, regs, r, f), Mc.R.free(), Hp.Fd(1n, cells, f))),
            List.length(&2, U32, List.set(&2, U32, regs, r, f)), List.length(&2, U32, regs),
            cl.list_set_len(U32, List.set(&2, U32, regs, r, f), Mc.R.free(), Hp.Fd(1n, cells, f)),
            cl.list_set_len(U32, regs, r, f)))

# Cell lookup helper for sequential stores
# ----------------------------------------

def cl.cells_get_set_eq(+m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), o) == v : Cr.Cir.Cell}:
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), o),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(o, o), v, Cr.Cir.Cells.get(m, o)), v,
    Lg.cells.get_set(m, o, v, o),
    Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, v, Cr.Cir.Cells.get(m, o)),
      U32.is_eq(o, o), True{}, cl.u32_eq_refl(o)))

def cl.cells_get_set_ne(+m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, +q: U32, +hne: {U32.is_eq(o, q) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), q) == Cr.Cir.Cells.get(m, q) : Cr.Cir.Cell}:
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), q),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(o, q), v, Cr.Cir.Cells.get(m, q)), Cr.Cir.Cells.get(m, q),
    Lg.cells.get_set(m, o, v, q),
    Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, v, Cr.Cir.Cells.get(m, q)),
      U32.is_eq(o, q), False{}, hne))

def cl.store_cells_eq(+st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32) ->
  {Lg.St.cells(Lg.St.store(st, k, o, v)) == Cr.Cir.Cells.set(Lg.St.cells(st), o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Lg.St.cells(st), o), v)) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def cl.cells_store4(+m: Cr.Cir.Cells, +p: U32, +hfr: U32, +sp: U32, +t_c: U32) -> Cr.Cir.Cells:
  +m0 = Cr.Cir.Cells.set(m, p, Cr.Cir.Cell.zero())
  +m1 = Cr.Cir.Cells.set(m0, p, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m0, p), hfr))
  +m2 = Cr.Cir.Cells.set(m1, p, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, p), sp))
  +m3 = Cr.Cir.Cells.set(m2, p, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m2, p), t_c))
  Cr.Cir.Cells.set(m3, p, Cr.Cir.Cell.set(3n, Cr.Cir.Cells.get(m3, p), 0))

def cl.cells_store4_at_p(+m: Cr.Cir.Cells, +p: U32, +hfr: U32, +sp: U32, +t_c: U32) ->
  {Cr.Cir.Cells.get(cl.cells_store4(m, p, hfr, sp, t_c), p) == Cr.Cir.Cell{hfr, sp, t_c, 0, 0} : Cr.Cir.Cell}:
  +m0 = Cr.Cir.Cells.set(m, p, Cr.Cir.Cell.zero())
  +e0 = cl.cells_get_set_eq(m, p, Cr.Cir.Cell.zero())
  +m1 = Cr.Cir.Cells.set(m0, p, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m0, p), hfr))
  +e1 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m1, p), Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m0, p), hfr), Cr.Cir.Cell{hfr, 0, 0, 0, 0},
    cl.cells_get_set_eq(m0, p, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m0, p), hfr)),
    Equal.cong(Cr.Cir.Cell, Cr.Cir.Cell, z => Cr.Cir.Cell.set(0n, z, hfr), Cr.Cir.Cells.get(m0, p), Cr.Cir.Cell.zero(), e0))
  +m2 = Cr.Cir.Cells.set(m1, p, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, p), sp))
  +e2 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, p), Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, p), sp), Cr.Cir.Cell{hfr, sp, 0, 0, 0},
    cl.cells_get_set_eq(m1, p, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, p), sp)),
    Equal.cong(Cr.Cir.Cell, Cr.Cir.Cell, z => Cr.Cir.Cell.set(1n, z, sp), Cr.Cir.Cells.get(m1, p), Cr.Cir.Cell{hfr, 0, 0, 0, 0}, e1))
  +m3 = Cr.Cir.Cells.set(m2, p, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m2, p), t_c))
  +e3 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m3, p), Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m2, p), t_c), Cr.Cir.Cell{hfr, sp, t_c, 0, 0},
    cl.cells_get_set_eq(m2, p, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m2, p), t_c)),
    Equal.cong(Cr.Cir.Cell, Cr.Cir.Cell, z => Cr.Cir.Cell.set(2n, z, t_c), Cr.Cir.Cells.get(m2, p), Cr.Cir.Cell{hfr, sp, 0, 0, 0}, e2))
  +m4 = Cr.Cir.Cells.set(m3, p, Cr.Cir.Cell.set(3n, Cr.Cir.Cells.get(m3, p), 0))
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m4, p), Cr.Cir.Cell.set(3n, Cr.Cir.Cells.get(m3, p), 0), Cr.Cir.Cell{hfr, sp, t_c, 0, 0},
    cl.cells_get_set_eq(m3, p, Cr.Cir.Cell.set(3n, Cr.Cir.Cells.get(m3, p), 0)),
    Equal.cong(Cr.Cir.Cell, Cr.Cir.Cell, z => Cr.Cir.Cell.set(3n, z, 0), Cr.Cir.Cells.get(m3, p), Cr.Cir.Cell{hfr, sp, t_c, 0, 0}, e3))

def cl.cells_store4_ne(+m: Cr.Cir.Cells, +p: U32, +hfr: U32, +sp: U32, +t_c: U32, +q: U32, +hne: {U32.is_eq(p, q) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(cl.cells_store4(m, p, hfr, sp, t_c), q) == Cr.Cir.Cells.get(m, q) : Cr.Cir.Cell}:
  +m0 = Cr.Cir.Cells.set(m, p, Cr.Cir.Cell.zero())
  +m1 = Cr.Cir.Cells.set(m0, p, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m0, p), hfr))
  +m2 = Cr.Cir.Cells.set(m1, p, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, p), sp))
  +m3 = Cr.Cir.Cells.set(m2, p, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m2, p), t_c))
  +e0 = cl.cells_get_set_ne(m, p, Cr.Cir.Cell.zero(), q, hne)
  +e1 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m1, q), Cr.Cir.Cells.get(m0, q), Cr.Cir.Cells.get(m, q),
    cl.cells_get_set_ne(m0, p, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m0, p), hfr), q, hne), e0)
  +e2 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, q), Cr.Cir.Cells.get(m1, q), Cr.Cir.Cells.get(m, q),
    cl.cells_get_set_ne(m1, p, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, p), sp), q, hne), e1)
  +e3 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m3, q), Cr.Cir.Cells.get(m2, q), Cr.Cir.Cells.get(m, q),
    cl.cells_get_set_ne(m2, p, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m2, p), t_c), q, hne), e2)
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(cl.cells_store4(m, p, hfr, sp, t_c), q), Cr.Cir.Cells.get(m3, q), Cr.Cir.Cells.get(m, q),
    cl.cells_get_set_ne(m3, p, Cr.Cir.Cell.set(3n, Cr.Cir.Cells.get(m3, p), 0), q, hne), e3)

def cl.cf_st2_cells(+st: Cr.Cir.State, +c: U32) -> {Lg.St.cells(cl.cf_st2(st, c)) == Lg.St.cells(st) : Cr.Cir.Cells}:
  Equal.trans(Cr.Cir.Cells, Lg.St.cells(cl.cf_st2(st, c)), Lg.St.cells(Lg.St.set(st, Mc.R.wa(), c)), Lg.St.cells(st),
    Lg.cells.set(Lg.St.set(st, Mc.R.wa(), c), Mc.R.wh(), Hp.Fd(1n, Lg.St.cells(st), c)), Lg.cells.set(st, Mc.R.wa(), c))

def cl.cf_st2_next(+st: Cr.Cir.State, +c: U32) -> {Lg.St.next(cl.cf_st2(st, c)) == Lg.St.next(st) : U32}:
  Equal.trans(U32, Lg.St.next(cl.cf_st2(st, c)), Lg.St.next(Lg.St.set(st, Mc.R.wa(), c)), Lg.St.next(st),
    Lg.next.set(Lg.St.set(st, Mc.R.wa(), c), Mc.R.wh(), Hp.Fd(1n, Lg.St.cells(st), c)), Lg.next.set(st, Mc.R.wa(), c))

def cl.cf_st2_first(+st: Cr.Cir.State, +c: U32) -> {Lg.St.first(cl.cf_st2(st, c)) == Lg.St.first(st) : U32}:
  Equal.trans(U32, Lg.St.first(cl.cf_st2(st, c)), Lg.St.first(Lg.St.set(st, Mc.R.wa(), c)), Lg.St.first(st),
    cl.st_first_set(Lg.St.set(st, Mc.R.wa(), c), Mc.R.wh(), Hp.Fd(1n, Lg.St.cells(st), c)), cl.st_first_set(st, Mc.R.wa(), c))

def cl.cf_st2_image(+st: Cr.Cir.State, +c: U32) -> {Lg.St.image(cl.cf_st2(st, c)) == Lg.St.image(st) : U32}:
  Equal.trans(U32, Lg.St.image(cl.cf_st2(st, c)), Lg.St.image(Lg.St.set(st, Mc.R.wa(), c)), Lg.St.image(st),
    cl.st_image_set(Lg.St.set(st, Mc.R.wa(), c), Mc.R.wh(), Hp.Fd(1n, Lg.St.cells(st), c)), cl.st_image_set(st, Mc.R.wa(), c))

def cl.cf_st2_nregs(+st: Cr.Cir.State, +c: U32) -> {Lg.St.nregs(cl.cf_st2(st, c)) == Lg.St.nregs(st) : Nat}:
  Equal.trans(Nat, Lg.St.nregs(cl.cf_st2(st, c)), Lg.St.nregs(Lg.St.set(st, Mc.R.wa(), c)), Lg.St.nregs(st),
    Lg.nregs.set(Lg.St.set(st, Mc.R.wa(), c), Mc.R.wh(), Hp.Fd(1n, Lg.St.cells(st), c)), Lg.nregs.set(st, Mc.R.wa(), c))

def cl.cf_st2_reg(+st: Cr.Cir.State, +c: U32, +r: Nat, +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +h1: {Nat.is_eq(Mc.R.wa(), r) == False{} : Bool}, +h2: {Nat.is_eq(Mc.R.wh(), r) == False{} : Bool}) ->
  {Lg.Reg(cl.cf_st2(st, c), r) == Lg.Reg(st, r) : Maybe<&2, U32>}:
  +lt1 = {(%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), hn) : {Nat.is_lt(Mc.R.wa(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.wa(), Lg.St.nregs(st)) == True{} : Bool}}
  +s1 = Lg.St.set(st, Mc.R.wa(), c)
  +hn1 = Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.wa(), c), hn)
  +lt2 = {(%Equal.sym(Nat, Lg.St.nregs(s1), Mc.Mach.regs(), hn1) : {Nat.is_lt(Mc.R.wh(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.wh(), Lg.St.nregs(s1)) == True{} : Bool}}
  Equal.trans(Maybe<&2, U32>, Lg.Reg(cl.cf_st2(st, c), r), Lg.Reg(s1, r), Lg.Reg(st, r),
    cl.reg_set_ne(s1, Mc.R.wh(), Hp.Fd(1n, Lg.St.cells(st), c), r, lt2, h2),
    cl.reg_set_ne(st, Mc.R.wa(), c, r, lt1, h1))

def cl.cf_st2_free_eq(+st: Cr.Cir.State, +c: U32, +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {Lg.St.reg(cl.cf_st2(st, c), Mc.R.free()) == Lg.St.reg(st, Mc.R.free()) : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0),
    Lg.Reg(cl.cf_st2(st, c), Mc.R.free()), Lg.Reg(st, Mc.R.free()),
    cl.cf_st2_reg(st, c, Mc.R.free(), hn, {==}, {==}))

def cl.cf_st2_alloc_cell(+st: Cr.Cir.State, +c: U32, +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {R.Alloc.cell(cl.cf_st2(st, c)) == R.Alloc.cell(st) : U32}:
  +ef = cl.cf_st2_free_eq(st, c, hn)
  +en = cl.cf_st2_next(st, c)
  %Equal.sym(U32, Lg.St.reg(cl.cf_st2(st, c), Mc.R.free()), Lg.St.reg(st, Mc.R.free()), ef) :
    {Bool.pick(U32, U32.is_zero(_), Lg.St.next(cl.cf_st2(st, c)), _) == R.Alloc.cell(st) : U32}
  %Equal.sym(U32, Lg.St.next(cl.cf_st2(st, c)), Lg.St.next(st), en) :
    {Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), _, Lg.St.reg(st, Mc.R.free())) == R.Alloc.cell(st) : U32}
  {==}

def cl.cf_st2_alloc_free(+st: Cr.Cir.State, +c: U32, +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {R.Alloc.free(cl.cf_st2(st, c)) == R.Alloc.free(st) : U32}:
  +ef = cl.cf_st2_free_eq(st, c, hn)
  +em = cl.cf_st2_cells(st, c)
  %Equal.sym(U32, Lg.St.reg(cl.cf_st2(st, c), Mc.R.free()), Lg.St.reg(st, Mc.R.free()), ef) :
    {Bool.pick(U32, U32.is_zero(_), 0, Hp.Fd(1n, Lg.St.cells(cl.cf_st2(st, c)), _)) == R.Alloc.free(st) : U32}
  %Equal.sym(Cr.Cir.Cells, Lg.St.cells(cl.cf_st2(st, c)), Lg.St.cells(st), em) :
    {Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), 0, Hp.Fd(1n, _, Lg.St.reg(st, Mc.R.free()))) == R.Alloc.free(st) : U32}
  {==}

def cl.cf_cells_end_raw(+st: Cr.Cir.State, +c: U32, +hfr: U32, +t_c: U32, +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)) ==
    Cr.Cir.Cells.set(
      Cr.Cir.Cells.set(cl.cells_store4(Lg.St.cells(st), R.Alloc.cell(st), hfr, Lg.St.reg(st, Mc.R.sp()), t_c),
        c, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cl.cells_store4(Lg.St.cells(st), R.Alloc.cell(st), hfr, Lg.St.reg(st, Mc.R.sp()), t_c), c), Mc.K.free())),
      c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(
        Cr.Cir.Cells.set(cl.cells_store4(Lg.St.cells(st), R.Alloc.cell(st), hfr, Lg.St.reg(st, Mc.R.sp()), t_c),
          c, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cl.cells_store4(Lg.St.cells(st), R.Alloc.cell(st), hfr, Lg.St.reg(st, Mc.R.sp()), t_c), c), Mc.K.free())), c),
        R.Alloc.free(st))) : Cr.Cir.Cells}:
  +s2 = cl.cf_st2(st, c)
  +s3 = cl.cf_st3(st, c)
  +p = R.Alloc.cell(s2)
  +p0 = R.Alloc.cell(st)
  +ep = cl.cf_st2_alloc_cell(st, c, hn)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +s4 = Lg.St.store(s3, 0n, p, hfr)
  +s5 = Lg.St.store(s4, 1n, p, sp)
  +s6 = Lg.St.store(s5, 2n, p, t_c)
  +s7 = Lg.St.store(s6, 3n, p, 0)
  +s8 = Lg.St.set(s7, Mc.R.sp(), p)
  +em3 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s3), Cr.Cir.Cells.set(Lg.St.cells(s2), p, Cr.Cir.Cell.zero()),
    Cr.Cir.Cells.set(Lg.St.cells(st), p0, Cr.Cir.Cell.zero()), cl.alloc_st_cells(s2, Mc.R.fr()),
    Equal.trans(Cr.Cir.Cells, Cr.Cir.Cells.set(Lg.St.cells(s2), p, Cr.Cir.Cell.zero()), Cr.Cir.Cells.set(Lg.St.cells(st), p, Cr.Cir.Cell.zero()),
      Cr.Cir.Cells.set(Lg.St.cells(st), p0, Cr.Cir.Cell.zero()),
      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, p, Cr.Cir.Cell.zero()), Lg.St.cells(s2), Lg.St.cells(st), cl.cf_st2_cells(st, c)),
      Equal.cong(U32, Cr.Cir.Cells, z => Cr.Cir.Cells.set(Lg.St.cells(st), z, Cr.Cir.Cell.zero()), p, p0, ep)))
  +m0 = Cr.Cir.Cells.set(Lg.St.cells(st), p0, Cr.Cir.Cell.zero())
  +m1 = Cr.Cir.Cells.set(m0, p0, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m0, p0), hfr))
  +m2 = Cr.Cir.Cells.set(m1, p0, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, p0), sp))
  +m3 = Cr.Cir.Cells.set(m2, p0, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m2, p0), t_c))
  +m4 = cl.cells_store4(Lg.St.cells(st), p0, hfr, sp, t_c)
  +em4 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s4), Cr.Cir.Cells.set(Lg.St.cells(s3), p, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(Lg.St.cells(s3), p), hfr)), m1,
    cl.store_cells_eq(s3, 0n, p, hfr),
    Equal.trans(Cr.Cir.Cells, Cr.Cir.Cells.set(Lg.St.cells(s3), p, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(Lg.St.cells(s3), p), hfr)),
      Cr.Cir.Cells.set(m0, p, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m0, p), hfr)), m1,
      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, p, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(z, p), hfr)), Lg.St.cells(s3), m0, em3),
      Equal.cong(U32, Cr.Cir.Cells, z => Cr.Cir.Cells.set(m0, z, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m0, z), hfr)), p, p0, ep)))
  +em5 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s5), Cr.Cir.Cells.set(Lg.St.cells(s4), p, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(s4), p), sp)), m2,
    cl.store_cells_eq(s4, 1n, p, sp),
    Equal.trans(Cr.Cir.Cells, Cr.Cir.Cells.set(Lg.St.cells(s4), p, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(s4), p), sp)),
      Cr.Cir.Cells.set(m1, p, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, p), sp)), m2,
      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, p, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(z, p), sp)), Lg.St.cells(s4), m1, em4),
      Equal.cong(U32, Cr.Cir.Cells, z => Cr.Cir.Cells.set(m1, z, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, z), sp)), p, p0, ep)))
  +em6 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s6), Cr.Cir.Cells.set(Lg.St.cells(s5), p, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(Lg.St.cells(s5), p), t_c)), m3,
    cl.store_cells_eq(s5, 2n, p, t_c),
    Equal.trans(Cr.Cir.Cells, Cr.Cir.Cells.set(Lg.St.cells(s5), p, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(Lg.St.cells(s5), p), t_c)),
      Cr.Cir.Cells.set(m2, p, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m2, p), t_c)), m3,
      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, p, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(z, p), t_c)), Lg.St.cells(s5), m2, em5),
      Equal.cong(U32, Cr.Cir.Cells, z => Cr.Cir.Cells.set(m2, z, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m2, z), t_c)), p, p0, ep)))
  +em7 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s7), Cr.Cir.Cells.set(Lg.St.cells(s6), p, Cr.Cir.Cell.set(3n, Cr.Cir.Cells.get(Lg.St.cells(s6), p), 0)), m4,
    cl.store_cells_eq(s6, 3n, p, 0),
    Equal.trans(Cr.Cir.Cells, Cr.Cir.Cells.set(Lg.St.cells(s6), p, Cr.Cir.Cell.set(3n, Cr.Cir.Cells.get(Lg.St.cells(s6), p), 0)),
      Cr.Cir.Cells.set(m3, p, Cr.Cir.Cell.set(3n, Cr.Cir.Cells.get(m3, p), 0)), m4,
      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, p, Cr.Cir.Cell.set(3n, Cr.Cir.Cells.get(z, p), 0)), Lg.St.cells(s6), m3, em6),
      Equal.cong(U32, Cr.Cir.Cells, z => Cr.Cir.Cells.set(m3, z, Cr.Cir.Cell.set(3n, Cr.Cir.Cells.get(m3, z), 0)), p, p0, ep)))
  +em8 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s8), Lg.St.cells(s7), m4, Lg.cells.set(s7, Mc.R.sp(), p), em7)
  +hn2 = Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(st), Mc.Mach.regs(), cl.cf_st2_nregs(st, c), hn)
  +hn3 = Equal.trans(Nat, Lg.St.nregs(s3), Lg.St.nregs(s2), Mc.Mach.regs(), cl.alloc_st_nregs(s2, Mc.R.fr()), hn2)
  +hn4 = Equal.trans(Nat, Lg.St.nregs(s4), Lg.St.nregs(s3), Mc.Mach.regs(), cl.st_nregs_store(s3, 0n, p, hfr), hn3)
  +hn5 = Equal.trans(Nat, Lg.St.nregs(s5), Lg.St.nregs(s4), Mc.Mach.regs(), cl.st_nregs_store(s4, 1n, p, sp), hn4)
  +hn6 = Equal.trans(Nat, Lg.St.nregs(s6), Lg.St.nregs(s5), Mc.Mach.regs(), cl.st_nregs_store(s5, 2n, p, t_c), hn5)
  +hn7 = Equal.trans(Nat, Lg.St.nregs(s7), Lg.St.nregs(s6), Mc.Mach.regs(), cl.st_nregs_store(s6, 3n, p, 0), hn6)
  +lt_fr2 = {(%Equal.sym(Nat, Lg.St.nregs(s2), Mc.Mach.regs(), hn2) : {Nat.is_lt(Mc.R.fr(), _) && Nat.is_lt(Mc.R.free(), _) && Bool.not(Nat.is_eq(Mc.R.fr(), Mc.R.free())) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.fr(), Lg.St.nregs(s2)) && Nat.is_lt(Mc.R.free(), Lg.St.nregs(s2)) && Bool.not(Nat.is_eq(Mc.R.fr(), Mc.R.free())) == True{} : Bool}}
  +hrf3 = R.alloc.regs(s2, Mc.R.fr(), Mc.R.free(), lt_fr2)
  +lt_sp7 = {(%Equal.sym(Nat, Lg.St.nregs(s7), Mc.Mach.regs(), hn7) : {Nat.is_lt(Mc.R.sp(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.sp(), Lg.St.nregs(s7)) == True{} : Bool}}
  +hrf8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.free()), Lg.Reg(s7, Mc.R.free()), Some{R.Alloc.free(st)},
    cl.reg_set_ne(s7, Mc.R.sp(), p, Mc.R.free(), lt_sp7, {==}),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.free()), Lg.Reg(s3, Mc.R.free()), Some{R.Alloc.free(st)},
      Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.free()), Lg.Reg(s5, Mc.R.free()), Lg.Reg(s3, Mc.R.free()),
        Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.free()), Lg.Reg(s6, Mc.R.free()), Lg.Reg(s5, Mc.R.free()),
          Lg.reg.store(s6, 3n, p, 0, Mc.R.free()), Lg.reg.store(s5, 2n, p, t_c, Mc.R.free())),
        Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.free()), Lg.Reg(s4, Mc.R.free()), Lg.Reg(s3, Mc.R.free()),
          Lg.reg.store(s4, 1n, p, sp, Mc.R.free()), Lg.reg.store(s3, 0n, p, hfr, Mc.R.free()))),
      Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.free()), Some{R.Alloc.free(s2)}, Some{R.Alloc.free(st)}, hrf3,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, R.Alloc.free(s2), R.Alloc.free(st), cl.cf_st2_alloc_free(st, c, hn)))))
  +ef8 = cl.reg_val(s8, Mc.R.free(), R.Alloc.free(st), hrf8)
  +s9 = Lg.St.store(s8, 0n, c, Mc.K.free())
  +s10 = Lg.St.store(s9, 1n, c, Lg.St.reg(s8, Mc.R.free()))
  +m5 = Cr.Cir.Cells.set(m4, c, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m4, c), Mc.K.free()))
  +em9 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s9), Cr.Cir.Cells.set(Lg.St.cells(s8), c, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(Lg.St.cells(s8), c), Mc.K.free())), m5,
    cl.store_cells_eq(s8, 0n, c, Mc.K.free()),
    Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, c, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(z, c), Mc.K.free())), Lg.St.cells(s8), m4, em8))
  +em10 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s10),
    Cr.Cir.Cells.set(Lg.St.cells(s9), c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(s9), c), Lg.St.reg(s8, Mc.R.free()))),
    Cr.Cir.Cells.set(m5, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st))),
    cl.store_cells_eq(s9, 1n, c, Lg.St.reg(s8, Mc.R.free())),
    Equal.trans(Cr.Cir.Cells, Cr.Cir.Cells.set(Lg.St.cells(s9), c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(s9), c), Lg.St.reg(s8, Mc.R.free()))),
      Cr.Cir.Cells.set(m5, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), Lg.St.reg(s8, Mc.R.free()))),
      Cr.Cir.Cells.set(m5, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st))),
      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(z, c), Lg.St.reg(s8, Mc.R.free()))), Lg.St.cells(s9), m5, em9),
      Equal.cong(U32, Cr.Cir.Cells, z => Cr.Cir.Cells.set(m5, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), z)), Lg.St.reg(s8, Mc.R.free()), R.Alloc.free(st), ef8)))
  Equal.trans(Cr.Cir.Cells, Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), Lg.St.cells(s10),
    Cr.Cir.Cells.set(m5, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st))),
    Lg.cells.set(s10, Mc.R.free(), c), em10)

def cl.cf_get_p(+st: Cr.Cir.State, +c: U32, +hfr: U32, +t_c: U32,
  +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +hne: {U32.is_eq(c, R.Alloc.cell(st)) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), R.Alloc.cell(st)) == Cr.Cir.Cell{hfr, Lg.St.reg(st, Mc.R.sp()), t_c, 0, 0} : Cr.Cir.Cell}:
  +p0 = R.Alloc.cell(st)
  +m4 = cl.cells_store4(Lg.St.cells(st), p0, hfr, Lg.St.reg(st, Mc.R.sp()), t_c)
  +m5 = Cr.Cir.Cells.set(m4, c, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m4, c), Mc.K.free()))
  +m6 = Cr.Cir.Cells.set(m5, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st)))
  +e = Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, p0), Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), m6, cl.cf_cells_end_raw(st, c, hfr, t_c, hn))
  +e1 = cl.cells_get_set_ne(m5, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st)), p0, hne)
  +e2 = cl.cells_get_set_ne(m4, c, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m4, c), Mc.K.free()), p0, hne)
  +e3 = cl.cells_store4_at_p(Lg.St.cells(st), p0, hfr, Lg.St.reg(st, Mc.R.sp()), t_c)
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), p0), Cr.Cir.Cells.get(m6, p0), Cr.Cir.Cell{hfr, Lg.St.reg(st, Mc.R.sp()), t_c, 0, 0}, e,
    Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m6, p0), Cr.Cir.Cells.get(m4, p0), Cr.Cir.Cell{hfr, Lg.St.reg(st, Mc.R.sp()), t_c, 0, 0},
      Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m6, p0), Cr.Cir.Cells.get(m5, p0), Cr.Cir.Cells.get(m4, p0), e1, e2), e3))

def cl.cell_get0_set1_set0(cell: Cr.Cir.Cell, +a: U32, +b: U32) ->
  {Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, cell, a), b)) == a : U32}:
  match cell:
    case Cr.Cir.Cell{_, _, _, _, _}:
      {==}

def cl.cell_get1_set1(cell: Cr.Cir.Cell, +b: U32) ->
  {Cr.Cir.Cell.get(1n, Cr.Cir.Cell.set(1n, cell, b)) == b : U32}:
  match cell:
    case Cr.Cir.Cell{_, _, _, _, _}:
      {==}

def cl.cf_get_c_f0(+st: Cr.Cir.State, +c: U32, +hfr: U32, +t_c: U32,
  +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {Hp.Fd(0n, Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), c) == Mc.K.free() : U32}:
  +p0 = R.Alloc.cell(st)
  +m4 = cl.cells_store4(Lg.St.cells(st), p0, hfr, Lg.St.reg(st, Mc.R.sp()), t_c)
  +m5 = Cr.Cir.Cells.set(m4, c, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m4, c), Mc.K.free()))
  +m6 = Cr.Cir.Cells.set(m5, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st)))
  +e = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(0n, z, c), Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), m6, cl.cf_cells_end_raw(st, c, hfr, t_c, hn))
  +ec1 = cl.cells_get_set_eq(m5, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st)))
  +ec0 = cl.cells_get_set_eq(m4, c, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m4, c), Mc.K.free()))
  +g0 = cl.cell_get0_set1_set0(Cr.Cir.Cells.get(m4, c), Mc.K.free(), R.Alloc.free(st))
  Equal.trans(U32, Hp.Fd(0n, Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), c), Hp.Fd(0n, m6, c), Mc.K.free(), e,
    Equal.trans(U32, Cr.Cir.Cell.get(0n, Cr.Cir.Cells.get(m6, c)), Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st))), Mc.K.free(),
      Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m6, c), Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st)), ec1),
      Equal.trans(U32, Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st))),
        Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m4, c), Mc.K.free()), R.Alloc.free(st))), Mc.K.free(),
        Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(1n, z, R.Alloc.free(st))), Cr.Cir.Cells.get(m5, c),
          Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m4, c), Mc.K.free()), ec0), g0)))

def cl.cf_get_c_f1(+st: Cr.Cir.State, +c: U32, +hfr: U32, +t_c: U32,
  +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {Hp.Fd(1n, Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), c) == R.Alloc.free(st) : U32}:
  +p0 = R.Alloc.cell(st)
  +m4 = cl.cells_store4(Lg.St.cells(st), p0, hfr, Lg.St.reg(st, Mc.R.sp()), t_c)
  +m5 = Cr.Cir.Cells.set(m4, c, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m4, c), Mc.K.free()))
  +m6 = Cr.Cir.Cells.set(m5, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st)))
  +e = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, c), Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), m6, cl.cf_cells_end_raw(st, c, hfr, t_c, hn))
  +ec1 = cl.cells_get_set_eq(m5, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st)))
  +g1 = cl.cell_get1_set1(Cr.Cir.Cells.get(m5, c), R.Alloc.free(st))
  Equal.trans(U32, Hp.Fd(1n, Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), c), Hp.Fd(1n, m6, c), R.Alloc.free(st), e,
    Equal.trans(U32, Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(m6, c)), Cr.Cir.Cell.get(1n, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st))), R.Alloc.free(st),
      Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m6, c), Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st)), ec1), g1))

def cl.cf_get_ne(+st: Cr.Cir.State, +c: U32, +hfr: U32, +t_c: U32, +q: U32,
  +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +hnc: {U32.is_eq(c, q) == False{} : Bool}, +hnp: {U32.is_eq(R.Alloc.cell(st), q) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), q) == Cr.Cir.Cells.get(Lg.St.cells(st), q) : Cr.Cir.Cell}:
  +p0 = R.Alloc.cell(st)
  +m4 = cl.cells_store4(Lg.St.cells(st), p0, hfr, Lg.St.reg(st, Mc.R.sp()), t_c)
  +m5 = Cr.Cir.Cells.set(m4, c, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m4, c), Mc.K.free()))
  +m6 = Cr.Cir.Cells.set(m5, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st)))
  +e = Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, q), Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), m6, cl.cf_cells_end_raw(st, c, hfr, t_c, hn))
  +e1 = cl.cells_get_set_ne(m5, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st)), q, hnc)
  +e2 = cl.cells_get_set_ne(m4, c, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m4, c), Mc.K.free()), q, hnc)
  +e3 = cl.cells_store4_ne(Lg.St.cells(st), p0, hfr, Lg.St.reg(st, Mc.R.sp()), t_c, q, hnp)
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), q), Cr.Cir.Cells.get(m6, q), Cr.Cir.Cells.get(Lg.St.cells(st), q), e,
    Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m6, q), Cr.Cir.Cells.get(m4, q), Cr.Cir.Cells.get(Lg.St.cells(st), q),
      Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m6, q), Cr.Cir.Cells.get(m5, q), Cr.Cir.Cells.get(m4, q), e1, e2), e3))

def cl.cf_end_next(+st: Cr.Cir.State, +c: U32, +hfr: U32, +t_c: U32, +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {Lg.St.next(cl.cf_st_end(st, c, hfr, t_c)) == Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(st)), Lg.St.next(st)) : U32}:
  +s2 = cl.cf_st2(st, c)
  +s3 = cl.cf_st3(st, c)
  +p = R.Alloc.cell(s2)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +s4 = Lg.St.store(s3, 0n, p, hfr)
  +s5 = Lg.St.store(s4, 1n, p, sp)
  +s6 = Lg.St.store(s5, 2n, p, t_c)
  +s7 = Lg.St.store(s6, 3n, p, 0)
  +s8 = Lg.St.set(s7, Mc.R.sp(), p)
  +s9 = Lg.St.store(s8, 0n, c, Mc.K.free())
  +s10 = Lg.St.store(s9, 1n, c, Lg.St.reg(s8, Mc.R.free()))
  +e10 = Equal.trans(U32, Lg.St.next(cl.cf_st_end(st, c, hfr, t_c)), Lg.St.next(s10), Lg.St.next(s8),
    Lg.next.set(s10, Mc.R.free(), c),
    Equal.trans(U32, Lg.St.next(s10), Lg.St.next(s9), Lg.St.next(s8),
      Lg.next.store(s9, 1n, c, Lg.St.reg(s8, Mc.R.free())), Lg.next.store(s8, 0n, c, Mc.K.free())))
  +e8 = Equal.trans(U32, Lg.St.next(s8), Lg.St.next(s5), Lg.St.next(s3),
    Equal.trans(U32, Lg.St.next(s8), Lg.St.next(s7), Lg.St.next(s5),
      Lg.next.set(s7, Mc.R.sp(), p),
      Equal.trans(U32, Lg.St.next(s7), Lg.St.next(s6), Lg.St.next(s5), Lg.next.store(s6, 3n, p, 0), Lg.next.store(s5, 2n, p, t_c))),
    Equal.trans(U32, Lg.St.next(s5), Lg.St.next(s4), Lg.St.next(s3), Lg.next.store(s4, 1n, p, sp), Lg.next.store(s3, 0n, p, hfr)))
  +e3 = Equal.trans(U32, Lg.St.next(s3), Bool.pick(U32, U32.is_zero(Lg.St.reg(s2, Mc.R.free())), U32.inc(Lg.St.next(s2)), Lg.St.next(s2)),
    Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(st)), Lg.St.next(st)),
    cl.alloc_st_next(s2, Mc.R.fr()),
    Equal.trans(U32, Bool.pick(U32, U32.is_zero(Lg.St.reg(s2, Mc.R.free())), U32.inc(Lg.St.next(s2)), Lg.St.next(s2)),
      Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(s2)), Lg.St.next(s2)),
      Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(st)), Lg.St.next(st)),
      Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_zero(z), U32.inc(Lg.St.next(s2)), Lg.St.next(s2)),
        Lg.St.reg(s2, Mc.R.free()), Lg.St.reg(st, Mc.R.free()), cl.cf_st2_free_eq(st, c, hn)),
      Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(z), z),
        Lg.St.next(s2), Lg.St.next(st), cl.cf_st2_next(st, c))))
  Equal.trans(U32, Lg.St.next(cl.cf_st_end(st, c, hfr, t_c)), Lg.St.next(s3),
    Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(st)), Lg.St.next(st)),
    Equal.trans(U32, Lg.St.next(cl.cf_st_end(st, c, hfr, t_c)), Lg.St.next(s8), Lg.St.next(s3), e10, e8), e3)

def cl.cf_end_same(+st: Cr.Cir.State, +c: U32, +hfr: U32, +t_c: U32) ->
  {R.Same(st, cl.cf_st_end(st, c, hfr, t_c), Mv.Call.frames.scr()) == True{} : Bool}:
  +ws = Mv.Call.frames.scr()
  +s1 = Lg.St.set(st, Mc.R.wa(), c)
  +s2 = cl.cf_st2(st, c)
  +s3 = cl.cf_st3(st, c)
  +p = R.Alloc.cell(s2)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +s4 = Lg.St.store(s3, 0n, p, hfr)
  +s5 = Lg.St.store(s4, 1n, p, sp)
  +s6 = Lg.St.store(s5, 2n, p, t_c)
  +s7 = Lg.St.store(s6, 3n, p, 0)
  +s8 = Lg.St.set(s7, Mc.R.sp(), p)
  +h02 = cl.same_trans(st, s1, s2, ws, cl.same_set(st, Mc.R.wa(), c, ws, {==}), cl.same_set(s1, Mc.R.wh(), Hp.Fd(1n, Lg.St.cells(st), c), ws, {==}))
  +h03 = cl.same_trans(st, s2, s3, ws, h02, cl.same_alloc(s2, Mc.R.fr(), ws, {==}, {==}))
  +h35 = cl.same_trans(s3, s4, s5, ws, cl.same_store(s3, 0n, p, hfr, ws), cl.same_store(s4, 1n, p, sp, ws))
  +h57 = cl.same_trans(s5, s6, s7, ws, cl.same_store(s5, 2n, p, t_c, ws), cl.same_store(s6, 3n, p, 0, ws))
  +h07 = cl.same_trans(st, s3, s7, ws, h03, cl.same_trans(s3, s5, s7, ws, h35, h57))
  +h08 = cl.same_trans(st, s7, s8, ws, h07, cl.same_set(s7, Mc.R.sp(), p, ws, {==}))
  cl.same_trans(st, s8, R.Release.st(s8, c), ws, h08, cl.same_release(s8, c, ws, {==}))

def cl.cf_end_nregs(+st: Cr.Cir.State, +c: U32, +hfr: U32, +t_c: U32) ->
  {Lg.St.nregs(cl.cf_st_end(st, c, hfr, t_c)) == Lg.St.nregs(st) : Nat}:
  +s2 = cl.cf_st2(st, c)
  +s3 = cl.cf_st3(st, c)
  +p = R.Alloc.cell(s2)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +s4 = Lg.St.store(s3, 0n, p, hfr)
  +s5 = Lg.St.store(s4, 1n, p, sp)
  +s6 = Lg.St.store(s5, 2n, p, t_c)
  +s7 = Lg.St.store(s6, 3n, p, 0)
  +s8 = Lg.St.set(s7, Mc.R.sp(), p)
  +s9 = Lg.St.store(s8, 0n, c, Mc.K.free())
  +s10 = Lg.St.store(s9, 1n, c, Lg.St.reg(s8, Mc.R.free()))
  +e10 = Equal.trans(Nat, Lg.St.nregs(cl.cf_st_end(st, c, hfr, t_c)), Lg.St.nregs(s10), Lg.St.nregs(s8),
    Lg.nregs.set(s10, Mc.R.free(), c),
    Equal.trans(Nat, Lg.St.nregs(s10), Lg.St.nregs(s9), Lg.St.nregs(s8),
      cl.st_nregs_store(s9, 1n, c, Lg.St.reg(s8, Mc.R.free())), cl.st_nregs_store(s8, 0n, c, Mc.K.free())))
  +e8 = Equal.trans(Nat, Lg.St.nregs(s8), Lg.St.nregs(s5), Lg.St.nregs(s3),
    Equal.trans(Nat, Lg.St.nregs(s8), Lg.St.nregs(s7), Lg.St.nregs(s5),
      Lg.nregs.set(s7, Mc.R.sp(), p),
      Equal.trans(Nat, Lg.St.nregs(s7), Lg.St.nregs(s6), Lg.St.nregs(s5), cl.st_nregs_store(s6, 3n, p, 0), cl.st_nregs_store(s5, 2n, p, t_c))),
    Equal.trans(Nat, Lg.St.nregs(s5), Lg.St.nregs(s4), Lg.St.nregs(s3), cl.st_nregs_store(s4, 1n, p, sp), cl.st_nregs_store(s3, 0n, p, hfr)))
  Equal.trans(Nat, Lg.St.nregs(cl.cf_st_end(st, c, hfr, t_c)), Lg.St.nregs(s3), Lg.St.nregs(st),
    Equal.trans(Nat, Lg.St.nregs(cl.cf_st_end(st, c, hfr, t_c)), Lg.St.nregs(s8), Lg.St.nregs(s3), e10, e8),
    Equal.trans(Nat, Lg.St.nregs(s3), Lg.St.nregs(s2), Lg.St.nregs(st), cl.alloc_st_nregs(s2, Mc.R.fr()), cl.cf_st2_nregs(st, c)))

def cl.cf_end_regs(+st: Cr.Cir.State, +c: U32, +hfr: U32, +t_c: U32, +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  -G: Type,
  fn: @+hwh: {Lg.Reg(cl.cf_st_end(st, c, hfr, t_c), Mc.R.wh()) == Some{Hp.Fd(1n, Lg.St.cells(st), c)} : Maybe<&2, U32>} ->
      @+hsp: {Lg.Reg(cl.cf_st_end(st, c, hfr, t_c), Mc.R.sp()) == Some{R.Alloc.cell(st)} : Maybe<&2, U32>} ->
      @+hfr_: {Lg.Reg(cl.cf_st_end(st, c, hfr, t_c), Mc.R.free()) == Some{c} : Maybe<&2, U32>} -> G) -> G:
  +s1 = Lg.St.set(st, Mc.R.wa(), c)
  +s2 = cl.cf_st2(st, c)
  +s3 = cl.cf_st3(st, c)
  +p = R.Alloc.cell(s2)
  +p0 = R.Alloc.cell(st)
  +ep = cl.cf_st2_alloc_cell(st, c, hn)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +s4 = Lg.St.store(s3, 0n, p, hfr)
  +s5 = Lg.St.store(s4, 1n, p, sp)
  +s6 = Lg.St.store(s5, 2n, p, t_c)
  +s7 = Lg.St.store(s6, 3n, p, 0)
  +s8 = Lg.St.set(s7, Mc.R.sp(), p)
  +s9 = Lg.St.store(s8, 0n, c, Mc.K.free())
  +s10 = Lg.St.store(s9, 1n, c, Lg.St.reg(s8, Mc.R.free()))
  +hn1 = Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.wa(), c), hn)
  +hn2 = Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(st), Mc.Mach.regs(), cl.cf_st2_nregs(st, c), hn)
  +hn3 = Equal.trans(Nat, Lg.St.nregs(s3), Lg.St.nregs(s2), Mc.Mach.regs(), cl.alloc_st_nregs(s2, Mc.R.fr()), hn2)
  +hn4 = Equal.trans(Nat, Lg.St.nregs(s4), Lg.St.nregs(s3), Mc.Mach.regs(), cl.st_nregs_store(s3, 0n, p, hfr), hn3)
  +hn5 = Equal.trans(Nat, Lg.St.nregs(s5), Lg.St.nregs(s4), Mc.Mach.regs(), cl.st_nregs_store(s4, 1n, p, sp), hn4)
  +hn6 = Equal.trans(Nat, Lg.St.nregs(s6), Lg.St.nregs(s5), Mc.Mach.regs(), cl.st_nregs_store(s5, 2n, p, t_c), hn5)
  +hn7 = Equal.trans(Nat, Lg.St.nregs(s7), Lg.St.nregs(s6), Mc.Mach.regs(), cl.st_nregs_store(s6, 3n, p, 0), hn6)
  +hn8 = Equal.trans(Nat, Lg.St.nregs(s8), Lg.St.nregs(s7), Mc.Mach.regs(), Lg.nregs.set(s7, Mc.R.sp(), p), hn7)
  +hn9 = Equal.trans(Nat, Lg.St.nregs(s9), Lg.St.nregs(s8), Mc.Mach.regs(), cl.st_nregs_store(s8, 0n, c, Mc.K.free()), hn8)
  +hn10 = Equal.trans(Nat, Lg.St.nregs(s10), Lg.St.nregs(s9), Mc.Mach.regs(), cl.st_nregs_store(s9, 1n, c, Lg.St.reg(s8, Mc.R.free())), hn9)
  +lt_wh1 = {(%Equal.sym(Nat, Lg.St.nregs(s1), Mc.Mach.regs(), hn1) : {Nat.is_lt(Mc.R.wh(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.wh(), Lg.St.nregs(s1)) == True{} : Bool}}
  +lt_fr2 = {(%Equal.sym(Nat, Lg.St.nregs(s2), Mc.Mach.regs(), hn2) : {Nat.is_lt(Mc.R.fr(), _) && Nat.is_lt(Mc.R.free(), _) && Bool.not(Nat.is_eq(Mc.R.fr(), Mc.R.free())) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.fr(), Lg.St.nregs(s2)) && Nat.is_lt(Mc.R.free(), Lg.St.nregs(s2)) && Bool.not(Nat.is_eq(Mc.R.fr(), Mc.R.free())) == True{} : Bool}}
  +lt_sp7 = {(%Equal.sym(Nat, Lg.St.nregs(s7), Mc.Mach.regs(), hn7) : {Nat.is_lt(Mc.R.sp(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.sp(), Lg.St.nregs(s7)) == True{} : Bool}}
  +lt_free10 = {(%Equal.sym(Nat, Lg.St.nregs(s10), Mc.Mach.regs(), hn10) : {Nat.is_lt(Mc.R.free(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.free(), Lg.St.nregs(s10)) == True{} : Bool}}
  +hfr_ = cl.reg_set_eq(s10, Mc.R.free(), c, lt_free10)
  +hsp8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.sp()), Some{p}, Some{p0}, cl.reg_set_eq(s7, Mc.R.sp(), p, lt_sp7), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, p, p0, ep))
  +hsp = Equal.trans(Maybe<&2, U32>, Lg.Reg(cl.cf_st_end(st, c, hfr, t_c), Mc.R.sp()), Lg.Reg(s10, Mc.R.sp()), Some{p0},
    cl.reg_set_ne(s10, Mc.R.free(), c, Mc.R.sp(), lt_free10, {==}),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s10, Mc.R.sp()), Lg.Reg(s9, Mc.R.sp()), Some{p0},
      Lg.reg.store(s9, 1n, c, Lg.St.reg(s8, Mc.R.free()), Mc.R.sp()),
      Equal.trans(Maybe<&2, U32>, Lg.Reg(s9, Mc.R.sp()), Lg.Reg(s8, Mc.R.sp()), Some{p0},
        Lg.reg.store(s8, 0n, c, Mc.K.free(), Mc.R.sp()), hsp8)))
  +hwh2 = cl.reg_set_eq(s1, Mc.R.wh(), Hp.Fd(1n, Lg.St.cells(st), c), lt_wh1)
  +hwh3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.wh()), Lg.Reg(s2, Mc.R.wh()), Some{Hp.Fd(1n, Lg.St.cells(st), c)},
    R.alloc.regs(s2, Mc.R.fr(), Mc.R.wh(), lt_fr2), hwh2)
  +hwh7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.wh()), Lg.Reg(s5, Mc.R.wh()), Some{Hp.Fd(1n, Lg.St.cells(st), c)},
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.wh()), Lg.Reg(s6, Mc.R.wh()), Lg.Reg(s5, Mc.R.wh()),
      Lg.reg.store(s6, 3n, p, 0, Mc.R.wh()), Lg.reg.store(s5, 2n, p, t_c, Mc.R.wh())),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.wh()), Lg.Reg(s3, Mc.R.wh()), Some{Hp.Fd(1n, Lg.St.cells(st), c)},
      Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.wh()), Lg.Reg(s4, Mc.R.wh()), Lg.Reg(s3, Mc.R.wh()),
        Lg.reg.store(s4, 1n, p, sp, Mc.R.wh()), Lg.reg.store(s3, 0n, p, hfr, Mc.R.wh())), hwh3))
  +hwh = Equal.trans(Maybe<&2, U32>, Lg.Reg(cl.cf_st_end(st, c, hfr, t_c), Mc.R.wh()), Lg.Reg(s8, Mc.R.wh()), Some{Hp.Fd(1n, Lg.St.cells(st), c)},
    Equal.trans(Maybe<&2, U32>, Lg.Reg(cl.cf_st_end(st, c, hfr, t_c), Mc.R.wh()), Lg.Reg(s10, Mc.R.wh()), Lg.Reg(s8, Mc.R.wh()),
      cl.reg_set_ne(s10, Mc.R.free(), c, Mc.R.wh(), lt_free10, {==}),
      Equal.trans(Maybe<&2, U32>, Lg.Reg(s10, Mc.R.wh()), Lg.Reg(s9, Mc.R.wh()), Lg.Reg(s8, Mc.R.wh()),
        Lg.reg.store(s9, 1n, c, Lg.St.reg(s8, Mc.R.free()), Mc.R.wh()), Lg.reg.store(s8, 0n, c, Mc.K.free(), Mc.R.wh()))),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.wh()), Lg.Reg(s7, Mc.R.wh()), Some{Hp.Fd(1n, Lg.St.cells(st), c)},
      cl.reg_set_ne(s7, Mc.R.sp(), p, Mc.R.wh(), lt_sp7, {==}), hwh7))
  fn(hwh, hsp, hfr_)

# Free-list and Part helpers for Call.frames
# ------------------------------------------

def cl.free_nz_elim(n: Nat, +m: Cr.Cir.Cells, +f: U32, +F: List<&2, U32>,
  +hz: {U32.is_zero(f) == False{} : Bool},
  +hf: {Hp.Free.list(n, m, f) == Some{F} : Maybe<&2, List<&2, U32>>}, -G: Type,
  fn: @+k: Nat -> @+en: {n == 1n+k : Nat} -> @+F1: List<&2, U32> ->
      @+htg: {U32.is_eq(Hp.Tg(m, f), Mc.K.free()) == True{} : Bool} ->
      @+er: {Hp.Free.list(k, m, Hp.Fd(1n, m, f)) == Some{F1} : Maybe<&2, List<&2, U32>>} ->
      @+eF: {Con{f, F1} == F : List<&2, U32>} -> G) -> G:
  match n:
    case 0n:
      +e0 = {(%hz : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) : {None{} == Some{F} : Maybe<&2, List<&2, U32>>}}
      cl.none_ne_some(List<&2, U32>, G, F, e0)
    case 1n++k:
      +hf1 = {(%hz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
        {Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))) == Some{F} : Maybe<&2, List<&2, U32>>}}
      K.bool.case(U32.is_eq(Hp.Tg(m, f), Mc.K.free()), G,
        +htg =>
          +hf2 = {(%htg : {Hp.V.free.step(False{}, _, f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf1) :
            {Hp.V.cons(f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))) == Some{F} : Maybe<&2, List<&2, U32>>}}
          cl.free_list_cons_elim(Hp.Free.list(k, m, Hp.Fd(1n, m, f)), f, F, hf2, G,
            +F1 => +er => +eF => fn(k, {==}, F1, htg, er, eF)),
        +hftg =>
          +hf2 = {(%hftg : {Hp.V.free.step(False{}, _, f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf1) :
            {None{} == Some{F} : Maybe<&2, List<&2, U32>>}}
          cl.none_ne_some(List<&2, U32>, G, F, hf2))

def cl.part_elim.go(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +er: {Hp.V.free(st) == r : Maybe<&2, List<&2, U32>>},
  +hp: {Hp.Part.of(r, x, st, L) == True{} : Bool}, -G: Type,
  fn: @+F: List<&2, U32> -> @+ef: {Hp.V.free(st) == Some{F} : Maybe<&2, List<&2, U32>>} ->
      @+hnd: {Hp.V.nodup(List.append(&2, U32, L, F)) == True{} : Bool} ->
      @+hown: {Hp.V.all.own(List.append(&2, U32, L, F), x, st) == True{} : Bool} ->
      @+hlen: {List.length(&2, U32, List.append(&2, U32, L, F)) == Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))) : Nat} -> G) -> G:
  match r:
    case None{}:
      K.bool.ff(G, hp)
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      +h12 = K.bool.and_l(Hp.V.nodup(all) && Hp.V.all.own(all, x, st), Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)
      +h3 = K.bool.and_r(Hp.V.nodup(all) && Hp.V.all.own(all, x, st), Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)
      +h1 = K.bool.and_l(Hp.V.nodup(all), Hp.V.all.own(all, x, st), h12)
      +h2 = K.bool.and_r(Hp.V.nodup(all), Hp.V.all.own(all, x, st), h12)
      fn(F, er, h1, h2, K.nat.is_eq_ok(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), h3))

def cl.part_elim(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hp: {Hp.Part(x, st, L) == True{} : Bool}, -G: Type,
  fn: @+F: List<&2, U32> -> @+ef: {Hp.V.free(st) == Some{F} : Maybe<&2, List<&2, U32>>} ->
      @+hnd: {Hp.V.nodup(List.append(&2, U32, L, F)) == True{} : Bool} ->
      @+hown: {Hp.V.all.own(List.append(&2, U32, L, F), x, st) == True{} : Bool} ->
      @+hlen: {List.length(&2, U32, List.append(&2, U32, L, F)) == Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))) : Nat} -> G) -> G:
  cl.part_elim.go(Hp.V.free(st), x, st, L, {==}, hp, G, fn)

def cl.all_own_mem(xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +q: U32,
  +ho: {Hp.V.all.own(xs, x, st) == True{} : Bool}, +hm: {K.Mem(xs, q) == True{} : Bool}) ->
  {Hp.V.own(x, st, q) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({Hp.V.own(x, st, q) == True{} : Bool}, hm)
    case Con{+a, +rest}:
      +ha = K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), ho)
      +hr = K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), ho)
      cl.or_elim(U32.is_eq(a, q), K.Mem(rest, q), {Hp.V.own(x, st, q) == True{} : Bool}, hm,
        +he => (%cl.u32_eq_ok(a, q, he) : {Hp.V.own(x, st, _) == True{} : Bool}; ha),
        +hmr => cl.all_own_mem(rest, x, st, q, hr, hmr))

def cl.all_own_app_l(+xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +h: {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool}) ->
  {Hp.V.all.own(xs, x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.and_i(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st),
        K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h),
        cl.all_own_app_l(rest, ys, x, st, K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h)))

def cl.all_own_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +h: {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool}) ->
  {Hp.V.all.own(ys, x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+a, +rest}:
      cl.all_own_app_r(rest, ys, x, st, K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h))

def cl.all_own_app_i(+xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +hx: {Hp.V.all.own(xs, x, st) == True{} : Bool}, +hy: {Hp.V.all.own(ys, x, st) == True{} : Bool}) ->
  {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+a, +rest}:
      K.bool.and_i(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st),
        K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), hx),
        cl.all_own_app_i(rest, ys, x, st, K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), hx), hy))

def cl.all_own_remove(+xs: List<&2, U32>, +c: U32, +x: Hp.Cx, +st: Cr.Cir.State,
  +ho: {Hp.V.all.own(xs, x, st) == True{} : Bool}) -> {Hp.V.all.own(cl.remove(xs, c), x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +ha = K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), ho)
      +hr = K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), ho)
      K.bool.case(U32.is_eq(a, c), {Hp.V.all.own(Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, cl.remove(rest, c)}), x, st) == True{} : Bool},
        +he => (%Equal.sym(Bool, U32.is_eq(a, c), True{}, he) : {Hp.V.all.own(Bool.pick(List<&2, U32>, _, rest, Con{a, cl.remove(rest, c)}), x, st) == True{} : Bool}; hr),
        +hf =>
          %Equal.sym(Bool, U32.is_eq(a, c), False{}, hf) : {Hp.V.all.own(Bool.pick(List<&2, U32>, _, rest, Con{a, cl.remove(rest, c)}), x, st) == True{} : Bool}
          K.bool.and_i(Hp.V.own(x, st, a), Hp.V.all.own(cl.remove(rest, c), x, st), ha, cl.all_own_remove(rest, c, x, st, hr)))

def cl.all_own_mono(xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +hle: {U32.is_le(Lg.St.next(st), Lg.St.next(st2)) == True{} : Bool},
  +ho: {Hp.V.all.own(xs, x, st) == True{} : Bool}) -> {Hp.V.all.own(xs, x, st2) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +ha = K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), ho)
      +hr = K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), ho)
      +hfi = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), a), U32.is_lt(a, Lg.St.next(st)), ha)
      +hlt = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), a), U32.is_lt(a, Lg.St.next(st)), ha)
      K.bool.and_i(Hp.V.own(x, st2, a), Hp.V.all.own(rest, x, st2),
        K.bool.and_i(U32.is_le(Hp.Cx.fi(x), a), U32.is_lt(a, Lg.St.next(st2)), hfi, cl.u32_lt_le(a, Lg.St.next(st), Lg.St.next(st2), hlt, hle)),
        cl.all_own_mono(rest, x, st, st2, hle, hr))

def cl.alloc_cell_not_in_L(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {Hp.Part(x, st, L) == True{} : Bool}) -> {K.Mem(L, R.Alloc.cell(st)) == False{} : Bool}:
  cl.part_elim(x, st, L, hp, {K.Mem(L, R.Alloc.cell(st)) == False{} : Bool},
    +F => +ef => +hnd => +hown => +hlen =>
      K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())), {K.Mem(L, Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), Lg.St.next(st), Lg.St.reg(st, Mc.R.free()))) == False{} : Bool},
        +hz =>
          %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, hz) : {K.Mem(L, Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free()))) == False{} : Bool}
          K.bool.case(K.Mem(L, Lg.St.next(st)), {K.Mem(L, Lg.St.next(st)) == False{} : Bool},
            +hm =>
              +ho = cl.all_own_mem(L, x, st, Lg.St.next(st), cl.all_own_app_l(L, F, x, st, hown), hm)
              +hlt = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_lt(Lg.St.next(st), Lg.St.next(st)), ho)
              K.bool.tf2({K.Mem(L, Lg.St.next(st)) == False{} : Bool}, U32.is_eq(Lg.St.next(st), Lg.St.next(st)),
                cl.u32_eq_refl(Lg.St.next(st)), cl.u32_ne_of_lt(Lg.St.next(st), Lg.St.next(st), hlt)),
            +hf => hf),
        +hnz =>
          %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hnz) : {K.Mem(L, Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free()))) == False{} : Bool}
          +f = Lg.St.reg(st, Mc.R.free())
          cl.free_nz_elim(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), f, F, hnz, ef, {K.Mem(L, f) == False{} : Bool},
            +k => +en => +F1 => +htg => +er => +eF =>
              K.bool.case(K.Mem(L, f), {K.Mem(L, f) == False{} : Bool},
                +hml =>
                  +hmf = cl.nodup_app_disj(L, F, f, hnd, hml)
                  +hmf2 = Equal.trans(Bool, K.Mem(Con{f, F1}, f), K.Mem(F, f), False{},
                    Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, f), Con{f, F1}, F, eF), hmf)
                  K.bool.tf2({K.Mem(L, f) == False{} : Bool}, K.Mem(Con{f, F1}, f),
                    K.bool.or_l(U32.is_eq(f, f), K.Mem(F1, f), cl.u32_eq_refl(f)), hmf2),
                +hf => hf))))

def cl.alloc_cell_ge_fi(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {Hp.Part(x, st, L) == True{} : Bool}, +hfix: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_le(Hp.Cx.fi(x), R.Alloc.cell(st)) == True{} : Bool}:
  cl.part_elim(x, st, L, hp, {U32.is_le(Hp.Cx.fi(x), R.Alloc.cell(st)) == True{} : Bool},
    +F => +ef => +hnd => +hown => +hlen =>
      cl.fix_elim(x, st, hfix, {U32.is_le(Hp.Cx.fi(x), R.Alloc.cell(st)) == True{} : Bool},
        +_ => +_ => +_ => +_ => +hfinx => +_ => +_ => +_ => +_ => +_ =>
          K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
            {U32.is_le(Hp.Cx.fi(x), Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), Lg.St.next(st), Lg.St.reg(st, Mc.R.free()))) == True{} : Bool},
            +hz =>
              %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, hz) :
                {U32.is_le(Hp.Cx.fi(x), Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free()))) == True{} : Bool}
              hfinx,
            +hnz =>
              %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hnz) :
                {U32.is_le(Hp.Cx.fi(x), Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free()))) == True{} : Bool}
              +f = Lg.St.reg(st, Mc.R.free())
              cl.free_nz_elim(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), f, F, hnz, ef, {U32.is_le(Hp.Cx.fi(x), f) == True{} : Bool},
                +k => +en => +F1 => +htg => +er => +eF =>
                  +ho = cl.all_own_mem(F, x, st, f, cl.all_own_app_r(L, F, x, st, hown),
                    Equal.trans(Bool, K.Mem(F, f), K.Mem(Con{f, F1}, f), True{},
                      Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, f), F, Con{f, F1}, Equal.sym(List<&2, U32>, Con{f, F1}, F, eF)),
                      K.bool.or_l(U32.is_eq(f, f), K.Mem(F1, f), cl.u32_eq_refl(f))))
                  K.bool.and_l(U32.is_le(Hp.Cx.fi(x), f), U32.is_lt(f, Lg.St.next(st)), ho)))))

# Cnt helpers for Call.frames
# ---------------------------

def cl.refs_remove(+L: List<&2, U32>, +m: Cr.Cir.Cells, +c: U32, +u: U32, +hm: {K.Mem(L, c) == True{} : Bool}) ->
  {Nat.add(Hp.V.occ(Hp.Ptrs(m, c), u), Hp.V.refs(cl.remove(L, c), m, u)) == Hp.V.refs(L, m, u) : Nat}:
  match L:
    case Nil{}:
      K.bool.ff({Nat.add(Hp.V.occ(Hp.Ptrs(m, c), u), 0n) == 0n : Nat}, hm)
    case Con{+a, +rest}:
      K.bool.case(U32.is_eq(a, c),
        {Nat.add(Hp.V.occ(Hp.Ptrs(m, c), u), Hp.V.refs(Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, cl.remove(rest, c)}), m, u)) ==
          Nat.add(Hp.V.occ(Hp.Ptrs(m, a), u), Hp.V.refs(rest, m, u)) : Nat},
        +he =>
          %Equal.sym(Bool, U32.is_eq(a, c), True{}, he) :
            {Nat.add(Hp.V.occ(Hp.Ptrs(m, c), u), Hp.V.refs(Bool.pick(List<&2, U32>, _, rest, Con{a, cl.remove(rest, c)}), m, u)) ==
              Nat.add(Hp.V.occ(Hp.Ptrs(m, a), u), Hp.V.refs(rest, m, u)) : Nat}
          %cl.u32_eq_ok(a, c, he) : {Nat.add(Hp.V.occ(Hp.Ptrs(m, _), u), Hp.V.refs(rest, m, u)) == Nat.add(Hp.V.occ(Hp.Ptrs(m, a), u), Hp.V.refs(rest, m, u)) : Nat}
          {==},
        +hf =>
          %Equal.sym(Bool, U32.is_eq(a, c), False{}, hf) :
            {Nat.add(Hp.V.occ(Hp.Ptrs(m, c), u), Hp.V.refs(Bool.pick(List<&2, U32>, _, rest, Con{a, cl.remove(rest, c)}), m, u)) ==
              Nat.add(Hp.V.occ(Hp.Ptrs(m, a), u), Hp.V.refs(rest, m, u)) : Nat}
          +hmr = cl.or_elim_f(U32.is_eq(a, c), K.Mem(rest, c), hf, hm)
          +ih = cl.refs_remove(rest, m, c, u, hmr)
          +oc = Hp.V.occ(Hp.Ptrs(m, c), u)
          +oa = Hp.V.occ(Hp.Ptrs(m, a), u)
          +rr = Hp.V.refs(cl.remove(rest, c), m, u)
          +e1 = Equal.trans(Nat, Nat.add(oc, Nat.add(oa, rr)), Nat.add(Nat.add(oc, oa), rr), Nat.add(Nat.add(oa, oc), rr),
            Equal.sym(Nat, Nat.add(Nat.add(oc, oa), rr), Nat.add(oc, Nat.add(oa, rr)), cl.add_assoc(oc, oa, rr)),
            Equal.cong(Nat, Nat, z => Nat.add(z, rr), Nat.add(oc, oa), Nat.add(oa, oc), cl.add_comm(oc, oa)))
          Equal.trans(Nat, Nat.add(oc, Nat.add(oa, rr)), Nat.add(oa, Nat.add(oc, rr)), Nat.add(oa, Hp.V.refs(rest, m, u)),
            Equal.trans(Nat, Nat.add(oc, Nat.add(oa, rr)), Nat.add(Nat.add(oa, oc), rr), Nat.add(oa, Nat.add(oc, rr)), e1, cl.add_assoc(oa, oc, rr)),
            Equal.cong(Nat, Nat, z => Nat.add(oa, z), Nat.add(oc, rr), Hp.V.refs(rest, m, u), ih)))

def cl.cf_refs_eq_rem(xs: List<&2, U32>, +st: Cr.Cir.State, +c: U32, +hfr: U32, +t_c: U32, +u: U32,
  +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +hnc: {K.Mem(xs, c) == False{} : Bool}, +hnp: {K.Mem(xs, R.Alloc.cell(st)) == False{} : Bool}) ->
  {Hp.V.refs(xs, Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), u) == Hp.V.refs(xs, Lg.St.cells(st), u) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +hca = Equal.trans(Bool, U32.is_eq(c, a), U32.is_eq(a, c), False{}, cl.u32_eq_sym(c, a), cl.or_fl(U32.is_eq(a, c), K.Mem(rest, c), hnc))
      +hpa = Equal.trans(Bool, U32.is_eq(R.Alloc.cell(st), a), U32.is_eq(a, R.Alloc.cell(st)), False{}, cl.u32_eq_sym(R.Alloc.cell(st), a), cl.or_fl(U32.is_eq(a, R.Alloc.cell(st)), K.Mem(rest, R.Alloc.cell(st)), hnp))
      +hncr = cl.or_fr(U32.is_eq(a, c), K.Mem(rest, c), hnc)
      +hnpr = cl.or_fr(U32.is_eq(a, R.Alloc.cell(st)), K.Mem(rest, R.Alloc.cell(st)), hnp)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c))
      +ecell = cl.cf_get_ne(st, c, hfr, t_c, a, hn, hca, hpa)
      +eptr = Equal.cong(Cr.Cir.Cell, List<&2, U32>, cell =>
        +mk = Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cell), Mc.F.build()), 0),
          U32.and(Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, cell), 63)), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, cell), 57344), 13n))),
          Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, cell), 63)))
        Hp.V.opt(U32.and(mk, 1), Cr.Cir.Cell.get(2n, cell), Hp.V.opt(U32.and(mk, 2), Cr.Cir.Cell.get(3n, cell), Hp.V.opt(U32.and(mk, 4), Cr.Cir.Cell.get(4n, cell), []))),
        Cr.Cir.Cells.get(m2, a), Cr.Cir.Cells.get(m, a), ecell)
      +erest = cl.cf_refs_eq_rem(rest, st, c, hfr, t_c, u, hn, hncr, hnpr)
      Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(m2, a), u), Hp.V.refs(rest, m2, u)),
        Nat.add(Hp.V.occ(Hp.Ptrs(m, a), u), Hp.V.refs(rest, m2, u)),
        Nat.add(Hp.V.occ(Hp.Ptrs(m, a), u), Hp.V.refs(rest, m, u)),
        Equal.cong(List<&2, U32>, Nat, z => Nat.add(Hp.V.occ(z, u), Hp.V.refs(rest, m2, u)), Hp.Ptrs(m2, a), Hp.Ptrs(m, a), eptr),
        Equal.cong(Nat, Nat, z => Nat.add(Hp.V.occ(Hp.Ptrs(m, a), u), z), Hp.V.refs(rest, m2, u), Hp.V.refs(rest, m, u), erest))

# Section 4c: Call.frames one-step preservation & loop proof
# ==========================================================

def cl.u32_is_le_nat(+a: U32, +b: U32) -> {U32.is_le(a, b) == Nat.is_le(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  K.bool.case(U32.is_le(a, b), {U32.is_le(a, b) == Nat.is_le(U32.to_nat(a), U32.to_nat(b)) : Bool},
    +ht => Equal.trans(Bool, U32.is_le(a, b), True{}, Nat.is_le(U32.to_nat(a), U32.to_nat(b)), ht,
      Equal.sym(Bool, Nat.is_le(U32.to_nat(a), U32.to_nat(b)), True{}, cl.u32_le_nat(a, b, ht))),
    +hf => K.bool.case(Nat.is_le(U32.to_nat(a), U32.to_nat(b)), {U32.is_le(a, b) == Nat.is_le(U32.to_nat(a), U32.to_nat(b)) : Bool},
      +hnt => K.bool.tf2({U32.is_le(a, b) == Nat.is_le(U32.to_nat(a), U32.to_nat(b)) : Bool}, U32.is_le(a, b), cl.nat_le_u32(a, b, hnt), hf),
      +hnf => Equal.trans(Bool, U32.is_le(a, b), False{}, Nat.is_le(U32.to_nat(a), U32.to_nat(b)), hf,
        Equal.sym(Bool, Nat.is_le(U32.to_nat(a), U32.to_nat(b)), False{}, hnf))))

def cl.u32_is_lt_nat(+a: U32, +b: U32) -> {U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  K.bool.case(U32.is_lt(a, b), {U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool},
    +ht => Equal.trans(Bool, U32.is_lt(a, b), True{}, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), ht,
      Equal.sym(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), True{}, cl.u32_lt_nat(a, b, ht))),
    +hf => K.bool.case(Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), {U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool},
      +hnt => K.bool.tf2({U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}, U32.is_lt(a, b), cl.nat_lt_u32(a, b, hnt), hf),
      +hnf => Equal.trans(Bool, U32.is_lt(a, b), False{}, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), hf,
        Equal.sym(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), False{}, hnf))))

def cl.u32_le_refl(+a: U32) -> {U32.is_le(a, a) == True{} : Bool}:
  cl.nat_le_u32(a, a, cl.le_refl(U32.to_nat(a)))

def cl.add_zero(+a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  N.add_zero(a)

def cl.add_succ_r(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 1n+b), 1n+Nat.add(p, b), cl.add_succ_r(p, b))

def cl.add_sub_cancel(+a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  cl.sub_add(a, b, h)

def cl.nat_le_refl(+a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  cl.le_refl(a)

def cl.nat_le_trans(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool}, +h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(a, c) == True{} : Bool}:
  cl.le_trans(a, b, c, h1, h2)

def cl.nat_le_max_l(+a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  cl.le_max_l(a, b)

def cl.nat_le_max_r(+a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  cl.le_max_r(a, b)

def cl.nat_le_of_lt(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  cl.le_of_lt(a, b, h)

def cl.nat_le_succ_r(+a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, 1n+b) == True{} : Bool}:
  cl.le_trans(a, b, 1n+b, h, cl.le_of_lt(b, 1n+b, cl.lt_of_le_succ(b, 1n+b, cl.le_refl(1n+b))))

def cl.nat_add_le_r(+c: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(c, a), Nat.add(c, b)) == True{} : Bool}:
  cl.le_add(c, c, a, b, cl.le_refl(c), h)

def cl.nat_eq_refl(a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      cl.nat_eq_refl(p)

def cl.some_inj(-A: Data, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  cl.some_eq(A, a, b, e)

def cl.mem_app_elim(+xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +h: {K.Mem(List.append(&2, U32, xs, ys), c) == True{} : Bool}, -G: Type,
  fl: @+hl: {K.Mem(xs, c) == True{} : Bool} -> G, fr: @+hr: {K.Mem(ys, c) == True{} : Bool} -> G) -> G:
  cl.or_elim(K.Mem(xs, c), K.Mem(ys, c), G,
    Equal.trans(Bool, K.Mem(xs, c) || K.Mem(ys, c), K.Mem(List.append(&2, U32, xs, ys), c), True{},
      Equal.sym(Bool, K.Mem(List.append(&2, U32, xs, ys), c), K.Mem(xs, c) || K.Mem(ys, c), cl.mem_app(xs, ys, c)), h), fl, fr)

def cl.mem_remove_in(xs: List<&2, U32>, +c: U32, +q: U32, +hm: {K.Mem(cl.remove(xs, c), q) == True{} : Bool}) ->
  {K.Mem(xs, q) == True{} : Bool}:
  match xs:
    case Nil{}:
      hm
    case Con{+a, +rest}:
      K.bool.case(U32.is_eq(a, c), {Bool.or(U32.is_eq(a, q), K.Mem(rest, q)) == True{} : Bool},
        +he =>
          +hr = {(%he : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{a, cl.remove(rest, c)}), q) == True{} : Bool}; hm) : {K.Mem(rest, q) == True{} : Bool}}
          K.bool.or_r(U32.is_eq(a, q), K.Mem(rest, q), hr),
        +hf =>
          +hr = {(%hf : {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{a, cl.remove(rest, c)}), q) == True{} : Bool}; hm) :
            {Bool.or(U32.is_eq(a, q), K.Mem(cl.remove(rest, c), q)) == True{} : Bool}}
          cl.or_elim(U32.is_eq(a, q), K.Mem(cl.remove(rest, c), q), {Bool.or(U32.is_eq(a, q), K.Mem(rest, q)) == True{} : Bool}, hr,
            +ha => K.bool.or_l(U32.is_eq(a, q), K.Mem(rest, q), ha),
            +hrest => K.bool.or_r(U32.is_eq(a, q), K.Mem(rest, q), cl.mem_remove_in(rest, c, q, hrest))))

def cl.mem_remove_ne(+xs: List<&2, U32>, +c: U32, +y: U32, +hne: {U32.is_eq(c, y) == False{} : Bool},
  +hm: {K.Mem(xs, y) == True{} : Bool}) -> {K.Mem(cl.remove(xs, c), y) == True{} : Bool}:
  Equal.trans(Bool, K.Mem(cl.remove(xs, c), y), K.Mem(xs, y), True{}, cl.remove_mem_ne(xs, c, y, hne), hm)

def cl.mem_remove_self(+xs: List<&2, U32>, +c: U32, +hnd: {Hp.V.nodup(xs) == True{} : Bool}) ->
  {K.Mem(cl.remove(xs, c), c) == False{} : Bool}:
  cl.remove_mem_self(xs, c, hnd)

def cl.nodup_remove(+xs: List<&2, U32>, +c: U32, +hnd: {Hp.V.nodup(xs) == True{} : Bool}) ->
  {Hp.V.nodup(cl.remove(xs, c)) == True{} : Bool}:
  cl.remove_nodup(xs, c, hnd)

def cl.same_image(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}) -> {Lg.St.image(st2) == Lg.St.image(st) : U32}:
  cl.and7_e(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)),
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), hs, {Lg.St.image(st2) == Lg.St.image(st) : U32},
    +_ => +_ => +_ => +_ => +him => +_ => +_ => cl.u32_eq_ok(Lg.St.image(st2), Lg.St.image(st), him))

def cl.same_outn(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}) -> {Lg.St.outn(st2) == Lg.St.outn(st) : U32}:
  cl.and7_e(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)),
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), hs, {Lg.St.outn(st2) == Lg.St.outn(st) : U32},
    +_ => +_ => +_ => +_ => +_ => +hon => +_ => cl.u32_eq_ok(Lg.St.outn(st2), Lg.St.outn(st), hon))

def cl.same_out(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}) -> {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>}:
  cl.and7_e(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)),
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), hs, {Lg.St.out(st2) == Lg.St.out(st) : List<&2, Word(8n)>},
    +_ => +_ => +_ => +_ => +_ => +_ => +ho => cl.name_eq_ok(Lg.St.out(st2), Lg.St.out(st), ho))

def cl.u32_le_of_lt(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(a, b), Nat.is_le(U32.to_nat(a), U32.to_nat(b)), cl.u32_is_le_nat(a, b)) : {_ == True{} : Bool}
  +hlt = Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), True{},
    Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), cl.u32_is_lt_nat(a, b)), h)
  cl.nat_le_of_lt(U32.to_nat(a), U32.to_nat(b), hlt)

def cl.mem_app_l(+xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32, +h: {K.Mem(xs, c) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, xs, ys), c) == True{} : Bool}:
  %Equal.sym(Bool, K.Mem(List.append(&2, U32, xs, ys), c), K.Mem(xs, c) || K.Mem(ys, c), cl.mem_app(xs, ys, c)) : {_ == True{} : Bool}
  K.bool.or_l(K.Mem(xs, c), K.Mem(ys, c), h)

def cl.mem_app_r(+xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32, +h: {K.Mem(ys, c) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, xs, ys), c) == True{} : Bool}:
  %Equal.sym(Bool, K.Mem(List.append(&2, U32, xs, ys), c), K.Mem(xs, c) || K.Mem(ys, c), cl.mem_app(xs, ys, c)) : {_ == True{} : Bool}
  K.bool.or_r(K.Mem(xs, c), K.Mem(ys, c), h)

def cl.mem_app_fl(+xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +h: {K.Mem(List.append(&2, U32, xs, ys), c) == False{} : Bool}) -> {K.Mem(xs, c) == False{} : Bool}:
  cl.or_fl(K.Mem(xs, c), K.Mem(ys, c), Equal.trans(Bool, K.Mem(xs, c) || K.Mem(ys, c), K.Mem(List.append(&2, U32, xs, ys), c), False{},
    Equal.sym(Bool, K.Mem(List.append(&2, U32, xs, ys), c), K.Mem(xs, c) || K.Mem(ys, c), cl.mem_app(xs, ys, c)), h))

def cl.mem_app_fr(+xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +h: {K.Mem(List.append(&2, U32, xs, ys), c) == False{} : Bool}) -> {K.Mem(ys, c) == False{} : Bool}:
  cl.or_fr(K.Mem(xs, c), K.Mem(ys, c), Equal.trans(Bool, K.Mem(xs, c) || K.Mem(ys, c), K.Mem(List.append(&2, U32, xs, ys), c), False{},
    Equal.sym(Bool, K.Mem(List.append(&2, U32, xs, ys), c), K.Mem(xs, c) || K.Mem(ys, c), cl.mem_app(xs, ys, c)), h))

def cl.fk_is_rwt(k: A.FK) -> Bool:
  match k:
    case A.FK.rwt{}:
      True{}
    case _:
      False{}

def cl.img_put_ok(+x: Hp.Cx, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell,
  +himg: {Hp.ImgOK(x, m) == True{} : Bool}, +hgt: {U32.is_lt(Hp.Cx.im(x), o) == True{} : Bool}) ->
  {Hp.ImgOK(x, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool}:
  I.img.frame(x, m, Cr.Cir.Cells.set(m, o, v), himg, I.img.put(x, m, o, v, hgt))

def cl.v_all_in_mem(ps: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +q: U32,
  +ha: {Hp.V.all.in(ps, x, st, L) == True{} : Bool}, +hm: {K.Mem(ps, q) == True{} : Bool}) ->
  {Hp.V.in(x, st, L, q) == True{} : Bool}:
  match ps:
    case Nil{}:
      K.bool.ff({Hp.V.in(x, st, L, q) == True{} : Bool}, hm)
    case Con{+a, +rest}:
      +h1 = K.bool.and_l(Hp.V.in(x, st, L, a), Hp.V.all.in(rest, x, st, L), ha)
      +h2 = K.bool.and_r(Hp.V.in(x, st, L, a), Hp.V.all.in(rest, x, st, L), ha)
      cl.or_elim(U32.is_eq(a, q), K.Mem(rest, q), {Hp.V.in(x, st, L, q) == True{} : Bool}, hm,
        +he => (%cl.u32_eq_ok(a, q, he) : {Hp.V.in(x, st, L, _) == True{} : Bool}; h1),
        +hmr => cl.v_all_in_mem(rest, x, st, L, q, h2, hmr))

def cl.v_all_in_app_l(+xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(xs, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.and_i(Hp.V.in(x, st, L, a), Hp.V.all.in(rest, x, st, L),
        K.bool.and_l(Hp.V.in(x, st, L, a), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h),
        cl.v_all_in_app_l(rest, ys, x, st, L, K.bool.and_r(Hp.V.in(x, st, L, a), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h)))

def cl.v_all_in_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(ys, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+a, +rest}:
      cl.v_all_in_app_r(rest, ys, x, st, L, K.bool.and_r(Hp.V.in(x, st, L, a), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h))

def cl.v_all_in_app_i(+xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hx: {Hp.V.all.in(xs, x, st, L) == True{} : Bool}, +hy: {Hp.V.all.in(ys, x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+a, +rest}:
      K.bool.and_i(Hp.V.in(x, st, L, a), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L),
        K.bool.and_l(Hp.V.in(x, st, L, a), Hp.V.all.in(rest, x, st, L), hx),
        cl.v_all_in_app_i(rest, ys, x, st, L, K.bool.and_r(Hp.V.in(x, st, L, a), Hp.V.all.in(rest, x, st, L), hx), hy))

def cl.v_in_own_mem(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool}, +hge: {U32.is_le(Hp.Cx.fi(x), c) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool}) -> {K.Mem(L, c) == True{} : Bool}:
  cl.fix_elim(x, st, hfix, {K.Mem(L, c) == True{} : Bool},
    +_ => +_ => +_ => +himfi => +_ => +_ => +_ => +_ => +_ => +_ =>
      cl.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {K.Mem(L, c) == True{} : Bool}, hin,
        +hm => hm,
        +himg =>
          +h12 = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), himg)
          +hle = K.bool.and_r(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), h12)
          +hlt = cl.u32_lt_le(Hp.Cx.im(x), Hp.Cx.fi(x), c, himfi, hge)
          +hll = cl.u32_lt_le(Hp.Cx.im(x), c, Hp.Cx.im(x), hlt, hle)
          K.bool.tf2({K.Mem(L, c) == True{} : Bool}, U32.is_eq(Hp.Cx.im(x), Hp.Cx.im(x)),
            cl.u32_eq_refl(Hp.Cx.im(x)), cl.u32_ne_of_lt(Hp.Cx.im(x), Hp.Cx.im(x), hll))))

def cl.cf_c_in_L(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +c: U32, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +rest: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{c, Con{A.Ag{q, k, t}, rest}}, chs}) == True{} : Bool}) ->
  {K.Mem(L, c) == True{} : Bool}:
  +ag = {A.Ag{q, k, t} : A.Ag}
  +chs0 = {Con{Hp.Ch{c, Con{ag, rest}}, chs} : List<&2, Hp.Ch>}
  cl.h_elim(x, st, L, rs, fs, chs0, hs, {K.Mem(L, c) == True{} : Bool},
    +hroom => +_ => +_ => +_ => +_ => +hchs => +hcov =>
      +hfix = cl.h_fix(x, st, L, rs, fs, chs0, hs)
      +hcov12 = K.bool.and_l(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs0)) && Hp.V.all.in(Hp.V.held(st, rs, fs, chs0), x, st, L),
        Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov)
      +hall_in = K.bool.and_r(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs0)), Hp.V.all.in(Hp.V.held(st, rs, fs, chs0), x, st, L), hcov12)
      +hchs_in = cl.v_all_in_app_r(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs0, st), x, st, L,
        cl.v_all_in_app_r(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs0, st)), x, st, L, hall_in))
      +hin_c = K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st),
          Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c))), Hp.Chs.cells(chs, st)), x, st, L), hchs_in)
      cl.chs_head_elim(x, st, c, q, k, t, rest, chs, hchs, {K.Mem(L, c) == True{} : Bool},
        +hown => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ =>
          cl.v_in_own_mem(x, st, L, c, hfix, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown), hin_c)))

def cl.cf_c_ne_p(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hpart: {Hp.Part(x, st, L) == True{} : Bool}, +hm: {K.Mem(L, c) == True{} : Bool}) ->
  {U32.is_eq(c, R.Alloc.cell(st)) == False{} : Bool}:
  +hnp = cl.alloc_cell_not_in_L(x, st, L, hpart)
  K.bool.case(U32.is_eq(c, R.Alloc.cell(st)), {U32.is_eq(c, R.Alloc.cell(st)) == False{} : Bool},
    +he =>
      +hmp = {(%cl.u32_eq_ok(c, R.Alloc.cell(st), he) : {K.Mem(L, _) == True{} : Bool}; hm) : {K.Mem(L, R.Alloc.cell(st)) == True{} : Bool}}
      K.bool.tf2({U32.is_eq(c, R.Alloc.cell(st)) == False{} : Bool}, K.Mem(L, R.Alloc.cell(st)), hmp, hnp),
    +hf => hf)

def cl.u32_le_inc_of_le214(+a: U32, +h: {U32.is_le(a, 214748364) == True{} : Bool}) ->
  {U32.is_le(a, U32.inc(a)) == True{} : Bool}:
  +en = cl.u32_inc_nat_214(a, h)
  %Equal.sym(Bool, U32.is_le(a, U32.inc(a)), Nat.is_le(U32.to_nat(a), U32.to_nat(U32.inc(a))), cl.u32_is_le_nat(a, U32.inc(a))) :
    {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), en) : {Nat.is_le(U32.to_nat(a), _) == True{} : Bool}
  cl.nat_le_succ_r(U32.to_nat(a), U32.to_nat(a), cl.nat_le_refl(U32.to_nat(a)))

def cl.u32_lt_inc_of_le214(+a: U32, +h: {U32.is_le(a, 214748364) == True{} : Bool}) ->
  {U32.is_lt(a, U32.inc(a)) == True{} : Bool}:
  cl.u32_lt_inc(a, h)

def cl.cf_end_next_ge(+st: Cr.Cir.State, +c: U32, +hfr: U32, +t_c: U32,
  +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}, +hle214: {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool}) ->
  {U32.is_le(Lg.St.next(st), Lg.St.next(cl.cf_st_end(st, c, hfr, t_c))) == True{} : Bool}:
  %Equal.sym(U32, Lg.St.next(cl.cf_st_end(st, c, hfr, t_c)),
    Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(st)), Lg.St.next(st)),
    cl.cf_end_next(st, c, hfr, t_c, hn)) : {U32.is_le(Lg.St.next(st), _) == True{} : Bool}
  K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
    {U32.is_le(Lg.St.next(st), Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(st)), Lg.St.next(st))) == True{} : Bool},
    +hz =>
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, hz) :
        {U32.is_le(Lg.St.next(st), Bool.pick(U32, _, U32.inc(Lg.St.next(st)), Lg.St.next(st))) == True{} : Bool}
      cl.u32_le_inc_of_le214(Lg.St.next(st), hle214),
    +hnz =>
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hnz) :
        {U32.is_le(Lg.St.next(st), Bool.pick(U32, _, U32.inc(Lg.St.next(st)), Lg.St.next(st))) == True{} : Bool}
      cl.u32_le_refl(Lg.St.next(st)))

def cl.cf_end_next_eq_s3(+st: Cr.Cir.State, +c: U32, +hfr: U32, +t_c: U32) ->
  {Lg.St.next(cl.cf_st_end(st, c, hfr, t_c)) == Lg.St.next(cl.cf_st3(st, c)) : U32}:
  +s2 = cl.cf_st2(st, c)
  +s3 = cl.cf_st3(st, c)
  +p = R.Alloc.cell(s2)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +s4 = Lg.St.store(s3, 0n, p, hfr)
  +s5 = Lg.St.store(s4, 1n, p, sp)
  +s6 = Lg.St.store(s5, 2n, p, t_c)
  +s7 = Lg.St.store(s6, 3n, p, 0)
  +s8 = Lg.St.set(s7, Mc.R.sp(), p)
  +s9 = Lg.St.store(s8, 0n, c, Mc.K.free())
  +s10 = Lg.St.store(s9, 1n, c, Lg.St.reg(s8, Mc.R.free()))
  +e10 = Equal.trans(U32, Lg.St.next(cl.cf_st_end(st, c, hfr, t_c)), Lg.St.next(s10), Lg.St.next(s8),
    Lg.next.set(s10, Mc.R.free(), c),
    Equal.trans(U32, Lg.St.next(s10), Lg.St.next(s9), Lg.St.next(s8),
      Lg.next.store(s9, 1n, c, Lg.St.reg(s8, Mc.R.free())), Lg.next.store(s8, 0n, c, Mc.K.free())))
  +e8 = Equal.trans(U32, Lg.St.next(s8), Lg.St.next(s5), Lg.St.next(s3),
    Equal.trans(U32, Lg.St.next(s8), Lg.St.next(s7), Lg.St.next(s5),
      Lg.next.set(s7, Mc.R.sp(), p),
      Equal.trans(U32, Lg.St.next(s7), Lg.St.next(s6), Lg.St.next(s5), Lg.next.store(s6, 3n, p, 0), Lg.next.store(s5, 2n, p, t_c))),
    Equal.trans(U32, Lg.St.next(s5), Lg.St.next(s4), Lg.St.next(s3), Lg.next.store(s4, 1n, p, sp), Lg.next.store(s3, 0n, p, hfr)))
  Equal.trans(U32, Lg.St.next(cl.cf_st_end(st, c, hfr, t_c)), Lg.St.next(s8), Lg.St.next(s3), e10, e8)

def cl.cf_step_fix(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +hfr: U32, +t_c: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +hown_c: {Hp.V.own(x, st, c) == True{} : Bool},
  +hnx214: {U32.is_le(Lg.St.next(cl.cf_st3(st, c)), 214748364) == True{} : Bool}) ->
  {Hp.Fix(x, cl.cf_st_end(st, c, hfr, t_c)) == True{} : Bool}:
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +st2 = cl.cf_st_end(st, c, hfr, t_c)
  +hsame = cl.cf_end_same(st, c, hfr, t_c)
  cl.fix_elim(x, st, hfix, {Hp.Fix(x, st2) == True{} : Bool},
    +himg => +eim => +efi => +himfi => +hfinx => +hle214 => +hnregs => +houtn => +hout => +hfr0 =>
      +p0 = R.Alloc.cell(st)
      +hge_p = cl.alloc_cell_ge_fi(x, st, L, hpart, hfix)
      +hge_c = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown_c)
      +hlt_c = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown_c)
      +hgt_p = cl.u32_lt_le(Hp.Cx.im(x), Hp.Cx.fi(x), p0, himfi, hge_p)
      +hgt_c = cl.u32_lt_le(Hp.Cx.im(x), Hp.Cx.fi(x), c, himfi, hge_c)
      +m0 = Cr.Cir.Cells.set(Lg.St.cells(st), p0, Cr.Cir.Cell.zero())
      +m1 = Cr.Cir.Cells.set(m0, p0, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m0, p0), hfr))
      +m2 = Cr.Cir.Cells.set(m1, p0, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, p0), Lg.St.reg(st, Mc.R.sp())))
      +m3 = Cr.Cir.Cells.set(m2, p0, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m2, p0), t_c))
      +m4 = cl.cells_store4(Lg.St.cells(st), p0, hfr, Lg.St.reg(st, Mc.R.sp()), t_c)
      +m5 = Cr.Cir.Cells.set(m4, c, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m4, c), Mc.K.free()))
      +m6 = Cr.Cir.Cells.set(m5, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st)))
      +hi0 = cl.img_put_ok(x, Lg.St.cells(st), p0, Cr.Cir.Cell.zero(), himg, hgt_p)
      +hi1 = cl.img_put_ok(x, m0, p0, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m0, p0), hfr), hi0, hgt_p)
      +hi2 = cl.img_put_ok(x, m1, p0, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, p0), Lg.St.reg(st, Mc.R.sp())), hi1, hgt_p)
      +hi3 = cl.img_put_ok(x, m2, p0, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m2, p0), t_c), hi2, hgt_p)
      +hi4 = cl.img_put_ok(x, m3, p0, Cr.Cir.Cell.set(3n, Cr.Cir.Cells.get(m3, p0), 0), hi3, hgt_p)
      +hi5 = cl.img_put_ok(x, m4, c, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m4, c), Mc.K.free()), hi4, hgt_c)
      +hi6 = cl.img_put_ok(x, m5, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st)), hi5, hgt_c)
      +himg2 = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), m6, cl.cf_cells_end_raw(st, c, hfr, t_c, hnregs)) : {Hp.ImgOK(x, _) == True{} : Bool}; hi6) :
        {Hp.ImgOK(x, Lg.St.cells(st2)) == True{} : Bool}}
      +eim_s = cl.same_image(st, st2, Mv.Call.frames.scr(), hsame)
      +efi_s = cl.same_first(st, st2, Mv.Call.frames.scr(), hsame)
      +eoutn_s = cl.same_outn(st, st2, Mv.Call.frames.scr(), hsame)
      +eout_s = cl.same_out(st, st2, Mv.Call.frames.scr(), hsame)
      +eim2 = Equal.trans(U32, Hp.Cx.im(x), Lg.St.image(st), Lg.St.image(st2), eim, Equal.sym(U32, Lg.St.image(st2), Lg.St.image(st), eim_s))
      +efi2 = Equal.trans(U32, Hp.Cx.fi(x), Lg.St.first(st), Lg.St.first(st2), efi, Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), efi_s))
      +hnx_ge = cl.cf_end_next_ge(st, c, hfr, t_c, hnregs, hle214)
      +hfinx2 = cl.u32_le_trans(Hp.Cx.fi(x), Lg.St.next(st), Lg.St.next(st2), hfinx, hnx_ge)
      +hle214_2 = {(%Equal.sym(U32, Lg.St.next(st2), Lg.St.next(cl.cf_st3(st, c)), cl.cf_end_next_eq_s3(st, c, hfr, t_c)) : {U32.is_le(_, 214748364) == True{} : Bool}; hnx214) :
        {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}}
      +hnregs2 = Equal.trans(Nat, Lg.St.nregs(st2), Lg.St.nregs(st), Mc.Mach.regs(), cl.cf_end_nregs(st, c, hfr, t_c), hnregs)
      +houtn2 = {(%Equal.sym(U32, Lg.St.outn(st2), Lg.St.outn(st), eoutn_s) : {U32.is_zero(_) == True{} : Bool}; houtn) : {U32.is_zero(Lg.St.outn(st2)) == True{} : Bool}}
      +hout2 = {(%Equal.sym(List<&2, Word(8n)>, Lg.St.out(st2), Lg.St.out(st), eout_s) : {Hp.V.no_out(_) == True{} : Bool}; hout) : {Hp.V.no_out(Lg.St.out(st2)) == True{} : Bool}}
      cl.cf_end_regs(st, c, hfr, t_c, hnregs, {Hp.Fix(x, st2) == True{} : Bool},
        +_ => +_ => +hfr_reg =>
          +efree = cl.reg_val(st2, Mc.R.free(), c, hfr_reg)
          +hcell_c = K.bool.or_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st2)), U32.is_le(Lg.St.first(st2), c) && U32.is_lt(c, Lg.St.next(st2)),
            K.bool.and_i(U32.is_le(Lg.St.first(st2), c), U32.is_lt(c, Lg.St.next(st2)),
              {(%efi2 : {U32.is_le(_, c) == True{} : Bool}; hge_c) : {U32.is_le(Lg.St.first(st2), c) == True{} : Bool}},
              cl.u32_lt_le(c, Lg.St.next(st), Lg.St.next(st2), hlt_c, hnx_ge)))
          +hfree_ok = K.bool.or_r(U32.is_zero(Lg.St.reg(st2, Mc.R.free())),
            Cr.Cir.is_cell(Lg.St.reg(st2, Mc.R.free()), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
            {(%Equal.sym(U32, Lg.St.reg(st2, Mc.R.free()), c, efree) : {Cr.Cir.is_cell(_, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) == True{} : Bool}; hcell_c) :
              {Cr.Cir.is_cell(Lg.St.reg(st2, Mc.R.free()), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) == True{} : Bool}})
          cl.fix_intro(x, st2, himg2, eim2, efi2, himfi, hfinx2, hle214_2, hnregs2, houtn2, hout2, hfree_ok)))

# Free-list preservation outside {c, p} for Call.frames
# -----------------------------------------------------

def cl.nat_pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def cl.cf_free_list_eq(+k: Nat, +st: Cr.Cir.State, +c: U32, +hfr: U32, +t_c: U32, +hd: U32, +F: List<&2, U32>,
  +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +hf: {Hp.Free.list(k, Lg.St.cells(st), hd) == Some{F} : Maybe<&2, List<&2, U32>>},
  +hnc: {K.Mem(F, c) == False{} : Bool}, +hnp: {K.Mem(F, R.Alloc.cell(st)) == False{} : Bool}) ->
  {Hp.Free.list(k, Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), hd) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match k:
    case 0n:
      hf
    case 1n+j:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c))
      K.bool.case(U32.is_zero(hd),
        {Hp.V.free.step(U32.is_zero(hd), U32.is_eq(Hp.Tg(m2, hd), Mc.K.free()), hd, Hp.Free.list(j, m2, Hp.Fd(1n, m2, hd))) == Some{F} : Maybe<&2, List<&2, U32>>},
        +hz =>
          +hf0 = {(%hz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, hd), Mc.K.free()), hd, Hp.Free.list(j, m, Hp.Fd(1n, m, hd))) == Some{F} : Maybe<&2, List<&2, U32>>}; hf) :
            {Some{[]} == Some{F} : Maybe<&2, List<&2, U32>>}}
          %Equal.sym(Bool, U32.is_zero(hd), True{}, hz) :
            {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m2, hd), Mc.K.free()), hd, Hp.Free.list(j, m2, Hp.Fd(1n, m2, hd))) == Some{F} : Maybe<&2, List<&2, U32>>}
          hf0,
        +hnz =>
          cl.free_nz_elim(1n+j, m, hd, F, hnz, hf,
            {Hp.V.free.step(U32.is_zero(hd), U32.is_eq(Hp.Tg(m2, hd), Mc.K.free()), hd, Hp.Free.list(j, m2, Hp.Fd(1n, m2, hd))) == Some{F} : Maybe<&2, List<&2, U32>>},
            +k2 => +en => +F1 => +htg => +er => +eF =>
              +ej = Equal.cong(Nat, Nat, cl.nat_pred, 1n+j, 1n+k2, en)
              +erj = {(%Equal.sym(Nat, j, k2, ej) : {Hp.Free.list(_, m, Hp.Fd(1n, m, hd)) == Some{F1} : Maybe<&2, List<&2, U32>>}; er) :
                {Hp.Free.list(j, m, Hp.Fd(1n, m, hd)) == Some{F1} : Maybe<&2, List<&2, U32>>}}
              +hnc0 = Equal.trans(Bool, K.Mem(Con{hd, F1}, c), K.Mem(F, c), False{}, Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, c), Con{hd, F1}, F, eF), hnc)
              +hnp0 = Equal.trans(Bool, K.Mem(Con{hd, F1}, R.Alloc.cell(st)), K.Mem(F, R.Alloc.cell(st)), False{},
                Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, R.Alloc.cell(st)), Con{hd, F1}, F, eF), hnp)
              +hchd = Equal.trans(Bool, U32.is_eq(c, hd), U32.is_eq(hd, c), False{}, cl.u32_eq_sym(c, hd), cl.or_fl(U32.is_eq(hd, c), K.Mem(F1, c), hnc0))
              +hphd = Equal.trans(Bool, U32.is_eq(R.Alloc.cell(st), hd), U32.is_eq(hd, R.Alloc.cell(st)), False{},
                cl.u32_eq_sym(R.Alloc.cell(st), hd), cl.or_fl(U32.is_eq(hd, R.Alloc.cell(st)), K.Mem(F1, R.Alloc.cell(st)), hnp0))
              +ecell = cl.cf_get_ne(st, c, hfr, t_c, hd, hn, hchd, hphd)
              +etg2 = Equal.trans(Bool, U32.is_eq(Hp.Tg(m2, hd), Mc.K.free()), U32.is_eq(Hp.Tg(m, hd), Mc.K.free()), True{},
                Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, z), 63), Mc.K.free()), Cr.Cir.Cells.get(m2, hd), Cr.Cir.Cells.get(m, hd), ecell), htg)
              +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, hd), Cr.Cir.Cells.get(m, hd), ecell)
              +ih = cl.cf_free_list_eq(j, st, c, hfr, t_c, Hp.Fd(1n, m, hd), F1, hn, erj,
                cl.or_fr(U32.is_eq(hd, c), K.Mem(F1, c), hnc0), cl.or_fr(U32.is_eq(hd, R.Alloc.cell(st)), K.Mem(F1, R.Alloc.cell(st)), hnp0))
              %Equal.sym(Bool, U32.is_zero(hd), False{}, hnz) :
                {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m2, hd), Mc.K.free()), hd, Hp.Free.list(j, m2, Hp.Fd(1n, m2, hd))) == Some{F} : Maybe<&2, List<&2, U32>>}
              %Equal.sym(Bool, U32.is_eq(Hp.Tg(m2, hd), Mc.K.free()), True{}, etg2) :
                {Hp.V.free.step(False{}, _, hd, Hp.Free.list(j, m2, Hp.Fd(1n, m2, hd))) == Some{F} : Maybe<&2, List<&2, U32>>}
              %Equal.sym(U32, Hp.Fd(1n, m2, hd), Hp.Fd(1n, m, hd), ef1) :
                {Hp.V.cons(hd, Hp.Free.list(j, m2, _)) == Some{F} : Maybe<&2, List<&2, U32>>}
              %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(j, m2, Hp.Fd(1n, m, hd)), Some{F1}, ih) :
                {Hp.V.cons(hd, _) == Some{F} : Maybe<&2, List<&2, U32>>}
              Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, Con{hd, F1}, F, eF)))

def cl.free_list_is_zero(n: Nat, +m: Cr.Cir.Cells, +f: U32, +hz: {U32.is_zero(f) == True{} : Bool}) ->
  {Hp.Free.list(n, m, f) == Some{[]} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      %Equal.sym(Bool, U32.is_zero(f), True{}, hz) :
        {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{[]} : Maybe<&2, List<&2, U32>>}
      {==}
    case 1n+j:
      %Equal.sym(Bool, U32.is_zero(f), True{}, hz) :
        {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), f, Hp.Free.list(j, m, Hp.Fd(1n, m, f))) == Some{[]} : Maybe<&2, List<&2, U32>>}
      {==}

def cl.nat_sub_succ_l(a: Nat, b: Nat, +h: {Nat.is_le(b, a) == True{} : Bool}) ->
  {Nat.sub(1n+a, b) == 1n+Nat.sub(a, b) : Nat}:
  match a b:
    case _ 0n:
      {==}
    case 0n 1n+q:
      K.bool.ff({Nat.sub(1n, 1n+q) == 1n+0n : Nat}, h)
    case 1n+p 1n+q:
      cl.nat_sub_succ_l(p, q, h)

def cl.imgok_im_le(+x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK(x, m) == True{} : Bool}) ->
  {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool}:
  +h1 = K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) &&
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book()), h)
  +h2 = K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), h1)
  K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)), Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m), h2)

def cl.cf_step_part(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +hfr: U32, +t_c: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +hown_c: {Hp.V.own(x, st, c) == True{} : Bool},
  +hmc: {K.Mem(L, c) == True{} : Bool}) ->
  {Hp.Part(x, cl.cf_st_end(st, c, hfr, t_c), Con{R.Alloc.cell(st), cl.remove(L, c)}) == True{} : Bool}:
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +st2 = cl.cf_st_end(st, c, hfr, t_c)
  +p0 = R.Alloc.cell(st)
  +L1 = {Con{p0, cl.remove(L, c)} : List<&2, U32>}
  +hnp = cl.alloc_cell_not_in_L(x, st, L, hpart)
  +hcnp = cl.cf_c_ne_p(x, st, L, c, hpart, hmc)
  +hpnc = Equal.trans(Bool, U32.is_eq(p0, c), U32.is_eq(c, p0), False{}, cl.u32_eq_sym(p0, c), hcnp)
  cl.fix_elim(x, st, hfix, {Hp.Part(x, st2, L1) == True{} : Bool},
    +himg => +eim => +efi => +himfi => +hfinx => +hle214 => +hnregs => +houtn => +hout => +hfr0 =>
      +himg_le = cl.imgok_im_le(x, Lg.St.cells(st), himg)
      +hge_c = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown_c)
      +hlt_c = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown_c)
      +hcz = cl.u32_nz_of_lt(0, c, cl.u32_lt_le(0, Hp.Cx.im(x), c, cl.u32_lt_le(0, 290, Hp.Cx.im(x), {==}, himg_le),
        cl.u32_le_trans(Hp.Cx.im(x), Hp.Cx.fi(x), c, cl.u32_le_of_lt(Hp.Cx.im(x), Hp.Cx.fi(x), himfi), hge_c)))
      +ef0_c = cl.cf_get_c_f0(st, c, hfr, t_c, hnregs)
      +ef1_c = cl.cf_get_c_f1(st, c, hfr, t_c, hnregs)
      +etg_c = Equal.trans(Bool, U32.is_eq(Hp.Tg(Lg.St.cells(st2), c), Mc.K.free()), U32.is_eq(U32.and(Mc.K.free(), 63), Mc.K.free()), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(U32.and(z, 63), Mc.K.free()), Hp.Fd(0n, Lg.St.cells(st2), c), Mc.K.free(), ef0_c), {==})
      +hnx_ge = cl.cf_end_next_ge(st, c, hfr, t_c, hnregs, hle214)
      cl.cf_end_regs(st, c, hfr, t_c, hnregs, {Hp.Part(x, st2, L1) == True{} : Bool},
        +_ => +_ => +hfr_reg =>
          +efree2 = cl.reg_val(st2, Mc.R.free(), c, hfr_reg)
          cl.part_elim(x, st, L, hpart, {Hp.Part(x, st2, L1) == True{} : Bool},
            +F => +ef => +hnd => +hown => +hlen =>
              +hnd_L = cl.nodup_app_l(L, F, hnd)
              +hown_L = cl.all_own_app_l(L, F, x, st, hown)
              +hown_L2 = cl.all_own_mono(L, x, st, st2, hnx_ge, hown_L)
              +hown_rem2 = cl.all_own_remove(L, c, x, st2, hown_L2)
              +hown_c2 = K.bool.and_i(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st2)), hge_c, cl.u32_lt_le(c, Lg.St.next(st), Lg.St.next(st2), hlt_c, hnx_ge))
              +hrem_nc = cl.mem_remove_self(L, c, hnd_L)
              +hrem_np = K.bool.case(K.Mem(cl.remove(L, c), p0), {K.Mem(cl.remove(L, c), p0) == False{} : Bool},
                +hm => K.bool.tf2({K.Mem(cl.remove(L, c), p0) == False{} : Bool}, K.Mem(L, p0), cl.mem_remove_in(L, c, p0, hm), hnp),
                +hf => hf)
              +erem_len = cl.remove_len(L, c, hmc)
              K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())), {Hp.Part(x, st2, L1) == True{} : Bool},
                +hz =>
                  +enx2 = Equal.trans(U32, Lg.St.next(st2), Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(st)), Lg.St.next(st)),
                    U32.inc(Lg.St.next(st)), cl.cf_end_next(st, c, hfr, t_c, hnregs),
                    Equal.cong(Bool, U32, b => Bool.pick(U32, b, U32.inc(Lg.St.next(st)), Lg.St.next(st)), U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, hz))
                  +enx2_n = Equal.trans(Nat, U32.to_nat(Lg.St.next(st2)), U32.to_nat(U32.inc(Lg.St.next(st))), 1n+U32.to_nat(Lg.St.next(st)),
                    Equal.cong(U32, Nat, U32.to_nat, Lg.St.next(st2), U32.inc(Lg.St.next(st)), enx2), cl.u32_inc_nat_214(Lg.St.next(st), hle214))
                  +ep0 = Equal.cong(Bool, U32, b => Bool.pick(U32, b, Lg.St.next(st), Lg.St.reg(st, Mc.R.free())), U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, hz)
                  +eaf = Equal.cong(Bool, U32, b => Bool.pick(U32, b, 0, Hp.Fd(1n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.free()))), U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, hz)
                  +ef1_0 = Equal.trans(U32, Hp.Fd(1n, Lg.St.cells(st2), c), R.Alloc.free(st), 0, ef1_c, eaf)
                  +eF_nil = cl.some_inj(List<&2, U32>, F, [], Equal.trans(Maybe<&2, List<&2, U32>>, Some{F}, Hp.V.free(st), Some{[]},
                    Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(st), Some{F}, ef),
                    cl.free_list_is_zero(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, Mc.R.free()), hz)))
                  +evfree2 = {(%Equal.sym(U32, Lg.St.reg(st2, Mc.R.free()), c, efree2) : {Hp.Free.list(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), _) == Some{[c]} : Maybe<&2, List<&2, U32>>};
                    (%Equal.sym(Nat, U32.to_nat(Lg.St.next(st2)), 1n+U32.to_nat(Lg.St.next(st)), enx2_n) : {Hp.Free.list(_, Lg.St.cells(st2), c) == Some{[c]} : Maybe<&2, List<&2, U32>>};
                    (%Equal.sym(Bool, U32.is_zero(c), False{}, hcz) : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(Lg.St.cells(st2), c), Mc.K.free()), c, Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st2), Hp.Fd(1n, Lg.St.cells(st2), c))) == Some{[c]} : Maybe<&2, List<&2, U32>>};
                    (%Equal.sym(Bool, U32.is_eq(Hp.Tg(Lg.St.cells(st2), c), Mc.K.free()), True{}, etg_c) : {Hp.V.free.step(False{}, _, c, Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st2), Hp.Fd(1n, Lg.St.cells(st2), c))) == Some{[c]} : Maybe<&2, List<&2, U32>>};
                    (%Equal.sym(U32, Hp.Fd(1n, Lg.St.cells(st2), c), 0, ef1_0) : {Hp.V.cons(c, Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st2), _)) == Some{[c]} : Maybe<&2, List<&2, U32>>};
                    (%Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st2), 0), Some{[]}, cl.free_list_zero(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st2))) : {Hp.V.cons(c, _) == Some{[c]} : Maybe<&2, List<&2, U32>>};
                    {==})))))) : {Hp.V.free(st2) == Some{[c]} : Maybe<&2, List<&2, U32>>}}
                  %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(st2), Some{[c]}, evfree2) : {Hp.Part.of(_, x, st2, L1) == True{} : Bool}
                  +all2 = List.append(&2, U32, L1, [c])
                  +hnd_r = cl.nodup_app_i(cl.remove(L, c), [c], cl.nodup_remove(L, c, hnd_L), {==},
                    cl.disj_u32_cons_r(cl.remove(L, c), c, [], hrem_nc, cl.disj_u32_nil_r(cl.remove(L, c))))
                  +hnp_rc = K.bool.case(K.Mem(List.append(&2, U32, cl.remove(L, c), [c]), p0),
                    {K.Mem(List.append(&2, U32, cl.remove(L, c), [c]), p0) == False{} : Bool},
                    +hm => cl.mem_app_elim(cl.remove(L, c), [c], p0, hm, {K.Mem(List.append(&2, U32, cl.remove(L, c), [c]), p0) == False{} : Bool},
                      +h1 => K.bool.tf2({K.Mem(List.append(&2, U32, cl.remove(L, c), [c]), p0) == False{} : Bool}, K.Mem(cl.remove(L, c), p0), h1, hrem_np),
                      +h2 => cl.or_elim(U32.is_eq(c, p0), False{}, {K.Mem(List.append(&2, U32, cl.remove(L, c), [c]), p0) == False{} : Bool}, h2,
                        +he => K.bool.tf2({K.Mem(List.append(&2, U32, cl.remove(L, c), [c]), p0) == False{} : Bool}, U32.is_eq(c, p0), he, hcnp),
                        +hf => K.bool.ff({K.Mem(List.append(&2, U32, cl.remove(L, c), [c]), p0) == False{} : Bool}, hf))),
                    +hf => hf)
                  +hnd2 = K.bool.and_i(Bool.not(K.Mem(List.append(&2, U32, cl.remove(L, c), [c]), p0)), Hp.V.nodup(List.append(&2, U32, cl.remove(L, c), [c])),
                    (%Equal.sym(Bool, K.Mem(List.append(&2, U32, cl.remove(L, c), [c]), p0), False{}, hnp_rc) : {Bool.not(_) == True{} : Bool}; {==}), hnd_r)
                  +hown_p0 = K.bool.and_i(U32.is_le(Hp.Cx.fi(x), p0), U32.is_lt(p0, Lg.St.next(st2)),
                    (%Equal.sym(U32, p0, Lg.St.next(st), ep0) : {U32.is_le(Hp.Cx.fi(x), _) == True{} : Bool}; hfinx),
                    (%Equal.sym(U32, p0, Lg.St.next(st), ep0) : {U32.is_lt(_, Lg.St.next(st2)) == True{} : Bool};
                    (%Equal.sym(U32, Lg.St.next(st2), U32.inc(Lg.St.next(st)), enx2) : {U32.is_lt(Lg.St.next(st), _) == True{} : Bool};
                    cl.u32_lt_inc_of_le214(Lg.St.next(st), hle214))))
                  +hown2 = K.bool.and_i(Hp.V.own(x, st2, p0), Hp.V.all.own(List.append(&2, U32, cl.remove(L, c), [c]), x, st2), hown_p0,
                    cl.all_own_app_i(cl.remove(L, c), [c], x, st2, hown_rem2, K.bool.and_i(Hp.V.own(x, st2, c), True{}, hown_c2, {==})))
                  +el_old = Equal.trans(Nat, List.length(&2, U32, L), List.length(&2, U32, List.append(&2, U32, L, F)),
                    Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
                    Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, L, F)), List.length(&2, U32, L),
                      Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, L, F)), List.length(&2, U32, List.append(&2, U32, L, [])), List.length(&2, U32, L),
                        Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, List.append(&2, U32, L, z)), F, [], eF_nil),
                        Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, L, [])), Nat.add(List.length(&2, U32, L), 0n), List.length(&2, U32, L),
                          cl.len_app(U32, L, []), cl.add_zero(List.length(&2, U32, L))))), hlen)
                  +el2 = Equal.trans(Nat, List.length(&2, U32, all2), 1n+Nat.add(List.length(&2, U32, cl.remove(L, c)), 1n),
                    Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))),
                    Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.append(&2, U32, cl.remove(L, c), [c])),
                      Nat.add(List.length(&2, U32, cl.remove(L, c)), 1n), cl.len_app(U32, cl.remove(L, c), [c])),
                    Equal.trans(Nat, 1n+Nat.add(List.length(&2, U32, cl.remove(L, c)), 1n), 1n+List.length(&2, U32, L),
                      Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))),
                      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(List.length(&2, U32, cl.remove(L, c)), 1n), List.length(&2, U32, L),
                        Equal.trans(Nat, Nat.add(List.length(&2, U32, cl.remove(L, c)), 1n), 1n+List.length(&2, U32, cl.remove(L, c)), List.length(&2, U32, L),
                          cl.add_comm(List.length(&2, U32, cl.remove(L, c)), 1n), erem_len)),
                      Equal.trans(Nat, 1n+List.length(&2, U32, L), 1n+Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
                        Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))),
                        Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), el_old),
                        Equal.trans(Nat, 1n+Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
                          Nat.sub(1n+U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
                          Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))),
                          Equal.sym(Nat, Nat.sub(1n+U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
                            1n+Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
                            cl.nat_sub_succ_l(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)),
                              Equal.trans(Bool, Nat.is_le(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st))), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), True{},
                                Equal.sym(Bool, U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), Nat.is_le(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st))), cl.u32_is_le_nat(Hp.Cx.fi(x), Lg.St.next(st))), hfinx))),
                          Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(Hp.Cx.fi(x))), 1n+U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st2)),
                            Equal.sym(Nat, U32.to_nat(Lg.St.next(st2)), 1n+U32.to_nat(Lg.St.next(st)), enx2_n))))))
                  K.bool.and_i(Hp.V.nodup(all2) && Hp.V.all.own(all2, x, st2),
                    Nat.is_eq(List.length(&2, U32, all2), Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))),
                    K.bool.and_i(Hp.V.nodup(all2), Hp.V.all.own(all2, x, st2), hnd2, hown2),
                    (%Equal.sym(Nat, List.length(&2, U32, all2), Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))), el2) :
                      {Nat.is_eq(_, Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool};
                    cl.nat_eq_refl(Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))))),
                +hnz =>
                  +f = Lg.St.reg(st, Mc.R.free())
                  +enx2 = Equal.trans(U32, Lg.St.next(st2), Bool.pick(U32, U32.is_zero(f), U32.inc(Lg.St.next(st)), Lg.St.next(st)),
                    Lg.St.next(st), cl.cf_end_next(st, c, hfr, t_c, hnregs),
                    Equal.cong(Bool, U32, b => Bool.pick(U32, b, U32.inc(Lg.St.next(st)), Lg.St.next(st)), U32.is_zero(f), False{}, hnz))
                  +ep0 = Equal.cong(Bool, U32, b => Bool.pick(U32, b, Lg.St.next(st), f), U32.is_zero(f), False{}, hnz)
                  +eaf = Equal.cong(Bool, U32, b => Bool.pick(U32, b, 0, Hp.Fd(1n, Lg.St.cells(st), f)), U32.is_zero(f), False{}, hnz)
                  +ef1_f = Equal.trans(U32, Hp.Fd(1n, Lg.St.cells(st2), c), R.Alloc.free(st), Hp.Fd(1n, Lg.St.cells(st), f), ef1_c, eaf)
                  cl.free_nz_elim(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), f, F, hnz, ef, {Hp.Part(x, st2, L1) == True{} : Bool},
                    +k_f => +en_f => +Ft => +_ => +er_f => +eF =>
                      +hnd_F = cl.nodup_app_r(L, F, hnd)
                      +hnd_fFt = {(%Equal.sym(List<&2, U32>, Con{f, Ft}, F, eF) : {Hp.V.nodup(_) == True{} : Bool}; hnd_F) : {Hp.V.nodup(Con{f, Ft}) == True{} : Bool}}
                      +hnf_Ft = K.bool.not_t(K.Mem(Ft, f), K.bool.and_l(Bool.not(K.Mem(Ft, f)), Hp.V.nodup(Ft), hnd_fFt))
                      +hnd_Ft = K.bool.and_r(Bool.not(K.Mem(Ft, f)), Hp.V.nodup(Ft), hnd_fFt)
                      +hnp_Ft = {(%Equal.sym(U32, p0, f, ep0) : {K.Mem(Ft, _) == False{} : Bool}; hnf_Ft) : {K.Mem(Ft, p0) == False{} : Bool}}
                      +hnc_F = cl.nodup_app_disj(L, F, c, hnd, hmc)
                      +hnc_fFt = Equal.trans(Bool, K.Mem(Con{f, Ft}, c), K.Mem(F, c), False{}, Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, c), Con{f, Ft}, F, eF), hnc_F)
                      +hnc_Ft = cl.or_fr(U32.is_eq(f, c), K.Mem(Ft, c), hnc_fFt)
                      +er2 = cl.cf_free_list_eq(k_f, st, c, hfr, t_c, Hp.Fd(1n, Lg.St.cells(st), f), Ft, hnregs, er_f, hnc_Ft, hnp_Ft)
                      +enx2_n = Equal.trans(Nat, U32.to_nat(Lg.St.next(st2)), U32.to_nat(Lg.St.next(st)), 1n+k_f,
                        Equal.cong(U32, Nat, U32.to_nat, Lg.St.next(st2), Lg.St.next(st), enx2), en_f)
                      +F1 = {Con{c, Ft} : List<&2, U32>}
                      +evfree2 = {(%Equal.sym(U32, Lg.St.reg(st2, Mc.R.free()), c, efree2) : {Hp.Free.list(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), _) == Some{F1} : Maybe<&2, List<&2, U32>>};
                        (%Equal.sym(Nat, U32.to_nat(Lg.St.next(st2)), 1n+k_f, enx2_n) : {Hp.Free.list(_, Lg.St.cells(st2), c) == Some{F1} : Maybe<&2, List<&2, U32>>};
                        (%Equal.sym(Bool, U32.is_zero(c), False{}, hcz) : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(Lg.St.cells(st2), c), Mc.K.free()), c, Hp.Free.list(k_f, Lg.St.cells(st2), Hp.Fd(1n, Lg.St.cells(st2), c))) == Some{F1} : Maybe<&2, List<&2, U32>>};
                        (%Equal.sym(Bool, U32.is_eq(Hp.Tg(Lg.St.cells(st2), c), Mc.K.free()), True{}, etg_c) : {Hp.V.free.step(False{}, _, c, Hp.Free.list(k_f, Lg.St.cells(st2), Hp.Fd(1n, Lg.St.cells(st2), c))) == Some{F1} : Maybe<&2, List<&2, U32>>};
                        (%Equal.sym(U32, Hp.Fd(1n, Lg.St.cells(st2), c), Hp.Fd(1n, Lg.St.cells(st), f), ef1_f) : {Hp.V.cons(c, Hp.Free.list(k_f, Lg.St.cells(st2), _)) == Some{F1} : Maybe<&2, List<&2, U32>>};
                        (%Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(k_f, Lg.St.cells(st2), Hp.Fd(1n, Lg.St.cells(st), f)), Some{Ft}, er2) : {Hp.V.cons(c, _) == Some{F1} : Maybe<&2, List<&2, U32>>};
                        {==})))))) : {Hp.V.free(st2) == Some{F1} : Maybe<&2, List<&2, U32>>}}
                      %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(st2), Some{F1}, evfree2) : {Hp.Part.of(_, x, st2, L1) == True{} : Bool}
                      +all2 = List.append(&2, U32, L1, F1)
                      +hnd_F1 = K.bool.and_i(Bool.not(K.Mem(Ft, c)), Hp.V.nodup(Ft),
                        (%Equal.sym(Bool, K.Mem(Ft, c), False{}, hnc_Ft) : {Bool.not(_) == True{} : Bool}; {==}), hnd_Ft)
                      +hd_LF = cl.disj_u32_of_nodup_app(L, F, hnd)
                      +hd_LfFt = {(%Equal.sym(List<&2, U32>, Con{f, Ft}, F, eF) : {cl.disj_u32(L, _) == True{} : Bool}; hd_LF) :
                        {cl.disj_u32(L, Con{f, Ft}) == True{} : Bool}}
                      +hnd_r = cl.nodup_app_i(cl.remove(L, c), F1, cl.nodup_remove(L, c, hnd_L), hnd_F1,
                        cl.disj_u32_cons_r(cl.remove(L, c), c, Ft, hrem_nc,
                          cl.disj_u32_remove_l(L, c, Ft, cl.disj_u32_tail_r(L, f, Ft, hd_LfFt))))
                      +hnp_r = K.bool.case(K.Mem(List.append(&2, U32, cl.remove(L, c), F1), p0),
                        {K.Mem(List.append(&2, U32, cl.remove(L, c), F1), p0) == False{} : Bool},
                        +hm => cl.mem_app_elim(cl.remove(L, c), F1, p0, hm, {K.Mem(List.append(&2, U32, cl.remove(L, c), F1), p0) == False{} : Bool},
                          +h1 => K.bool.tf2({K.Mem(List.append(&2, U32, cl.remove(L, c), F1), p0) == False{} : Bool}, K.Mem(cl.remove(L, c), p0), h1, hrem_np),
                          +h2 => cl.or_elim(U32.is_eq(c, p0), K.Mem(Ft, p0), {K.Mem(List.append(&2, U32, cl.remove(L, c), F1), p0) == False{} : Bool}, h2,
                            +he => K.bool.tf2({K.Mem(List.append(&2, U32, cl.remove(L, c), F1), p0) == False{} : Bool}, U32.is_eq(c, p0), he, hcnp),
                            +h3 => K.bool.tf2({K.Mem(List.append(&2, U32, cl.remove(L, c), F1), p0) == False{} : Bool}, K.Mem(Ft, p0), h3, hnp_Ft))),
                        +hf => hf)
                      +hnd2 = K.bool.and_i(Bool.not(K.Mem(List.append(&2, U32, cl.remove(L, c), F1), p0)), Hp.V.nodup(List.append(&2, U32, cl.remove(L, c), F1)),
                        (%Equal.sym(Bool, K.Mem(List.append(&2, U32, cl.remove(L, c), F1), p0), False{}, hnp_r) : {Bool.not(_) == True{} : Bool}; {==}), hnd_r)
                      +hown_F = cl.all_own_mono(F, x, st, st2, hnx_ge, cl.all_own_app_r(L, F, x, st, hown))
                      +hown_fFt = {(%Equal.sym(List<&2, U32>, Con{f, Ft}, F, eF) : {Hp.V.all.own(_, x, st2) == True{} : Bool}; hown_F) : {Hp.V.all.own(Con{f, Ft}, x, st2) == True{} : Bool}}
                      +hown_p0 = {(%Equal.sym(U32, p0, f, ep0) : {Hp.V.own(x, st2, _) == True{} : Bool};
                        K.bool.and_l(Hp.V.own(x, st2, f), Hp.V.all.own(Ft, x, st2), hown_fFt)) : {Hp.V.own(x, st2, p0) == True{} : Bool}}
                      +hown_Ft = K.bool.and_r(Hp.V.own(x, st2, f), Hp.V.all.own(Ft, x, st2), hown_fFt)
                      +hown2 = K.bool.and_i(Hp.V.own(x, st2, p0), Hp.V.all.own(List.append(&2, U32, cl.remove(L, c), F1), x, st2), hown_p0,
                        cl.all_own_app_i(cl.remove(L, c), F1, x, st2, hown_rem2, K.bool.and_i(Hp.V.own(x, st2, c), Hp.V.all.own(Ft, x, st2), hown_c2, hown_Ft)))
                      +eFlen = Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), Con{f, Ft}, F, eF)
                      +el_eq = Equal.trans(Nat, List.length(&2, U32, all2), 1n+Nat.add(List.length(&2, U32, cl.remove(L, c)), 1n+List.length(&2, U32, Ft)),
                        List.length(&2, U32, List.append(&2, U32, L, F)),
                        Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.append(&2, U32, cl.remove(L, c), F1)),
                          Nat.add(List.length(&2, U32, cl.remove(L, c)), 1n+List.length(&2, U32, Ft)), cl.len_app(U32, cl.remove(L, c), F1)),
                        Equal.trans(Nat, 1n+Nat.add(List.length(&2, U32, cl.remove(L, c)), 1n+List.length(&2, U32, Ft)),
                          Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)),
                          List.length(&2, U32, List.append(&2, U32, L, F)),
                          Equal.trans(Nat, Nat.add(1n+List.length(&2, U32, cl.remove(L, c)), 1n+List.length(&2, U32, Ft)),
                            Nat.add(List.length(&2, U32, L), 1n+List.length(&2, U32, Ft)),
                            Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)),
                            Equal.cong(Nat, Nat, z => Nat.add(z, 1n+List.length(&2, U32, Ft)), 1n+List.length(&2, U32, cl.remove(L, c)), List.length(&2, U32, L), erem_len),
                            Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, U32, L), z), 1n+List.length(&2, U32, Ft), List.length(&2, U32, F), eFlen)),
                          Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, L, F)), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), cl.len_app(U32, L, F))))
                      +el2 = Equal.trans(Nat, List.length(&2, U32, all2), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
                        Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))),
                        Equal.trans(Nat, List.length(&2, U32, all2), List.length(&2, U32, List.append(&2, U32, L, F)),
                          Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), el_eq, hlen),
                        Equal.cong(U32, Nat, z => Nat.sub(U32.to_nat(z), U32.to_nat(Hp.Cx.fi(x))), Lg.St.next(st), Lg.St.next(st2),
                          Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), enx2)))
                      K.bool.and_i(Hp.V.nodup(all2) && Hp.V.all.own(all2, x, st2),
                        Nat.is_eq(List.length(&2, U32, all2), Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))),
                        K.bool.and_i(Hp.V.nodup(all2), Hp.V.all.own(all2, x, st2), hnd2, hown2),
                        (%Equal.sym(Nat, List.length(&2, U32, all2), Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))), el2) :
                          {Nat.is_eq(_, Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool};
                        cl.nat_eq_refl(Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))))))))))

# Cnt preservation for Call.frames
# --------------------------------

def cl.cf_ptrs_p(+st: Cr.Cir.State, +c: U32, +q: Bk.Quan, +k: Bool, +t_c: U32,
  +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}, +hcnp: {U32.is_eq(c, R.Alloc.cell(st)) == False{} : Bool}) ->
  {Hp.Ptrs(Lg.St.cells(cl.cf_st_end(st, c, U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), t_c)), R.Alloc.cell(st)) == [t_c] : List<&2, U32>}:
  +hfr = U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0))
  +m2 = Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c))
  +p0 = R.Alloc.cell(st)
  +ecell = cl.cf_get_p(st, c, hfr, t_c, hn, hcnp)
  +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, p0), Cr.Cir.Cell{hfr, Lg.St.reg(st, Mc.R.sp()), t_c, 0, 0}, ecell)
  +ef2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m2, p0), Cr.Cir.Cell{hfr, Lg.St.reg(st, Mc.R.sp()), t_c, 0, 0}, ecell)
  +hnb = Equal.trans(Bool, Hp.Fl(m2, p0, Mc.F.build()), U32.is_ne(U32.and(hfr, 4096), 0), False{},
    Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, 4096), 0), Hp.Fd(0n, m2, p0), hfr, ef0), cl.hfr_build(q, k))
  +etg = Equal.trans(U32, Hp.Tg(m2, p0), U32.and(hfr, 63), 33,
    Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, p0), hfr, ef0), cl.hfr_tg(q, k))
  +emk = Equal.trans(U32, Hp.V.mask(m2, p0), Hs.Tbl.mask(Hp.Tg(m2, p0)), 1,
    cl.vmask_of_not_build(m2, p0, hnb),
    Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m2, p0), 33, etg))
  %Equal.sym(U32, Hp.V.mask(m2, p0), 1, emk) :
    {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m2, p0), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m2, p0), Hp.V.opt(U32.and(_, 4), Hp.Fd(4n, m2, p0), []))) == [t_c] : List<&2, U32>}
  Equal.cong(U32, List<&2, U32>, z => [z], Hp.Fd(2n, m2, p0), t_c, ef2)

def cl.cf_ptrs_c(+m: Cr.Cir.Cells, +c: U32, +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +etg: {Hp.Tg(m, c) == Mc.K.arg() : U32}) ->
  {Hp.Ptrs(m, c) == [Hp.Fd(2n, m, c)] : List<&2, U32>}:
  +emk = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), 1,
    cl.vmask_of_not_build(m, c, hnb),
    Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), Mc.K.arg(), etg))
  %Equal.sym(U32, Hp.V.mask(m, c), 1, emk) :
    {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(_, 4), Hp.Fd(4n, m, c), []))) == [Hp.Fd(2n, m, c)] : List<&2, U32>}
  {==}

def cl.cov_go_mem_bool(cs: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>, +q: U32,
  +hc: {Hp.Cov.go(cs, m, hs) == True{} : Bool}, +hm: {K.Mem(cs, q) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs, q)) && Hp.V.st.ok(m, q) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs, q)) && Hp.V.st.ok(m, q) == True{} : Bool}, hm)
    case Con{+a, +rest}:
      +p1 = Bool.not(Hp.Fl(m, a, Mc.F.build()))
      +p2 = Hp.Fl(m, a, Mc.F.static()) || K.Mem(hs, a)
      +p3 = Hp.V.st.ok(m, a)
      +h123 = K.bool.and_l(p1 && p2 && p3, Hp.Cov.go(rest, m, hs), hc)
      +hr = K.bool.and_r(p1 && p2 && p3, Hp.Cov.go(rest, m, hs), hc)
      cl.or_elim(U32.is_eq(a, q), K.Mem(rest, q),
        {Bool.not(Hp.Fl(m, q, Mc.F.build())) && (Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs, q)) && Hp.V.st.ok(m, q) == True{} : Bool}, hm,
        +he =>
          +eaq = cl.u32_eq_ok(a, q, he)
          %eaq : {Bool.not(Hp.Fl(m, _, Mc.F.build())) && (Hp.Fl(m, _, Mc.F.static()) || K.Mem(hs, _)) && Hp.V.st.ok(m, _) == True{} : Bool}
          h123,
        +hmr => cl.cov_go_mem_bool(rest, m, hs, q, hr, hmr))

def cl.cov_go_mem(cs: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>, +q: U32,
  +hc: {Hp.Cov.go(cs, m, hs) == True{} : Bool}, +hm: {K.Mem(cs, q) == True{} : Bool}, -G: Type,
  fn: @+hnb: {Hp.Fl(m, q, Mc.F.build()) == False{} : Bool} ->
      @+hsh: {Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs, q) == True{} : Bool} ->
      @+hst: {Hp.V.st.ok(m, q) == True{} : Bool} -> G) -> G:
  +h123 = cl.cov_go_mem_bool(cs, m, hs, q, hc, hm)
  +p1 = Bool.not(Hp.Fl(m, q, Mc.F.build()))
  +p2 = Hp.Fl(m, q, Mc.F.static()) || K.Mem(hs, q)
  +p3 = Hp.V.st.ok(m, q)
  +h12 = K.bool.and_l(p1 && p2, p3, h123)
  +h3 = K.bool.and_r(p1 && p2, p3, h123)
  +h1 = K.bool.and_l(p1, p2, h12)
  +h2 = K.bool.and_r(p1, p2, h12)
  fn(K.bool.not_t(Hp.Fl(m, q, Mc.F.build()), h1), h2, h3)

def cl.cnt_go_mem(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +q: U32,
  +hc: {Hp.Cnt.go(cs, m, L, rs) == True{} : Bool}, +hm: {K.Mem(cs, q) == True{} : Bool}) ->
  {Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))) == True{} : Bool}, hm)
    case Con{+a, +rest}:
      +ha = K.bool.and_l(Bool.not(Hp.V.counted(m, a)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, a)), Nat.add(Hp.V.refs(L, m, a), Hp.Rt.count(rs, a))),
        Hp.Cnt.go(rest, m, L, rs), hc)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, a)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, a)), Nat.add(Hp.V.refs(L, m, a), Hp.Rt.count(rs, a))),
        Hp.Cnt.go(rest, m, L, rs), hc)
      cl.or_elim(U32.is_eq(a, q), K.Mem(rest, q),
        {Bool.not(Hp.V.counted(m, q)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, q)), Nat.add(Hp.V.refs(L, m, q), Hp.Rt.count(rs, q))) == True{} : Bool}, hm,
        +he => (%cl.u32_eq_ok(a, q, he) : {Bool.not(Hp.V.counted(m, _)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, _)), Nat.add(Hp.V.refs(L, m, _), Hp.Rt.count(rs, _))) == True{} : Bool}; ha),
        +hmr => cl.cnt_go_mem(rest, m, L, rs, q, hr, hmr))

def cl.cf_cnt_go(cs: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +c: U32, +q: Bk.Quan, +k: Bool, +t_c: U32,
  +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}, +hcnp: {U32.is_eq(c, R.Alloc.cell(st)) == False{} : Bool},
  +hmc: {K.Mem(L, c) == True{} : Bool}, +hnb_c: {Hp.Fl(Lg.St.cells(st), c, Mc.F.build()) == False{} : Bool},
  +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32}, +et_c: {t_c == Hp.Fd(2n, Lg.St.cells(st), c) : U32},
  +hrem_nc: {K.Mem(cl.remove(L, c), c) == False{} : Bool}, +hrem_np: {K.Mem(cl.remove(L, c), R.Alloc.cell(st)) == False{} : Bool},
  +hcnt: {Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool},
  +hsub: {R.Live.sub(cs, L) == True{} : Bool},
  +hcs_nc: {K.Mem(cs, c) == False{} : Bool}, +hcs_np: {K.Mem(cs, R.Alloc.cell(st)) == False{} : Bool}) ->
  {Hp.Cnt.go(cs, Lg.St.cells(cl.cf_st_end(st, c, U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), t_c)),
    Con{R.Alloc.cell(st), cl.remove(L, c)}, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +hfr = U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0))
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c))
      +p0 = R.Alloc.cell(st)
      +L1 = {Con{p0, cl.remove(L, c)} : List<&2, U32>}
      +hma = K.bool.and_l(K.Mem(L, a), R.Live.sub(rest, L), hsub)
      +hsubr = K.bool.and_r(K.Mem(L, a), R.Live.sub(rest, L), hsub)
      +hca = Equal.trans(Bool, U32.is_eq(c, a), U32.is_eq(a, c), False{}, cl.u32_eq_sym(c, a), cl.or_fl(U32.is_eq(a, c), K.Mem(rest, c), hcs_nc))
      +hpa = Equal.trans(Bool, U32.is_eq(p0, a), U32.is_eq(a, p0), False{}, cl.u32_eq_sym(p0, a), cl.or_fl(U32.is_eq(a, p0), K.Mem(rest, p0), hcs_np))
      +ecell = cl.cf_get_ne(st, c, hfr, t_c, a, hn, hca, hpa)
      +ep_ptrs = Equal.trans(List<&2, U32>, Hp.Ptrs(m2, p0), [t_c], Hp.Ptrs(m, c),
        cl.cf_ptrs_p(st, c, q, k, t_c, hn, hcnp),
        Equal.trans(List<&2, U32>, [t_c], [Hp.Fd(2n, m, c)], Hp.Ptrs(m, c),
          Equal.cong(U32, List<&2, U32>, z => [z], t_c, Hp.Fd(2n, m, c), et_c),
          Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [Hp.Fd(2n, m, c)], cl.cf_ptrs_c(m, c, hnb_c, etg_c))))
      +erefs = Equal.trans(Nat, Hp.V.refs(L1, m2, a),
        Nat.add(Hp.V.occ(Hp.Ptrs(m, c), a), Hp.V.refs(cl.remove(L, c), m, a)), Hp.V.refs(L, m, a),
        Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(m2, p0), a), Hp.V.refs(cl.remove(L, c), m2, a)),
          Nat.add(Hp.V.occ(Hp.Ptrs(m, c), a), Hp.V.refs(cl.remove(L, c), m2, a)),
          Nat.add(Hp.V.occ(Hp.Ptrs(m, c), a), Hp.V.refs(cl.remove(L, c), m, a)),
          Equal.cong(List<&2, U32>, Nat, z => Nat.add(Hp.V.occ(z, a), Hp.V.refs(cl.remove(L, c), m2, a)), Hp.Ptrs(m2, p0), Hp.Ptrs(m, c), ep_ptrs),
          Equal.cong(Nat, Nat, z => Nat.add(Hp.V.occ(Hp.Ptrs(m, c), a), z), Hp.V.refs(cl.remove(L, c), m2, a), Hp.V.refs(cl.remove(L, c), m, a),
            cl.cf_refs_eq_rem(cl.remove(L, c), st, c, hfr, t_c, a, hn, hrem_nc, hrem_np))),
        cl.refs_remove(L, m, c, a, hmc))
      +ha0 = cl.cnt_go_mem(L, m, L, rs, a, hcnt, hma)
      +ha1 = {(%Equal.sym(Nat, Hp.V.refs(L1, m2, a), Hp.V.refs(L, m, a), erefs) :
        {Bool.not(Hp.V.counted(m, a)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, a)), Nat.add(_, Hp.Rt.count(rs, a))) == True{} : Bool}; ha0) :
        {Bool.not(Hp.V.counted(m, a)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, a)), Nat.add(Hp.V.refs(L1, m2, a), Hp.Rt.count(rs, a))) == True{} : Bool}}
      +ha2 = {(%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, a), Cr.Cir.Cells.get(m, a), ecell) :
        {Bool.not(U32.is_lt(U32.and(Cr.Cir.Cell.get(0n, _), 63), 19) && Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0)) &&
          Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.build()), 0))) ||
          Nat.is_eq(U32.to_nat(Cr.Cir.Cell.get(1n, _)), Nat.add(Hp.V.refs(L1, m2, a), Hp.Rt.count(rs, a))) == True{} : Bool}; ha1) :
        {Bool.not(Hp.V.counted(m2, a)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, a)), Nat.add(Hp.V.refs(L1, m2, a), Hp.Rt.count(rs, a))) == True{} : Bool}}
      K.bool.and_i(Bool.not(Hp.V.counted(m2, a)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, a)), Nat.add(Hp.V.refs(L1, m2, a), Hp.Rt.count(rs, a))),
        Hp.Cnt.go(rest, m2, L1, rs), ha2,
        cl.cf_cnt_go(rest, st, L, rs, c, q, k, t_c, hn, hcnp, hmc, hnb_c, etg_c, et_c, hrem_nc, hrem_np, hcnt, hsubr,
          cl.or_fr(U32.is_eq(a, c), K.Mem(rest, c), hcs_nc), cl.or_fr(U32.is_eq(a, p0), K.Mem(rest, p0), hcs_np)))

def cl.live_sub_remove(xs: List<&2, U32>, +L: List<&2, U32>, +c: U32,
  +hsub: {R.Live.sub(xs, L) == True{} : Bool}) -> {R.Live.sub(cl.remove(xs, c), L) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +ha = K.bool.and_l(K.Mem(L, a), R.Live.sub(rest, L), hsub)
      +hr = K.bool.and_r(K.Mem(L, a), R.Live.sub(rest, L), hsub)
      K.bool.case(U32.is_eq(a, c), {R.Live.sub(Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, cl.remove(rest, c)}), L) == True{} : Bool},
        +he => (%Equal.sym(Bool, U32.is_eq(a, c), True{}, he) : {R.Live.sub(Bool.pick(List<&2, U32>, _, rest, Con{a, cl.remove(rest, c)}), L) == True{} : Bool}; hr),
        +hf =>
          %Equal.sym(Bool, U32.is_eq(a, c), False{}, hf) : {R.Live.sub(Bool.pick(List<&2, U32>, _, rest, Con{a, cl.remove(rest, c)}), L) == True{} : Bool}
          K.bool.and_i(K.Mem(L, a), R.Live.sub(cl.remove(rest, c), L), ha, cl.live_sub_remove(rest, L, c, hr)))

def cl.live_sub_cons(xs: List<&2, U32>, +b: U32, +ys: List<&2, U32>,
  +h: {R.Live.sub(xs, ys) == True{} : Bool}) -> {R.Live.sub(xs, Con{b, ys}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.and_i(K.Mem(Con{b, ys}, a), R.Live.sub(rest, Con{b, ys}),
        K.bool.or_r(U32.is_eq(b, a), K.Mem(ys, a), K.bool.and_l(K.Mem(ys, a), R.Live.sub(rest, ys), h)),
        cl.live_sub_cons(rest, b, ys, K.bool.and_r(K.Mem(ys, a), R.Live.sub(rest, ys), h)))

def cl.live_sub_refl(xs: List<&2, U32>) -> {R.Live.sub(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.and_i(K.Mem(Con{a, rest}, a), R.Live.sub(rest, Con{a, rest}),
        K.bool.or_l(U32.is_eq(a, a), K.Mem(rest, a), cl.u32_eq_refl(a)),
        cl.live_sub_cons(rest, a, rest, cl.live_sub_refl(rest)))

def cl.cf_step_cnt(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +c: U32, +q: Bk.Quan, +k: Bool, +t_c: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +hcnt: {Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool},
  +hmc: {K.Mem(L, c) == True{} : Bool}, +hnb_c: {Hp.Fl(Lg.St.cells(st), c, Mc.F.build()) == False{} : Bool},
  +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32}, +et_c: {t_c == Hp.Fd(2n, Lg.St.cells(st), c) : U32}) ->
  {Hp.Cnt(Lg.St.cells(cl.cf_st_end(st, c, U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), t_c)),
    Con{R.Alloc.cell(st), cl.remove(L, c)}, rs) == True{} : Bool}:
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hn = cl.fix_nregs(x, st, hfix)
  +hfr = U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0))
  +m2 = Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c))
  +p0 = R.Alloc.cell(st)
  +L1 = {Con{p0, cl.remove(L, c)} : List<&2, U32>}
  +hcnp = cl.cf_c_ne_p(x, st, L, c, hpart, hmc)
  +hnp = cl.alloc_cell_not_in_L(x, st, L, hpart)
  +ecell_p = cl.cf_get_p(st, c, hfr, t_c, hn, hcnp)
  +ef0_p = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, p0), Cr.Cir.Cell{hfr, Lg.St.reg(st, Mc.R.sp()), t_c, 0, 0}, ecell_p)
  +etg_p = Equal.trans(U32, Hp.Tg(m2, p0), U32.and(hfr, 63), 33, Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, p0), hfr, ef0_p), cl.hfr_tg(q, k))
  +hnot_cnt_p = {(%Equal.sym(U32, Hp.Tg(m2, p0), 33, etg_p) :
    {Bool.not(U32.is_lt(_, 19) && Bool.not(Hp.Fl(m2, p0, Mc.F.static())) && Bool.not(Hp.Fl(m2, p0, Mc.F.build()))) == True{} : Bool}; {==}) :
    {Bool.not(Hp.V.counted(m2, p0)) == True{} : Bool}}
  cl.part_elim(x, st, L, hpart, {Hp.Cnt(m2, L1, rs) == True{} : Bool},
    +F => +_ => +hnd => +_ => +_ =>
      +hrem_nc = cl.mem_remove_self(L, c, cl.nodup_app_l(L, F, hnd))
      +hrem_np = K.bool.case(K.Mem(cl.remove(L, c), p0), {K.Mem(cl.remove(L, c), p0) == False{} : Bool},
        +hm => K.bool.tf2({K.Mem(cl.remove(L, c), p0) == False{} : Bool}, K.Mem(L, p0), cl.mem_remove_in(L, c, p0, hm), hnp),
        +hf => hf)
      K.bool.and_i(Bool.not(Hp.V.counted(m2, p0)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, p0)), Nat.add(Hp.V.refs(L1, m2, p0), Hp.Rt.count(rs, p0))),
        Hp.Cnt.go(cl.remove(L, c), m2, L1, rs),
        K.bool.or_l(Bool.not(Hp.V.counted(m2, p0)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, p0)), Nat.add(Hp.V.refs(L1, m2, p0), Hp.Rt.count(rs, p0))), hnot_cnt_p),
        cl.cf_cnt_go(cl.remove(L, c), st, L, rs, c, q, k, t_c, hn, hcnp, hmc, hnb_c, etg_c, et_c, hrem_nc, hrem_np, hcnt,
          cl.live_sub_remove(L, L, c, cl.live_sub_refl(L)), hrem_nc, hrem_np)))

# Every pointer of every live cell (or held cell) is either STATIC or Tg < 19,
# hence never equals c (which is non-static with Tg == K.arg == 42)
# ----------------------------------------------------------------------------

def cl.vheld_at_some(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.held.at(x, st, c, d, t) == True{} : Bool}) ->
  {Hp.V.at(x, st, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  cl.v_is_eq(Hp.V.at(x, st, c, d), t, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d), h))

def cl.vheld_at_rc(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.held.at(x, st, c, d, t) == True{} : Bool}) ->
  {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d) == True{} : Bool}:
  K.bool.and_r(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d), h)

def cl.rts_cells_ptr_lt19(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +l: U32, +q: U32,
  +hrts: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hl: {K.Mem(Hp.Rts.cells(rs, st), l) == True{} : Bool}, +hq: {K.Mem(Hp.Ptrs(Lg.St.cells(st), l), q) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(Lg.St.cells(st), q), 19) == True{} : Bool}:
  match rs:
    case Nil{}:
      K.bool.ff({U32.is_lt(Hp.Tg(Lg.St.cells(st), q), 19) == True{} : Bool}, hl)
    case Con{Hp.Rt{+r, +d, +t}, +rest}:
      +p1 = Hp.V.own(x, st, r) || Hp.V.img(x, Lg.St.cells(st), r)
      +p2 = Cr.Cir.is_cell(r, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +p3 = Hp.V.held.at(x, st, r, d, t)
      +h123 = K.bool.and_l(p1 && p2 && p3, Hp.Rts(rest, x, st), hrts)
      +hr = K.bool.and_r(p1 && p2 && p3, Hp.Rts(rest, x, st), hrts)
      +h3 = K.bool.and_r(p1 && p2, p3, h123)
      cl.mem_app_elim(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), r), Hp.Rts.cells(rest, st), l, hl,
        {U32.is_lt(Hp.Tg(Lg.St.cells(st), q), 19) == True{} : Bool},
        +hml => cl.vcells_ptrs_lt19(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), r, d, t, cl.vheld_at_some(x, st, r, d, t, h3), l, hml, q, hq),
        +hmr => cl.rts_cells_ptr_lt19(rest, x, st, l, q, hr, hmr, hq))

def cl.fk_tag_mask(kind: A.FK) -> {Hs.Tbl.mask(A.FK.tag(kind)) == Bool.pick(U32, cl.fk_is_rwt(kind), 3, 1) : U32}:
  match kind:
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

def cl.vframe_elim(+x: Hp.Cx, +st: Cr.Cir.State, +fc: U32, fr: A.AF,
  +hf: {Hp.V.frame(x, st, fc, fr) == True{} : Bool}, -G: Type,
  fn: @+kind: A.FK -> @+q: Bk.Quan -> @+k: Bool -> @+a: Bk.Term -> @+b: Bk.Term ->
      @+efr: {fr == A.AF{kind, q, k, a, b} : A.AF} ->
      @+hns: {Hp.Fl(Lg.St.cells(st), fc, Mc.F.static()) == False{} : Bool} ->
      @+etg: {Hp.Tg(Lg.St.cells(st), fc) == A.FK.tag(kind) : U32} ->
      @+eqn: {Hp.Qn(Lg.St.cells(st), fc) == Mc.Img.quan(q) : U32} ->
      @+ekn: {Hp.Fl(Lg.St.cells(st), fc, Mc.F.known()) == k : Bool} ->
      @+ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), fc), Hp.V.FK.depth(kind), a) == True{} : Bool} ->
      @+hb: {Hp.V.frame.b(kind, x, st, Hp.Fd(3n, Lg.St.cells(st), fc), b) == True{} : Bool} -> G) -> G:
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      +m = Lg.St.cells(st)
      +p1 = Bool.not(Hp.Fl(m, fc, Mc.F.static()))
      +p2 = U32.is_eq(Hp.Tg(m, fc), A.FK.tag(kind))
      +p3 = U32.is_eq(Hp.Qn(m, fc), Mc.Img.quan(q))
      +p4 = Hp.V.beq(Hp.Fl(m, fc, Mc.F.known()), k)
      +p5 = Hp.V.held.at(x, st, Hp.Fd(2n, m, fc), Hp.V.FK.depth(kind), a)
      +p6 = Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, fc), b)
      +h15 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, hf)
      +h6 = K.bool.and_r(p1 && p2 && p3 && p4 && p5, p6, hf)
      +h14 = K.bool.and_l(p1 && p2 && p3 && p4, p5, h15)
      +h5 = K.bool.and_r(p1 && p2 && p3 && p4, p5, h15)
      +h13 = K.bool.and_l(p1 && p2 && p3, p4, h14)
      +h4 = K.bool.and_r(p1 && p2 && p3, p4, h14)
      +h12 = K.bool.and_l(p1 && p2, p3, h13)
      +h3 = K.bool.and_r(p1 && p2, p3, h13)
      +h1 = K.bool.and_l(p1, p2, h12)
      +h2 = K.bool.and_r(p1, p2, h12)
      fn(kind, q, k, a, b, {==}, K.bool.not_t(Hp.Fl(m, fc, Mc.F.static()), h1),
        cl.u32_eq_ok(Hp.Tg(m, fc), A.FK.tag(kind), h2),
        cl.u32_eq_ok(Hp.Qn(m, fc), Mc.Img.quan(q), h3),
        cl.beq_eq(Hp.Fl(m, fc, Mc.F.known()), k, h4), h5, h6)

def cl.vframe_ptrs_pick(b: Bool, +a: U32, +c: U32, +d: U32) ->
  {Hp.V.opt(U32.and(Bool.pick(U32, b, 3, 1), 1), a, Hp.V.opt(U32.and(Bool.pick(U32, b, 3, 1), 2), c, Hp.V.opt(U32.and(Bool.pick(U32, b, 3, 1), 4), d, []))) ==
    Bool.pick(List<&2, U32>, b, [a, c], [a]) : List<&2, U32>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cl.vframe_ptrs_eq(+x: Hp.Cx, +st: Cr.Cir.State, +fc: U32, +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +hnb: {Hp.Fl(Lg.St.cells(st), fc, Mc.F.build()) == False{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(st), fc) == A.FK.tag(kind) : U32}) ->
  {Hp.Ptrs(Lg.St.cells(st), fc) == Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, Lg.St.cells(st), fc), Hp.Fd(3n, Lg.St.cells(st), fc)], [Hp.Fd(2n, Lg.St.cells(st), fc)]) : List<&2, U32>}:
  +m = Lg.St.cells(st)
  +emk = Equal.trans(U32, Hp.V.mask(m, fc), Hs.Tbl.mask(Hp.Tg(m, fc)), Bool.pick(U32, cl.fk_is_rwt(kind), 3, 1),
    cl.vmask_of_not_build(m, fc, hnb),
    Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m, fc)), Hs.Tbl.mask(A.FK.tag(kind)), Bool.pick(U32, cl.fk_is_rwt(kind), 3, 1),
      Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, fc), A.FK.tag(kind), etg), cl.fk_tag_mask(kind)))
  %Equal.sym(U32, Hp.V.mask(m, fc), Bool.pick(U32, cl.fk_is_rwt(kind), 3, 1), emk) :
    {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, fc), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, fc), Hp.V.opt(U32.and(_, 4), Hp.Fd(4n, m, fc), []))) ==
      Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, m, fc), Hp.Fd(3n, m, fc)], [Hp.Fd(2n, m, fc)]) : List<&2, U32>}
  cl.vframe_ptrs_pick(cl.fk_is_rwt(kind), Hp.Fd(2n, m, fc), Hp.Fd(3n, m, fc), Hp.Fd(4n, m, fc))

def cl.vframe_ptrs_lt19.one(+x: Hp.Cx, +st: Cr.Cir.State, +fc: U32, +d: Nat, +a: Bk.Term,
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), fc), d, a) == True{} : Bool},
  +p: U32, +hp1: {K.Mem([Hp.Fd(2n, Lg.St.cells(st), fc)], p) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 19) == True{} : Bool}:
  +m = Lg.St.cells(st)
  cl.or_elim(U32.is_eq(Hp.Fd(2n, m, fc), p), False{}, {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool}, hp1,
    +he =>
      +et = Hp.view.tag(U32.to_nat(Lg.St.next(st)), x, m, Hp.Fd(2n, m, fc), d, a, cl.vheld_at_some(x, st, Hp.Fd(2n, m, fc), d, a, ha))
      %cl.u32_eq_ok(Hp.Fd(2n, m, fc), p, he) : {U32.is_lt(Hp.Tg(m, _), 19) == True{} : Bool}
      %Equal.sym(U32, Hp.Tg(m, Hp.Fd(2n, m, fc)), Hp.V.tag(a), et) : {U32.is_lt(_, 19) == True{} : Bool}
      cl.vtag_lt19(a),
    +hf => K.bool.ff({U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool}, hf))

def cl.vframe_ptrs_lt19.go(kind: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +fc: U32, +a: Bk.Term, +b: Bk.Term,
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), fc), Hp.V.FK.depth(kind), a) == True{} : Bool},
  +hb: {Hp.V.frame.b(kind, x, st, Hp.Fd(3n, Lg.St.cells(st), fc), b) == True{} : Bool},
  +p: U32, +hp1: {K.Mem(Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, Lg.St.cells(st), fc), Hp.Fd(3n, Lg.St.cells(st), fc)], [Hp.Fd(2n, Lg.St.cells(st), fc)]), p) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 19) == True{} : Bool}:
  match kind:
    case A.FK.rwt{}:
      +m = Lg.St.cells(st)
      cl.or_elim(U32.is_eq(Hp.Fd(2n, m, fc), p), K.Mem([Hp.Fd(3n, m, fc)], p), {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool}, hp1,
        +he =>
          +et = Hp.view.tag(U32.to_nat(Lg.St.next(st)), x, m, Hp.Fd(2n, m, fc), 2n, a, cl.vheld_at_some(x, st, Hp.Fd(2n, m, fc), 2n, a, ha))
          %cl.u32_eq_ok(Hp.Fd(2n, m, fc), p, he) : {U32.is_lt(Hp.Tg(m, _), 19) == True{} : Bool}
          %Equal.sym(U32, Hp.Tg(m, Hp.Fd(2n, m, fc)), Hp.V.tag(a), et) : {U32.is_lt(_, 19) == True{} : Bool}
          cl.vtag_lt19(a),
        +hr => cl.or_elim(U32.is_eq(Hp.Fd(3n, m, fc), p), False{}, {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool}, hr,
          +he =>
            +et = Hp.view.tag(U32.to_nat(Lg.St.next(st)), x, m, Hp.Fd(3n, m, fc), 0n, b, cl.vheld_at_some(x, st, Hp.Fd(3n, m, fc), 0n, b, hb))
            %cl.u32_eq_ok(Hp.Fd(3n, m, fc), p, he) : {U32.is_lt(Hp.Tg(m, _), 19) == True{} : Bool}
            %Equal.sym(U32, Hp.Tg(m, Hp.Fd(3n, m, fc)), Hp.V.tag(b), et) : {U32.is_lt(_, 19) == True{} : Bool}
            cl.vtag_lt19(b),
          +hf => K.bool.ff({U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool}, hf)))
    case A.FK.arg{}:
      cl.vframe_ptrs_lt19.one(x, st, fc, 0n, a, ha, p, hp1)
    case A.FK.val{}:
      cl.vframe_ptrs_lt19.one(x, st, fc, 0n, a, ha, p, hp1)
    case A.FK.fun{}:
      cl.vframe_ptrs_lt19.one(x, st, fc, 0n, a, ha, p, hp1)
    case A.FK.let{}:
      cl.vframe_ptrs_lt19.one(x, st, fc, 1n, a, ha, p, hp1)
    case A.FK.tupb{}:
      cl.vframe_ptrs_lt19.one(x, st, fc, 0n, a, ha, p, hp1)
    case A.FK.tupa{}:
      cl.vframe_ptrs_lt19.one(x, st, fc, 0n, a, ha, p, hp1)
    case A.FK.minb{}:
      cl.vframe_ptrs_lt19.one(x, st, fc, 0n, a, ha, p, hp1)
    case A.FK.mina{}:
      cl.vframe_ptrs_lt19.one(x, st, fc, 0n, a, ha, p, hp1)

def cl.vframe_ptrs_lt19(+x: Hp.Cx, +st: Cr.Cir.State, +fc: U32, +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +hnb: {Hp.Fl(Lg.St.cells(st), fc, Mc.F.build()) == False{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(st), fc) == A.FK.tag(kind) : U32},
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), fc), Hp.V.FK.depth(kind), a) == True{} : Bool},
  +hb: {Hp.V.frame.b(kind, x, st, Hp.Fd(3n, Lg.St.cells(st), fc), b) == True{} : Bool},
  +p: U32, +hp: {K.Mem(Hp.Ptrs(Lg.St.cells(st), fc), p) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 19) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +ep = cl.vframe_ptrs_eq(x, st, fc, kind, q, k, a, b, hnb, etg)
  +hp1 = {(%ep : {K.Mem(_, p) == True{} : Bool}; hp) :
    {K.Mem(Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, m, fc), Hp.Fd(3n, m, fc)], [Hp.Fd(2n, m, fc)]), p) == True{} : Bool}}
  cl.vframe_ptrs_lt19.go(kind, x, st, fc, a, b, ha, hb, p, hp1)

def cl.vframe_cells_ptr_lt19.one(+x: Hp.Cx, +st: Cr.Cir.State, +fc: U32, +d: Nat, +a: Bk.Term,
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), fc), d, a) == True{} : Bool},
  +l: U32, +hl1: {K.Mem(Hp.V.cells.ptrs([Hp.Fd(2n, Lg.St.cells(st), fc)], st), l) == True{} : Bool},
  +p: U32, +hp: {K.Mem(Hp.Ptrs(Lg.St.cells(st), l), p) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 19) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +n = U32.to_nat(Lg.St.next(st))
  cl.mem_app_elim(Hp.V.cells(n, m, Hp.Fd(2n, m, fc)), [], l, hl1, {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool},
    +h1 => cl.vcells_ptrs_lt19(n, x, m, Hp.Fd(2n, m, fc), d, a, cl.vheld_at_some(x, st, Hp.Fd(2n, m, fc), d, a, ha), l, h1, p, hp),
    +h2 => K.bool.ff({U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool}, h2))

def cl.vframe_cells_ptr_lt19.go(kind: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +fc: U32, +a: Bk.Term, +b: Bk.Term,
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), fc), Hp.V.FK.depth(kind), a) == True{} : Bool},
  +hb: {Hp.V.frame.b(kind, x, st, Hp.Fd(3n, Lg.St.cells(st), fc), b) == True{} : Bool},
  +l: U32, +hl1: {K.Mem(Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, Lg.St.cells(st), fc), Hp.Fd(3n, Lg.St.cells(st), fc)], [Hp.Fd(2n, Lg.St.cells(st), fc)]), st), l) == True{} : Bool},
  +p: U32, +hp: {K.Mem(Hp.Ptrs(Lg.St.cells(st), l), p) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 19) == True{} : Bool}:
  match kind:
    case A.FK.rwt{}:
      +m = Lg.St.cells(st)
      +n = U32.to_nat(Lg.St.next(st))
      cl.mem_app_elim(Hp.V.cells(n, m, Hp.Fd(2n, m, fc)), List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(3n, m, fc)), []), l, hl1,
        {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool},
        +h1 => cl.vcells_ptrs_lt19(n, x, m, Hp.Fd(2n, m, fc), 2n, a, cl.vheld_at_some(x, st, Hp.Fd(2n, m, fc), 2n, a, ha), l, h1, p, hp),
        +h2 => cl.mem_app_elim(Hp.V.cells(n, m, Hp.Fd(3n, m, fc)), [], l, h2, {U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool},
          +h3 => cl.vcells_ptrs_lt19(n, x, m, Hp.Fd(3n, m, fc), 0n, b, cl.vheld_at_some(x, st, Hp.Fd(3n, m, fc), 0n, b, hb), l, h3, p, hp),
          +h4 => K.bool.ff({U32.is_lt(Hp.Tg(m, p), 19) == True{} : Bool}, h4)))
    case A.FK.arg{}:
      cl.vframe_cells_ptr_lt19.one(x, st, fc, 0n, a, ha, l, hl1, p, hp)
    case A.FK.val{}:
      cl.vframe_cells_ptr_lt19.one(x, st, fc, 0n, a, ha, l, hl1, p, hp)
    case A.FK.fun{}:
      cl.vframe_cells_ptr_lt19.one(x, st, fc, 0n, a, ha, l, hl1, p, hp)
    case A.FK.let{}:
      cl.vframe_cells_ptr_lt19.one(x, st, fc, 1n, a, ha, l, hl1, p, hp)
    case A.FK.tupb{}:
      cl.vframe_cells_ptr_lt19.one(x, st, fc, 0n, a, ha, l, hl1, p, hp)
    case A.FK.tupa{}:
      cl.vframe_cells_ptr_lt19.one(x, st, fc, 0n, a, ha, l, hl1, p, hp)
    case A.FK.minb{}:
      cl.vframe_cells_ptr_lt19.one(x, st, fc, 0n, a, ha, l, hl1, p, hp)
    case A.FK.mina{}:
      cl.vframe_cells_ptr_lt19.one(x, st, fc, 0n, a, ha, l, hl1, p, hp)

def cl.vframe_cells_ptr_lt19(+x: Hp.Cx, +st: Cr.Cir.State, +fc: U32, +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +hnb: {Hp.Fl(Lg.St.cells(st), fc, Mc.F.build()) == False{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(st), fc) == A.FK.tag(kind) : U32},
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), fc), Hp.V.FK.depth(kind), a) == True{} : Bool},
  +hb: {Hp.V.frame.b(kind, x, st, Hp.Fd(3n, Lg.St.cells(st), fc), b) == True{} : Bool},
  +l: U32, +hl: {K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), fc), st), l) == True{} : Bool},
  +p: U32, +hp: {K.Mem(Hp.Ptrs(Lg.St.cells(st), l), p) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(Lg.St.cells(st), p), 19) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +ep = cl.vframe_ptrs_eq(x, st, fc, kind, q, k, a, b, hnb, etg)
  +hl1 = {(%ep : {K.Mem(Hp.V.cells.ptrs(_, st), l) == True{} : Bool}; hl) :
    {K.Mem(Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, m, fc), Hp.Fd(3n, m, fc)], [Hp.Fd(2n, m, fc)]), st), l) == True{} : Bool}}
  cl.vframe_cells_ptr_lt19.go(kind, x, st, fc, a, b, ha, hb, l, hl1, p, hp)

def cl.frs_cells_ptr_lt19(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs: List<&2, U32>,
  +fc: U32, +l: U32, +q: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool}, +hfrs: {Hp.Frs.go(fs, x, st, fc) == True{} : Bool},
  +hcov: {Hp.Cov.go(L, Lg.St.cells(st), hs) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Frs.cells(fs, st, fc), x, st, L) == True{} : Bool},
  +hl: {K.Mem(Hp.Frs.cells(fs, st, fc), l) == True{} : Bool}, +hq: {K.Mem(Hp.Ptrs(Lg.St.cells(st), l), q) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(Lg.St.cells(st), q), 19) == True{} : Bool}:
  match fs:
    case Nil{}:
      K.bool.ff({U32.is_lt(Hp.Tg(Lg.St.cells(st), q), 19) == True{} : Bool}, hl)
    case Con{+fr, +rest}:
      +m = Lg.St.cells(st)
      +p1 = Hp.V.own(x, st, fc)
      +p2 = Cr.Cir.is_cell(fc, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +p3 = Hp.V.frame(x, st, fc, fr)
      +h123 = K.bool.and_l(p1 && p2 && p3, Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, fc)), hfrs)
      +hfr_rest = K.bool.and_r(p1 && p2 && p3, Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, fc)), hfrs)
      +h12 = K.bool.and_l(p1 && p2, p3, h123)
      +h3 = K.bool.and_r(p1 && p2, p3, h123)
      +h1 = K.bool.and_l(p1, p2, h12)
      +hin_fc = K.bool.and_l(Hp.V.in(x, st, L, fc), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc))), x, st, L), hin)
      +hin_r = K.bool.and_r(Hp.V.in(x, st, L, fc), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc))), x, st, L), hin)
      +hin_rest = cl.v_all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc)), x, st, L, hin_r)
      +hm_fc = cl.v_in_own_mem(x, st, L, fc, hfix, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), fc), U32.is_lt(fc, Lg.St.next(st)), h1), hin_fc)
      cl.cov_go_mem(L, m, hs, fc, hcov, hm_fc, {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool},
        +hnb_fc => +_ => +_ =>
          cl.vframe_elim(x, st, fc, fr, h3, {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool},
            +kind => +fq => +fk => +fa => +fb => +_ => +_ => +etg => +_ => +_ => +ha => +hb =>
              cl.or_elim(U32.is_eq(fc, l), K.Mem(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc))), l),
                {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool}, hl,
                +he =>
                  +hq_fc = {(%Equal.sym(U32, fc, l, cl.u32_eq_ok(fc, l, he)) : {K.Mem(Hp.Ptrs(m, _), q) == True{} : Bool}; hq) : {K.Mem(Hp.Ptrs(m, fc), q) == True{} : Bool}}
                  cl.vframe_ptrs_lt19(x, st, fc, kind, fq, fk, fa, fb, hnb_fc, etg, ha, hb, q, hq_fc),
                +hlr => cl.mem_app_elim(Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc)), l, hlr,
                  {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool},
                  +hml => cl.vframe_cells_ptr_lt19(x, st, fc, kind, fq, fk, fa, fb, hnb_fc, etg, ha, hb, l, hml, q, hq),
                  +hmr => cl.frs_cells_ptr_lt19(rest, x, st, L, hs, Hp.Fd(1n, m, fc), l, q, hfix, hfr_rest, hcov, hin_rest, hmr, hq)))))

def cl.chs_go_cells_ptr_lt19(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs: List<&2, U32>,
  +cc: U32, +l: U32, +q: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool}, +hgo: {Hp.Chs.go(as, x, st, cc) == True{} : Bool},
  +hcov: {Hp.Cov.go(L, Lg.St.cells(st), hs) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(as, st, cc), x, st, L) == True{} : Bool},
  +hl: {K.Mem(Hp.Chs.cells.go(as, st, cc), l) == True{} : Bool}, +hq: {K.Mem(Hp.Ptrs(Lg.St.cells(st), l), q) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(Lg.St.cells(st), q), 19) == True{} : Bool}:
  match as:
    case Nil{}:
      K.bool.ff({U32.is_lt(Hp.Tg(Lg.St.cells(st), q), 19) == True{} : Bool}, hl)
    case Con{+ag, +rest}:
      +m = Lg.St.cells(st)
      +n = U32.to_nat(Lg.St.next(st))
      +p1 = Hp.V.own(x, st, cc)
      +p2 = Cr.Cir.is_cell(cc, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +p3 = Bool.not(Hp.Fl(m, cc, Mc.F.static()))
      +p4 = U32.is_eq(Hp.Tg(m, cc), Mc.K.arg())
      +p5 = U32.is_eq(Hp.Qn(m, cc), Mc.Img.quan(Hp.V.ag.q(ag)))
      +p6 = Hp.V.beq(Hp.Fl(m, cc, Mc.F.known()), Hp.V.ag.k(ag))
      +p7 = Hp.V.held.at(x, st, Hp.Fd(2n, m, cc), 0n, Hp.V.ag.t(ag))
      +p8 = Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, cc))
      +a7 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, hgo)
      +h8 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, hgo)
      +hin_cc = K.bool.and_l(Hp.V.in(x, st, L, cc), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc))), x, st, L), hin)
      +hin_r = K.bool.and_r(Hp.V.in(x, st, L, cc), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc))), x, st, L), hin)
      +hin_rest = cl.v_all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc)), x, st, L, hin_r)
      cl.and7_e(p1, p2, p3, p4, p5, p6, p7, a7, {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool},
        +h1 => +_ => +_ => +h4 => +_ => +_ => +h7 =>
          +hm_cc = cl.v_in_own_mem(x, st, L, cc, hfix, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), cc), U32.is_lt(cc, Lg.St.next(st)), h1), hin_cc)
          cl.cov_go_mem(L, m, hs, cc, hcov, hm_cc, {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool},
            +hnb_cc => +_ => +_ =>
              +ep = cl.cf_ptrs_c(m, cc, hnb_cc, cl.u32_eq_ok(Hp.Tg(m, cc), Mc.K.arg(), h4))
              cl.or_elim(U32.is_eq(cc, l), K.Mem(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc))), l),
                {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool}, hl,
                +he =>
                  +hq_cc = {(%Equal.sym(U32, cc, l, cl.u32_eq_ok(cc, l, he)) : {K.Mem(Hp.Ptrs(m, _), q) == True{} : Bool}; hq) : {K.Mem(Hp.Ptrs(m, cc), q) == True{} : Bool}}
                  +hq1 = {(%ep : {K.Mem(_, q) == True{} : Bool}; hq_cc) : {K.Mem([Hp.Fd(2n, m, cc)], q) == True{} : Bool}}
                  cl.or_elim(U32.is_eq(Hp.Fd(2n, m, cc), q), False{}, {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool}, hq1,
                    +he2 =>
                      +et = Hp.view.tag(n, x, m, Hp.Fd(2n, m, cc), 0n, Hp.V.ag.t(ag), cl.vheld_at_some(x, st, Hp.Fd(2n, m, cc), 0n, Hp.V.ag.t(ag), h7))
                      %cl.u32_eq_ok(Hp.Fd(2n, m, cc), q, he2) : {U32.is_lt(Hp.Tg(m, _), 19) == True{} : Bool}
                      %Equal.sym(U32, Hp.Tg(m, Hp.Fd(2n, m, cc)), Hp.V.tag(Hp.V.ag.t(ag)), et) : {U32.is_lt(_, 19) == True{} : Bool}
                      cl.vtag_lt19(Hp.V.ag.t(ag)),
                    +hf => K.bool.ff({U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool}, hf)),
                +hlr => cl.mem_app_elim(Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc)), l, hlr,
                  {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool},
                  +hml =>
                    +hml1 = {(%ep : {K.Mem(Hp.V.cells.ptrs(_, st), l) == True{} : Bool}; hml) : {K.Mem(List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(2n, m, cc)), []), l) == True{} : Bool}}
                    cl.mem_app_elim(Hp.V.cells(n, m, Hp.Fd(2n, m, cc)), [], l, hml1, {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool},
                      +h1m => cl.vcells_ptrs_lt19(n, x, m, Hp.Fd(2n, m, cc), 0n, Hp.V.ag.t(ag), cl.vheld_at_some(x, st, Hp.Fd(2n, m, cc), 0n, Hp.V.ag.t(ag), h7), l, h1m, q, hq),
                      +h2m => K.bool.ff({U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool}, h2m)),
                  +hmr => cl.chs_go_cells_ptr_lt19(rest, x, st, L, hs, Hp.Fd(1n, m, cc), l, q, hfix, h8, hcov, hin_rest, hmr, hq)))))

def cl.chs_cells_ptr_lt19(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs: List<&2, U32>,
  +l: U32, +q: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool}, +hall: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hcov: {Hp.Cov.go(L, Lg.St.cells(st), hs) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool},
  +hl: {K.Mem(Hp.Chs.cells(chs, st), l) == True{} : Bool}, +hq: {K.Mem(Hp.Ptrs(Lg.St.cells(st), l), q) == True{} : Bool}) ->
  {U32.is_lt(Hp.Tg(Lg.St.cells(st), q), 19) == True{} : Bool}:
  match chs:
    case Nil{}:
      K.bool.ff({U32.is_lt(Hp.Tg(Lg.St.cells(st), q), 19) == True{} : Bool}, hl)
    case Con{Hp.Ch{+cc, +as}, +rest}:
      +h1 = K.bool.and_l(Hp.Chs.go(as, x, st, cc), Hp.Chs.all(rest, x, st), hall)
      +h2 = K.bool.and_r(Hp.Chs.go(as, x, st, cc), Hp.Chs.all(rest, x, st), hall)
      +hin1 = cl.v_all_in_app_l(Hp.Chs.cells.go(as, st, cc), Hp.Chs.cells(rest, st), x, st, L, hin)
      +hin2 = cl.v_all_in_app_r(Hp.Chs.cells.go(as, st, cc), Hp.Chs.cells(rest, st), x, st, L, hin)
      cl.mem_app_elim(Hp.Chs.cells.go(as, st, cc), Hp.Chs.cells(rest, st), l, hl, {U32.is_lt(Hp.Tg(Lg.St.cells(st), q), 19) == True{} : Bool},
        +hm1 => cl.chs_go_cells_ptr_lt19(as, x, st, L, hs, cc, l, q, hfix, h1, hcov, hin1, hm1, hq),
        +hm2 => cl.chs_cells_ptr_lt19(rest, x, st, L, hs, l, q, hfix, h2, hcov, hin2, hm2, hq))

def cl.live_ptr_ne_arg(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +c: U32, +l: U32, +q: U32,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  +hns_c: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == False{} : Bool},
  +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +hml: {K.Mem(L, l) == True{} : Bool}, +hq: {K.Mem(Hp.Ptrs(Lg.St.cells(st), l), q) == True{} : Bool}) ->
  {U32.is_eq(q, c) == False{} : Bool}:
  +m = Lg.St.cells(st)
  +hfix = cl.h_fix(x, st, L, rs, fs, chs, hs)
  cl.h_elim(x, st, L, rs, fs, chs, hs, {U32.is_eq(q, c) == False{} : Bool},
    +_ => +_ => +_ => +hrts => +hfrs => +hchs => +hcov =>
      +held = Hp.V.held(st, rs, fs, chs)
      +hcov12 = K.bool.and_l(Hp.Cov.go(L, m, held) && Hp.V.all.in(held, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hcov_go = K.bool.and_l(Hp.Cov.go(L, m, held), Hp.V.all.in(held, x, st, L), hcov12)
      +hall_in = K.bool.and_r(Hp.Cov.go(L, m, held), Hp.V.all.in(held, x, st, L), hcov12)
      +hfrs_go = K.bool.and_l(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, m, Lg.St.reg(st, Mc.R.sp()))), hfrs)
      +hchs_all = K.bool.and_l(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, m)), hchs)
      +hin_fc = cl.v_all_in_app_r(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L, hall_in)
      +hin_frs = cl.v_all_in_app_l(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st), x, st, L, hin_fc)
      +hin_chs = cl.v_all_in_app_r(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st), x, st, L, hin_fc)
      cl.cov_go_mem(L, m, held, l, hcov_go, hml, {U32.is_eq(q, c) == False{} : Bool},
        +_ => +hsh => +hst =>
          K.bool.case(U32.is_eq(q, c), {U32.is_eq(q, c) == False{} : Bool},
            +he =>
              +eqc = cl.u32_eq_ok(q, c, he)
              cl.or_elim(Hp.Fl(m, l, Mc.F.static()), K.Mem(held, l), {U32.is_eq(q, c) == False{} : Bool}, hsh,
                +hsl =>
                  +hst1 = {(%hsl : {Bool.or(Bool.not(_), Hp.V.all.static(Hp.Ptrs(m, l), m) && (Bool.not(U32.is_zero(Hp.Tg(m, l))) || Bool.not(U32.is_zero(Hp.Fv(m, l))))) == True{} : Bool}; hst) :
                    {Hp.V.all.static(Hp.Ptrs(m, l), m) && (Bool.not(U32.is_zero(Hp.Tg(m, l))) || Bool.not(U32.is_zero(Hp.Fv(m, l)))) == True{} : Bool}}
                  +hsq = cl.all_static_mem(Hp.Ptrs(m, l), m, q, K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m, l), m), Bool.not(U32.is_zero(Hp.Tg(m, l))) || Bool.not(U32.is_zero(Hp.Fv(m, l))), hst1), hq)
                  +hsc = {(%eqc : {Hp.Fl(m, _, Mc.F.static()) == True{} : Bool}; hsq) : {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool}}
                  K.bool.tf2({U32.is_eq(q, c) == False{} : Bool}, Hp.Fl(m, c, Mc.F.static()), hsc, hns_c),
                +hml_held =>
                  +hlt_q = cl.mem_app_elim(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), l, hml_held,
                    {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool},
                    +h1 => cl.rts_cells_ptr_lt19(rs, x, st, l, q, hrts, h1, hq),
                    +h2 => cl.mem_app_elim(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st), l, h2,
                      {U32.is_lt(Hp.Tg(m, q), 19) == True{} : Bool},
                      +h3 => cl.frs_cells_ptr_lt19(fs, x, st, L, held, Lg.St.reg(st, Mc.R.sp()), l, q, hfix, hfrs_go, hcov_go, hin_frs, h3, hq),
                      +h4 => cl.chs_cells_ptr_lt19(chs, x, st, L, held, l, q, hfix, hchs_all, hcov_go, hin_chs, h4, hq)))
                  +hlt_c = {(%eqc : {U32.is_lt(Hp.Tg(m, _), 19) == True{} : Bool}; hlt_q) : {U32.is_lt(Hp.Tg(m, c), 19) == True{} : Bool}}
                  +h42 = {(%etg_c : {U32.is_lt(_, 19) == True{} : Bool}; hlt_c) : {False{} == True{} : Bool}}
                  K.bool.ff({U32.is_eq(q, c) == False{} : Bool}, h42)),
            +hf => hf)))

# V.in preservation for non-c cells
# ---------------------------------

def cl.cf_v_in_keep(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +hfr: U32, +t_c: U32, +q: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +hown_c: {Hp.V.own(x, st, c) == True{} : Bool},
  +hin: {Hp.V.in(x, st, L, q) == True{} : Bool}, +hne: {U32.is_eq(q, c) == False{} : Bool}) ->
  {Hp.V.in(x, cl.cf_st_end(st, c, hfr, t_c), Con{R.Alloc.cell(st), cl.remove(L, c)}, q) == True{} : Bool}:
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +st2 = cl.cf_st_end(st, c, hfr, t_c)
  +p0 = R.Alloc.cell(st)
  +L1 = {Con{p0, cl.remove(L, c)} : List<&2, U32>}
  cl.or_elim(K.Mem(L, q), Hp.V.img(x, Lg.St.cells(st), q), {Hp.V.in(x, st2, L1, q) == True{} : Bool}, hin,
    +hmL =>
      +hneq = Equal.trans(Bool, U32.is_eq(c, q), U32.is_eq(q, c), False{}, cl.u32_eq_sym(c, q), hne)
      K.bool.or_l(K.Mem(L1, q), Hp.V.img(x, Lg.St.cells(st2), q),
        K.bool.or_r(U32.is_eq(p0, q), K.Mem(cl.remove(L, c), q), cl.mem_remove_ne(L, c, q, hneq, hmL))),
    +himg =>
      cl.fix_elim(x, st, hfix, {Hp.V.in(x, st2, L1, q) == True{} : Bool},
        +_ => +_ => +_ => +himfi => +_ => +_ => +hnregs => +_ => +_ => +_ =>
          +h12 = K.bool.and_l(Bool.not(U32.is_zero(q)) && U32.is_le(q, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), q, Mc.F.static()), himg)
          +hqim = K.bool.and_r(Bool.not(U32.is_zero(q)), U32.is_le(q, Hp.Cx.im(x)), h12)
          +hge_c = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown_c)
          +hge_p = cl.alloc_cell_ge_fi(x, st, L, hpart, hfix)
          +hcq = Equal.trans(Bool, U32.is_eq(c, q), U32.is_eq(q, c), False{}, cl.u32_eq_sym(c, q),
            cl.u32_ne_of_lt(q, c, cl.u32_le_lt(q, Hp.Cx.im(x), c, hqim, cl.u32_lt_le(Hp.Cx.im(x), Hp.Cx.fi(x), c, himfi, hge_c))))
          +hpq = Equal.trans(Bool, U32.is_eq(p0, q), U32.is_eq(q, p0), False{}, cl.u32_eq_sym(p0, q),
            cl.u32_ne_of_lt(q, p0, cl.u32_le_lt(q, Hp.Cx.im(x), p0, hqim, cl.u32_lt_le(Hp.Cx.im(x), Hp.Cx.fi(x), p0, himfi, hge_p))))
          +ecell = cl.cf_get_ne(st, c, hfr, t_c, q, hnregs, hcq, hpq)
          +himg2 = {(%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(st2), q), Cr.Cir.Cells.get(Lg.St.cells(st), q), ecell) :
            {Bool.not(U32.is_zero(q)) && U32.is_le(q, Hp.Cx.im(x)) && U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0) == True{} : Bool}; himg) :
            {Hp.V.img(x, Lg.St.cells(st2), q) == True{} : Bool}}
          K.bool.or_r(K.Mem(L1, q), Hp.V.img(x, Lg.St.cells(st2), q), himg2)))

def cl.clo_go_mem(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +l: U32,
  +hclo: {Hp.Clo.go(cs, x, st, L) == True{} : Bool}, +hm: {K.Mem(cs, l) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), l), x, st, L) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), l), x, st, L) == True{} : Bool}, hm)
    case Con{+a, +rest}:
      +h1 = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), a), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      +h2 = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), a), x, st, L), Hp.Clo.go(rest, x, st, L), hclo)
      cl.or_elim(U32.is_eq(a, l), K.Mem(rest, l), {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), l), x, st, L) == True{} : Bool}, hm,
        +he => (%cl.u32_eq_ok(a, l, he) : {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), _), x, st, L) == True{} : Bool}; h1),
        +hmr => cl.clo_go_mem(rest, x, st, L, l, h2, hmr))

def cl.cf_all_in_ptrs(ps: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +hfr: U32, +t_c: U32, +l: U32,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  +hown_c: {Hp.V.own(x, st, c) == True{} : Bool}, +hns_c: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == False{} : Bool},
  +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32}, +hml: {K.Mem(L, l) == True{} : Bool},
  +hsub: {R.Live.sub(ps, Hp.Ptrs(Lg.St.cells(st), l)) == True{} : Bool},
  +hall: {Hp.V.all.in(ps, x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(ps, x, cl.cf_st_end(st, c, hfr, t_c), Con{R.Alloc.cell(st), cl.remove(L, c)}) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +hq = K.bool.and_l(K.Mem(Hp.Ptrs(Lg.St.cells(st), l), q), R.Live.sub(rest, Hp.Ptrs(Lg.St.cells(st), l)), hsub)
      +hsubr = K.bool.and_r(K.Mem(Hp.Ptrs(Lg.St.cells(st), l), q), R.Live.sub(rest, Hp.Ptrs(Lg.St.cells(st), l)), hsub)
      +hinq = K.bool.and_l(Hp.V.in(x, st, L, q), Hp.V.all.in(rest, x, st, L), hall)
      +hallr = K.bool.and_r(Hp.V.in(x, st, L, q), Hp.V.all.in(rest, x, st, L), hall)
      +hne = cl.live_ptr_ne_arg(x, st, L, rs, fs, chs, c, l, q, hs, hns_c, etg_c, hml, hq)
      K.bool.and_i(Hp.V.in(x, cl.cf_st_end(st, c, hfr, t_c), Con{R.Alloc.cell(st), cl.remove(L, c)}, q),
        Hp.V.all.in(rest, x, cl.cf_st_end(st, c, hfr, t_c), Con{R.Alloc.cell(st), cl.remove(L, c)}),
        cl.cf_v_in_keep(x, st, L, c, hfr, t_c, q, cl.h_room(x, st, L, rs, fs, chs, hs), hown_c, hinq, hne),
        cl.cf_all_in_ptrs(rest, x, st, L, rs, fs, chs, c, hfr, t_c, l, hs, hown_c, hns_c, etg_c, hml, hsubr, hallr))

def cl.cf_clo_go(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +hfr: U32, +t_c: U32,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  +hown_c: {Hp.V.own(x, st, c) == True{} : Bool}, +hns_c: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == False{} : Bool},
  +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +hsub: {R.Live.sub(cs, L) == True{} : Bool},
  +hnc: {K.Mem(cs, c) == False{} : Bool}, +hnp: {K.Mem(cs, R.Alloc.cell(st)) == False{} : Bool}) ->
  {Hp.Clo.go(cs, x, cl.cf_st_end(st, c, hfr, t_c), Con{R.Alloc.cell(st), cl.remove(L, c)}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +st2 = cl.cf_st_end(st, c, hfr, t_c)
      +p0 = R.Alloc.cell(st)
      +L1 = {Con{p0, cl.remove(L, c)} : List<&2, U32>}
      +hn = cl.fix_nregs(x, st, cl.h_fix(x, st, L, rs, fs, chs, hs))
      +hma = K.bool.and_l(K.Mem(L, a), R.Live.sub(rest, L), hsub)
      +hsubr = K.bool.and_r(K.Mem(L, a), R.Live.sub(rest, L), hsub)
      +hca = Equal.trans(Bool, U32.is_eq(c, a), U32.is_eq(a, c), False{}, cl.u32_eq_sym(c, a), cl.or_fl(U32.is_eq(a, c), K.Mem(rest, c), hnc))
      +hpa = Equal.trans(Bool, U32.is_eq(p0, a), U32.is_eq(a, p0), False{}, cl.u32_eq_sym(p0, a), cl.or_fl(U32.is_eq(a, p0), K.Mem(rest, p0), hnp))
      +ecell = cl.cf_get_ne(st, c, hfr, t_c, a, hn, hca, hpa)
      +eptr = Equal.cong(Cr.Cir.Cell, List<&2, U32>, cell =>
        +mk = Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cell), Mc.F.build()), 0),
          U32.and(Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, cell), 63)), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, cell), 57344), 13n))),
          Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, cell), 63)))
        Hp.V.opt(U32.and(mk, 1), Cr.Cir.Cell.get(2n, cell), Hp.V.opt(U32.and(mk, 2), Cr.Cir.Cell.get(3n, cell), Hp.V.opt(U32.and(mk, 4), Cr.Cir.Cell.get(4n, cell), []))),
        Cr.Cir.Cells.get(Lg.St.cells(st2), a), Cr.Cir.Cells.get(Lg.St.cells(st), a), ecell)
      +ha = cl.h_elim(x, st, L, rs, fs, chs, hs, {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st2), a), x, st2, L1) == True{} : Bool},
        +_ => +_ => +hclo => +_ => +_ => +_ => +_ =>
          +hpa_old = cl.clo_go_mem(L, x, st, L, a, hclo, hma)
          +hpa_new = cl.cf_all_in_ptrs(Hp.Ptrs(Lg.St.cells(st), a), x, st, L, rs, fs, chs, c, hfr, t_c, a, hs, hown_c, hns_c, etg_c, hma,
            cl.live_sub_refl(Hp.Ptrs(Lg.St.cells(st), a)), hpa_old)
          %Equal.sym(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st2), a), Hp.Ptrs(Lg.St.cells(st), a), eptr) : {Hp.V.all.in(_, x, st2, L1) == True{} : Bool}
          hpa_new)
      K.bool.and_i(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st2), a), x, st2, L1), Hp.Clo.go(rest, x, st2, L1), ha,
        cl.cf_clo_go(rest, x, st, L, rs, fs, chs, c, hfr, t_c, hs, hown_c, hns_c, etg_c, hsubr,
          cl.or_fr(U32.is_eq(a, c), K.Mem(rest, c), hnc), cl.or_fr(U32.is_eq(a, p0), K.Mem(rest, p0), hnp)))

def cl.cf_step_clo(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +q: Bk.Quan, +k: Bool, +t_c: U32,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  +hmc: {K.Mem(L, c) == True{} : Bool}, +hown_c: {Hp.V.own(x, st, c) == True{} : Bool},
  +hns_c: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == False{} : Bool},
  +hnb_c: {Hp.Fl(Lg.St.cells(st), c, Mc.F.build()) == False{} : Bool},
  +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32}, +et_c: {t_c == Hp.Fd(2n, Lg.St.cells(st), c) : U32}) ->
  {Hp.Clo(x, cl.cf_st_end(st, c, U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), t_c),
    Con{R.Alloc.cell(st), cl.remove(L, c)}) == True{} : Bool}:
  +hfr = U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0))
  +st2 = cl.cf_st_end(st, c, hfr, t_c)
  +p0 = R.Alloc.cell(st)
  +L1 = {Con{p0, cl.remove(L, c)} : List<&2, U32>}
  +hroom = cl.h_room(x, st, L, rs, fs, chs, hs)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hn = cl.fix_nregs(x, st, cl.h_fix(x, st, L, rs, fs, chs, hs))
  +hcnp = cl.cf_c_ne_p(x, st, L, c, hpart, hmc)
  +hnp = cl.alloc_cell_not_in_L(x, st, L, hpart)
  cl.h_elim(x, st, L, rs, fs, chs, hs, {Hp.Clo(x, st2, L1) == True{} : Bool},
    +_ => +_ => +hclo => +_ => +_ => +_ => +_ =>
      +ep_ptrs = Equal.trans(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st2), p0), [t_c], Hp.Ptrs(Lg.St.cells(st), c),
        cl.cf_ptrs_p(st, c, q, k, t_c, hn, hcnp),
        Equal.trans(List<&2, U32>, [t_c], [Hp.Fd(2n, Lg.St.cells(st), c)], Hp.Ptrs(Lg.St.cells(st), c),
          Equal.cong(U32, List<&2, U32>, z => [z], t_c, Hp.Fd(2n, Lg.St.cells(st), c), et_c),
          Equal.sym(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st), c), [Hp.Fd(2n, Lg.St.cells(st), c)], cl.cf_ptrs_c(Lg.St.cells(st), c, hnb_c, etg_c))))
      +hp_in = {(%Equal.sym(List<&2, U32>, Hp.Ptrs(Lg.St.cells(st2), p0), Hp.Ptrs(Lg.St.cells(st), c), ep_ptrs) : {Hp.V.all.in(_, x, st2, L1) == True{} : Bool};
        cl.cf_all_in_ptrs(Hp.Ptrs(Lg.St.cells(st), c), x, st, L, rs, fs, chs, c, hfr, t_c, c, hs, hown_c, hns_c, etg_c, hmc,
          cl.live_sub_refl(Hp.Ptrs(Lg.St.cells(st), c)), cl.clo_go_mem(L, x, st, L, c, hclo, hmc))) :
        {Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st2), p0), x, st2, L1) == True{} : Bool}}
      cl.part_elim(x, st, L, hpart, {Hp.Clo(x, st2, L1) == True{} : Bool},
        +F => +_ => +hnd => +_ => +_ =>
          +hrem_nc = cl.mem_remove_self(L, c, cl.nodup_app_l(L, F, hnd))
          +hrem_np = K.bool.case(K.Mem(cl.remove(L, c), p0), {K.Mem(cl.remove(L, c), p0) == False{} : Bool},
            +hm => K.bool.tf2({K.Mem(cl.remove(L, c), p0) == False{} : Bool}, K.Mem(L, p0), cl.mem_remove_in(L, c, p0, hm), hnp),
            +hf => hf)
          K.bool.and_i(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st2), p0), x, st2, L1), Hp.Clo.go(cl.remove(L, c), x, st2, L1), hp_in,
            cl.cf_clo_go(cl.remove(L, c), x, st, L, rs, fs, chs, c, hfr, t_c, hs, hown_c, hns_c, etg_c,
              cl.live_sub_remove(L, L, c, cl.live_sub_refl(L)), hrem_nc, hrem_np))))

# Held-term preservation (V.held.at & V.cells) for Call.frames
# ------------------------------------------------------------

def cl.cf_agree_outside(cs: List<&2, U32>, +st: Cr.Cir.State, +c: U32, +hfr: U32, +t_c: U32,
  +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +hnc: {K.Mem(cs, c) == False{} : Bool}, +hnp: {K.Mem(cs, R.Alloc.cell(st)) == False{} : Bool}) ->
  {Hp.Agree(cs, Lg.St.cells(st), Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c))) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c))
      +p0 = R.Alloc.cell(st)
      +hca = Equal.trans(Bool, U32.is_eq(c, a), U32.is_eq(a, c), False{}, cl.u32_eq_sym(c, a), cl.or_fl(U32.is_eq(a, c), K.Mem(rest, c), hnc))
      +hpa = Equal.trans(Bool, U32.is_eq(p0, a), U32.is_eq(a, p0), False{}, cl.u32_eq_sym(p0, a), cl.or_fl(U32.is_eq(a, p0), K.Mem(rest, p0), hnp))
      +ecell = cl.cf_get_ne(st, c, hfr, t_c, a, hn, hca, hpa)
      +hsame = {(%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, a), Cr.Cir.Cells.get(m, a), ecell) :
        {U32.is_eq(Cr.Cir.Cell.get(0n, _), Hp.Fd(0n, m, a)) && U32.is_eq(Cr.Cir.Cell.get(2n, _), Hp.Fd(2n, m, a)) &&
         U32.is_eq(Cr.Cir.Cell.get(3n, _), Hp.Fd(3n, m, a)) && U32.is_eq(Cr.Cir.Cell.get(4n, _), Hp.Fd(4n, m, a)) == True{} : Bool};
        K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, a), Hp.Fd(0n, m, a)) && U32.is_eq(Hp.Fd(2n, m, a), Hp.Fd(2n, m, a)) && U32.is_eq(Hp.Fd(3n, m, a), Hp.Fd(3n, m, a)),
          U32.is_eq(Hp.Fd(4n, m, a), Hp.Fd(4n, m, a)),
          K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, a), Hp.Fd(0n, m, a)) && U32.is_eq(Hp.Fd(2n, m, a), Hp.Fd(2n, m, a)), U32.is_eq(Hp.Fd(3n, m, a), Hp.Fd(3n, m, a)),
            K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, a), Hp.Fd(0n, m, a)), U32.is_eq(Hp.Fd(2n, m, a), Hp.Fd(2n, m, a)),
              cl.u32_eq_refl(Hp.Fd(0n, m, a)), cl.u32_eq_refl(Hp.Fd(2n, m, a))), cl.u32_eq_refl(Hp.Fd(3n, m, a))),
          cl.u32_eq_refl(Hp.Fd(4n, m, a)))) : {Hp.V.same(m, m2, a) == True{} : Bool}}
      K.bool.and_i(Hp.V.same(m, m2, a), Hp.Agree(rest, m, m2), hsame,
        cl.cf_agree_outside(rest, st, c, hfr, t_c, hn, cl.or_fr(U32.is_eq(a, c), K.Mem(rest, c), hnc), cl.or_fr(U32.is_eq(a, p0), K.Mem(rest, p0), hnp)))

def cl.v_in_not_p(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +q: U32, +hin: {Hp.V.in(x, st, L, q) == True{} : Bool}) -> {U32.is_eq(q, R.Alloc.cell(st)) == False{} : Bool}:
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +p0 = R.Alloc.cell(st)
  +hnp = cl.alloc_cell_not_in_L(x, st, L, hpart)
  K.bool.case(U32.is_eq(q, p0), {U32.is_eq(q, p0) == False{} : Bool},
    +he =>
      +hin_p = {(%cl.u32_eq_ok(q, p0, he) : {Hp.V.in(x, st, L, _) == True{} : Bool}; hin) : {Hp.V.in(x, st, L, p0) == True{} : Bool}}
      +hmp = cl.v_in_own_mem(x, st, L, p0, hfix, cl.alloc_cell_ge_fi(x, st, L, hpart, hfix), hin_p)
      K.bool.tf2({U32.is_eq(q, p0) == False{} : Bool}, K.Mem(L, p0), hmp, hnp),
    +hf => hf)

def cl.all_in_not_mem_p(+cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +hall: {Hp.V.all.in(cs, x, st, L) == True{} : Bool}) ->
  {K.Mem(cs, R.Alloc.cell(st)) == False{} : Bool}:
  K.bool.case(K.Mem(cs, R.Alloc.cell(st)), {K.Mem(cs, R.Alloc.cell(st)) == False{} : Bool},
    +hm =>
      +hne = cl.v_in_not_p(x, st, L, hroom, R.Alloc.cell(st), cl.v_all_in_mem(cs, x, st, L, R.Alloc.cell(st), hall, hm))
      K.bool.tf2({K.Mem(cs, R.Alloc.cell(st)) == False{} : Bool}, U32.is_eq(R.Alloc.cell(st), R.Alloc.cell(st)), cl.u32_eq_refl(R.Alloc.cell(st)), hne),
    +hf => hf)

def cl.vcells_not_mem_arg(+x: Hp.Cx, +st: Cr.Cir.State, +r: U32, +d: Nat, +t: Bk.Term, +c: U32,
  +etm: {Hp.V.at(x, st, r, d) == Some{t} : Maybe<&2, Bk.Term>}, +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32}) ->
  {K.Mem(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), r), c) == False{} : Bool}:
  +n = U32.to_nat(Lg.St.next(st))
  +m = Lg.St.cells(st)
  K.bool.case(K.Mem(Hp.V.cells(n, m, r), c), {K.Mem(Hp.V.cells(n, m, r), c) == False{} : Bool},
    +hm =>
      +hlt = cl.vcells_lt19(n, x, m, r, d, t, etm, c, hm)
      +h42 = {(%etg_c : {U32.is_lt(_, 19) == True{} : Bool}; hlt) : {False{} == True{} : Bool}}
      K.bool.ff({K.Mem(Hp.V.cells(n, m, r), c) == False{} : Bool}, h42),
    +hf => hf)

def cl.cf_end_next_add(+st: Cr.Cir.State, +c: U32, +hfr: U32, +t_c: U32,
  +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}, +hle214: {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool}) ->
  {U32.to_nat(Lg.St.next(cl.cf_st_end(st, c, hfr, t_c))) == Nat.add(U32.to_nat(Lg.St.next(st)), Bool.pick(Nat, U32.is_zero(Lg.St.reg(st, Mc.R.free())), 1n, 0n)) : Nat}:
  +st2 = cl.cf_st_end(st, c, hfr, t_c)
  +enx = cl.cf_end_next(st, c, hfr, t_c, hn)
  K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
    {U32.to_nat(Lg.St.next(st2)) == Nat.add(U32.to_nat(Lg.St.next(st)), Bool.pick(Nat, U32.is_zero(Lg.St.reg(st, Mc.R.free())), 1n, 0n)) : Nat},
    +hz =>
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, hz) :
        {U32.to_nat(Lg.St.next(st2)) == Nat.add(U32.to_nat(Lg.St.next(st)), Bool.pick(Nat, _, 1n, 0n)) : Nat}
      +e1 = Equal.trans(U32, Lg.St.next(st2), Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(st)), Lg.St.next(st)), U32.inc(Lg.St.next(st)), enx,
        Equal.cong(Bool, U32, b => Bool.pick(U32, b, U32.inc(Lg.St.next(st)), Lg.St.next(st)), U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, hz))
      Equal.trans(Nat, U32.to_nat(Lg.St.next(st2)), 1n+U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Lg.St.next(st)), 1n),
        Equal.trans(Nat, U32.to_nat(Lg.St.next(st2)), U32.to_nat(U32.inc(Lg.St.next(st))), 1n+U32.to_nat(Lg.St.next(st)),
          Equal.cong(U32, Nat, U32.to_nat, Lg.St.next(st2), U32.inc(Lg.St.next(st)), e1), cl.u32_inc_nat_214(Lg.St.next(st), hle214)),
        cl.add_comm(1n, U32.to_nat(Lg.St.next(st)))),
    +hnz =>
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hnz) :
        {U32.to_nat(Lg.St.next(st2)) == Nat.add(U32.to_nat(Lg.St.next(st)), Bool.pick(Nat, _, 1n, 0n)) : Nat}
      +e1 = Equal.trans(U32, Lg.St.next(st2), Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(st)), Lg.St.next(st)), Lg.St.next(st), enx,
        Equal.cong(Bool, U32, b => Bool.pick(U32, b, U32.inc(Lg.St.next(st)), Lg.St.next(st)), U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hnz))
      Equal.trans(Nat, U32.to_nat(Lg.St.next(st2)), U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Lg.St.next(st)), 0n),
        Equal.cong(U32, Nat, U32.to_nat, Lg.St.next(st2), Lg.St.next(st), e1), Equal.sym(Nat, Nat.add(U32.to_nat(Lg.St.next(st)), 0n), U32.to_nat(Lg.St.next(st)), cl.add_zero(U32.to_nat(Lg.St.next(st))))))

def cl.cf_step_held_at(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +hfr: U32, +t_c: U32,
  +r: U32, +d: Nat, +t: Bk.Term,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +hheld: {Hp.V.held.at(x, st, r, d, t) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), r), x, st, L) == True{} : Bool}) ->
  {Hp.V.held.at(x, cl.cf_st_end(st, c, hfr, t_c), r, d, t) == True{} : Bool}:
  +st2 = cl.cf_st_end(st, c, hfr, t_c)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +n = U32.to_nat(Lg.St.next(st))
  +n2 = U32.to_nat(Lg.St.next(st2))
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  cl.fix_elim(x, st, hfix, {Hp.V.held.at(x, st2, r, d, t) == True{} : Bool},
    +_ => +_ => +_ => +_ => +_ => +hle214 => +hnregs => +_ => +_ => +_ =>
      +etm = cl.vheld_at_some(x, st, r, d, t, hheld)
      +hrc = cl.vheld_at_rc(x, st, r, d, t, hheld)
      +hag = cl.cf_agree_outside(Hp.V.cells(n, m, r), st, c, hfr, t_c, hnregs,
        cl.vcells_not_mem_arg(x, st, r, d, t, c, etm, etg_c), cl.all_in_not_mem_p(Hp.V.cells(n, m, r), x, st, L, hroom, hin))
      +etm_m2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(n, x, m2, r, d), Hp.V.tm(n, x, m, r, d), Some{t}, Hp.view.frame(n, x, m, m2, r, d, hag), etm)
      +hrc_m2 = Equal.trans(Bool, Hp.V.rc(n, m2, r, d), Hp.V.rc(n, m, r, d), True{}, Hp.view.rc_frame(n, m, m2, r, d, hag), hrc)
      +dn = Bool.pick(Nat, U32.is_zero(Lg.St.reg(st, Mc.R.free())), 1n, 0n)
      +en2 = cl.cf_end_next_add(st, c, hfr, t_c, hnregs, hle214)
      +etm2 = {(%Equal.sym(Nat, n2, Nat.add(n, dn), en2) : {Hp.V.tm(_, x, m2, r, d) == Some{t} : Maybe<&2, Bk.Term>};
        Hp.view.more(n, dn, x, m2, r, d, t, etm_m2)) : {Hp.V.at(x, st2, r, d) == Some{t} : Maybe<&2, Bk.Term>}}
      +hrc2 = {(%Equal.sym(Nat, n2, Nat.add(n, dn), en2) : {Hp.V.rc(_, m2, r, d) == True{} : Bool};
        Hp.view.rc_more(n, dn, m2, r, d, hrc_m2)) : {Hp.V.rc(n2, m2, r, d) == True{} : Bool}}
      K.bool.and_i(Hp.V.is(Hp.V.at(x, st2, r, d), t), Hp.V.rc(n2, m2, r, d), cl.v_is_of_some(Hp.V.at(x, st2, r, d), t, etm2), hrc2))

def cl.cf_step_vcells(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +hfr: U32, +t_c: U32,
  +r: U32, +d: Nat, +t: Bk.Term,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +hheld: {Hp.V.held.at(x, st, r, d, t) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), r), x, st, L) == True{} : Bool}) ->
  {Hp.V.cells(U32.to_nat(Lg.St.next(cl.cf_st_end(st, c, hfr, t_c))), Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), r) ==
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), r) : List<&2, U32>}:
  +st2 = cl.cf_st_end(st, c, hfr, t_c)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +n = U32.to_nat(Lg.St.next(st))
  +n2 = U32.to_nat(Lg.St.next(st2))
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  cl.fix_elim(x, st, hfix, {Hp.V.cells(n2, m2, r) == Hp.V.cells(n, m, r) : List<&2, U32>},
    +_ => +_ => +_ => +_ => +_ => +hle214 => +hnregs => +_ => +_ => +_ =>
      +etm = cl.vheld_at_some(x, st, r, d, t, hheld)
      +hag = cl.cf_agree_outside(Hp.V.cells(n, m, r), st, c, hfr, t_c, hnregs,
        cl.vcells_not_mem_arg(x, st, r, d, t, c, etm, etg_c), cl.all_in_not_mem_p(Hp.V.cells(n, m, r), x, st, L, hroom, hin))
      +etm_m2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(n, x, m2, r, d), Hp.V.tm(n, x, m, r, d), Some{t}, Hp.view.frame(n, x, m, m2, r, d, hag), etm)
      +dn = Bool.pick(Nat, U32.is_zero(Lg.St.reg(st, Mc.R.free())), 1n, 0n)
      +en2 = cl.cf_end_next_add(st, c, hfr, t_c, hnregs, hle214)
      Equal.trans(List<&2, U32>, Hp.V.cells(n2, m2, r), Hp.V.cells(n, m2, r), Hp.V.cells(n, m, r),
        Equal.trans(List<&2, U32>, Hp.V.cells(n2, m2, r), Hp.V.cells(Nat.add(n, dn), m2, r), Hp.V.cells(n, m2, r),
          Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, m2, r), n2, Nat.add(n, dn), en2),
          cl.vcells_more(n, dn, x, m2, r, d, t, etm_m2)),
        cl.vcells_agree(n, m, m2, r, hag)))

# Rts, Frs, Chs preservation for Call.frames
# ------------------------------------------

def cl.cf_step_rts(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +hfr: U32, +t_c: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +hown_c: {Hp.V.own(x, st, c) == True{} : Bool},
  +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +hrts: {Hp.Rts(rs, x, st) == True{} : Bool}, +hin: {Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L) == True{} : Bool}) ->
  {Hp.Rts(rs, x, cl.cf_st_end(st, c, hfr, t_c)) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+r, +d, +t}, +rest}:
      +st2 = cl.cf_st_end(st, c, hfr, t_c)
      +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
      +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
      +hsame = cl.cf_end_same(st, c, hfr, t_c)
      +p1 = Hp.V.own(x, st, r) || Hp.V.img(x, Lg.St.cells(st), r)
      +p2 = Cr.Cir.is_cell(r, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +p3 = Hp.V.held.at(x, st, r, d, t)
      +h123 = K.bool.and_l(p1 && p2 && p3, Hp.Rts(rest, x, st), hrts)
      +hr = K.bool.and_r(p1 && p2 && p3, Hp.Rts(rest, x, st), hrts)
      +h12 = K.bool.and_l(p1 && p2, p3, h123)
      +h3 = K.bool.and_r(p1 && p2, p3, h123)
      +h1 = K.bool.and_l(p1, p2, h12)
      +h2 = K.bool.and_r(p1, p2, h12)
      +hin1 = cl.v_all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), r), Hp.Rts.cells(rest, st), x, st, L, hin)
      +hin2 = cl.v_all_in_app_r(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), r), Hp.Rts.cells(rest, st), x, st, L, hin)
      cl.fix_elim(x, st, hfix, {Hp.Rts(Con{Hp.Rt{r, d, t}, rest}, x, st2) == True{} : Bool},
        +_ => +_ => +_ => +himfi => +_ => +hle214 => +hnregs => +_ => +_ => +_ =>
          +hnx_ge = cl.cf_end_next_ge(st, c, hfr, t_c, hnregs, hle214)
          +eim = cl.same_image(st, st2, Mv.Call.frames.scr(), hsame)
          +efi = cl.same_first(st, st2, Mv.Call.frames.scr(), hsame)
          +hp1_2 = cl.or_elim(Hp.V.own(x, st, r), Hp.V.img(x, Lg.St.cells(st), r),
            {Hp.V.own(x, st2, r) || Hp.V.img(x, Lg.St.cells(st2), r) == True{} : Bool}, h1,
            +ho => K.bool.or_l(Hp.V.own(x, st2, r), Hp.V.img(x, Lg.St.cells(st2), r),
              K.bool.and_i(U32.is_le(Hp.Cx.fi(x), r), U32.is_lt(r, Lg.St.next(st2)),
                K.bool.and_l(U32.is_le(Hp.Cx.fi(x), r), U32.is_lt(r, Lg.St.next(st)), ho),
                cl.u32_lt_le(r, Lg.St.next(st), Lg.St.next(st2), K.bool.and_r(U32.is_le(Hp.Cx.fi(x), r), U32.is_lt(r, Lg.St.next(st)), ho), hnx_ge))),
            +hi =>
              +h12i = K.bool.and_l(Bool.not(U32.is_zero(r)) && U32.is_le(r, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), r, Mc.F.static()), hi)
              +hrim = K.bool.and_r(Bool.not(U32.is_zero(r)), U32.is_le(r, Hp.Cx.im(x)), h12i)
              +hge_c = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown_c)
              +hge_p = cl.alloc_cell_ge_fi(x, st, L, hpart, hfix)
              +hcr = Equal.trans(Bool, U32.is_eq(c, r), U32.is_eq(r, c), False{}, cl.u32_eq_sym(c, r),
                cl.u32_ne_of_lt(r, c, cl.u32_le_lt(r, Hp.Cx.im(x), c, hrim, cl.u32_lt_le(Hp.Cx.im(x), Hp.Cx.fi(x), c, himfi, hge_c))))
              +hpr = Equal.trans(Bool, U32.is_eq(R.Alloc.cell(st), r), U32.is_eq(r, R.Alloc.cell(st)), False{}, cl.u32_eq_sym(R.Alloc.cell(st), r),
                cl.u32_ne_of_lt(r, R.Alloc.cell(st), cl.u32_le_lt(r, Hp.Cx.im(x), R.Alloc.cell(st), hrim, cl.u32_lt_le(Hp.Cx.im(x), Hp.Cx.fi(x), R.Alloc.cell(st), himfi, hge_p))))
              +ecell = cl.cf_get_ne(st, c, hfr, t_c, r, hnregs, hcr, hpr)
              K.bool.or_r(Hp.V.own(x, st2, r), Hp.V.img(x, Lg.St.cells(st2), r),
                {(%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(st2), r), Cr.Cir.Cells.get(Lg.St.cells(st), r), ecell) :
                  {Bool.not(U32.is_zero(r)) && U32.is_le(r, Hp.Cx.im(x)) && U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0) == True{} : Bool}; hi) :
                  {Hp.V.img(x, Lg.St.cells(st2), r) == True{} : Bool}}))
          +hp2_2 = cl.or_elim(Bool.not(U32.is_zero(r)) && U32.is_le(r, Lg.St.image(st)), U32.is_le(Lg.St.first(st), r) && U32.is_lt(r, Lg.St.next(st)),
            {Cr.Cir.is_cell(r, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) == True{} : Bool}, h2,
            +ha => K.bool.or_l(Bool.not(U32.is_zero(r)) && U32.is_le(r, Lg.St.image(st2)), U32.is_le(Lg.St.first(st2), r) && U32.is_lt(r, Lg.St.next(st2)),
              {(%Equal.sym(U32, Lg.St.image(st2), Lg.St.image(st), eim) : {Bool.not(U32.is_zero(r)) && U32.is_le(r, _) == True{} : Bool}; ha) :
                {Bool.not(U32.is_zero(r)) && U32.is_le(r, Lg.St.image(st2)) == True{} : Bool}}),
            +hb => K.bool.or_r(Bool.not(U32.is_zero(r)) && U32.is_le(r, Lg.St.image(st2)), U32.is_le(Lg.St.first(st2), r) && U32.is_lt(r, Lg.St.next(st2)),
              K.bool.and_i(U32.is_le(Lg.St.first(st2), r), U32.is_lt(r, Lg.St.next(st2)),
                {(%Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), efi) : {U32.is_le(_, r) == True{} : Bool}; K.bool.and_l(U32.is_le(Lg.St.first(st), r), U32.is_lt(r, Lg.St.next(st)), hb)) :
                  {U32.is_le(Lg.St.first(st2), r) == True{} : Bool}},
                cl.u32_lt_le(r, Lg.St.next(st), Lg.St.next(st2), K.bool.and_r(U32.is_le(Lg.St.first(st), r), U32.is_lt(r, Lg.St.next(st)), hb), hnx_ge))))
          +hp3_2 = cl.cf_step_held_at(x, st, L, c, hfr, t_c, r, d, t, hroom, etg_c, h3, hin1)
          K.bool.and_i((Hp.V.own(x, st2, r) || Hp.V.img(x, Lg.St.cells(st2), r)) && Cr.Cir.is_cell(r, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) && Hp.V.held.at(x, st2, r, d, t),
            Hp.Rts(rest, x, st2),
            K.bool.and_i((Hp.V.own(x, st2, r) || Hp.V.img(x, Lg.St.cells(st2), r)) && Cr.Cir.is_cell(r, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
              Hp.V.held.at(x, st2, r, d, t),
              K.bool.and_i(Hp.V.own(x, st2, r) || Hp.V.img(x, Lg.St.cells(st2), r), Cr.Cir.is_cell(r, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)), hp1_2, hp2_2), hp3_2),
            cl.cf_step_rts(rest, x, st, L, c, hfr, t_c, hroom, hown_c, etg_c, hr, hin2)))

def cl.fk_tag_ne_arg(kind: A.FK) -> {U32.is_eq(A.FK.tag(kind), Mc.K.arg()) == False{} : Bool}:
  match kind:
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

def cl.cf_frs_hin_f2(kind: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +fc: U32,
  +hin_p: {Hp.V.all.in(Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, Lg.St.cells(st), fc), Hp.Fd(3n, Lg.St.cells(st), fc)], [Hp.Fd(2n, Lg.St.cells(st), fc)]), st), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), fc)), x, st, L) == True{} : Bool}:
  match kind:
    case A.FK.rwt{}:
      cl.v_all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), fc)),
        List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), fc)), []), x, st, L, hin_p)
    case A.FK.arg{}:
      cl.v_all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), fc)), [], x, st, L, hin_p)
    case A.FK.val{}:
      cl.v_all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), fc)), [], x, st, L, hin_p)
    case A.FK.fun{}:
      cl.v_all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), fc)), [], x, st, L, hin_p)
    case A.FK.let{}:
      cl.v_all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), fc)), [], x, st, L, hin_p)
    case A.FK.tupb{}:
      cl.v_all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), fc)), [], x, st, L, hin_p)
    case A.FK.tupa{}:
      cl.v_all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), fc)), [], x, st, L, hin_p)
    case A.FK.minb{}:
      cl.v_all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), fc)), [], x, st, L, hin_p)
    case A.FK.mina{}:
      cl.v_all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), fc)), [], x, st, L, hin_p)

def cl.cf_frs_hb2(kind: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +hfr: U32, +t_c: U32, +fc: U32, +fb: Bk.Term,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +hb: {Hp.V.frame.b(kind, x, st, Hp.Fd(3n, Lg.St.cells(st), fc), fb) == True{} : Bool},
  +hin_p: {Hp.V.all.in(Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, Lg.St.cells(st), fc), Hp.Fd(3n, Lg.St.cells(st), fc)], [Hp.Fd(2n, Lg.St.cells(st), fc)]), st), x, st, L) == True{} : Bool}) ->
  {Hp.V.frame.b(kind, x, cl.cf_st_end(st, c, hfr, t_c), Hp.Fd(3n, Lg.St.cells(st), fc), fb) == True{} : Bool}:
  match kind:
    case A.FK.rwt{}:
      +m = Lg.St.cells(st)
      +hin_f3 = cl.v_all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m, fc)), [], x, st, L,
        cl.v_all_in_app_r(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, fc)),
          List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(3n, m, fc)), []), x, st, L, hin_p))
      cl.cf_step_held_at(x, st, L, c, hfr, t_c, Hp.Fd(3n, m, fc), 0n, fb, hroom, etg_c, hb, hin_f3)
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

def cl.cf_step_frs_old(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs_all: List<&2, U32>,
  +c: U32, +hfr: U32, +t_c: U32, +fc: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +hcov: {Hp.Cov.go(L, Lg.St.cells(st), hs_all) == True{} : Bool},
  +hfrs: {Hp.Frs.go(fs, x, st, fc) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Frs.cells(fs, st, fc), x, st, L) == True{} : Bool}) ->
  {Hp.Frs.go(fs, x, cl.cf_st_end(st, c, hfr, t_c), fc) == True{} : Bool} &
  {Hp.Frs.nodes(fs, Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), fc) == Hp.Frs.nodes(fs, Lg.St.cells(st), fc) : List<&2, U32>}:
  match fs:
    case Nil{}:
      Tuple{hfrs, {==}}
    case Con{+fr, +rest}:
      +st2 = cl.cf_st_end(st, c, hfr, t_c)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +p0 = R.Alloc.cell(st)
      +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
      +hsame = cl.cf_end_same(st, c, hfr, t_c)
      +p1 = Hp.V.own(x, st, fc)
      +p2 = Cr.Cir.is_cell(fc, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +p3 = Hp.V.frame(x, st, fc, fr)
      +h123 = K.bool.and_l(p1 && p2 && p3, Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, fc)), hfrs)
      +hfr_r = K.bool.and_r(p1 && p2 && p3, Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, fc)), hfrs)
      +h12 = K.bool.and_l(p1 && p2, p3, h123)
      +h3 = K.bool.and_r(p1 && p2, p3, h123)
      +h1 = K.bool.and_l(p1, p2, h12)
      +h2 = K.bool.and_r(p1, p2, h12)
      +hin_fc = K.bool.and_l(Hp.V.in(x, st, L, fc), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc))), x, st, L), hin)
      +hin_r = K.bool.and_r(Hp.V.in(x, st, L, fc), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc))), x, st, L), hin)
      +hin_ptrs = cl.v_all_in_app_l(Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc)), x, st, L, hin_r)
      +hin_rest = cl.v_all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc)), x, st, L, hin_r)
      +hm_fc = cl.v_in_own_mem(x, st, L, fc, hfix, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), fc), U32.is_lt(fc, Lg.St.next(st)), h1), hin_fc)
      -G = {Hp.Frs.go(Con{fr, rest}, x, st2, fc) == True{} : Bool} & {Hp.Frs.nodes(Con{fr, rest}, m2, fc) == Hp.Frs.nodes(Con{fr, rest}, m, fc) : List<&2, U32>}
      cl.fix_elim(x, st, hfix, G,
        +_ => +_ => +_ => +_ => +_ => +hle214 => +hnregs => +_ => +_ => +_ =>
          +hnx_ge = cl.cf_end_next_ge(st, c, hfr, t_c, hnregs, hle214)
          +eim = cl.same_image(st, st2, Mv.Call.frames.scr(), hsame)
          +efi = cl.same_first(st, st2, Mv.Call.frames.scr(), hsame)
          cl.cov_go_mem(L, m, hs_all, fc, hcov, hm_fc, G,
            +hnb_fc => +_ => +_ =>
              cl.vframe_elim(x, st, fc, fr, h3, G,
                +kind => +fq => +fk => +fa => +fb => +efr => +hns => +etg => +eqn => +ekn => +ha => +hb =>
                  +hcfc = K.bool.case(U32.is_eq(c, fc), {U32.is_eq(c, fc) == False{} : Bool},
                    +he =>
                      +et1 = Equal.trans(U32, A.FK.tag(kind), Hp.Tg(m, fc), Mc.K.arg(), Equal.sym(U32, Hp.Tg(m, fc), A.FK.tag(kind), etg),
                        Equal.trans(U32, Hp.Tg(m, fc), Hp.Tg(m, c), Mc.K.arg(), Equal.cong(U32, U32, z => Hp.Tg(m, z), fc, c, Equal.sym(U32, c, fc, cl.u32_eq_ok(c, fc, he))), etg_c))
                      K.bool.tf2({U32.is_eq(c, fc) == False{} : Bool}, U32.is_eq(A.FK.tag(kind), Mc.K.arg()),
                        (%Equal.sym(U32, A.FK.tag(kind), Mc.K.arg(), et1) : {U32.is_eq(_, Mc.K.arg()) == True{} : Bool}; cl.u32_eq_refl(Mc.K.arg())), cl.fk_tag_ne_arg(kind)),
                    +hf => hf)
                  +hpfc = Equal.trans(Bool, U32.is_eq(p0, fc), U32.is_eq(fc, p0), False{}, cl.u32_eq_sym(p0, fc), cl.v_in_not_p(x, st, L, hroom, fc, hin_fc))
                  +ecell = cl.cf_get_ne(st, c, hfr, t_c, fc, hnregs, hcfc, hpfc)
                  +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, fc), Cr.Cir.Cells.get(m, fc), ecell)
                  +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, fc), Cr.Cir.Cells.get(m, fc), ecell)
                  +ef2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m2, fc), Cr.Cir.Cells.get(m, fc), ecell)
                  +ef3 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m2, fc), Cr.Cir.Cells.get(m, fc), ecell)
                  +ep_fc = cl.vframe_ptrs_eq(x, st, fc, kind, fq, fk, fa, fb, hnb_fc, etg)
                  +hin_p = {(%ep_fc : {Hp.V.all.in(Hp.V.cells.ptrs(_, st), x, st, L) == True{} : Bool}; hin_ptrs) :
                    {Hp.V.all.in(Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, m, fc), Hp.Fd(3n, m, fc)], [Hp.Fd(2n, m, fc)]), st), x, st, L) == True{} : Bool}}
                  +hin_f2 = cl.cf_frs_hin_f2(kind, x, st, L, fc, hin_p)
                  +ha2 = cl.cf_step_held_at(x, st, L, c, hfr, t_c, Hp.Fd(2n, m, fc), Hp.V.FK.depth(kind), fa, hroom, etg_c, ha, hin_f2)
                  +hb2 = cl.cf_frs_hb2(kind, x, st, L, c, hfr, t_c, fc, fb, hroom, etg_c, hb, hin_p)
                  +hvfr_af = K.bool.and_i(Bool.not(Hp.Fl(m2, fc, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, fc), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m2, fc), Mc.Img.quan(fq)) &&
                      Hp.V.beq(Hp.Fl(m2, fc, Mc.F.known()), fk) && Hp.V.held.at(x, st2, Hp.Fd(2n, m2, fc), Hp.V.FK.depth(kind), fa),
                    Hp.V.frame.b(kind, x, st2, Hp.Fd(3n, m2, fc), fb),
                    K.bool.and_i(Bool.not(Hp.Fl(m2, fc, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, fc), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m2, fc), Mc.Img.quan(fq)) &&
                        Hp.V.beq(Hp.Fl(m2, fc, Mc.F.known()), fk),
                      Hp.V.held.at(x, st2, Hp.Fd(2n, m2, fc), Hp.V.FK.depth(kind), fa),
                      K.bool.and_i(Bool.not(Hp.Fl(m2, fc, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, fc), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m2, fc), Mc.Img.quan(fq)),
                        Hp.V.beq(Hp.Fl(m2, fc, Mc.F.known()), fk),
                        K.bool.and_i(Bool.not(Hp.Fl(m2, fc, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, fc), A.FK.tag(kind)),
                          U32.is_eq(Hp.Qn(m2, fc), Mc.Img.quan(fq)),
                          K.bool.and_i(Bool.not(Hp.Fl(m2, fc, Mc.F.static())), U32.is_eq(Hp.Tg(m2, fc), A.FK.tag(kind)),
                            (%Equal.sym(U32, Hp.Fd(0n, m2, fc), Hp.Fd(0n, m, fc), ef0) : {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) == True{} : Bool};
                            (%Equal.sym(Bool, Hp.Fl(m, fc, Mc.F.static()), False{}, hns) : {Bool.not(_) == True{} : Bool}; {==})),
                            (%Equal.sym(U32, Hp.Fd(0n, m2, fc), Hp.Fd(0n, m, fc), ef0) : {U32.is_eq(U32.and(_, 63), A.FK.tag(kind)) == True{} : Bool};
                            (%Equal.sym(U32, Hp.Tg(m, fc), A.FK.tag(kind), etg) : {U32.is_eq(_, A.FK.tag(kind)) == True{} : Bool}; cl.u32_eq_refl(A.FK.tag(kind))))),
                          (%Equal.sym(U32, Hp.Fd(0n, m2, fc), Hp.Fd(0n, m, fc), ef0) : {U32.is_eq(U32.and(U32.shrn(_, 6n), 3), Mc.Img.quan(fq)) == True{} : Bool};
                          (%Equal.sym(U32, Hp.Qn(m, fc), Mc.Img.quan(fq), eqn) : {U32.is_eq(_, Mc.Img.quan(fq)) == True{} : Bool}; cl.u32_eq_refl(Mc.Img.quan(fq))))),
                        (%Equal.sym(U32, Hp.Fd(0n, m2, fc), Hp.Fd(0n, m, fc), ef0) : {Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.known()), 0), fk) == True{} : Bool};
                        (%Equal.sym(Bool, Hp.Fl(m, fc, Mc.F.known()), fk, ekn) : {Hp.V.beq(_, fk) == True{} : Bool}; cl.beq_refl(fk)))),
                      (%Equal.sym(U32, Hp.Fd(2n, m2, fc), Hp.Fd(2n, m, fc), ef2) : {Hp.V.held.at(x, st2, _, Hp.V.FK.depth(kind), fa) == True{} : Bool}; ha2)),
                    (%Equal.sym(U32, Hp.Fd(3n, m2, fc), Hp.Fd(3n, m, fc), ef3) : {Hp.V.frame.b(kind, x, st2, _, fb) == True{} : Bool}; hb2))
                  +hvfr2 = {(%Equal.sym(A.AF, fr, A.AF{kind, fq, fk, fa, fb}, efr) : {Hp.V.frame(x, st2, fc, _) == True{} : Bool}; hvfr_af) : {Hp.V.frame(x, st2, fc, fr) == True{} : Bool}}
                  +hown_fc2 = K.bool.and_i(U32.is_le(Hp.Cx.fi(x), fc), U32.is_lt(fc, Lg.St.next(st2)),
                    K.bool.and_l(U32.is_le(Hp.Cx.fi(x), fc), U32.is_lt(fc, Lg.St.next(st)), h1),
                    cl.u32_lt_le(fc, Lg.St.next(st), Lg.St.next(st2), K.bool.and_r(U32.is_le(Hp.Cx.fi(x), fc), U32.is_lt(fc, Lg.St.next(st)), h1), hnx_ge))
                  +hcell_fc2 = cl.or_elim(Bool.not(U32.is_zero(fc)) && U32.is_le(fc, Lg.St.image(st)), U32.is_le(Lg.St.first(st), fc) && U32.is_lt(fc, Lg.St.next(st)),
                    {Cr.Cir.is_cell(fc, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) == True{} : Bool}, h2,
                    +ha_c => K.bool.or_l(Bool.not(U32.is_zero(fc)) && U32.is_le(fc, Lg.St.image(st2)), U32.is_le(Lg.St.first(st2), fc) && U32.is_lt(fc, Lg.St.next(st2)),
                      {(%Equal.sym(U32, Lg.St.image(st2), Lg.St.image(st), eim) : {Bool.not(U32.is_zero(fc)) && U32.is_le(fc, _) == True{} : Bool}; ha_c) :
                        {Bool.not(U32.is_zero(fc)) && U32.is_le(fc, Lg.St.image(st2)) == True{} : Bool}}),
                    +hb_c => K.bool.or_r(Bool.not(U32.is_zero(fc)) && U32.is_le(fc, Lg.St.image(st2)), U32.is_le(Lg.St.first(st2), fc) && U32.is_lt(fc, Lg.St.next(st2)),
                      K.bool.and_i(U32.is_le(Lg.St.first(st2), fc), U32.is_lt(fc, Lg.St.next(st2)),
                        {(%Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), efi) : {U32.is_le(_, fc) == True{} : Bool}; K.bool.and_l(U32.is_le(Lg.St.first(st), fc), U32.is_lt(fc, Lg.St.next(st)), hb_c)) :
                          {U32.is_le(Lg.St.first(st2), fc) == True{} : Bool}},
                        cl.u32_lt_le(fc, Lg.St.next(st), Lg.St.next(st2), K.bool.and_r(U32.is_le(Lg.St.first(st), fc), U32.is_lt(fc, Lg.St.next(st)), hb_c), hnx_ge))))
                  cl.pair_elim({Hp.Frs.go(rest, x, st2, Hp.Fd(1n, m, fc)) == True{} : Bool},
                    {Hp.Frs.nodes(rest, m2, Hp.Fd(1n, m, fc)) == Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, fc)) : List<&2, U32>}, G,
                    cl.cf_step_frs_old(rest, x, st, L, hs_all, c, hfr, t_c, Hp.Fd(1n, m, fc), hroom, etg_c, hcov, hfr_r, hin_rest),
                    hrest_go => erest_nd =>
                      Tuple{K.bool.and_i(Hp.V.own(x, st2, fc) && Cr.Cir.is_cell(fc, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) && Hp.V.frame(x, st2, fc, fr),
                          Hp.Frs.go(rest, x, st2, Hp.Fd(1n, m2, fc)),
                          K.bool.and_i(Hp.V.own(x, st2, fc) && Cr.Cir.is_cell(fc, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)), Hp.V.frame(x, st2, fc, fr),
                            K.bool.and_i(Hp.V.own(x, st2, fc), Cr.Cir.is_cell(fc, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)), hown_fc2, hcell_fc2), hvfr2),
                          (%Equal.sym(U32, Hp.Fd(1n, m2, fc), Hp.Fd(1n, m, fc), ef1) : {Hp.Frs.go(rest, x, st2, _) == True{} : Bool}; hrest_go)),
                        Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{fc, z}, Hp.Frs.nodes(rest, m2, Hp.Fd(1n, m2, fc)), Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, fc)),
                          (%Equal.sym(U32, Hp.Fd(1n, m2, fc), Hp.Fd(1n, m, fc), ef1) : {Hp.Frs.nodes(rest, m2, _) == Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, fc)) : List<&2, U32>}; erest_nd))}))))

def cl.frs_nodes_in_cells(fs: List<&2, A.AF>, +st: Cr.Cir.State, +fc: U32, +q: U32,
  +hm: {K.Mem(Hp.Frs.nodes(fs, Lg.St.cells(st), fc), q) == True{} : Bool}) ->
  {K.Mem(Hp.Frs.cells(fs, st, fc), q) == True{} : Bool}:
  match fs:
    case Nil{}:
      hm
    case Con{_, +rest}:
      cl.or_elim(U32.is_eq(fc, q), K.Mem(Hp.Frs.nodes(rest, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), fc)), q),
        {K.Mem(Hp.Frs.cells(Con{A.AF{A.FK.arg{}, Bk.Quan.Q0{}, False{}, Bk.Term.Efq{}, Bk.Term.Efq{}}, rest}, st, fc), q) == True{} : Bool}, hm,
        +he => K.bool.or_l(U32.is_eq(fc, q), K.Mem(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), fc))), q), he),
        +hr => K.bool.or_r(U32.is_eq(fc, q), K.Mem(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), fc))), q),
          cl.mem_app_r(Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), fc)), q,
            cl.frs_nodes_in_cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), fc), q, hr))))

def cl.cf_step_frs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +rest: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{c, Con{A.Ag{q, k, t}, rest}}, chs}) == True{} : Bool},
  +hroom2: {Hp.Room(x, cl.cf_st_end(st, c, U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), Hp.Fd(2n, Lg.St.cells(st), c)), Con{R.Alloc.cell(st), cl.remove(L, c)}) == True{} : Bool}) ->
  {Hp.Frs(Con{A.AF{A.FK.val{}, q, k, t, t}, fs}, x, cl.cf_st_end(st, c, U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), Hp.Fd(2n, Lg.St.cells(st), c))) == True{} : Bool}:
  +ag = {A.Ag{q, k, t} : A.Ag}
  +chs0 = {Con{Hp.Ch{c, Con{ag, rest}}, chs} : List<&2, Hp.Ch>}
  +hfr = U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0))
  +t_c = Hp.Fd(2n, Lg.St.cells(st), c)
  +st2 = cl.cf_st_end(st, c, hfr, t_c)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +p0 = R.Alloc.cell(st)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +fr1 = {A.AF{A.FK.val{}, q, k, t, t} : A.AF}
  +fs1 = {Con{fr1, fs} : List<&2, A.AF>}
  +hroom = cl.h_room(x, st, L, rs, fs, chs0, hs)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hpart2 = K.bool.and_l(Hp.Part(x, st2, Con{p0, cl.remove(L, c)}), Hp.Fix(x, st2), hroom2)
  +hfix2 = K.bool.and_r(Hp.Part(x, st2, Con{p0, cl.remove(L, c)}), Hp.Fix(x, st2), hroom2)
  +hn = cl.fix_nregs(x, st, hfix)
  +hmc = cl.cf_c_in_L(x, st, L, rs, fs, chs, c, q, k, t, rest, hs)
  +hcnp = cl.cf_c_ne_p(x, st, L, c, hpart, hmc)
  cl.h_elim(x, st, L, rs, fs, chs0, hs, {Hp.Frs(fs1, x, st2) == True{} : Bool},
    +_ => +_ => +_ => +_ => +hfrs => +hchs => +hcov =>
      +held = Hp.V.held(st, rs, fs, chs0)
      +hcov12 = K.bool.and_l(Hp.Cov.go(L, m, held) && Hp.V.all.in(held, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hcov_go = K.bool.and_l(Hp.Cov.go(L, m, held), Hp.V.all.in(held, x, st, L), hcov12)
      +hall_in = K.bool.and_r(Hp.Cov.go(L, m, held), Hp.V.all.in(held, x, st, L), hcov12)
      +hin_fc = cl.v_all_in_app_r(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, sp), Hp.Chs.cells(chs0, st)), x, st, L, hall_in)
      +hin_frs = cl.v_all_in_app_l(Hp.Frs.cells(fs, st, sp), Hp.Chs.cells(chs0, st), x, st, L, hin_fc)
      +hin_chs = cl.v_all_in_app_r(Hp.Frs.cells(fs, st, sp), Hp.Chs.cells(chs0, st), x, st, L, hin_fc)
      +hfrs_go = K.bool.and_l(Hp.Frs.go(fs, x, st, sp), Hp.V.nodup(Hp.Frs.nodes(fs, m, sp)), hfrs)
      +hfrs_nd = K.bool.and_r(Hp.Frs.go(fs, x, st, sp), Hp.V.nodup(Hp.Frs.nodes(fs, m, sp)), hfrs)
      cl.chs_head_elim(x, st, c, q, k, t, rest, chs, hchs, {Hp.Frs(fs1, x, st2) == True{} : Bool},
        +_ => +_ => +_ => +etg_c => +_ => +_ => +hheld_tc => +_ => +_ =>
          cl.cov_go_mem(L, m, held, c, hcov_go, hmc, {Hp.Frs(fs1, x, st2) == True{} : Bool},
            +hnb_c => +_ => +_ =>
              +ep_c = cl.cf_ptrs_c(m, c, hnb_c, etg_c)
              +hin_c_r = K.bool.and_r(Hp.V.in(x, st, L, c),
                Hp.V.all.in(List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), Hp.Chs.cells(chs, st)), x, st, L), hin_chs)
              +hin_ptrs_c = cl.v_all_in_app_l(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L,
                cl.v_all_in_app_l(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), Hp.Chs.cells(chs, st), x, st, L, hin_c_r))
              +hin_tc = cl.v_all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, t_c), [], x, st, L,
                {(%ep_c : {Hp.V.all.in(Hp.V.cells.ptrs(_, st), x, st, L) == True{} : Bool}; hin_ptrs_c) :
                  {Hp.V.all.in(List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, t_c), []), x, st, L) == True{} : Bool}})
              +htc2 = cl.cf_step_held_at(x, st, L, c, hfr, t_c, t_c, 0n, t, hroom, etg_c, hheld_tc, hin_tc)
              +ecell_p = cl.cf_get_p(st, c, hfr, t_c, hn, hcnp)
              +ef0_p = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, p0), Cr.Cir.Cell{hfr, sp, t_c, 0, 0}, ecell_p)
              +ef1_p = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, p0), Cr.Cir.Cell{hfr, sp, t_c, 0, 0}, ecell_p)
              +ef2_p = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m2, p0), Cr.Cir.Cell{hfr, sp, t_c, 0, 0}, ecell_p)
              +hvfr_p = K.bool.and_i(Bool.not(Hp.Fl(m2, p0, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, p0), 33) && U32.is_eq(Hp.Qn(m2, p0), Mc.Img.quan(q)) &&
                  Hp.V.beq(Hp.Fl(m2, p0, Mc.F.known()), k) && Hp.V.held.at(x, st2, Hp.Fd(2n, m2, p0), 0n, t),
                True{},
                K.bool.and_i(Bool.not(Hp.Fl(m2, p0, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, p0), 33) && U32.is_eq(Hp.Qn(m2, p0), Mc.Img.quan(q)) &&
                    Hp.V.beq(Hp.Fl(m2, p0, Mc.F.known()), k),
                  Hp.V.held.at(x, st2, Hp.Fd(2n, m2, p0), 0n, t),
                  K.bool.and_i(Bool.not(Hp.Fl(m2, p0, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, p0), 33) && U32.is_eq(Hp.Qn(m2, p0), Mc.Img.quan(q)),
                    Hp.V.beq(Hp.Fl(m2, p0, Mc.F.known()), k),
                    K.bool.and_i(Bool.not(Hp.Fl(m2, p0, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, p0), 33),
                      U32.is_eq(Hp.Qn(m2, p0), Mc.Img.quan(q)),
                      K.bool.and_i(Bool.not(Hp.Fl(m2, p0, Mc.F.static())), U32.is_eq(Hp.Tg(m2, p0), 33),
                        (%Equal.sym(U32, Hp.Fd(0n, m2, p0), hfr, ef0_p) : {Bool.not(U32.is_ne(U32.and(_, 1024), 0)) == True{} : Bool};
                        (%Equal.sym(Bool, U32.is_ne(U32.and(hfr, 1024), 0), False{}, cl.hfr_static(q, k)) : {Bool.not(_) == True{} : Bool}; {==})),
                        (%Equal.sym(U32, Hp.Fd(0n, m2, p0), hfr, ef0_p) : {U32.is_eq(U32.and(_, 63), 33) == True{} : Bool};
                        (%Equal.sym(U32, U32.and(hfr, 63), 33, cl.hfr_tg(q, k)) : {U32.is_eq(_, 33) == True{} : Bool}; {==}))),
                      (%Equal.sym(U32, Hp.Fd(0n, m2, p0), hfr, ef0_p) : {U32.is_eq(U32.and(U32.shrn(_, 6n), 3), Mc.Img.quan(q)) == True{} : Bool};
                      (%Equal.sym(U32, U32.and(U32.shrn(hfr, 6n), 3), Mc.Img.quan(q), cl.hfr_qn(q, k)) : {U32.is_eq(_, Mc.Img.quan(q)) == True{} : Bool}; cl.u32_eq_refl(Mc.Img.quan(q))))),
                    (%Equal.sym(U32, Hp.Fd(0n, m2, p0), hfr, ef0_p) : {Hp.V.beq(U32.is_ne(U32.and(_, 2048), 0), k) == True{} : Bool};
                    (%Equal.sym(Bool, U32.is_ne(U32.and(hfr, 2048), 0), k, cl.hfr_known(q, k)) : {Hp.V.beq(_, k) == True{} : Bool}; cl.beq_refl(k)))),
                  (%Equal.sym(U32, Hp.Fd(2n, m2, p0), t_c, ef2_p) : {Hp.V.held.at(x, st2, _, 0n, t) == True{} : Bool}; htc2)),
                {==})
              cl.part_elim(x, st2, Con{p0, cl.remove(L, c)}, hpart2, {Hp.Frs(fs1, x, st2) == True{} : Bool},
                +F2 => +_ => +_ => +hown2 => +_ =>
                  +hown_p2 = K.bool.and_l(Hp.V.own(x, st2, p0), Hp.V.all.own(List.append(&2, U32, cl.remove(L, c), F2), x, st2), hown2)
                  cl.fix_elim(x, st2, hfix2, {Hp.Frs(fs1, x, st2) == True{} : Bool},
                    +_ => +_ => +efi2 => +_ => +_ => +_ => +_ => +_ => +_ => +_ =>
                      +hcell_p2 = K.bool.or_r(Bool.not(U32.is_zero(p0)) && U32.is_le(p0, Lg.St.image(st2)), U32.is_le(Lg.St.first(st2), p0) && U32.is_lt(p0, Lg.St.next(st2)),
                        {(%efi2 : {U32.is_le(_, p0) && U32.is_lt(p0, Lg.St.next(st2)) == True{} : Bool}; hown_p2) :
                          {U32.is_le(Lg.St.first(st2), p0) && U32.is_lt(p0, Lg.St.next(st2)) == True{} : Bool}})
                      cl.cf_end_regs(st, c, hfr, t_c, hn, {Hp.Frs(fs1, x, st2) == True{} : Bool},
                        +_ => +hsp_reg => +_ =>
                          +esp2 = cl.reg_val(st2, Mc.R.sp(), p0, hsp_reg)
                          cl.pair_elim({Hp.Frs.go(fs, x, st2, sp) == True{} : Bool},
                            {Hp.Frs.nodes(fs, m2, sp) == Hp.Frs.nodes(fs, m, sp) : List<&2, U32>},
                            {Hp.Frs(fs1, x, st2) == True{} : Bool},
                            cl.cf_step_frs_old(fs, x, st, L, held, c, hfr, t_c, sp, hroom, etg_c, hcov_go, hfrs_go, hin_frs),
                            hrest_go => erest_nd =>
                              +hnp_frs = K.bool.case(K.Mem(Hp.Frs.nodes(fs, m, sp), p0), {K.Mem(Hp.Frs.nodes(fs, m, sp), p0) == False{} : Bool},
                                +hm => K.bool.tf2({K.Mem(Hp.Frs.nodes(fs, m, sp), p0) == False{} : Bool}, K.Mem(Hp.Frs.cells(fs, st, sp), p0),
                                  cl.frs_nodes_in_cells(fs, st, sp, p0, hm), cl.all_in_not_mem_p(Hp.Frs.cells(fs, st, sp), x, st, L, hroom, hin_frs)),
                                +hf => hf)
                              %Equal.sym(U32, Lg.St.reg(st2, Mc.R.sp()), p0, esp2) :
                                {Hp.Frs.go(fs1, x, st2, _) && Hp.V.nodup(Hp.Frs.nodes(fs1, m2, _)) == True{} : Bool}
                              K.bool.and_i(Hp.Frs.go(fs1, x, st2, p0), Hp.V.nodup(Hp.Frs.nodes(fs1, m2, p0)),
                                K.bool.and_i(Hp.V.own(x, st2, p0) && Cr.Cir.is_cell(p0, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) && Hp.V.frame(x, st2, p0, fr1),
                                  Hp.Frs.go(fs, x, st2, Hp.Fd(1n, m2, p0)),
                                  K.bool.and_i(Hp.V.own(x, st2, p0) && Cr.Cir.is_cell(p0, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)), Hp.V.frame(x, st2, p0, fr1),
                                    K.bool.and_i(Hp.V.own(x, st2, p0), Cr.Cir.is_cell(p0, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)), hown_p2, hcell_p2), hvfr_p),
                                  (%Equal.sym(U32, Hp.Fd(1n, m2, p0), sp, ef1_p) : {Hp.Frs.go(fs, x, st2, _) == True{} : Bool}; hrest_go)),
                                (%Equal.sym(U32, Hp.Fd(1n, m2, p0), sp, ef1_p) : {Hp.V.nodup(Con{p0, Hp.Frs.nodes(fs, m2, _)}) == True{} : Bool};
                                (%Equal.sym(List<&2, U32>, Hp.Frs.nodes(fs, m2, sp), Hp.Frs.nodes(fs, m, sp), erest_nd) : {Hp.V.nodup(Con{p0, _}) == True{} : Bool};
                                K.bool.and_i(Bool.not(K.Mem(Hp.Frs.nodes(fs, m, sp), p0)), Hp.V.nodup(Hp.Frs.nodes(fs, m, sp)),
                                  (%Equal.sym(Bool, K.Mem(Hp.Frs.nodes(fs, m, sp), p0), False{}, hnp_frs) : {Bool.not(_) == True{} : Bool}; {==}), hfrs_nd)))))))))))

def cl.cf_step_chs_go(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs_all: List<&2, U32>,
  +c: U32, +hfr: U32, +t_c: U32, +cc: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +hcov: {Hp.Cov.go(L, Lg.St.cells(st), hs_all) == True{} : Bool},
  +hgo: {Hp.Chs.go(as, x, st, cc) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(as, st, cc), x, st, L) == True{} : Bool},
  +hnc: {K.Mem(Hp.Chs.nodes.go(as, Lg.St.cells(st), cc), c) == False{} : Bool}) ->
  {Hp.Chs.go(as, x, cl.cf_st_end(st, c, hfr, t_c), cc) == True{} : Bool} &
  {Hp.Chs.nodes.go(as, Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), cc) == Hp.Chs.nodes.go(as, Lg.St.cells(st), cc) : List<&2, U32>}:
  match as:
    case Nil{}:
      Tuple{hgo, {==}}
    case Con{+ag, +rest}:
      +st2 = cl.cf_st_end(st, c, hfr, t_c)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +p0 = R.Alloc.cell(st)
      +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
      +hsame = cl.cf_end_same(st, c, hfr, t_c)
      +p1 = Hp.V.own(x, st, cc)
      +p2 = Cr.Cir.is_cell(cc, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +p3 = Bool.not(Hp.Fl(m, cc, Mc.F.static()))
      +p4 = U32.is_eq(Hp.Tg(m, cc), Mc.K.arg())
      +p5 = U32.is_eq(Hp.Qn(m, cc), Mc.Img.quan(Hp.V.ag.q(ag)))
      +p6 = Hp.V.beq(Hp.Fl(m, cc, Mc.F.known()), Hp.V.ag.k(ag))
      +p7 = Hp.V.held.at(x, st, Hp.Fd(2n, m, cc), 0n, Hp.V.ag.t(ag))
      +p8 = Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, cc))
      +a7 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, hgo)
      +h8 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, hgo)
      +hin_cc = K.bool.and_l(Hp.V.in(x, st, L, cc), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc))), x, st, L), hin)
      +hin_r = K.bool.and_r(Hp.V.in(x, st, L, cc), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc))), x, st, L), hin)
      +hin_ptrs = cl.v_all_in_app_l(Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc)), x, st, L, hin_r)
      +hin_rest = cl.v_all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc)), x, st, L, hin_r)
      +hccc = Equal.trans(Bool, U32.is_eq(c, cc), U32.is_eq(cc, c), False{}, cl.u32_eq_sym(c, cc), cl.or_fl(U32.is_eq(cc, c), K.Mem(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, cc)), c), hnc))
      +hnc_r = cl.or_fr(U32.is_eq(cc, c), K.Mem(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, cc)), c), hnc)
      +hpcc = Equal.trans(Bool, U32.is_eq(p0, cc), U32.is_eq(cc, p0), False{}, cl.u32_eq_sym(p0, cc), cl.v_in_not_p(x, st, L, hroom, cc, hin_cc))
      -G = {Hp.Chs.go(Con{ag, rest}, x, st2, cc) == True{} : Bool} & {Hp.Chs.nodes.go(Con{ag, rest}, m2, cc) == Hp.Chs.nodes.go(Con{ag, rest}, m, cc) : List<&2, U32>}
      cl.fix_elim(x, st, hfix, G,
        +_ => +_ => +_ => +_ => +_ => +hle214 => +hnregs => +_ => +_ => +_ =>
          +hnx_ge = cl.cf_end_next_ge(st, c, hfr, t_c, hnregs, hle214)
          +eim = cl.same_image(st, st2, Mv.Call.frames.scr(), hsame)
          +efi = cl.same_first(st, st2, Mv.Call.frames.scr(), hsame)
          +ecell = cl.cf_get_ne(st, c, hfr, t_c, cc, hnregs, hccc, hpcc)
          +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, cc), Cr.Cir.Cells.get(m, cc), ecell)
          +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, cc), Cr.Cir.Cells.get(m, cc), ecell)
          +ef2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m2, cc), Cr.Cir.Cells.get(m, cc), ecell)
          cl.and7_e(p1, p2, p3, p4, p5, p6, p7, a7, G,
            +h1 => +h2 => +h3 => +h4 => +h5 => +h6 => +h7 =>
              +hm_cc = cl.v_in_own_mem(x, st, L, cc, hfix, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), cc), U32.is_lt(cc, Lg.St.next(st)), h1), hin_cc)
              cl.cov_go_mem(L, m, hs_all, cc, hcov, hm_cc, G,
                +hnb_cc => +_ => +_ =>
                  +ep_cc = cl.cf_ptrs_c(m, cc, hnb_cc, cl.u32_eq_ok(Hp.Tg(m, cc), Mc.K.arg(), h4))
                  +hin_f2 = cl.v_all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, cc)), [], x, st, L,
                    {(%ep_cc : {Hp.V.all.in(Hp.V.cells.ptrs(_, st), x, st, L) == True{} : Bool}; hin_ptrs) :
                      {Hp.V.all.in(List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, cc)), []), x, st, L) == True{} : Bool}})
                  +h7_2 = cl.cf_step_held_at(x, st, L, c, hfr, t_c, Hp.Fd(2n, m, cc), 0n, Hp.V.ag.t(ag), hroom, etg_c, h7, hin_f2)
                  +h1_2 = K.bool.and_i(U32.is_le(Hp.Cx.fi(x), cc), U32.is_lt(cc, Lg.St.next(st2)),
                    K.bool.and_l(U32.is_le(Hp.Cx.fi(x), cc), U32.is_lt(cc, Lg.St.next(st)), h1),
                    cl.u32_lt_le(cc, Lg.St.next(st), Lg.St.next(st2), K.bool.and_r(U32.is_le(Hp.Cx.fi(x), cc), U32.is_lt(cc, Lg.St.next(st)), h1), hnx_ge))
                  +h2_2 = cl.or_elim(Bool.not(U32.is_zero(cc)) && U32.is_le(cc, Lg.St.image(st)), U32.is_le(Lg.St.first(st), cc) && U32.is_lt(cc, Lg.St.next(st)),
                    {Cr.Cir.is_cell(cc, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) == True{} : Bool}, h2,
                    +ha_c => K.bool.or_l(Bool.not(U32.is_zero(cc)) && U32.is_le(cc, Lg.St.image(st2)), U32.is_le(Lg.St.first(st2), cc) && U32.is_lt(cc, Lg.St.next(st2)),
                      {(%Equal.sym(U32, Lg.St.image(st2), Lg.St.image(st), eim) : {Bool.not(U32.is_zero(cc)) && U32.is_le(cc, _) == True{} : Bool}; ha_c) :
                        {Bool.not(U32.is_zero(cc)) && U32.is_le(cc, Lg.St.image(st2)) == True{} : Bool}}),
                    +hb_c => K.bool.or_r(Bool.not(U32.is_zero(cc)) && U32.is_le(cc, Lg.St.image(st2)), U32.is_le(Lg.St.first(st2), cc) && U32.is_lt(cc, Lg.St.next(st2)),
                      K.bool.and_i(U32.is_le(Lg.St.first(st2), cc), U32.is_lt(cc, Lg.St.next(st2)),
                        {(%Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), efi) : {U32.is_le(_, cc) == True{} : Bool}; K.bool.and_l(U32.is_le(Lg.St.first(st), cc), U32.is_lt(cc, Lg.St.next(st)), hb_c)) :
                          {U32.is_le(Lg.St.first(st2), cc) == True{} : Bool}},
                        cl.u32_lt_le(cc, Lg.St.next(st), Lg.St.next(st2), K.bool.and_r(U32.is_le(Lg.St.first(st), cc), U32.is_lt(cc, Lg.St.next(st)), hb_c), hnx_ge))))
                  +h3_2 = {(%Equal.sym(U32, Hp.Fd(0n, m2, cc), Hp.Fd(0n, m, cc), ef0) : {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) == True{} : Bool}; h3) : {Bool.not(Hp.Fl(m2, cc, Mc.F.static())) == True{} : Bool}}
                  +h4_2 = {(%Equal.sym(U32, Hp.Fd(0n, m2, cc), Hp.Fd(0n, m, cc), ef0) : {U32.is_eq(U32.and(_, 63), Mc.K.arg()) == True{} : Bool}; h4) : {U32.is_eq(Hp.Tg(m2, cc), Mc.K.arg()) == True{} : Bool}}
                  +h5_2 = {(%Equal.sym(U32, Hp.Fd(0n, m2, cc), Hp.Fd(0n, m, cc), ef0) : {U32.is_eq(U32.and(U32.shrn(_, 6n), 3), Mc.Img.quan(Hp.V.ag.q(ag))) == True{} : Bool}; h5) : {U32.is_eq(Hp.Qn(m2, cc), Mc.Img.quan(Hp.V.ag.q(ag))) == True{} : Bool}}
                  +h6_2 = {(%Equal.sym(U32, Hp.Fd(0n, m2, cc), Hp.Fd(0n, m, cc), ef0) : {Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.known()), 0), Hp.V.ag.k(ag)) == True{} : Bool}; h6) : {Hp.V.beq(Hp.Fl(m2, cc, Mc.F.known()), Hp.V.ag.k(ag)) == True{} : Bool}}
                  +h7_2f = {(%Equal.sym(U32, Hp.Fd(2n, m2, cc), Hp.Fd(2n, m, cc), ef2) : {Hp.V.held.at(x, st2, _, 0n, Hp.V.ag.t(ag)) == True{} : Bool}; h7_2) : {Hp.V.held.at(x, st2, Hp.Fd(2n, m2, cc), 0n, Hp.V.ag.t(ag)) == True{} : Bool}}
                  +a7_2 = cl.and7_i(Hp.V.own(x, st2, cc), Cr.Cir.is_cell(cc, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
                    Bool.not(Hp.Fl(m2, cc, Mc.F.static())), U32.is_eq(Hp.Tg(m2, cc), Mc.K.arg()),
                    U32.is_eq(Hp.Qn(m2, cc), Mc.Img.quan(Hp.V.ag.q(ag))), Hp.V.beq(Hp.Fl(m2, cc, Mc.F.known()), Hp.V.ag.k(ag)),
                    Hp.V.held.at(x, st2, Hp.Fd(2n, m2, cc), 0n, Hp.V.ag.t(ag)), h1_2, h2_2, h3_2, h4_2, h5_2, h6_2, h7_2f)
                  cl.pair_elim({Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m, cc)) == True{} : Bool},
                    {Hp.Chs.nodes.go(rest, m2, Hp.Fd(1n, m, cc)) == Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, cc)) : List<&2, U32>}, G,
                    cl.cf_step_chs_go(rest, x, st, L, hs_all, c, hfr, t_c, Hp.Fd(1n, m, cc), hroom, etg_c, hcov, h8, hin_rest, hnc_r),
                    hrest_go => erest_nd =>
                      Tuple{K.bool.and_i(Hp.V.own(x, st2, cc) && Cr.Cir.is_cell(cc, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) &&
                          Bool.not(Hp.Fl(m2, cc, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, cc), Mc.K.arg()) &&
                          U32.is_eq(Hp.Qn(m2, cc), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m2, cc, Mc.F.known()), Hp.V.ag.k(ag)) &&
                          Hp.V.held.at(x, st2, Hp.Fd(2n, m2, cc), 0n, Hp.V.ag.t(ag)),
                          Hp.Chs.go(rest, x, st2, Hp.Fd(1n, m2, cc)), a7_2,
                          (%Equal.sym(U32, Hp.Fd(1n, m2, cc), Hp.Fd(1n, m, cc), ef1) : {Hp.Chs.go(rest, x, st2, _) == True{} : Bool}; hrest_go)),
                        Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{cc, z}, Hp.Chs.nodes.go(rest, m2, Hp.Fd(1n, m2, cc)), Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, cc)),
                          (%Equal.sym(U32, Hp.Fd(1n, m2, cc), Hp.Fd(1n, m, cc), ef1) : {Hp.Chs.nodes.go(rest, m2, _) == Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, cc)) : List<&2, U32>}; erest_nd))}))))

def cl.cf_step_chs_all(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs_all: List<&2, U32>,
  +c: U32, +hfr: U32, +t_c: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +hcov: {Hp.Cov.go(L, Lg.St.cells(st), hs_all) == True{} : Bool},
  +hall: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool},
  +hnc: {K.Mem(Hp.Chs.nodes(chs, Lg.St.cells(st)), c) == False{} : Bool}) ->
  {Hp.Chs.all(chs, x, cl.cf_st_end(st, c, hfr, t_c)) == True{} : Bool} &
  {Hp.Chs.nodes(chs, Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c))) == Hp.Chs.nodes(chs, Lg.St.cells(st)) : List<&2, U32>}:
  match chs:
    case Nil{}:
      Tuple{{==}, {==}}
    case Con{Hp.Ch{+cc, +as}, +rest}:
      +st2 = cl.cf_st_end(st, c, hfr, t_c)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +h1 = K.bool.and_l(Hp.Chs.go(as, x, st, cc), Hp.Chs.all(rest, x, st), hall)
      +h2 = K.bool.and_r(Hp.Chs.go(as, x, st, cc), Hp.Chs.all(rest, x, st), hall)
      +hin1 = cl.v_all_in_app_l(Hp.Chs.cells.go(as, st, cc), Hp.Chs.cells(rest, st), x, st, L, hin)
      +hin2 = cl.v_all_in_app_r(Hp.Chs.cells.go(as, st, cc), Hp.Chs.cells(rest, st), x, st, L, hin)
      +hnc1 = cl.mem_app_fl(Hp.Chs.nodes.go(as, m, cc), Hp.Chs.nodes(rest, m), c, hnc)
      +hnc2 = cl.mem_app_fr(Hp.Chs.nodes.go(as, m, cc), Hp.Chs.nodes(rest, m), c, hnc)
      cl.pair_elim({Hp.Chs.go(as, x, st2, cc) == True{} : Bool}, {Hp.Chs.nodes.go(as, m2, cc) == Hp.Chs.nodes.go(as, m, cc) : List<&2, U32>},
        {Hp.Chs.all(Con{Hp.Ch{cc, as}, rest}, x, st2) == True{} : Bool} & {Hp.Chs.nodes(Con{Hp.Ch{cc, as}, rest}, m2) == Hp.Chs.nodes(Con{Hp.Ch{cc, as}, rest}, m) : List<&2, U32>},
        cl.cf_step_chs_go(as, x, st, L, hs_all, c, hfr, t_c, cc, hroom, etg_c, hcov, h1, hin1, hnc1),
        ha1 => en1 =>
          cl.pair_elim({Hp.Chs.all(rest, x, st2) == True{} : Bool}, {Hp.Chs.nodes(rest, m2) == Hp.Chs.nodes(rest, m) : List<&2, U32>},
            {Hp.Chs.all(Con{Hp.Ch{cc, as}, rest}, x, st2) == True{} : Bool} & {Hp.Chs.nodes(Con{Hp.Ch{cc, as}, rest}, m2) == Hp.Chs.nodes(Con{Hp.Ch{cc, as}, rest}, m) : List<&2, U32>},
            cl.cf_step_chs_all(rest, x, st, L, hs_all, c, hfr, t_c, hroom, etg_c, hcov, h2, hin2, hnc2),
            ha2 => en2 =>
              Tuple{K.bool.and_i(Hp.Chs.go(as, x, st2, cc), Hp.Chs.all(rest, x, st2), ha1, ha2),
                Equal.trans(List<&2, U32>, List.append(&2, U32, Hp.Chs.nodes.go(as, m2, cc), Hp.Chs.nodes(rest, m2)),
                  List.append(&2, U32, Hp.Chs.nodes.go(as, m, cc), Hp.Chs.nodes(rest, m2)),
                  List.append(&2, U32, Hp.Chs.nodes.go(as, m, cc), Hp.Chs.nodes(rest, m)),
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.nodes(rest, m2)), Hp.Chs.nodes.go(as, m2, cc), Hp.Chs.nodes.go(as, m, cc), en1),
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.nodes.go(as, m, cc), z), Hp.Chs.nodes(rest, m2), Hp.Chs.nodes(rest, m), en2))}))

def cl.cf_step_chs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +rest: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{c, Con{A.Ag{q, k, t}, rest}}, chs}) == True{} : Bool}) ->
  {Hp.Chs(Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st), c), rest}, chs}, x, cl.cf_st_end(st, c, U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), Hp.Fd(2n, Lg.St.cells(st), c))) == True{} : Bool}:
  +ag = {A.Ag{q, k, t} : A.Ag}
  +chs0 = {Con{Hp.Ch{c, Con{ag, rest}}, chs} : List<&2, Hp.Ch>}
  +chs1 = {Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st), c), rest}, chs} : List<&2, Hp.Ch>}
  +hfr = U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0))
  +t_c = Hp.Fd(2n, Lg.St.cells(st), c)
  +st2 = cl.cf_st_end(st, c, hfr, t_c)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +hroom = cl.h_room(x, st, L, rs, fs, chs0, hs)
  cl.h_elim(x, st, L, rs, fs, chs0, hs, {Hp.Chs(chs1, x, st2) == True{} : Bool},
    +_ => +_ => +_ => +_ => +_ => +hchs => +hcov =>
      +held = Hp.V.held(st, rs, fs, chs0)
      +hcov12 = K.bool.and_l(Hp.Cov.go(L, m, held) && Hp.V.all.in(held, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hcov_go = K.bool.and_l(Hp.Cov.go(L, m, held), Hp.V.all.in(held, x, st, L), hcov12)
      +hall_in = K.bool.and_r(Hp.Cov.go(L, m, held), Hp.V.all.in(held, x, st, L), hcov12)
      +hin_chs0 = cl.v_all_in_app_r(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs0, st), x, st, L,
        cl.v_all_in_app_r(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs0, st)), x, st, L, hall_in))
      +hin_r1 = K.bool.and_r(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), Hp.Chs.cells(chs, st)), x, st, L), hin_chs0)
      +hin_rest_go = cl.v_all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L,
        cl.v_all_in_app_l(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), Hp.Chs.cells(chs, st), x, st, L, hin_r1))
      +hin_tail = cl.v_all_in_app_r(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), Hp.Chs.cells(chs, st), x, st, L, hin_r1)
      +hin_chs1 = cl.v_all_in_app_i(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), Hp.Chs.cells(chs, st), x, st, L, hin_rest_go, hin_tail)
      cl.chs_head_elim(x, st, c, q, k, t, rest, chs, hchs, {Hp.Chs(chs1, x, st2) == True{} : Bool},
        +_ => +_ => +_ => +etg_c => +_ => +_ => +_ => +hrest => +hnc =>
          +hrest_all = K.bool.and_l(Hp.Chs.all(chs1, x, st), Hp.V.nodup(Hp.Chs.nodes(chs1, m)), hrest)
          +hrest_nd = K.bool.and_r(Hp.Chs.all(chs1, x, st), Hp.V.nodup(Hp.Chs.nodes(chs1, m)), hrest)
          cl.pair_elim({Hp.Chs.all(chs1, x, st2) == True{} : Bool}, {Hp.Chs.nodes(chs1, m2) == Hp.Chs.nodes(chs1, m) : List<&2, U32>},
            {Hp.Chs(chs1, x, st2) == True{} : Bool},
            cl.cf_step_chs_all(chs1, x, st, L, held, c, hfr, t_c, hroom, etg_c, hcov_go, hrest_all, hin_chs1, hnc),
            hall2 => end2 =>
              K.bool.and_i(Hp.Chs.all(chs1, x, st2), Hp.V.nodup(Hp.Chs.nodes(chs1, m2)), hall2,
                (%Equal.sym(List<&2, U32>, Hp.Chs.nodes(chs1, m2), Hp.Chs.nodes(chs1, m), end2) : {Hp.V.nodup(_) == True{} : Bool}; hrest_nd)))))

# Cov preservation for Call.frames
# --------------------------------

def cl.cf_step_rts_cells(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +c: U32, +hfr: U32, +t_c: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +hrts: {Hp.Rts(rs, x, st) == True{} : Bool}, +hin: {Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L) == True{} : Bool}) ->
  {Hp.Rts.cells(rs, cl.cf_st_end(st, c, hfr, t_c)) == Hp.Rts.cells(rs, st) : List<&2, U32>}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+r, +d, +t}, +rest}:
      +st2 = cl.cf_st_end(st, c, hfr, t_c)
      +p1 = Hp.V.own(x, st, r) || Hp.V.img(x, Lg.St.cells(st), r)
      +p2 = Cr.Cir.is_cell(r, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +p3 = Hp.V.held.at(x, st, r, d, t)
      +h123 = K.bool.and_l(p1 && p2 && p3, Hp.Rts(rest, x, st), hrts)
      +hr = K.bool.and_r(p1 && p2 && p3, Hp.Rts(rest, x, st), hrts)
      +h3 = K.bool.and_r(p1 && p2, p3, h123)
      +hin1 = cl.v_all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), r), Hp.Rts.cells(rest, st), x, st, L, hin)
      +hin2 = cl.v_all_in_app_r(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), r), Hp.Rts.cells(rest, st), x, st, L, hin)
      +ec1 = cl.cf_step_vcells(x, st, L, c, hfr, t_c, r, d, t, hroom, etg_c, h3, hin1)
      +ec2 = cl.cf_step_rts_cells(rest, x, st, L, c, hfr, t_c, hroom, etg_c, hr, hin2)
      Equal.trans(List<&2, U32>,
        List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), r), Hp.Rts.cells(rest, st2)),
        List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), r), Hp.Rts.cells(rest, st2)),
        List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), r), Hp.Rts.cells(rest, st)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Rts.cells(rest, st2)),
          Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), r), Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), r), ec1),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), r), z),
          Hp.Rts.cells(rest, st2), Hp.Rts.cells(rest, st), ec2))

def cl.cf_frs_vcells_ptrs.one(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +c: U32, +hfr: U32, +t_c: U32, +fc: U32, +d: Nat, +fa: Bk.Term,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), fc), d, fa) == True{} : Bool},
  +hin_p: {Hp.V.all.in(Hp.V.cells.ptrs([Hp.Fd(2n, Lg.St.cells(st), fc)], st), x, st, L) == True{} : Bool}) ->
  {Hp.V.cells.ptrs([Hp.Fd(2n, Lg.St.cells(st), fc)], cl.cf_st_end(st, c, hfr, t_c)) ==
    Hp.V.cells.ptrs([Hp.Fd(2n, Lg.St.cells(st), fc)], st) : List<&2, U32>}:
  +st2 = cl.cf_st_end(st, c, hfr, t_c)
  +m = Lg.St.cells(st)
  +n = U32.to_nat(Lg.St.next(st))
  +m2 = Lg.St.cells(st2)
  +n2 = U32.to_nat(Lg.St.next(st2))
  +hin2 = cl.v_all_in_app_l(Hp.V.cells(n, m, Hp.Fd(2n, m, fc)), [], x, st, L, hin_p)
  +e2 = cl.cf_step_vcells(x, st, L, c, hfr, t_c, Hp.Fd(2n, m, fc), d, fa, hroom, etg_c, ha, hin2)
  Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, []),
    Hp.V.cells(n2, m2, Hp.Fd(2n, m, fc)), Hp.V.cells(n, m, Hp.Fd(2n, m, fc)), e2)

def cl.cf_frs_vcells_ptrs(kind: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +c: U32, +hfr: U32, +t_c: U32, +fc: U32, +fa: Bk.Term, +fb: Bk.Term,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), fc), Hp.V.FK.depth(kind), fa) == True{} : Bool},
  +hb: {Hp.V.frame.b(kind, x, st, Hp.Fd(3n, Lg.St.cells(st), fc), fb) == True{} : Bool},
  +hin_p: {Hp.V.all.in(Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, Lg.St.cells(st), fc), Hp.Fd(3n, Lg.St.cells(st), fc)], [Hp.Fd(2n, Lg.St.cells(st), fc)]), st), x, st, L) == True{} : Bool}) ->
  {Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, Lg.St.cells(st), fc), Hp.Fd(3n, Lg.St.cells(st), fc)], [Hp.Fd(2n, Lg.St.cells(st), fc)]), cl.cf_st_end(st, c, hfr, t_c)) ==
    Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, Lg.St.cells(st), fc), Hp.Fd(3n, Lg.St.cells(st), fc)], [Hp.Fd(2n, Lg.St.cells(st), fc)]), st) : List<&2, U32>}:
  match kind:
    case A.FK.rwt{}:
      +st2 = cl.cf_st_end(st, c, hfr, t_c)
      +m = Lg.St.cells(st)
      +n = U32.to_nat(Lg.St.next(st))
      +m2 = Lg.St.cells(st2)
      +n2 = U32.to_nat(Lg.St.next(st2))
      +hin2 = cl.v_all_in_app_l(Hp.V.cells(n, m, Hp.Fd(2n, m, fc)), List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(3n, m, fc)), []), x, st, L, hin_p)
      +hin3 = cl.v_all_in_app_l(Hp.V.cells(n, m, Hp.Fd(3n, m, fc)), [], x, st, L,
        cl.v_all_in_app_r(Hp.V.cells(n, m, Hp.Fd(2n, m, fc)), List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(3n, m, fc)), []), x, st, L, hin_p))
      +e2 = cl.cf_step_vcells(x, st, L, c, hfr, t_c, Hp.Fd(2n, m, fc), 2n, fa, hroom, etg_c, ha, hin2)
      +e3 = cl.cf_step_vcells(x, st, L, c, hfr, t_c, Hp.Fd(3n, m, fc), 0n, fb, hroom, etg_c, hb, hin3)
      Equal.trans(List<&2, U32>,
        List.append(&2, U32, Hp.V.cells(n2, m2, Hp.Fd(2n, m, fc)), List.append(&2, U32, Hp.V.cells(n2, m2, Hp.Fd(3n, m, fc)), [])),
        List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(2n, m, fc)), List.append(&2, U32, Hp.V.cells(n2, m2, Hp.Fd(3n, m, fc)), [])),
        List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(2n, m, fc)), List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(3n, m, fc)), [])),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, List.append(&2, U32, Hp.V.cells(n2, m2, Hp.Fd(3n, m, fc)), [])),
          Hp.V.cells(n2, m2, Hp.Fd(2n, m, fc)), Hp.V.cells(n, m, Hp.Fd(2n, m, fc)), e2),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(2n, m, fc)), List.append(&2, U32, z, [])),
          Hp.V.cells(n2, m2, Hp.Fd(3n, m, fc)), Hp.V.cells(n, m, Hp.Fd(3n, m, fc)), e3))
    case A.FK.arg{}:
      cl.cf_frs_vcells_ptrs.one(x, st, L, c, hfr, t_c, fc, 0n, fa, hroom, etg_c, ha, hin_p)
    case A.FK.val{}:
      cl.cf_frs_vcells_ptrs.one(x, st, L, c, hfr, t_c, fc, 0n, fa, hroom, etg_c, ha, hin_p)
    case A.FK.fun{}:
      cl.cf_frs_vcells_ptrs.one(x, st, L, c, hfr, t_c, fc, 0n, fa, hroom, etg_c, ha, hin_p)
    case A.FK.let{}:
      cl.cf_frs_vcells_ptrs.one(x, st, L, c, hfr, t_c, fc, 1n, fa, hroom, etg_c, ha, hin_p)
    case A.FK.tupb{}:
      cl.cf_frs_vcells_ptrs.one(x, st, L, c, hfr, t_c, fc, 0n, fa, hroom, etg_c, ha, hin_p)
    case A.FK.tupa{}:
      cl.cf_frs_vcells_ptrs.one(x, st, L, c, hfr, t_c, fc, 0n, fa, hroom, etg_c, ha, hin_p)
    case A.FK.minb{}:
      cl.cf_frs_vcells_ptrs.one(x, st, L, c, hfr, t_c, fc, 0n, fa, hroom, etg_c, ha, hin_p)
    case A.FK.mina{}:
      cl.cf_frs_vcells_ptrs.one(x, st, L, c, hfr, t_c, fc, 0n, fa, hroom, etg_c, ha, hin_p)

def cl.cf_step_frs_cells(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs_all: List<&2, U32>,
  +c: U32, +hfr: U32, +t_c: U32, +fc: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +hcov: {Hp.Cov.go(L, Lg.St.cells(st), hs_all) == True{} : Bool},
  +hfrs: {Hp.Frs.go(fs, x, st, fc) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Frs.cells(fs, st, fc), x, st, L) == True{} : Bool}) ->
  {Hp.Frs.cells(fs, cl.cf_st_end(st, c, hfr, t_c), fc) == Hp.Frs.cells(fs, st, fc) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+fr, +rest}:
      +st2 = cl.cf_st_end(st, c, hfr, t_c)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +p0 = R.Alloc.cell(st)
      +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
      +p1 = Hp.V.own(x, st, fc)
      +p2 = Cr.Cir.is_cell(fc, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +p3 = Hp.V.frame(x, st, fc, fr)
      +h123 = K.bool.and_l(p1 && p2 && p3, Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, fc)), hfrs)
      +hfr_r = K.bool.and_r(p1 && p2 && p3, Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, fc)), hfrs)
      +h12 = K.bool.and_l(p1 && p2, p3, h123)
      +h3 = K.bool.and_r(p1 && p2, p3, h123)
      +h1 = K.bool.and_l(p1, p2, h12)
      +hin_fc = K.bool.and_l(Hp.V.in(x, st, L, fc), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc))), x, st, L), hin)
      +hin_r = K.bool.and_r(Hp.V.in(x, st, L, fc), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc))), x, st, L), hin)
      +hin_ptrs = cl.v_all_in_app_l(Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc)), x, st, L, hin_r)
      +hin_rest = cl.v_all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc)), x, st, L, hin_r)
      +hm_fc = cl.v_in_own_mem(x, st, L, fc, hfix, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), fc), U32.is_lt(fc, Lg.St.next(st)), h1), hin_fc)
      +hn = cl.fix_nregs(x, st, hfix)
      cl.cov_go_mem(L, m, hs_all, fc, hcov, hm_fc, {Hp.Frs.cells(Con{fr, rest}, st2, fc) == Hp.Frs.cells(Con{fr, rest}, st, fc) : List<&2, U32>},
        +hnb_fc => +_ => +_ =>
          cl.vframe_elim(x, st, fc, fr, h3, {Hp.Frs.cells(Con{fr, rest}, st2, fc) == Hp.Frs.cells(Con{fr, rest}, st, fc) : List<&2, U32>},
            +kind => +fq => +fk => +fa => +fb => +_ => +_ => +etg => +_ => +_ => +ha => +hb =>
              +hcfc = K.bool.case(U32.is_eq(c, fc), {U32.is_eq(c, fc) == False{} : Bool},
                +he =>
                  +et1 = Equal.trans(U32, A.FK.tag(kind), Hp.Tg(m, fc), Mc.K.arg(), Equal.sym(U32, Hp.Tg(m, fc), A.FK.tag(kind), etg),
                    Equal.trans(U32, Hp.Tg(m, fc), Hp.Tg(m, c), Mc.K.arg(), Equal.cong(U32, U32, z => Hp.Tg(m, z), fc, c, Equal.sym(U32, c, fc, cl.u32_eq_ok(c, fc, he))), etg_c))
                  K.bool.tf2({U32.is_eq(c, fc) == False{} : Bool}, U32.is_eq(A.FK.tag(kind), Mc.K.arg()),
                    (%Equal.sym(U32, A.FK.tag(kind), Mc.K.arg(), et1) : {U32.is_eq(_, Mc.K.arg()) == True{} : Bool}; cl.u32_eq_refl(Mc.K.arg())), cl.fk_tag_ne_arg(kind)),
                +hf => hf)
              +hpfc = Equal.trans(Bool, U32.is_eq(p0, fc), U32.is_eq(fc, p0), False{}, cl.u32_eq_sym(p0, fc), cl.v_in_not_p(x, st, L, hroom, fc, hin_fc))
              +ecell = cl.cf_get_ne(st, c, hfr, t_c, fc, hn, hcfc, hpfc)
              +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, fc), Cr.Cir.Cells.get(m, fc), ecell)
              +eptr = Equal.cong(Cr.Cir.Cell, List<&2, U32>, cell =>
                +mk = Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cell), Mc.F.build()), 0),
                  U32.and(Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, cell), 63)), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, cell), 57344), 13n))),
                  Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, cell), 63)))
                Hp.V.opt(U32.and(mk, 1), Cr.Cir.Cell.get(2n, cell), Hp.V.opt(U32.and(mk, 2), Cr.Cir.Cell.get(3n, cell), Hp.V.opt(U32.and(mk, 4), Cr.Cir.Cell.get(4n, cell), []))),
                Cr.Cir.Cells.get(m2, fc), Cr.Cir.Cells.get(m, fc), ecell)
              +ep_fc = cl.vframe_ptrs_eq(x, st, fc, kind, fq, fk, fa, fb, hnb_fc, etg)
              +hin_p = {(%ep_fc : {Hp.V.all.in(Hp.V.cells.ptrs(_, st), x, st, L) == True{} : Bool}; hin_ptrs) :
                {Hp.V.all.in(Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, m, fc), Hp.Fd(3n, m, fc)], [Hp.Fd(2n, m, fc)]), st), x, st, L) == True{} : Bool}}
              +evcp = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, fc), st2),
                Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, m, fc), Hp.Fd(3n, m, fc)], [Hp.Fd(2n, m, fc)]), st2),
                Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st),
                Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st2), Hp.Ptrs(m2, fc),
                  Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, m, fc), Hp.Fd(3n, m, fc)], [Hp.Fd(2n, m, fc)]),
                  Equal.trans(List<&2, U32>, Hp.Ptrs(m2, fc), Hp.Ptrs(m, fc), Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, m, fc), Hp.Fd(3n, m, fc)], [Hp.Fd(2n, m, fc)]), eptr, ep_fc)),
                Equal.trans(List<&2, U32>,
                  Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, m, fc), Hp.Fd(3n, m, fc)], [Hp.Fd(2n, m, fc)]), st2),
                  Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, m, fc), Hp.Fd(3n, m, fc)], [Hp.Fd(2n, m, fc)]), st),
                  Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st),
                  cl.cf_frs_vcells_ptrs(kind, x, st, L, c, hfr, t_c, fc, fa, fb, hroom, etg_c, ha, hb, hin_p),
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st),
                    Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, m, fc), Hp.Fd(3n, m, fc)], [Hp.Fd(2n, m, fc)]), Hp.Ptrs(m, fc),
                    Equal.sym(List<&2, U32>, Hp.Ptrs(m, fc), Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, m, fc), Hp.Fd(3n, m, fc)], [Hp.Fd(2n, m, fc)]), ep_fc))))
              +erest = Equal.trans(List<&2, U32>, Hp.Frs.cells(rest, st2, Hp.Fd(1n, m2, fc)), Hp.Frs.cells(rest, st2, Hp.Fd(1n, m, fc)), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc)),
                Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(rest, st2, z), Hp.Fd(1n, m2, fc), Hp.Fd(1n, m, fc), ef1),
                cl.cf_step_frs_cells(rest, x, st, L, hs_all, c, hfr, t_c, Hp.Fd(1n, m, fc), hroom, etg_c, hcov, hfr_r, hin_rest))
              Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{fc, z},
                List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, fc), st2), Hp.Frs.cells(rest, st2, Hp.Fd(1n, m2, fc))),
                List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc))),
                Equal.trans(List<&2, U32>,
                  List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, fc), st2), Hp.Frs.cells(rest, st2, Hp.Fd(1n, m2, fc))),
                  List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st2, Hp.Fd(1n, m2, fc))),
                  List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc))),
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Frs.cells(rest, st2, Hp.Fd(1n, m2, fc))), Hp.V.cells.ptrs(Hp.Ptrs(m2, fc), st2), Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), evcp),
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), z), Hp.Frs.cells(rest, st2, Hp.Fd(1n, m2, fc)), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc)), erest)))))

def cl.cf_step_chs_cells_go(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs_all: List<&2, U32>,
  +c: U32, +hfr: U32, +t_c: U32, +cc: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +hcov: {Hp.Cov.go(L, Lg.St.cells(st), hs_all) == True{} : Bool},
  +hgo: {Hp.Chs.go(as, x, st, cc) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(as, st, cc), x, st, L) == True{} : Bool},
  +hnc: {K.Mem(Hp.Chs.nodes.go(as, Lg.St.cells(st), cc), c) == False{} : Bool}) ->
  {Hp.Chs.cells.go(as, cl.cf_st_end(st, c, hfr, t_c), cc) == Hp.Chs.cells.go(as, st, cc) : List<&2, U32>}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      +st2 = cl.cf_st_end(st, c, hfr, t_c)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +n = U32.to_nat(Lg.St.next(st))
      +n2 = U32.to_nat(Lg.St.next(st2))
      +p0 = R.Alloc.cell(st)
      +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
      +hn = cl.fix_nregs(x, st, hfix)
      +p1 = Hp.V.own(x, st, cc)
      +p2 = Cr.Cir.is_cell(cc, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +p3 = Bool.not(Hp.Fl(m, cc, Mc.F.static()))
      +p4 = U32.is_eq(Hp.Tg(m, cc), Mc.K.arg())
      +p5 = U32.is_eq(Hp.Qn(m, cc), Mc.Img.quan(Hp.V.ag.q(ag)))
      +p6 = Hp.V.beq(Hp.Fl(m, cc, Mc.F.known()), Hp.V.ag.k(ag))
      +p7 = Hp.V.held.at(x, st, Hp.Fd(2n, m, cc), 0n, Hp.V.ag.t(ag))
      +p8 = Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, cc))
      +a7 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, hgo)
      +h8 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, hgo)
      +hin_cc = K.bool.and_l(Hp.V.in(x, st, L, cc), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc))), x, st, L), hin)
      +hin_r = K.bool.and_r(Hp.V.in(x, st, L, cc), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc))), x, st, L), hin)
      +hin_ptrs = cl.v_all_in_app_l(Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc)), x, st, L, hin_r)
      +hin_rest = cl.v_all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc)), x, st, L, hin_r)
      +hccc = Equal.trans(Bool, U32.is_eq(c, cc), U32.is_eq(cc, c), False{}, cl.u32_eq_sym(c, cc), cl.or_fl(U32.is_eq(cc, c), K.Mem(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, cc)), c), hnc))
      +hnc_r = cl.or_fr(U32.is_eq(cc, c), K.Mem(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, cc)), c), hnc)
      +hpcc = Equal.trans(Bool, U32.is_eq(p0, cc), U32.is_eq(cc, p0), False{}, cl.u32_eq_sym(p0, cc), cl.v_in_not_p(x, st, L, hroom, cc, hin_cc))
      +ecell = cl.cf_get_ne(st, c, hfr, t_c, cc, hn, hccc, hpcc)
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, cc), Cr.Cir.Cells.get(m, cc), ecell)
      +eptr = Equal.cong(Cr.Cir.Cell, List<&2, U32>, cell =>
        +mk = Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cell), Mc.F.build()), 0),
          U32.and(Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, cell), 63)), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, cell), 57344), 13n))),
          Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, cell), 63)))
        Hp.V.opt(U32.and(mk, 1), Cr.Cir.Cell.get(2n, cell), Hp.V.opt(U32.and(mk, 2), Cr.Cir.Cell.get(3n, cell), Hp.V.opt(U32.and(mk, 4), Cr.Cir.Cell.get(4n, cell), []))),
        Cr.Cir.Cells.get(m2, cc), Cr.Cir.Cells.get(m, cc), ecell)
      cl.and7_e(p1, p2, p3, p4, p5, p6, p7, a7, {Hp.Chs.cells.go(Con{ag, rest}, st2, cc) == Hp.Chs.cells.go(Con{ag, rest}, st, cc) : List<&2, U32>},
        +h1 => +_ => +_ => +h4 => +_ => +_ => +h7 =>
          +hm_cc = cl.v_in_own_mem(x, st, L, cc, hfix, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), cc), U32.is_lt(cc, Lg.St.next(st)), h1), hin_cc)
          cl.cov_go_mem(L, m, hs_all, cc, hcov, hm_cc, {Hp.Chs.cells.go(Con{ag, rest}, st2, cc) == Hp.Chs.cells.go(Con{ag, rest}, st, cc) : List<&2, U32>},
            +hnb_cc => +_ => +_ =>
              +ep_cc = cl.cf_ptrs_c(m, cc, hnb_cc, cl.u32_eq_ok(Hp.Tg(m, cc), Mc.K.arg(), h4))
              +hin_f2 = cl.v_all_in_app_l(Hp.V.cells(n, m, Hp.Fd(2n, m, cc)), [], x, st, L,
                {(%ep_cc : {Hp.V.all.in(Hp.V.cells.ptrs(_, st), x, st, L) == True{} : Bool}; hin_ptrs) :
                  {Hp.V.all.in(List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(2n, m, cc)), []), x, st, L) == True{} : Bool}})
              +evc2 = cl.cf_step_vcells(x, st, L, c, hfr, t_c, Hp.Fd(2n, m, cc), 0n, Hp.V.ag.t(ag), hroom, etg_c, h7, hin_f2)
              +evcp = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, cc), st2), Hp.V.cells.ptrs([Hp.Fd(2n, m, cc)], st2), Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st),
                Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st2), Hp.Ptrs(m2, cc), [Hp.Fd(2n, m, cc)],
                  Equal.trans(List<&2, U32>, Hp.Ptrs(m2, cc), Hp.Ptrs(m, cc), [Hp.Fd(2n, m, cc)], eptr, ep_cc)),
                Equal.trans(List<&2, U32>, List.append(&2, U32, Hp.V.cells(n2, m2, Hp.Fd(2n, m, cc)), []), List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(2n, m, cc)), []), Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st),
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, []), Hp.V.cells(n2, m2, Hp.Fd(2n, m, cc)), Hp.V.cells(n, m, Hp.Fd(2n, m, cc)), evc2),
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st), [Hp.Fd(2n, m, cc)], Hp.Ptrs(m, cc), Equal.sym(List<&2, U32>, Hp.Ptrs(m, cc), [Hp.Fd(2n, m, cc)], ep_cc))))
              +erest = Equal.trans(List<&2, U32>, Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m2, cc)), Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m, cc)), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc)),
                Equal.cong(U32, List<&2, U32>, z => Hp.Chs.cells.go(rest, st2, z), Hp.Fd(1n, m2, cc), Hp.Fd(1n, m, cc), ef1),
                cl.cf_step_chs_cells_go(rest, x, st, L, hs_all, c, hfr, t_c, Hp.Fd(1n, m, cc), hroom, etg_c, hcov, h8, hin_rest, hnc_r))
              Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{cc, z},
                List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, cc), st2), Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m2, cc))),
                List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc))),
                Equal.trans(List<&2, U32>,
                  List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, cc), st2), Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m2, cc))),
                  List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m2, cc))),
                  List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc))),
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m2, cc))), Hp.V.cells.ptrs(Hp.Ptrs(m2, cc), st2), Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), evcp),
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), z), Hp.Chs.cells.go(rest, st2, Hp.Fd(1n, m2, cc)), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc)), erest)))))

def cl.cf_step_chs_cells(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs_all: List<&2, U32>,
  +c: U32, +hfr: U32, +t_c: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +hcov: {Hp.Cov.go(L, Lg.St.cells(st), hs_all) == True{} : Bool},
  +hall: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool},
  +hnc: {K.Mem(Hp.Chs.nodes(chs, Lg.St.cells(st)), c) == False{} : Bool}) ->
  {Hp.Chs.cells(chs, cl.cf_st_end(st, c, hfr, t_c)) == Hp.Chs.cells(chs, st) : List<&2, U32>}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+cc, +as}, +rest}:
      +st2 = cl.cf_st_end(st, c, hfr, t_c)
      +m = Lg.St.cells(st)
      +h1 = K.bool.and_l(Hp.Chs.go(as, x, st, cc), Hp.Chs.all(rest, x, st), hall)
      +h2 = K.bool.and_r(Hp.Chs.go(as, x, st, cc), Hp.Chs.all(rest, x, st), hall)
      +hin1 = cl.v_all_in_app_l(Hp.Chs.cells.go(as, st, cc), Hp.Chs.cells(rest, st), x, st, L, hin)
      +hin2 = cl.v_all_in_app_r(Hp.Chs.cells.go(as, st, cc), Hp.Chs.cells(rest, st), x, st, L, hin)
      +hnc1 = cl.mem_app_fl(Hp.Chs.nodes.go(as, m, cc), Hp.Chs.nodes(rest, m), c, hnc)
      +hnc2 = cl.mem_app_fr(Hp.Chs.nodes.go(as, m, cc), Hp.Chs.nodes(rest, m), c, hnc)
      +e1 = cl.cf_step_chs_cells_go(as, x, st, L, hs_all, c, hfr, t_c, cc, hroom, etg_c, hcov, h1, hin1, hnc1)
      +e2 = cl.cf_step_chs_cells(rest, x, st, L, hs_all, c, hfr, t_c, hroom, etg_c, hcov, h2, hin2, hnc2)
      Equal.trans(List<&2, U32>, List.append(&2, U32, Hp.Chs.cells.go(as, st2, cc), Hp.Chs.cells(rest, st2)),
        List.append(&2, U32, Hp.Chs.cells.go(as, st, cc), Hp.Chs.cells(rest, st2)),
        List.append(&2, U32, Hp.Chs.cells.go(as, st, cc), Hp.Chs.cells(rest, st)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.cells(rest, st2)), Hp.Chs.cells.go(as, st2, cc), Hp.Chs.cells.go(as, st, cc), e1),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.cells.go(as, st, cc), z), Hp.Chs.cells(rest, st2), Hp.Chs.cells(rest, st), e2))

def cl.vstat_remove(+L: List<&2, U32>, +m: Cr.Cir.Cells, +c: U32) ->
  {Nat.is_le(Hp.V.stat(cl.remove(L, c), m), Hp.V.stat(L, m)) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.case(U32.is_eq(a, c),
        {Nat.is_le(Hp.V.stat(Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, cl.remove(rest, c)}), m),
          Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m))) == True{} : Bool},
        +he =>
          %Equal.sym(Bool, U32.is_eq(a, c), True{}, he) :
            {Nat.is_le(Hp.V.stat(Bool.pick(List<&2, U32>, _, rest, Con{a, cl.remove(rest, c)}), m),
              Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m))) == True{} : Bool}
          K.bool.case(Hp.Fl(m, a, Mc.F.static()),
            {Nat.is_le(Hp.V.stat(rest, m), Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m))) == True{} : Bool},
            +ht => (%Equal.sym(Bool, Hp.Fl(m, a, Mc.F.static()), True{}, ht) : {Nat.is_le(Hp.V.stat(rest, m), Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.V.stat(rest, m))) == True{} : Bool};
              cl.nat_le_succ_r(Hp.V.stat(rest, m), Hp.V.stat(rest, m), cl.nat_le_refl(Hp.V.stat(rest, m)))),
            +hf => (%Equal.sym(Bool, Hp.Fl(m, a, Mc.F.static()), False{}, hf) : {Nat.is_le(Hp.V.stat(rest, m), Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.V.stat(rest, m))) == True{} : Bool};
              cl.nat_le_refl(Hp.V.stat(rest, m)))),
        +hf =>
          %Equal.sym(Bool, U32.is_eq(a, c), False{}, hf) :
            {Nat.is_le(Hp.V.stat(Bool.pick(List<&2, U32>, _, rest, Con{a, cl.remove(rest, c)}), m),
              Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m))) == True{} : Bool}
          cl.nat_add_le_r(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Hp.V.stat(cl.remove(rest, c), m), Hp.V.stat(rest, m), cl.vstat_remove(rest, m, c)))

def cl.cf_vstat_rem(xs: List<&2, U32>, +st: Cr.Cir.State, +c: U32, +hfr: U32, +t_c: U32,
  +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +hnc: {K.Mem(xs, c) == False{} : Bool}, +hnp: {K.Mem(xs, R.Alloc.cell(st)) == False{} : Bool}) ->
  {Hp.V.stat(xs, Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c))) == Hp.V.stat(xs, Lg.St.cells(st)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c))
      +p0 = R.Alloc.cell(st)
      +hca = Equal.trans(Bool, U32.is_eq(c, a), U32.is_eq(a, c), False{}, cl.u32_eq_sym(c, a), cl.or_fl(U32.is_eq(a, c), K.Mem(rest, c), hnc))
      +hpa = Equal.trans(Bool, U32.is_eq(p0, a), U32.is_eq(a, p0), False{}, cl.u32_eq_sym(p0, a), cl.or_fl(U32.is_eq(a, p0), K.Mem(rest, p0), hnp))
      +ecell = cl.cf_get_ne(st, c, hfr, t_c, a, hn, hca, hpa)
      +efl = Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0), Cr.Cir.Cells.get(m2, a), Cr.Cir.Cells.get(m, a), ecell)
      +erest = cl.cf_vstat_rem(rest, st, c, hfr, t_c, hn, cl.or_fr(U32.is_eq(a, c), K.Mem(rest, c), hnc), cl.or_fr(U32.is_eq(a, p0), K.Mem(rest, p0), hnp))
      Equal.trans(Nat, Nat.add(Bool.pick(Nat, Hp.Fl(m2, a, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m2)),
        Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m2)),
        Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)),
        Equal.cong(Bool, Nat, b => Nat.add(Bool.pick(Nat, b, 1n, 0n), Hp.V.stat(rest, m2)), Hp.Fl(m2, a, Mc.F.static()), Hp.Fl(m, a, Mc.F.static()), efl),
        Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), z), Hp.V.stat(rest, m2), Hp.V.stat(rest, m), erest))

def cl.cf_all_static_keep(ps: List<&2, U32>, +st: Cr.Cir.State, +c: U32, +hfr: U32, +t_c: U32,
  +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +hns_c: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == False{} : Bool},
  +hnc: {K.Mem(ps, c) == False{} : Bool}, +hnp: {K.Mem(ps, R.Alloc.cell(st)) == False{} : Bool},
  +hst: {Hp.V.all.static(ps, Lg.St.cells(st)) == True{} : Bool}) ->
  {Hp.V.all.static(ps, Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c))) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c))
      +p0 = R.Alloc.cell(st)
      +hca = Equal.trans(Bool, U32.is_eq(c, a), U32.is_eq(a, c), False{}, cl.u32_eq_sym(c, a), cl.or_fl(U32.is_eq(a, c), K.Mem(rest, c), hnc))
      +hpa = Equal.trans(Bool, U32.is_eq(p0, a), U32.is_eq(a, p0), False{}, cl.u32_eq_sym(p0, a), cl.or_fl(U32.is_eq(a, p0), K.Mem(rest, p0), hnp))
      +ecell = cl.cf_get_ne(st, c, hfr, t_c, a, hn, hca, hpa)
      +h1 = K.bool.and_l(Hp.Fl(m, a, Mc.F.static()), Hp.V.all.static(rest, m), hst)
      +h2 = K.bool.and_r(Hp.Fl(m, a, Mc.F.static()), Hp.V.all.static(rest, m), hst)
      K.bool.and_i(Hp.Fl(m2, a, Mc.F.static()), Hp.V.all.static(rest, m2),
        (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, a), Cr.Cir.Cells.get(m, a), ecell) : {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0) == True{} : Bool}; h1),
        cl.cf_all_static_keep(rest, st, c, hfr, t_c, hn, hns_c, cl.or_fr(U32.is_eq(a, c), K.Mem(rest, c), hnc), cl.or_fr(U32.is_eq(a, p0), K.Mem(rest, p0), hnp), h2))

def cl.cf_all_in_keep(xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +c: U32, +hfr: U32, +t_c: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +hown_c: {Hp.V.own(x, st, c) == True{} : Bool},
  +hall: {Hp.V.all.in(xs, x, st, L) == True{} : Bool}, +hnc: {K.Mem(xs, c) == False{} : Bool}) ->
  {Hp.V.all.in(xs, x, cl.cf_st_end(st, c, hfr, t_c), Con{R.Alloc.cell(st), cl.remove(L, c)}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +h1 = K.bool.and_l(Hp.V.in(x, st, L, a), Hp.V.all.in(rest, x, st, L), hall)
      +h2 = K.bool.and_r(Hp.V.in(x, st, L, a), Hp.V.all.in(rest, x, st, L), hall)
      +hne = cl.or_fl(U32.is_eq(a, c), K.Mem(rest, c), hnc)
      K.bool.and_i(Hp.V.in(x, cl.cf_st_end(st, c, hfr, t_c), Con{R.Alloc.cell(st), cl.remove(L, c)}, a),
        Hp.V.all.in(rest, x, cl.cf_st_end(st, c, hfr, t_c), Con{R.Alloc.cell(st), cl.remove(L, c)}),
        cl.cf_v_in_keep(x, st, L, c, hfr, t_c, a, hroom, hown_c, h1, hne),
        cl.cf_all_in_keep(rest, x, st, L, c, hfr, t_c, hroom, hown_c, h2, cl.or_fr(U32.is_eq(a, c), K.Mem(rest, c), hnc)))

def cl.rts_cells_not_arg(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hrts: {Hp.Rts(rs, x, st) == True{} : Bool}, +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32}) ->
  {K.Mem(Hp.Rts.cells(rs, st), c) == False{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+r, +d, +t}, +rest}:
      +p1 = Hp.V.own(x, st, r) || Hp.V.img(x, Lg.St.cells(st), r)
      +p2 = Cr.Cir.is_cell(r, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +p3 = Hp.V.held.at(x, st, r, d, t)
      +h123 = K.bool.and_l(p1 && p2 && p3, Hp.Rts(rest, x, st), hrts)
      +hr = K.bool.and_r(p1 && p2 && p3, Hp.Rts(rest, x, st), hrts)
      +h3 = K.bool.and_r(p1 && p2, p3, h123)
      +hn1 = cl.vcells_not_mem_arg(x, st, r, d, t, c, cl.vheld_at_some(x, st, r, d, t, h3), etg_c)
      +hn2 = cl.rts_cells_not_arg(rest, x, st, c, hr, etg_c)
      Equal.trans(Bool, K.Mem(List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), r), Hp.Rts.cells(rest, st)), c),
        K.Mem(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), r), c) || K.Mem(Hp.Rts.cells(rest, st), c), False{},
        cl.mem_app(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), r), Hp.Rts.cells(rest, st), c),
        (%Equal.sym(Bool, K.Mem(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), r), c), False{}, hn1) : {_ || K.Mem(Hp.Rts.cells(rest, st), c) == False{} : Bool}; hn2))

def cl.vframe_cells_not_arg.one(+x: Hp.Cx, +st: Cr.Cir.State, +fc: U32, +d: Nat, +fa: Bk.Term, +c: U32,
  +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), fc), d, fa) == True{} : Bool}) ->
  {K.Mem(Hp.V.cells.ptrs([Hp.Fd(2n, Lg.St.cells(st), fc)], st), c) == False{} : Bool}:
  +m = Lg.St.cells(st)
  +n = U32.to_nat(Lg.St.next(st))
  +hn2 = cl.vcells_not_mem_arg(x, st, Hp.Fd(2n, m, fc), d, fa, c, cl.vheld_at_some(x, st, Hp.Fd(2n, m, fc), d, fa, ha), etg_c)
  Equal.trans(Bool, K.Mem(List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(2n, m, fc)), []), c),
    K.Mem(Hp.V.cells(n, m, Hp.Fd(2n, m, fc)), c) || False{}, False{},
    cl.mem_app(Hp.V.cells(n, m, Hp.Fd(2n, m, fc)), [], c),
    (%Equal.sym(Bool, K.Mem(Hp.V.cells(n, m, Hp.Fd(2n, m, fc)), c), False{}, hn2) : {_ || False{} == False{} : Bool}; {==}))

def cl.vframe_cells_not_arg.go(kind: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +fc: U32, +fa: Bk.Term, +fb: Bk.Term, +c: U32,
  +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +ha: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), fc), Hp.V.FK.depth(kind), fa) == True{} : Bool},
  +hb: {Hp.V.frame.b(kind, x, st, Hp.Fd(3n, Lg.St.cells(st), fc), fb) == True{} : Bool}) ->
  {K.Mem(Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, Lg.St.cells(st), fc), Hp.Fd(3n, Lg.St.cells(st), fc)], [Hp.Fd(2n, Lg.St.cells(st), fc)]), st), c) == False{} : Bool}:
  match kind:
    case A.FK.rwt{}:
      +m = Lg.St.cells(st)
      +n = U32.to_nat(Lg.St.next(st))
      +hn2 = cl.vcells_not_mem_arg(x, st, Hp.Fd(2n, m, fc), 2n, fa, c, cl.vheld_at_some(x, st, Hp.Fd(2n, m, fc), 2n, fa, ha), etg_c)
      +hn3 = cl.vcells_not_mem_arg(x, st, Hp.Fd(3n, m, fc), 0n, fb, c, cl.vheld_at_some(x, st, Hp.Fd(3n, m, fc), 0n, fb, hb), etg_c)
      +e3 = Equal.trans(Bool, K.Mem(List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(3n, m, fc)), []), c),
        K.Mem(Hp.V.cells(n, m, Hp.Fd(3n, m, fc)), c) || False{}, False{},
        cl.mem_app(Hp.V.cells(n, m, Hp.Fd(3n, m, fc)), [], c),
        (%Equal.sym(Bool, K.Mem(Hp.V.cells(n, m, Hp.Fd(3n, m, fc)), c), False{}, hn3) : {_ || False{} == False{} : Bool}; {==}))
      Equal.trans(Bool, K.Mem(List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(2n, m, fc)), List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(3n, m, fc)), [])), c),
        K.Mem(Hp.V.cells(n, m, Hp.Fd(2n, m, fc)), c) || K.Mem(List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(3n, m, fc)), []), c), False{},
        cl.mem_app(Hp.V.cells(n, m, Hp.Fd(2n, m, fc)), List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(3n, m, fc)), []), c),
        (%Equal.sym(Bool, K.Mem(Hp.V.cells(n, m, Hp.Fd(2n, m, fc)), c), False{}, hn2) : {_ || K.Mem(List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(3n, m, fc)), []), c) == False{} : Bool}; e3))
    case A.FK.arg{}:
      cl.vframe_cells_not_arg.one(x, st, fc, 0n, fa, c, etg_c, ha)
    case A.FK.val{}:
      cl.vframe_cells_not_arg.one(x, st, fc, 0n, fa, c, etg_c, ha)
    case A.FK.fun{}:
      cl.vframe_cells_not_arg.one(x, st, fc, 0n, fa, c, etg_c, ha)
    case A.FK.let{}:
      cl.vframe_cells_not_arg.one(x, st, fc, 1n, fa, c, etg_c, ha)
    case A.FK.tupb{}:
      cl.vframe_cells_not_arg.one(x, st, fc, 0n, fa, c, etg_c, ha)
    case A.FK.tupa{}:
      cl.vframe_cells_not_arg.one(x, st, fc, 0n, fa, c, etg_c, ha)
    case A.FK.minb{}:
      cl.vframe_cells_not_arg.one(x, st, fc, 0n, fa, c, etg_c, ha)
    case A.FK.mina{}:
      cl.vframe_cells_not_arg.one(x, st, fc, 0n, fa, c, etg_c, ha)

def cl.frs_cells_not_arg(fs: List<&2, A.AF>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs_all: List<&2, U32>,
  +fc: U32, +c: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool}, +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +hcov: {Hp.Cov.go(L, Lg.St.cells(st), hs_all) == True{} : Bool},
  +hfrs: {Hp.Frs.go(fs, x, st, fc) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Frs.cells(fs, st, fc), x, st, L) == True{} : Bool}) ->
  {K.Mem(Hp.Frs.cells(fs, st, fc), c) == False{} : Bool}:
  match fs:
    case Nil{}:
      {==}
    case Con{+fr, +rest}:
      +m = Lg.St.cells(st)
      +p1 = Hp.V.own(x, st, fc)
      +p2 = Cr.Cir.is_cell(fc, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +p3 = Hp.V.frame(x, st, fc, fr)
      +h123 = K.bool.and_l(p1 && p2 && p3, Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, fc)), hfrs)
      +hfr_r = K.bool.and_r(p1 && p2 && p3, Hp.Frs.go(rest, x, st, Hp.Fd(1n, m, fc)), hfrs)
      +h12 = K.bool.and_l(p1 && p2, p3, h123)
      +h3 = K.bool.and_r(p1 && p2, p3, h123)
      +h1 = K.bool.and_l(p1, p2, h12)
      +hin_fc = K.bool.and_l(Hp.V.in(x, st, L, fc), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc))), x, st, L), hin)
      +hin_r = K.bool.and_r(Hp.V.in(x, st, L, fc), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc))), x, st, L), hin)
      +hin_rest = cl.v_all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc)), x, st, L, hin_r)
      +hm_fc = cl.v_in_own_mem(x, st, L, fc, hfix, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), fc), U32.is_lt(fc, Lg.St.next(st)), h1), hin_fc)
      cl.cov_go_mem(L, m, hs_all, fc, hcov, hm_fc, {K.Mem(Hp.Frs.cells(Con{fr, rest}, st, fc), c) == False{} : Bool},
        +hnb_fc => +_ => +_ =>
          cl.vframe_elim(x, st, fc, fr, h3, {K.Mem(Hp.Frs.cells(Con{fr, rest}, st, fc), c) == False{} : Bool},
            +kind => +fq => +fk => +fa => +fb => +_ => +_ => +etg => +_ => +_ => +ha => +hb =>
              +hfcc = K.bool.case(U32.is_eq(fc, c), {U32.is_eq(fc, c) == False{} : Bool},
                +he =>
                  +et1 = Equal.trans(U32, A.FK.tag(kind), Hp.Tg(m, fc), Mc.K.arg(), Equal.sym(U32, Hp.Tg(m, fc), A.FK.tag(kind), etg),
                    Equal.trans(U32, Hp.Tg(m, fc), Hp.Tg(m, c), Mc.K.arg(), Equal.cong(U32, U32, z => Hp.Tg(m, z), fc, c, cl.u32_eq_ok(fc, c, he)), etg_c))
                  K.bool.tf2({U32.is_eq(fc, c) == False{} : Bool}, U32.is_eq(A.FK.tag(kind), Mc.K.arg()),
                    (%Equal.sym(U32, A.FK.tag(kind), Mc.K.arg(), et1) : {U32.is_eq(_, Mc.K.arg()) == True{} : Bool}; cl.u32_eq_refl(Mc.K.arg())), cl.fk_tag_ne_arg(kind)),
                +hf => hf)
              +ep = cl.vframe_ptrs_eq(x, st, fc, kind, fq, fk, fa, fb, hnb_fc, etg)
              +hnp = Equal.trans(Bool, K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), c),
                K.Mem(Hp.V.cells.ptrs(Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, m, fc), Hp.Fd(3n, m, fc)], [Hp.Fd(2n, m, fc)]), st), c), False{},
                Equal.cong(List<&2, U32>, Bool, z => K.Mem(Hp.V.cells.ptrs(z, st), c), Hp.Ptrs(m, fc),
                  Bool.pick(List<&2, U32>, cl.fk_is_rwt(kind), [Hp.Fd(2n, m, fc), Hp.Fd(3n, m, fc)], [Hp.Fd(2n, m, fc)]), ep),
                cl.vframe_cells_not_arg.go(kind, x, st, fc, fa, fb, c, etg_c, ha, hb))
              +hnr = cl.frs_cells_not_arg(rest, x, st, L, hs_all, Hp.Fd(1n, m, fc), c, hfix, etg_c, hcov, hfr_r, hin_rest)
              %Equal.sym(Bool, U32.is_eq(fc, c), False{}, hfcc) :
                {Bool.or(_, K.Mem(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc))), c)) == False{} : Bool}
              Equal.trans(Bool, K.Mem(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc))), c),
                K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), c) || K.Mem(Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc)), c), False{},
                cl.mem_app(Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc)), c),
                (%Equal.sym(Bool, K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(m, fc), st), c), False{}, hnp) : {_ || K.Mem(Hp.Frs.cells(rest, st, Hp.Fd(1n, m, fc)), c) == False{} : Bool}; hnr))))

def cl.chs_go_cells_not_arg(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs_all: List<&2, U32>,
  +cc: U32, +c: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool}, +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +hcov: {Hp.Cov.go(L, Lg.St.cells(st), hs_all) == True{} : Bool},
  +hgo: {Hp.Chs.go(as, x, st, cc) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(as, st, cc), x, st, L) == True{} : Bool},
  +hnc: {K.Mem(Hp.Chs.nodes.go(as, Lg.St.cells(st), cc), c) == False{} : Bool}) ->
  {K.Mem(Hp.Chs.cells.go(as, st, cc), c) == False{} : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      +m = Lg.St.cells(st)
      +n = U32.to_nat(Lg.St.next(st))
      +p1 = Hp.V.own(x, st, cc)
      +p2 = Cr.Cir.is_cell(cc, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +p3 = Bool.not(Hp.Fl(m, cc, Mc.F.static()))
      +p4 = U32.is_eq(Hp.Tg(m, cc), Mc.K.arg())
      +p5 = U32.is_eq(Hp.Qn(m, cc), Mc.Img.quan(Hp.V.ag.q(ag)))
      +p6 = Hp.V.beq(Hp.Fl(m, cc, Mc.F.known()), Hp.V.ag.k(ag))
      +p7 = Hp.V.held.at(x, st, Hp.Fd(2n, m, cc), 0n, Hp.V.ag.t(ag))
      +p8 = Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, cc))
      +a7 = K.bool.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, hgo)
      +h8 = K.bool.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, hgo)
      +hin_cc = K.bool.and_l(Hp.V.in(x, st, L, cc), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc))), x, st, L), hin)
      +hin_r = K.bool.and_r(Hp.V.in(x, st, L, cc), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc))), x, st, L), hin)
      +hin_rest = cl.v_all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc)), x, st, L, hin_r)
      +hccc = cl.or_fl(U32.is_eq(cc, c), K.Mem(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, cc)), c), hnc)
      +hnc_r = cl.or_fr(U32.is_eq(cc, c), K.Mem(Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, cc)), c), hnc)
      cl.and7_e(p1, p2, p3, p4, p5, p6, p7, a7, {K.Mem(Hp.Chs.cells.go(Con{ag, rest}, st, cc), c) == False{} : Bool},
        +h1 => +_ => +_ => +h4 => +_ => +_ => +h7 =>
          +hm_cc = cl.v_in_own_mem(x, st, L, cc, hfix, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), cc), U32.is_lt(cc, Lg.St.next(st)), h1), hin_cc)
          cl.cov_go_mem(L, m, hs_all, cc, hcov, hm_cc, {K.Mem(Hp.Chs.cells.go(Con{ag, rest}, st, cc), c) == False{} : Bool},
            +hnb_cc => +_ => +_ =>
              +ep = cl.cf_ptrs_c(m, cc, hnb_cc, cl.u32_eq_ok(Hp.Tg(m, cc), Mc.K.arg(), h4))
              +hn2 = cl.vcells_not_mem_arg(x, st, Hp.Fd(2n, m, cc), 0n, Hp.V.ag.t(ag), c, cl.vheld_at_some(x, st, Hp.Fd(2n, m, cc), 0n, Hp.V.ag.t(ag), h7), etg_c)
              +hnp = Equal.trans(Bool, K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), c), K.Mem(List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(2n, m, cc)), []), c), False{},
                Equal.cong(List<&2, U32>, Bool, z => K.Mem(Hp.V.cells.ptrs(z, st), c), Hp.Ptrs(m, cc), [Hp.Fd(2n, m, cc)], ep),
                Equal.trans(Bool, K.Mem(List.append(&2, U32, Hp.V.cells(n, m, Hp.Fd(2n, m, cc)), []), c), K.Mem(Hp.V.cells(n, m, Hp.Fd(2n, m, cc)), c) || False{}, False{},
                  cl.mem_app(Hp.V.cells(n, m, Hp.Fd(2n, m, cc)), [], c),
                  (%Equal.sym(Bool, K.Mem(Hp.V.cells(n, m, Hp.Fd(2n, m, cc)), c), False{}, hn2) : {_ || False{} == False{} : Bool}; {==})))
              +hnr = cl.chs_go_cells_not_arg(rest, x, st, L, hs_all, Hp.Fd(1n, m, cc), c, hfix, etg_c, hcov, h8, hin_rest, hnc_r)
              %Equal.sym(Bool, U32.is_eq(cc, c), False{}, hccc) :
                {Bool.or(_, K.Mem(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc))), c)) == False{} : Bool}
              Equal.trans(Bool, K.Mem(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc))), c),
                K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), c) || K.Mem(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc)), c), False{},
                cl.mem_app(Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc)), c),
                (%Equal.sym(Bool, K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(m, cc), st), c), False{}, hnp) : {_ || K.Mem(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, cc)), c) == False{} : Bool}; hnr))))

def cl.chs_cells_not_arg(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs_all: List<&2, U32>,
  +c: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool}, +etg_c: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +hcov: {Hp.Cov.go(L, Lg.St.cells(st), hs_all) == True{} : Bool},
  +hall: {Hp.Chs.all(chs, x, st) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool},
  +hnc: {K.Mem(Hp.Chs.nodes(chs, Lg.St.cells(st)), c) == False{} : Bool}) ->
  {K.Mem(Hp.Chs.cells(chs, st), c) == False{} : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+cc, +as}, +rest}:
      +m = Lg.St.cells(st)
      +h1 = K.bool.and_l(Hp.Chs.go(as, x, st, cc), Hp.Chs.all(rest, x, st), hall)
      +h2 = K.bool.and_r(Hp.Chs.go(as, x, st, cc), Hp.Chs.all(rest, x, st), hall)
      +hin1 = cl.v_all_in_app_l(Hp.Chs.cells.go(as, st, cc), Hp.Chs.cells(rest, st), x, st, L, hin)
      +hin2 = cl.v_all_in_app_r(Hp.Chs.cells.go(as, st, cc), Hp.Chs.cells(rest, st), x, st, L, hin)
      +hnc1 = cl.mem_app_fl(Hp.Chs.nodes.go(as, m, cc), Hp.Chs.nodes(rest, m), c, hnc)
      +hnc2 = cl.mem_app_fr(Hp.Chs.nodes.go(as, m, cc), Hp.Chs.nodes(rest, m), c, hnc)
      +e1 = cl.chs_go_cells_not_arg(as, x, st, L, hs_all, cc, c, hfix, etg_c, hcov, h1, hin1, hnc1)
      +e2 = cl.chs_cells_not_arg(rest, x, st, L, hs_all, c, hfix, etg_c, hcov, h2, hin2, hnc2)
      Equal.trans(Bool, K.Mem(List.append(&2, U32, Hp.Chs.cells.go(as, st, cc), Hp.Chs.cells(rest, st)), c),
        K.Mem(Hp.Chs.cells.go(as, st, cc), c) || K.Mem(Hp.Chs.cells(rest, st), c), False{},
        cl.mem_app(Hp.Chs.cells.go(as, st, cc), Hp.Chs.cells(rest, st), c),
        (%Equal.sym(Bool, K.Mem(Hp.Chs.cells.go(as, st, cc), c), False{}, e1) : {_ || K.Mem(Hp.Chs.cells(rest, st), c) == False{} : Bool}; e2))

def cl.cf_cov_go_rem(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +c: U32, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +rest_ag: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{c, Con{A.Ag{q, k, t}, rest_ag}}, chs}) == True{} : Bool},
  +e_rts: {Hp.Rts.cells(rs, cl.cf_st_end(st, c, U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), Hp.Fd(2n, Lg.St.cells(st), c))) == Hp.Rts.cells(rs, st) : List<&2, U32>},
  +e_frs: {Hp.Frs.cells(Con{A.AF{A.FK.val{}, q, k, t, t}, fs}, cl.cf_st_end(st, c, U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), Hp.Fd(2n, Lg.St.cells(st), c)),
             Lg.St.reg(cl.cf_st_end(st, c, U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), Hp.Fd(2n, Lg.St.cells(st), c)), Mc.R.sp())) ==
           Con{R.Alloc.cell(st), List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())))} : List<&2, U32>},
  +e_chs: {Hp.Chs.cells(Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st), c), rest_ag}, chs}, cl.cf_st_end(st, c, U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), Hp.Fd(2n, Lg.St.cells(st), c))) ==
           Hp.Chs.cells(Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st), c), rest_ag}, chs}, st) : List<&2, U32>},
  +hsub: {R.Live.sub(cs, L) == True{} : Bool},
  +hnc: {K.Mem(cs, c) == False{} : Bool}, +hnp: {K.Mem(cs, R.Alloc.cell(st)) == False{} : Bool}) ->
  {Hp.Cov.go(cs, Lg.St.cells(cl.cf_st_end(st, c, U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), Hp.Fd(2n, Lg.St.cells(st), c))),
    Hp.V.held(cl.cf_st_end(st, c, U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), Hp.Fd(2n, Lg.St.cells(st), c)),
      rs, Con{A.AF{A.FK.val{}, q, k, t, t}, fs}, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st), c), rest_ag}, chs})) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +ag = {A.Ag{q, k, t} : A.Ag}
      +chs0 = {Con{Hp.Ch{c, Con{ag, rest_ag}}, chs} : List<&2, Hp.Ch>}
      +chs1 = {Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st), c), rest_ag}, chs} : List<&2, Hp.Ch>}
      +fs1 = {Con{A.AF{A.FK.val{}, q, k, t, t}, fs} : List<&2, A.AF>}
      +hfr = U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0))
      +t_c = Hp.Fd(2n, Lg.St.cells(st), c)
      +st2 = cl.cf_st_end(st, c, hfr, t_c)
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(st2)
      +p0 = R.Alloc.cell(st)
      +sp = Lg.St.reg(st, Mc.R.sp())
      +held0 = Hp.V.held(st, rs, fs, chs0)
      +held2 = Hp.V.held(st2, rs, fs1, chs1)
      +hroom = cl.h_room(x, st, L, rs, fs, chs0, hs)
      +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
      +hn = cl.fix_nregs(x, st, hfix)
      +hma = K.bool.and_l(K.Mem(L, a), R.Live.sub(rest, L), hsub)
      +hsubr = K.bool.and_r(K.Mem(L, a), R.Live.sub(rest, L), hsub)
      +hca = Equal.trans(Bool, U32.is_eq(c, a), U32.is_eq(a, c), False{}, cl.u32_eq_sym(c, a), cl.or_fl(U32.is_eq(a, c), K.Mem(rest, c), hnc))
      +hpa = Equal.trans(Bool, U32.is_eq(p0, a), U32.is_eq(a, p0), False{}, cl.u32_eq_sym(p0, a), cl.or_fl(U32.is_eq(a, p0), K.Mem(rest, p0), hnp))
      +ecell = cl.cf_get_ne(st, c, hfr, t_c, a, hn, hca, hpa)
      +eptr = Equal.cong(Cr.Cir.Cell, List<&2, U32>, cell =>
        +mk = Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cell), Mc.F.build()), 0),
          U32.and(Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, cell), 63)), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, cell), 57344), 13n))),
          Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, cell), 63)))
        Hp.V.opt(U32.and(mk, 1), Cr.Cir.Cell.get(2n, cell), Hp.V.opt(U32.and(mk, 2), Cr.Cir.Cell.get(3n, cell), Hp.V.opt(U32.and(mk, 4), Cr.Cir.Cell.get(4n, cell), []))),
        Cr.Cir.Cells.get(m2, a), Cr.Cir.Cells.get(m, a), ecell)
      +h_elem = cl.h_elim(x, st, L, rs, fs, chs0, hs,
        {Bool.not(Hp.Fl(m2, a, Mc.F.build())) && (Hp.Fl(m2, a, Mc.F.static()) || K.Mem(held2, a)) && Hp.V.st.ok(m2, a) == True{} : Bool},
        +_ => +_ => +hclo => +_ => +_ => +hchs => +hcov =>
          +hcov12 = K.bool.and_l(Hp.Cov.go(L, m, held0) && Hp.V.all.in(held0, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
          +hcov_go = K.bool.and_l(Hp.Cov.go(L, m, held0), Hp.V.all.in(held0, x, st, L), hcov12)
          cl.chs_head_elim(x, st, c, q, k, t, rest_ag, chs, hchs,
            {Bool.not(Hp.Fl(m2, a, Mc.F.build())) && (Hp.Fl(m2, a, Mc.F.static()) || K.Mem(held2, a)) && Hp.V.st.ok(m2, a) == True{} : Bool},
            +_ => +_ => +hns_c => +etg_c => +_ => +_ => +_ => +_ => +_ =>
              cl.cov_go_mem(L, m, held0, a, hcov_go, hma,
                {Bool.not(Hp.Fl(m2, a, Mc.F.build())) && (Hp.Fl(m2, a, Mc.F.static()) || K.Mem(held2, a)) && Hp.V.st.ok(m2, a) == True{} : Bool},
                +hnb => +hsh => +hst =>
                  +hnb2 = {(%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, a), Cr.Cir.Cells.get(m, a), ecell) : {Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.build()), 0)) == True{} : Bool};
                    (%Equal.sym(Bool, Hp.Fl(m, a, Mc.F.build()), False{}, hnb) : {Bool.not(_) == True{} : Bool}; {==})) : {Bool.not(Hp.Fl(m2, a, Mc.F.build())) == True{} : Bool}}
                  +hsh2 = cl.or_elim(Hp.Fl(m, a, Mc.F.static()), K.Mem(held0, a), {Hp.Fl(m2, a, Mc.F.static()) || K.Mem(held2, a) == True{} : Bool}, hsh,
                    +hsa => K.bool.or_l(Hp.Fl(m2, a, Mc.F.static()), K.Mem(held2, a),
                      (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, a), Cr.Cir.Cells.get(m, a), ecell) : {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0) == True{} : Bool}; hsa)),
                    +hmh => K.bool.or_r(Hp.Fl(m2, a, Mc.F.static()), K.Mem(held2, a),
                      %Equal.sym(List<&2, U32>, Hp.Rts.cells(rs, st2), Hp.Rts.cells(rs, st), e_rts) :
                        {K.Mem(List.append(&2, U32, _, List.append(&2, U32, Hp.Frs.cells(fs1, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Chs.cells(chs1, st2))), a) == True{} : Bool}
                      %Equal.sym(List<&2, U32>, Hp.Frs.cells(fs1, st2, Lg.St.reg(st2, Mc.R.sp())),
                        Con{p0, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp))}, e_frs) :
                        {K.Mem(List.append(&2, U32, Hp.Rts.cells(rs, st), List.append(&2, U32, _, Hp.Chs.cells(chs1, st2))), a) == True{} : Bool}
                      %Equal.sym(List<&2, U32>, Hp.Chs.cells(chs1, st2), Hp.Chs.cells(chs1, st), e_chs) :
                        {K.Mem(List.append(&2, U32, Hp.Rts.cells(rs, st), List.append(&2, U32, Con{p0, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp))}, _)), a) == True{} : Bool}
                      +tail_fc = List.append(&2, U32, Con{p0, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp))}, Hp.Chs.cells(chs1, st))
                      cl.mem_app_elim(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, sp), Hp.Chs.cells(chs0, st)), a, hmh,
                        {K.Mem(List.append(&2, U32, Hp.Rts.cells(rs, st), tail_fc), a) == True{} : Bool},
                        +h1 => cl.mem_app_l(Hp.Rts.cells(rs, st), tail_fc, a, h1),
                        +h2 => cl.mem_app_r(Hp.Rts.cells(rs, st), tail_fc, a,
                          cl.mem_app_elim(Hp.Frs.cells(fs, st, sp), Hp.Chs.cells(chs0, st), a, h2, {K.Mem(tail_fc, a) == True{} : Bool},
                            +h3 => K.bool.or_r(U32.is_eq(p0, a), K.Mem(List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp)), Hp.Chs.cells(chs1, st)), a),
                              cl.mem_app_l(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp)), Hp.Chs.cells(chs1, st), a,
                                cl.mem_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp), a, h3))),
                            +h4 =>
                              +h4r = cl.or_elim_f(U32.is_eq(c, a),
                                K.Mem(List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest_ag, st, Hp.Fd(1n, m, c))), Hp.Chs.cells(chs, st)), a), hca, h4)
                              cl.mem_app_elim(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest_ag, st, Hp.Fd(1n, m, c))), Hp.Chs.cells(chs, st), a, h4r,
                                {K.Mem(tail_fc, a) == True{} : Bool},
                                +h5 => cl.mem_app_elim(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest_ag, st, Hp.Fd(1n, m, c)), a, h5, {K.Mem(tail_fc, a) == True{} : Bool},
                                  +h6 => K.bool.or_r(U32.is_eq(p0, a), K.Mem(List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp)), Hp.Chs.cells(chs1, st)), a),
                                    cl.mem_app_l(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp)), Hp.Chs.cells(chs1, st), a,
                                      cl.mem_app_l(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp), a, h6))),
                                  +h7 => K.bool.or_r(U32.is_eq(p0, a), K.Mem(List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp)), Hp.Chs.cells(chs1, st)), a),
                                    cl.mem_app_r(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp)), Hp.Chs.cells(chs1, st), a,
                                      cl.mem_app_l(Hp.Chs.cells.go(rest_ag, st, Hp.Fd(1n, m, c)), Hp.Chs.cells(chs, st), a, h7)))),
                                +h8 => K.bool.or_r(U32.is_eq(p0, a), K.Mem(List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp)), Hp.Chs.cells(chs1, st)), a),
                                  cl.mem_app_r(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp)), Hp.Chs.cells(chs1, st), a,
                                    cl.mem_app_r(Hp.Chs.cells.go(rest_ag, st, Hp.Fd(1n, m, c)), Hp.Chs.cells(chs, st), a, h8)))))))))
                  +hst2 = K.bool.case(Hp.Fl(m, a, Mc.F.static()), {Hp.V.st.ok(m2, a) == True{} : Bool},
                    +hsa =>
                      +hst_r = {(%hsa : {Bool.or(Bool.not(_), Hp.V.all.static(Hp.Ptrs(m, a), m) && (Bool.not(U32.is_zero(Hp.Tg(m, a))) || Bool.not(U32.is_zero(Hp.Fv(m, a))))) == True{} : Bool}; hst) :
                        {Hp.V.all.static(Hp.Ptrs(m, a), m) && (Bool.not(U32.is_zero(Hp.Tg(m, a))) || Bool.not(U32.is_zero(Hp.Fv(m, a)))) == True{} : Bool}}
                      +has_old = K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m, a), m), Bool.not(U32.is_zero(Hp.Tg(m, a))) || Bool.not(U32.is_zero(Hp.Fv(m, a))), hst_r)
                      +hnpois = K.bool.and_r(Hp.V.all.static(Hp.Ptrs(m, a), m), Bool.not(U32.is_zero(Hp.Tg(m, a))) || Bool.not(U32.is_zero(Hp.Fv(m, a))), hst_r)
                      +hnc_pa = K.bool.case(K.Mem(Hp.Ptrs(m, a), c), {K.Mem(Hp.Ptrs(m, a), c) == False{} : Bool},
                        +hm => K.bool.tf2({K.Mem(Hp.Ptrs(m, a), c) == False{} : Bool}, Hp.Fl(m, c, Mc.F.static()), cl.all_static_mem(Hp.Ptrs(m, a), m, c, has_old, hm), hns_c),
                        +hf => hf)
                      +hnp_pa = cl.all_in_not_mem_p(Hp.Ptrs(m, a), x, st, L, hroom, cl.clo_go_mem(L, x, st, L, a, hclo, hma))
                      +has_new = {(%Equal.sym(List<&2, U32>, Hp.Ptrs(m2, a), Hp.Ptrs(m, a), eptr) : {Hp.V.all.static(_, m2) == True{} : Bool};
                        cl.cf_all_static_keep(Hp.Ptrs(m, a), st, c, hfr, t_c, hn, hns_c, hnc_pa, hnp_pa, has_old)) : {Hp.V.all.static(Hp.Ptrs(m2, a), m2) == True{} : Bool}}
                      +hnpois2 = {(%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, a), Cr.Cir.Cells.get(m, a), ecell) :
                        {Bool.not(U32.is_zero(U32.and(Cr.Cir.Cell.get(0n, _), 63))) || Bool.not(U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n))) == True{} : Bool}; hnpois) :
                        {Bool.not(U32.is_zero(Hp.Tg(m2, a))) || Bool.not(U32.is_zero(Hp.Fv(m2, a))) == True{} : Bool}}
                      K.bool.or_r(Bool.not(Hp.Fl(m2, a, Mc.F.static())),
                        Hp.V.all.static(Hp.Ptrs(m2, a), m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, a))) || Bool.not(U32.is_zero(Hp.Fv(m2, a)))),
                        K.bool.and_i(Hp.V.all.static(Hp.Ptrs(m2, a), m2), Bool.not(U32.is_zero(Hp.Tg(m2, a))) || Bool.not(U32.is_zero(Hp.Fv(m2, a))), has_new, hnpois2)),
                    +hnsa => K.bool.or_l(Bool.not(Hp.Fl(m2, a, Mc.F.static())),
                      Hp.V.all.static(Hp.Ptrs(m2, a), m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, a))) || Bool.not(U32.is_zero(Hp.Fv(m2, a)))),
                      (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, a), Cr.Cir.Cells.get(m, a), ecell) : {Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0)) == True{} : Bool};
                      (%Equal.sym(Bool, Hp.Fl(m, a, Mc.F.static()), False{}, hnsa) : {Bool.not(_) == True{} : Bool}; {==}))))
                  K.bool.and_i(Bool.not(Hp.Fl(m2, a, Mc.F.build())) && (Hp.Fl(m2, a, Mc.F.static()) || K.Mem(held2, a)), Hp.V.st.ok(m2, a),
                    K.bool.and_i(Bool.not(Hp.Fl(m2, a, Mc.F.build())), Hp.Fl(m2, a, Mc.F.static()) || K.Mem(held2, a), hnb2, hsh2), hst2))))
      K.bool.and_i(Bool.not(Hp.Fl(m2, a, Mc.F.build())) && (Hp.Fl(m2, a, Mc.F.static()) || K.Mem(held2, a)) && Hp.V.st.ok(m2, a),
        Hp.Cov.go(rest, m2, held2), h_elem,
        cl.cf_cov_go_rem(rest, x, st, L, rs, fs, chs, c, q, k, t, rest_ag, hs, e_rts, e_frs, e_chs, hsubr,
          cl.or_fr(U32.is_eq(a, c), K.Mem(rest, c), hnc), cl.or_fr(U32.is_eq(a, p0), K.Mem(rest, p0), hnp)))

def cl.cf_step_cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +rest_ag: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{c, Con{A.Ag{q, k, t}, rest_ag}}, chs}) == True{} : Bool}) ->
  {Hp.Cov(x, cl.cf_st_end(st, c, U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), Hp.Fd(2n, Lg.St.cells(st), c)),
    Con{R.Alloc.cell(st), cl.remove(L, c)}, rs, Con{A.AF{A.FK.val{}, q, k, t, t}, fs}, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st), c), rest_ag}, chs}) == True{} : Bool}:
  +ag = {A.Ag{q, k, t} : A.Ag}
  +chs0 = {Con{Hp.Ch{c, Con{ag, rest_ag}}, chs} : List<&2, Hp.Ch>}
  +chs1 = {Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st), c), rest_ag}, chs} : List<&2, Hp.Ch>}
  +fs1 = {Con{A.AF{A.FK.val{}, q, k, t, t}, fs} : List<&2, A.AF>}
  +hfr = U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0))
  +t_c = Hp.Fd(2n, Lg.St.cells(st), c)
  +st2 = cl.cf_st_end(st, c, hfr, t_c)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(st2)
  +p0 = R.Alloc.cell(st)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +L1 = {Con{p0, cl.remove(L, c)} : List<&2, U32>}
  +hroom = cl.h_room(x, st, L, rs, fs, chs0, hs)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hn = cl.fix_nregs(x, st, hfix)
  +hmc = cl.cf_c_in_L(x, st, L, rs, fs, chs, c, q, k, t, rest_ag, hs)
  +hcnp = cl.cf_c_ne_p(x, st, L, c, hpart, hmc)
  +hnp = cl.alloc_cell_not_in_L(x, st, L, hpart)
  cl.h_elim(x, st, L, rs, fs, chs0, hs, {Hp.Cov(x, st2, L1, rs, fs1, chs1) == True{} : Bool},
    +_ => +_ => +_ => +hrts => +hfrs => +hchs => +hcov =>
      +held0 = Hp.V.held(st, rs, fs, chs0)
      +held2 = Hp.V.held(st2, rs, fs1, chs1)
      +hcov12 = K.bool.and_l(Hp.Cov.go(L, m, held0) && Hp.V.all.in(held0, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hstat_le = K.bool.and_r(Hp.Cov.go(L, m, held0) && Hp.V.all.in(held0, x, st, L), Nat.is_le(Hp.V.stat(L, m), 6144n), hcov)
      +hcov_go = K.bool.and_l(Hp.Cov.go(L, m, held0), Hp.V.all.in(held0, x, st, L), hcov12)
      +hall_in = K.bool.and_r(Hp.Cov.go(L, m, held0), Hp.V.all.in(held0, x, st, L), hcov12)
      +hin_rts = cl.v_all_in_app_l(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, sp), Hp.Chs.cells(chs0, st)), x, st, L, hall_in)
      +hin_fc = cl.v_all_in_app_r(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, sp), Hp.Chs.cells(chs0, st)), x, st, L, hall_in)
      +hin_frs = cl.v_all_in_app_l(Hp.Frs.cells(fs, st, sp), Hp.Chs.cells(chs0, st), x, st, L, hin_fc)
      +hin_chs0 = cl.v_all_in_app_r(Hp.Frs.cells(fs, st, sp), Hp.Chs.cells(chs0, st), x, st, L, hin_fc)
      +hin_r1 = K.bool.and_r(Hp.V.in(x, st, L, c),
        Hp.V.all.in(List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest_ag, st, Hp.Fd(1n, m, c))), Hp.Chs.cells(chs, st)), x, st, L), hin_chs0)
      +hin_ptrs_c = cl.v_all_in_app_l(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest_ag, st, Hp.Fd(1n, m, c)), x, st, L,
        cl.v_all_in_app_l(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest_ag, st, Hp.Fd(1n, m, c))), Hp.Chs.cells(chs, st), x, st, L, hin_r1))
      +hin_rest_go = cl.v_all_in_app_r(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest_ag, st, Hp.Fd(1n, m, c)), x, st, L,
        cl.v_all_in_app_l(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest_ag, st, Hp.Fd(1n, m, c))), Hp.Chs.cells(chs, st), x, st, L, hin_r1))
      +hin_tail = cl.v_all_in_app_r(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest_ag, st, Hp.Fd(1n, m, c))), Hp.Chs.cells(chs, st), x, st, L, hin_r1)
      +hin_chs1 = cl.v_all_in_app_i(Hp.Chs.cells.go(rest_ag, st, Hp.Fd(1n, m, c)), Hp.Chs.cells(chs, st), x, st, L, hin_rest_go, hin_tail)
      +hfrs_go = K.bool.and_l(Hp.Frs.go(fs, x, st, sp), Hp.V.nodup(Hp.Frs.nodes(fs, m, sp)), hfrs)
      cl.chs_head_elim(x, st, c, q, k, t, rest_ag, chs, hchs, {Hp.Cov(x, st2, L1, rs, fs1, chs1) == True{} : Bool},
        +hown_c => +_ => +_ => +etg_c => +_ => +_ => +hheld_tc => +hrest_chs => +hnc_chs =>
          +hrest_all = K.bool.and_l(Hp.Chs.all(chs1, x, st), Hp.V.nodup(Hp.Chs.nodes(chs1, m)), hrest_chs)
          cl.cov_go_mem(L, m, held0, c, hcov_go, hmc, {Hp.Cov(x, st2, L1, rs, fs1, chs1) == True{} : Bool},
            +hnb_c => +_ => +_ =>
              +ep_c = cl.cf_ptrs_c(m, c, hnb_c, etg_c)
              +hin_tc = cl.v_all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, t_c), [], x, st, L,
                {(%ep_c : {Hp.V.all.in(Hp.V.cells.ptrs(_, st), x, st, L) == True{} : Bool}; hin_ptrs_c) :
                  {Hp.V.all.in(List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, t_c), []), x, st, L) == True{} : Bool}})
              +e_rts = cl.cf_step_rts_cells(rs, x, st, L, c, hfr, t_c, hroom, etg_c, hrts, hin_rts)
              +e_frs_old = cl.cf_step_frs_cells(fs, x, st, L, held0, c, hfr, t_c, sp, hroom, etg_c, hcov_go, hfrs_go, hin_frs)
              +e_chs = cl.cf_step_chs_cells(chs1, x, st, L, held0, c, hfr, t_c, hroom, etg_c, hcov_go, hrest_all, hin_chs1, hnc_chs)
              +ecell_p = cl.cf_get_p(st, c, hfr, t_c, hn, hcnp)
              +ef0_p = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, p0), Cr.Cir.Cell{hfr, sp, t_c, 0, 0}, ecell_p)
              +ef1_p = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, p0), Cr.Cir.Cell{hfr, sp, t_c, 0, 0}, ecell_p)
              +ep_p = cl.cf_ptrs_p(st, c, q, k, t_c, hn, hcnp)
              +evc_tc = cl.cf_step_vcells(x, st, L, c, hfr, t_c, t_c, 0n, t, hroom, etg_c, hheld_tc, hin_tc)
              +evcp_p = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, p0), st2), Hp.V.cells.ptrs([t_c], st2), Hp.V.cells.ptrs(Hp.Ptrs(m, c), st),
                Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st2), Hp.Ptrs(m2, p0), [t_c], ep_p),
                Equal.trans(List<&2, U32>, List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, t_c), []),
                  List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, t_c), []), Hp.V.cells.ptrs(Hp.Ptrs(m, c), st),
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, []),
                    Hp.V.cells(U32.to_nat(Lg.St.next(st2)), m2, t_c), Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, t_c), evc_tc),
                  Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st), [t_c], Hp.Ptrs(m, c), Equal.sym(List<&2, U32>, Hp.Ptrs(m, c), [t_c], ep_c))))
              cl.cf_end_regs(st, c, hfr, t_c, hn, {Hp.Cov(x, st2, L1, rs, fs1, chs1) == True{} : Bool},
                +_ => +hsp_reg => +_ =>
                  +esp2 = cl.reg_val(st2, Mc.R.sp(), p0, hsp_reg)
                  +e_frs = Equal.trans(List<&2, U32>, Hp.Frs.cells(fs1, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Frs.cells(fs1, st2, p0),
                    Con{p0, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp))},
                    Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs1, st2, z), Lg.St.reg(st2, Mc.R.sp()), p0, esp2),
                    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{p0, z},
                      List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, p0), st2), Hp.Frs.cells(fs, st2, Hp.Fd(1n, m2, p0))),
                      List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp)),
                      Equal.trans(List<&2, U32>,
                        List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, p0), st2), Hp.Frs.cells(fs, st2, Hp.Fd(1n, m2, p0))),
                        List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st2, Hp.Fd(1n, m2, p0))),
                        List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp)),
                        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Frs.cells(fs, st2, Hp.Fd(1n, m2, p0))), Hp.V.cells.ptrs(Hp.Ptrs(m2, p0), st2), Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), evcp_p),
                        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), z),
                          Hp.Frs.cells(fs, st2, Hp.Fd(1n, m2, p0)), Hp.Frs.cells(fs, st, sp),
                          Equal.trans(List<&2, U32>, Hp.Frs.cells(fs, st2, Hp.Fd(1n, m2, p0)), Hp.Frs.cells(fs, st2, sp), Hp.Frs.cells(fs, st, sp),
                            Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs, st2, z), Hp.Fd(1n, m2, p0), sp, ef1_p), e_frs_old)))))
                  cl.part_elim(x, st, L, hpart, {Hp.Cov(x, st2, L1, rs, fs1, chs1) == True{} : Bool},
                    +F => +_ => +hnd => +_ => +_ =>
                      +hrem_nc = cl.mem_remove_self(L, c, cl.nodup_app_l(L, F, hnd))
                      +hrem_np = K.bool.case(K.Mem(cl.remove(L, c), p0), {K.Mem(cl.remove(L, c), p0) == False{} : Bool},
                        +hm => K.bool.tf2({K.Mem(cl.remove(L, c), p0) == False{} : Bool}, K.Mem(L, p0), cl.mem_remove_in(L, c, p0, hm), hnp),
                        +hf => hf)
                      +hnb_p = Equal.trans(Bool, Hp.Fl(m2, p0, Mc.F.build()), U32.is_ne(U32.and(hfr, 4096), 0), False{},
                        Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, 4096), 0), Hp.Fd(0n, m2, p0), hfr, ef0_p), cl.hfr_build(q, k))
                      +hns_p = Equal.trans(Bool, Hp.Fl(m2, p0, Mc.F.static()), U32.is_ne(U32.and(hfr, 1024), 0), False{},
                        Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, 1024), 0), Hp.Fd(0n, m2, p0), hfr, ef0_p), cl.hfr_static(q, k))
                      +hp_in_held2 = cl.mem_app_r(Hp.Rts.cells(rs, st2), List.append(&2, U32, Hp.Frs.cells(fs1, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Chs.cells(chs1, st2)), p0,
                        cl.mem_app_l(Hp.Frs.cells(fs1, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Chs.cells(chs1, st2), p0,
                          (%Equal.sym(List<&2, U32>, Hp.Frs.cells(fs1, st2, Lg.St.reg(st2, Mc.R.sp())),
                            Con{p0, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp))}, e_frs) : {K.Mem(_, p0) == True{} : Bool};
                          K.bool.or_l(U32.is_eq(p0, p0), K.Mem(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp)), p0), cl.u32_eq_refl(p0)))))
                      +hcov_p = K.bool.and_i(Bool.not(Hp.Fl(m2, p0, Mc.F.build())) && (Hp.Fl(m2, p0, Mc.F.static()) || K.Mem(held2, p0)), Hp.V.st.ok(m2, p0),
                        K.bool.and_i(Bool.not(Hp.Fl(m2, p0, Mc.F.build())), Hp.Fl(m2, p0, Mc.F.static()) || K.Mem(held2, p0),
                          (%Equal.sym(Bool, Hp.Fl(m2, p0, Mc.F.build()), False{}, hnb_p) : {Bool.not(_) == True{} : Bool}; {==}),
                          K.bool.or_r(Hp.Fl(m2, p0, Mc.F.static()), K.Mem(held2, p0), hp_in_held2)),
                        K.bool.or_l(Bool.not(Hp.Fl(m2, p0, Mc.F.static())),
                          Hp.V.all.static(Hp.Ptrs(m2, p0), m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, p0))) || Bool.not(U32.is_zero(Hp.Fv(m2, p0)))),
                          (%Equal.sym(Bool, Hp.Fl(m2, p0, Mc.F.static()), False{}, hns_p) : {Bool.not(_) == True{} : Bool}; {==})))
                      +hcov_go2 = K.bool.and_i(Bool.not(Hp.Fl(m2, p0, Mc.F.build())) && (Hp.Fl(m2, p0, Mc.F.static()) || K.Mem(held2, p0)) && Hp.V.st.ok(m2, p0),
                        Hp.Cov.go(cl.remove(L, c), m2, held2), hcov_p,
                        cl.cf_cov_go_rem(cl.remove(L, c), x, st, L, rs, fs, chs, c, q, k, t, rest_ag, hs, e_rts, e_frs, e_chs,
                          cl.live_sub_remove(L, L, c, cl.live_sub_refl(L)), hrem_nc, hrem_np))
                      +hnc_ptrs_c = Equal.trans(Bool, K.Mem(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), c),
                        K.Mem(List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, t_c), []), c), False{},
                        Equal.cong(List<&2, U32>, Bool, z => K.Mem(Hp.V.cells.ptrs(z, st), c), Hp.Ptrs(m, c), [t_c], ep_c),
                        Equal.trans(Bool, K.Mem(List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, t_c), []), c),
                          K.Mem(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, t_c), c) || False{}, False{},
                          cl.mem_app(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, t_c), [], c),
                          (%Equal.sym(Bool, K.Mem(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, t_c), c), False{},
                            cl.vcells_not_mem_arg(x, st, t_c, 0n, t, c, cl.vheld_at_some(x, st, t_c, 0n, t, hheld_tc), etg_c)) : {_ || False{} == False{} : Bool}; {==})))
                      +hall_in2 = {(%Equal.sym(List<&2, U32>, Hp.Rts.cells(rs, st2), Hp.Rts.cells(rs, st), e_rts) :
                        {Hp.V.all.in(List.append(&2, U32, _, List.append(&2, U32, Hp.Frs.cells(fs1, st2, Lg.St.reg(st2, Mc.R.sp())), Hp.Chs.cells(chs1, st2))), x, st2, L1) == True{} : Bool};
                        (%Equal.sym(List<&2, U32>, Hp.Frs.cells(fs1, st2, Lg.St.reg(st2, Mc.R.sp())),
                          Con{p0, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp))}, e_frs) :
                          {Hp.V.all.in(List.append(&2, U32, Hp.Rts.cells(rs, st), List.append(&2, U32, _, Hp.Chs.cells(chs1, st2))), x, st2, L1) == True{} : Bool};
                        (%Equal.sym(List<&2, U32>, Hp.Chs.cells(chs1, st2), Hp.Chs.cells(chs1, st), e_chs) :
                          {Hp.V.all.in(List.append(&2, U32, Hp.Rts.cells(rs, st), List.append(&2, U32, Con{p0, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp))}, _)), x, st2, L1) == True{} : Bool};
                        cl.v_all_in_app_i(Hp.Rts.cells(rs, st),
                          List.append(&2, U32, Con{p0, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp))}, Hp.Chs.cells(chs1, st)), x, st2, L1,
                          cl.cf_all_in_keep(Hp.Rts.cells(rs, st), x, st, L, c, hfr, t_c, hroom, hown_c, hin_rts, cl.rts_cells_not_arg(rs, x, st, c, hrts, etg_c)),
                          cl.v_all_in_app_i(Con{p0, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp))}, Hp.Chs.cells(chs1, st), x, st2, L1,
                            K.bool.and_i(Hp.V.in(x, st2, L1, p0), Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp)), x, st2, L1),
                              K.bool.or_l(K.Mem(L1, p0), Hp.V.img(x, m2, p0), K.bool.or_l(U32.is_eq(p0, p0), K.Mem(cl.remove(L, c), p0), cl.u32_eq_refl(p0))),
                              cl.v_all_in_app_i(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Frs.cells(fs, st, sp), x, st2, L1,
                                cl.cf_all_in_keep(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L, c, hfr, t_c, hroom, hown_c, hin_ptrs_c, hnc_ptrs_c),
                                cl.cf_all_in_keep(Hp.Frs.cells(fs, st, sp), x, st, L, c, hfr, t_c, hroom, hown_c, hin_frs, cl.frs_cells_not_arg(fs, x, st, L, held0, sp, c, hfix, etg_c, hcov_go, hfrs_go, hin_frs)))),
                            cl.cf_all_in_keep(Hp.Chs.cells(chs1, st), x, st, L, c, hfr, t_c, hroom, hown_c, hin_chs1, cl.chs_cells_not_arg(chs1, x, st, L, held0, c, hfix, etg_c, hcov_go, hrest_all, hin_chs1, hnc_chs))))))) :
                        {Hp.V.all.in(held2, x, st2, L1) == True{} : Bool}}
                      +evstat = Equal.trans(Nat, Hp.V.stat(L1, m2), Hp.V.stat(cl.remove(L, c), m2), Hp.V.stat(cl.remove(L, c), m),
                        Equal.cong(Bool, Nat, b => Nat.add(Bool.pick(Nat, b, 1n, 0n), Hp.V.stat(cl.remove(L, c), m2)), Hp.Fl(m2, p0, Mc.F.static()), False{}, hns_p),
                        cl.cf_vstat_rem(cl.remove(L, c), st, c, hfr, t_c, hn, hrem_nc, hrem_np))
                      +hstat_le2 = cl.nat_le_trans(Hp.V.stat(L1, m2), Hp.V.stat(L, m), 6144n,
                        (%Equal.sym(Nat, Hp.V.stat(L1, m2), Hp.V.stat(cl.remove(L, c), m), evstat) : {Nat.is_le(_, Hp.V.stat(L, m)) == True{} : Bool};
                        cl.vstat_remove(L, m, c)), hstat_le)
                      K.bool.and_i(Hp.Cov.go(L1, m2, held2) && Hp.V.all.in(held2, x, st2, L1), Nat.is_le(Hp.V.stat(L1, m2), 6144n),
                        K.bool.and_i(Hp.Cov.go(L1, m2, held2), Hp.V.all.in(held2, x, st2, L1), hcov_go2, hall_in2), hstat_le2))))))

# Stat and Hw preservation for Call.frames
# ----------------------------------------

def cl.cell_set_nonstat(k: Nat, cell: Cr.Cir.Cell, +v: U32,
  +h: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, cell), Mc.F.static()), 0) == False{} : Bool},
  +hk: {Nat.is_eq(k, 0n) == False{} : Bool}) ->
  {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(k, cell, v)), Mc.F.static()), 0) == False{} : Bool}:
  match k cell:
    case 0n _:
      K.bool.tf({U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(0n, cell, v)), Mc.F.static()), 0) == False{} : Bool}, hk)
    case 1n Cr.Cir.Cell{_, _, _, _, _}:
      h
    case 2n Cr.Cir.Cell{_, _, _, _, _}:
      h
    case 3n Cr.Cir.Cell{_, _, _, _, _}:
      h
    case 4n Cr.Cir.Cell{_, _, _, _, _}:
      h
    case _ Cr.Cir.Cell{_, _, _, _, _}:
      h

def cl.cell_set0_nonstat(cell: Cr.Cir.Cell, +v: U32, +hv: {U32.is_ne(U32.and(v, Mc.F.static()), 0) == False{} : Bool}) ->
  {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(0n, cell, v)), Mc.F.static()), 0) == False{} : Bool}:
  match cell:
    case Cr.Cir.Cell{_, _, _, _, _}:
      hv

def cl.cf_stat_go_le(+n: Nat, +st: Cr.Cir.State, +c: U32, +q: Bk.Quan, +k: Bool, +t_c: U32, +base: U32,
  +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {Nat.is_le(R.Stat.go(n, Lg.St.cells(cl.cf_st_end(st, c, U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), t_c)), base),
    R.Stat.go(n, Lg.St.cells(st), base)) == True{} : Bool}:
  +hfr = U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0))
  +p0 = R.Alloc.cell(st)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +m = Lg.St.cells(st)
  +m0 = Cr.Cir.Cells.set(m, p0, Cr.Cir.Cell.zero())
  +m1 = Cr.Cir.Cells.set(m0, p0, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m0, p0), hfr))
  +m2 = Cr.Cir.Cells.set(m1, p0, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, p0), sp))
  +m3 = Cr.Cir.Cells.set(m2, p0, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m2, p0), t_c))
  +m4 = cl.cells_store4(m, p0, hfr, sp, t_c)
  +m5 = Cr.Cir.Cells.set(m4, c, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m4, c), Mc.K.free()))
  +m6 = Cr.Cir.Cells.set(m5, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st)))
  +hns1 = cl.cell_set0_nonstat(Cr.Cir.Cells.get(m0, p0), hfr, cl.hfr_static(q, k))
  +eg1 = cl.cells_get_set_eq(m0, p0, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m0, p0), hfr))
  +hns2 = cl.cell_set_nonstat(1n, Cr.Cir.Cells.get(m1, p0), sp,
    (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m1, p0), Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m0, p0), hfr), eg1) :
      {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0) == False{} : Bool}; hns1), {==})
  +eg2 = cl.cells_get_set_eq(m1, p0, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, p0), sp))
  +hns3 = cl.cell_set_nonstat(2n, Cr.Cir.Cells.get(m2, p0), t_c,
    (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, p0), Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, p0), sp), eg2) :
      {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0) == False{} : Bool}; hns2), {==})
  +eg3 = cl.cells_get_set_eq(m2, p0, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m2, p0), t_c))
  +hns4 = cl.cell_set_nonstat(3n, Cr.Cir.Cells.get(m3, p0), 0,
    (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m3, p0), Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m2, p0), t_c), eg3) :
      {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0) == False{} : Bool}; hns3), {==})
  +hns5 = cl.cell_set0_nonstat(Cr.Cir.Cells.get(m4, c), Mc.K.free(), {==})
  +eg5 = cl.cells_get_set_eq(m4, c, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m4, c), Mc.K.free()))
  +hns6 = cl.cell_set_nonstat(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st),
    (%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m5, c), Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m4, c), Mc.K.free()), eg5) :
      {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0) == False{} : Bool}; hns5), {==})
  +l0 = cl.stat_go_set_nonstat(n, m, base, p0, Cr.Cir.Cell.zero(), {==})
  +l1 = cl.nat_le_trans(R.Stat.go(n, m1, base), R.Stat.go(n, m0, base), R.Stat.go(n, m, base), cl.stat_go_set_nonstat(n, m0, base, p0, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m0, p0), hfr), hns1), l0)
  +l2 = cl.nat_le_trans(R.Stat.go(n, m2, base), R.Stat.go(n, m1, base), R.Stat.go(n, m, base), cl.stat_go_set_nonstat(n, m1, base, p0, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m1, p0), sp), hns2), l1)
  +l3 = cl.nat_le_trans(R.Stat.go(n, m3, base), R.Stat.go(n, m2, base), R.Stat.go(n, m, base), cl.stat_go_set_nonstat(n, m2, base, p0, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m2, p0), t_c), hns3), l2)
  +l4 = cl.nat_le_trans(R.Stat.go(n, m4, base), R.Stat.go(n, m3, base), R.Stat.go(n, m, base), cl.stat_go_set_nonstat(n, m3, base, p0, Cr.Cir.Cell.set(3n, Cr.Cir.Cells.get(m3, p0), 0), hns4), l3)
  +l5 = cl.nat_le_trans(R.Stat.go(n, m5, base), R.Stat.go(n, m4, base), R.Stat.go(n, m, base), cl.stat_go_set_nonstat(n, m4, base, c, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(m4, c), Mc.K.free()), hns5), l4)
  +l6 = cl.nat_le_trans(R.Stat.go(n, m6, base), R.Stat.go(n, m5, base), R.Stat.go(n, m, base), cl.stat_go_set_nonstat(n, m5, base, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m5, c), R.Alloc.free(st)), hns6), l5)
  %Equal.sym(Cr.Cir.Cells, Lg.St.cells(cl.cf_st_end(st, c, hfr, t_c)), m6, cl.cf_cells_end_raw(st, c, hfr, t_c, hn)) :
    {Nat.is_le(R.Stat.go(n, _, base), R.Stat.go(n, m, base)) == True{} : Bool}
  l6

def cl.cf_step_stat(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +q: Bk.Quan, +k: Bool, +t_c: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +hmc: {K.Mem(L, c) == True{} : Bool}) ->
  {Nat.is_le(Me.Stat(cl.cf_st_end(st, c, U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), t_c)), Me.Stat(st)) == True{} : Bool}:
  +hfr = U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0))
  +st2 = cl.cf_st_end(st, c, hfr, t_c)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hcnp = cl.cf_c_ne_p(x, st, L, c, hpart, hmc)
  +hsame = cl.cf_end_same(st, c, hfr, t_c)
  +efi_s = cl.same_first(st, st2, Mv.Call.frames.scr(), hsame)
  cl.fix_elim(x, st, hfix, {Nat.is_le(Me.Stat(st2), Me.Stat(st)) == True{} : Bool},
    +_ => +_ => +efi => +_ => +hfinx => +hle214 => +hnregs => +_ => +_ => +_ =>
      +enx = cl.cf_end_next(st, c, hfr, t_c, hnregs)
      +hfi_le_nx = {(%efi : {U32.is_le(_, Lg.St.next(st)) == True{} : Bool}; hfinx) : {U32.is_le(Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}}
      %Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), efi_s) :
        {Nat.is_le(R.Stat.go(Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(_)), Lg.St.cells(st2), _), Me.Stat(st)) == True{} : Bool}
      K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
        {Nat.is_le(R.Stat.go(Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Lg.St.first(st))), Lg.St.cells(st2), Lg.St.first(st)), Me.Stat(st)) == True{} : Bool},
        +hz =>
          +enx2 = Equal.trans(U32, Lg.St.next(st2), Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(st)), Lg.St.next(st)),
            U32.inc(Lg.St.next(st)), enx, Equal.cong(Bool, U32, b => Bool.pick(U32, b, U32.inc(Lg.St.next(st)), Lg.St.next(st)), U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, hz))
          +enx2_n = Equal.trans(Nat, U32.to_nat(Lg.St.next(st2)), U32.to_nat(U32.inc(Lg.St.next(st))), 1n+U32.to_nat(Lg.St.next(st)),
            Equal.cong(U32, Nat, U32.to_nat, Lg.St.next(st2), U32.inc(Lg.St.next(st)), enx2), cl.u32_inc_nat_214(Lg.St.next(st), hle214))
          +hfi_le_n = Equal.trans(Bool, Nat.is_le(U32.to_nat(Lg.St.first(st)), U32.to_nat(Lg.St.next(st))), U32.is_le(Lg.St.first(st), Lg.St.next(st)), True{},
            Equal.sym(Bool, U32.is_le(Lg.St.first(st), Lg.St.next(st)), Nat.is_le(U32.to_nat(Lg.St.first(st)), U32.to_nat(Lg.St.next(st))), cl.u32_is_le_nat(Lg.St.first(st), Lg.St.next(st))), hfi_le_nx)
          +emem = Equal.trans(Nat, Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Lg.St.first(st))),
            Nat.sub(1n+U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.first(st))), 1n+R.Mem.cells(st),
            Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(Lg.St.first(st))), U32.to_nat(Lg.St.next(st2)), 1n+U32.to_nat(Lg.St.next(st)), enx2_n),
            cl.nat_sub_succ_l(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.first(st)), hfi_le_n))
          +ep0 = Equal.cong(Bool, U32, b => Bool.pick(U32, b, Lg.St.next(st), Lg.St.reg(st, Mc.R.free())), U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, hz)
          +ecell_p = cl.cf_get_p(st, c, hfr, t_c, hnregs, hcnp)
          +ef0_p = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(Lg.St.cells(st2), R.Alloc.cell(st)), Cr.Cir.Cell{hfr, Lg.St.reg(st, Mc.R.sp()), t_c, 0, 0}, ecell_p)
          +hns_p = Equal.trans(Bool, Hp.Fl(Lg.St.cells(st2), R.Alloc.cell(st), Mc.F.static()), U32.is_ne(U32.and(hfr, 1024), 0), False{},
            Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, 1024), 0), Hp.Fd(0n, Lg.St.cells(st2), R.Alloc.cell(st)), hfr, ef0_p), cl.hfr_static(q, k))
          +hns_nx = {(%ep0 : {Hp.Fl(Lg.St.cells(st2), _, Mc.F.static()) == False{} : Bool}; hns_p) : {Hp.Fl(Lg.St.cells(st2), Lg.St.next(st), Mc.F.static()) == False{} : Bool}}
          +eend = cl.stat_go_end(R.Mem.cells(st), Lg.St.cells(st2), Lg.St.first(st), Lg.St.next(st), hns_nx,
            cl.add_sub_cancel(U32.to_nat(Lg.St.first(st)), U32.to_nat(Lg.St.next(st)), hfi_le_n))
          %Equal.sym(Nat, Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Lg.St.first(st))), 1n+R.Mem.cells(st), emem) :
            {Nat.is_le(R.Stat.go(_, Lg.St.cells(st2), Lg.St.first(st)), Me.Stat(st)) == True{} : Bool}
          %Equal.sym(Nat, R.Stat.go(1n+R.Mem.cells(st), Lg.St.cells(st2), Lg.St.first(st)), R.Stat.go(R.Mem.cells(st), Lg.St.cells(st2), Lg.St.first(st)), eend) :
            {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}
          cl.cf_stat_go_le(R.Mem.cells(st), st, c, q, k, t_c, Lg.St.first(st), hnregs),
        +hnz =>
          +enx2 = Equal.trans(U32, Lg.St.next(st2), Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(st)), Lg.St.next(st)),
            Lg.St.next(st), enx, Equal.cong(Bool, U32, b => Bool.pick(U32, b, U32.inc(Lg.St.next(st)), Lg.St.next(st)), U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hnz))
          %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), enx2) :
            {Nat.is_le(R.Stat.go(Nat.sub(U32.to_nat(_), U32.to_nat(Lg.St.first(st))), Lg.St.cells(st2), Lg.St.first(st)), Me.Stat(st)) == True{} : Bool}
          cl.cf_stat_go_le(R.Mem.cells(st), st, c, q, k, t_c, Lg.St.first(st), hnregs)))

def cl.cf_step_hw(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +hfr: U32, +t_c: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}) ->
  {R.Hw(st, cl.cf_st_end(st, c, hfr, t_c), Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool}:
  +st2 = cl.cf_st_end(st, c, hfr, t_c)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  cl.fix_elim(x, st, hfix, {R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool},
    +_ => +_ => +_ => +_ => +hfinx => +hle214 => +hnregs => +_ => +_ => +_ =>
      +enx = cl.cf_end_next(st, c, hfr, t_c, hnregs)
      K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())), {R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool},
        +hz =>
          cl.part_elim(x, st, L, hpart, {R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool},
            +F => +ef => +_ => +_ => +hlen =>
              +eF_nil = cl.some_inj(List<&2, U32>, F, [], Equal.trans(Maybe<&2, List<&2, U32>>, Some{F}, Hp.V.free(st), Some{[]},
                Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(st), Some{F}, ef),
                cl.free_list_is_zero(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, Mc.R.free()), hz)))
              +el = Equal.trans(Nat, List.length(&2, U32, L), List.length(&2, U32, List.append(&2, U32, L, F)),
                Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
                Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, L, F)), List.length(&2, U32, L),
                  Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, L, F)), List.length(&2, U32, List.append(&2, U32, L, [])), List.length(&2, U32, L),
                    Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, List.append(&2, U32, L, z)), F, [], eF_nil),
                    Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, L, [])), Nat.add(List.length(&2, U32, L), 0n), List.length(&2, U32, L),
                      cl.len_app(U32, L, []), cl.add_zero(List.length(&2, U32, L))))), hlen)
              +hfinx_n = Equal.trans(Bool, Nat.is_le(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st))), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), True{},
                Equal.sym(Bool, U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), Nat.is_le(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st))), cl.u32_is_le_nat(Hp.Cx.fi(x), Lg.St.next(st))), hfinx)
              +esum = Equal.trans(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
                Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), U32.to_nat(Lg.St.next(st)),
                Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(Hp.Cx.fi(x)), z), List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), el),
                cl.add_sub_cancel(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)), hfinx_n))
              +enx2 = Equal.trans(U32, Lg.St.next(st2), Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(st)), Lg.St.next(st)),
                U32.inc(Lg.St.next(st)), enx, Equal.cong(Bool, U32, b => Bool.pick(U32, b, U32.inc(Lg.St.next(st)), Lg.St.next(st)), U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, hz))
              +enx2_n = Equal.trans(Nat, U32.to_nat(Lg.St.next(st2)), 1n+U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
                Equal.trans(Nat, U32.to_nat(Lg.St.next(st2)), U32.to_nat(U32.inc(Lg.St.next(st))), 1n+U32.to_nat(Lg.St.next(st)),
                  Equal.cong(U32, Nat, U32.to_nat, Lg.St.next(st2), U32.inc(Lg.St.next(st)), enx2), cl.u32_inc_nat_214(Lg.St.next(st), hle214)),
                Equal.trans(Nat, 1n+U32.to_nat(Lg.St.next(st)), 1n+Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
                  Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
                    Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)), U32.to_nat(Lg.St.next(st)), esum)),
                  Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)), 1n+Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
                    cl.add_succ_r(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)))))
              %Equal.sym(Nat, U32.to_nat(Lg.St.next(st2)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)), enx2_n) :
                {Nat.is_le(_, Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool}
              cl.nat_le_max_r(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))),
        +hnz =>
          +enx2 = Equal.trans(U32, Lg.St.next(st2), Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(st)), Lg.St.next(st)),
            Lg.St.next(st), enx, Equal.cong(Bool, U32, b => Bool.pick(U32, b, U32.inc(Lg.St.next(st)), Lg.St.next(st)), U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hnz))
          %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), enx2) :
            {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool}
          cl.nat_le_max_l(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))))

# Full H preservation for one step of Call.frames
# -----------------------------------------------

def cl.cf_step_H(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +rest: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{c, Con{A.Ag{q, k, t}, rest}}, chs}) == True{} : Bool},
  +hnx214: {U32.is_le(Lg.St.next(cl.cf_st3(st, c)), 214748364) == True{} : Bool}) ->
  {Hp.H(x, cl.cf_st_end(st, c, U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), Hp.Fd(2n, Lg.St.cells(st), c)),
    Con{R.Alloc.cell(st), cl.remove(L, c)}, rs, Con{A.AF{A.FK.val{}, q, k, t, t}, fs}, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st), c), rest}, chs}) == True{} : Bool}:
  +ag = {A.Ag{q, k, t} : A.Ag}
  +chs0 = {Con{Hp.Ch{c, Con{ag, rest}}, chs} : List<&2, Hp.Ch>}
  +chs1 = {Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st), c), rest}, chs} : List<&2, Hp.Ch>}
  +fs1 = {Con{A.AF{A.FK.val{}, q, k, t, t}, fs} : List<&2, A.AF>}
  +hfr = U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0))
  +t_c = Hp.Fd(2n, Lg.St.cells(st), c)
  +st2 = cl.cf_st_end(st, c, hfr, t_c)
  +L1 = {Con{R.Alloc.cell(st), cl.remove(L, c)} : List<&2, U32>}
  +hmc = cl.cf_c_in_L(x, st, L, rs, fs, chs, c, q, k, t, rest, hs)
  cl.h_elim(x, st, L, rs, fs, chs0, hs, {Hp.H(x, st2, L1, rs, fs1, chs1) == True{} : Bool},
    +hroom => +hcnt => +_ => +hrts => +_ => +hchs => +hcov =>
      +held0 = Hp.V.held(st, rs, fs, chs0)
      +hcov12 = K.bool.and_l(Hp.Cov.go(L, Lg.St.cells(st), held0) && Hp.V.all.in(held0, x, st, L), Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov)
      +hcov_go = K.bool.and_l(Hp.Cov.go(L, Lg.St.cells(st), held0), Hp.V.all.in(held0, x, st, L), hcov12)
      +hall_in = K.bool.and_r(Hp.Cov.go(L, Lg.St.cells(st), held0), Hp.V.all.in(held0, x, st, L), hcov12)
      +hin_rts = cl.v_all_in_app_l(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs0, st)), x, st, L, hall_in)
      cl.chs_head_elim(x, st, c, q, k, t, rest, chs, hchs, {Hp.H(x, st2, L1, rs, fs1, chs1) == True{} : Bool},
        +hown_c => +_ => +hns_c => +etg_c => +_ => +_ => +_ => +_ => +_ =>
          cl.cov_go_mem(L, Lg.St.cells(st), held0, c, hcov_go, hmc, {Hp.H(x, st2, L1, rs, fs1, chs1) == True{} : Bool},
            +hnb_c => +_ => +_ =>
              +hpart2 = cl.cf_step_part(x, st, L, c, hfr, t_c, hroom, hown_c, hmc)
              +hfix2 = cl.cf_step_fix(x, st, L, c, hfr, t_c, hroom, hown_c, hnx214)
              +hroom2 = K.bool.and_i(Hp.Part(x, st2, L1), Hp.Fix(x, st2), hpart2, hfix2)
              +hcnt2 = cl.cf_step_cnt(x, st, L, rs, c, q, k, t_c, hroom, hcnt, hmc, hnb_c, etg_c, {==})
              +hclo2 = cl.cf_step_clo(x, st, L, rs, fs, chs0, c, q, k, t_c, hs, hmc, hown_c, hns_c, hnb_c, etg_c, {==})
              +hrts2 = cl.cf_step_rts(rs, x, st, L, c, hfr, t_c, hroom, hown_c, etg_c, hrts, hin_rts)
              +hfrs2 = cl.cf_step_frs(x, st, L, rs, fs, chs, c, q, k, t, rest, hs, hroom2)
              +hchs2 = cl.cf_step_chs(x, st, L, rs, fs, chs, c, q, k, t, rest, hs)
              +hcov2 = cl.cf_step_cov(x, st, L, rs, fs, chs, c, q, k, t, rest, hs)
              cl.h_intro(x, st2, L1, rs, fs1, chs1, hroom2, hcnt2, hclo2, hrts2, hfrs2, hchs2, hcov2))))

# Execute one iteration of Call.frames body
# -----------------------------------------

def cl.cf_body() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.wa(), Mc.M.g(Mc.R.wh())),
    Mc.M.set(Mc.R.wh(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))),
    Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.q(Mc.M.g(Mc.R.wa())), Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.wa())), Mc.M.c(Mc.F.known()))),
      Mc.M.f(2n, Mc.M.g(Mc.R.wa())), Mc.M.c(0)),
    Mc.M.release(Mc.R.wa())])

def cl.cf_eval_hdr(+st: Cr.Cir.State, +c: U32, +q: Bk.Quan, +k: Bool,
  +hwa: {Lg.Reg(st, Mc.R.wa()) == Some{c} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, c) == True{} : Bool},
  +eqn: {Hp.Qn(Lg.St.cells(st), c) == Mc.Img.quan(q) : U32},
  +ekn: {Hp.Fl(Lg.St.cells(st), c, Mc.F.known()) == k : Bool}) ->
  {Cr.Cir.eval(Mc.M.header(Mc.K.app_val(), Mc.M.q(Mc.M.g(Mc.R.wa())), Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.wa())), Mc.M.c(Mc.F.known()))), st) ==
    Some{U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0))} : Maybe<&2, U32>}:
  +ef0 = cl.eval_field(0n, Mc.M.g(Mc.R.wa()), st, c, hwa, hc)
  +f0 = Hp.Fd(0n, Lg.St.cells(st), c)
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(0n, Mc.M.g(Mc.R.wa())), st), Some{f0}, ef0) :
    {Cr.Cir.eval.op(Wa.Wasm.Op.or{}, Cr.Cir.eval.op(Wa.Wasm.Op.or{}, Some{33},
      Cr.Cir.eval.op(Wa.Wasm.Op.shl{}, Cr.Cir.eval.op(Wa.Wasm.Op.and{}, Cr.Cir.eval.op(Wa.Wasm.Op.shr_u{}, _, Some{6}), Some{3}), Some{6})),
      Cr.Cir.eval.op(Wa.Wasm.Op.and{}, _, Some{2048})) == Some{U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0))} : Maybe<&2, U32>}
  +ek = Equal.trans(U32, U32.and(f0, 2048), Bool.pick(U32, Hp.Fl(Lg.St.cells(st), c, Mc.F.known()), 2048, 0), Bool.pick(U32, k, 2048, 0),
    cl.and_known(f0), Equal.cong(Bool, U32, b => Bool.pick(U32, b, 2048, 0), Hp.Fl(Lg.St.cells(st), c, Mc.F.known()), k, ekn))
  %Equal.sym(U32, Hp.Qn(Lg.St.cells(st), c), Mc.Img.quan(q), eqn) :
    {Some{U32.or(U32.or(33, U32.shln(_, 6n)), U32.and(f0, 2048))} == Some{U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0))} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, z => Some{U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), z)}, U32.and(f0, 2048), Bool.pick(U32, k, 2048, 0), ek)

def cl.cf_step_tot(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +q: Bk.Quan, +k: Bool, +t: Bk.Term, +rest: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{c, Con{A.Ag{q, k, t}, rest}}, chs}) == True{} : Bool},
  +hw: {Lg.Reg(st, Mc.R.wh()) == Some{c} : Maybe<&2, U32>}) ->
  Lg.Tot(cl.cf_body(), st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    st2 => {st2 == cl.cf_st_end(st, c, U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0)), Hp.Fd(2n, Lg.St.cells(st), c)) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(cl.cf_st3(st, c)), 214748364) == True{} : Bool}, Lg.No):
  +ag = {A.Ag{q, k, t} : A.Ag}
  +chs0 = {Con{Hp.Ch{c, Con{ag, rest}}, chs} : List<&2, Hp.Ch>}
  +hfr = U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0))
  +t_c = Hp.Fd(2n, Lg.St.cells(st), c)
  +c1 = Hp.Fd(1n, Lg.St.cells(st), c)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +bud = I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
  +s1 = Lg.St.set(st, Mc.R.wa(), c)
  +s2 = cl.cf_st2(st, c)
  +s3 = cl.cf_st3(st, c)
  +p = R.Alloc.cell(s2)
  +s4 = Lg.St.store(s3, 0n, p, hfr)
  +s5 = Lg.St.store(s4, 1n, p, sp)
  +s6 = Lg.St.store(s5, 2n, p, t_c)
  +s7 = Lg.St.store(s6, 3n, p, 0)
  +s8 = Lg.St.set(s7, Mc.R.sp(), p)
  +st_end = cl.cf_st_end(st, c, hfr, t_c)
  -Q = {st2 => {st2 == st_end : Cr.Cir.State} & {U32.is_le(Lg.St.next(s3), 214748364) == True{} : Bool} : Cr.Cir.State -> Type}
  -Q8 = {st2 => {st2 == s8 : Cr.Cir.State} & {U32.is_le(Lg.St.next(s3), 214748364) == True{} : Bool} : Cr.Cir.State -> Type}
  +hroom = cl.h_room(x, st, L, rs, fs, chs0, hs)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hn = cl.fix_nregs(x, st, hfix)
  +hmc = cl.cf_c_in_L(x, st, L, rs, fs, chs, c, q, k, t, rest, hs)
  +hcnp = cl.cf_c_ne_p(x, st, L, c, hpart, hmc)
  +ep = cl.cf_st2_alloc_cell(st, c, hn)
  +h_chs = cl.h_elim(x, st, L, rs, fs, chs0, hs, {Hp.Chs(chs0, x, st) == True{} : Bool}, +_ => +_ => +_ => +_ => +_ => +h => +_ => h)
  cl.chs_head_elim(x, st, c, q, k, t, rest, chs, h_chs, Lg.Tot(cl.cf_body(), st, bud, Q, Lg.No),
    +hown_c => +hcell_c => +_ => +_ => +eqn_c => +ekn_c => +_ => +_ => +_ =>
      +lt_wa = cl.reg_lt(x, st, Mc.R.wa(), hfix, {==})
      +hn1 = Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.wa(), c), hn)
      +lt_wh1 = {(%Equal.sym(Nat, Lg.St.nregs(s1), Mc.Mach.regs(), hn1) : {Nat.is_lt(Mc.R.wh(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.wh(), Lg.St.nregs(s1)) == True{} : Bool}}
      +hwa1 = cl.reg_set_eq(st, Mc.R.wa(), c, lt_wa)
      +hcell_c1 = {(%Equal.sym(U32, Lg.St.image(s1), Lg.St.image(st), cl.st_image_set(st, Mc.R.wa(), c)) : {Cr.Cir.is_cell(c, _, Lg.St.first(s1), Lg.St.next(s1)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.first(s1), Lg.St.first(st), cl.st_first_set(st, Mc.R.wa(), c)) : {Cr.Cir.is_cell(c, Lg.St.image(st), _, Lg.St.next(s1)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.next(s1), Lg.St.next(st), Lg.next.set(st, Mc.R.wa(), c)) : {Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), _) == True{} : Bool}; hcell_c))) :
        {Lg.St.is_cell(s1, c) == True{} : Bool}}
      +ec1_s1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(1n, Mc.M.g(Mc.R.wa())), s1), Some{Hp.Fd(1n, Lg.St.cells(s1), c)}, Some{c1},
        cl.eval_field(1n, Mc.M.g(Mc.R.wa()), s1, c, hwa1, hcell_c1),
        Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(1n, z, c)}, Lg.St.cells(s1), Lg.St.cells(st), Lg.cells.set(st, Mc.R.wa(), c)))
      +hs2 = Hp.h.set(x, s1, L, rs, fs, chs0, Mc.R.wh(), c1, Hp.h.set(x, st, L, rs, fs, chs0, Mc.R.wa(), c, hs, {==}), {==})
      +hroom2 = cl.h_room(x, s2, L, rs, fs, chs0, hs2)
      +hfix2 = K.bool.and_r(Hp.Part(x, s2, L), Hp.Fix(x, s2), hroom2)
      +hn2 = cl.fix_nregs(x, s2, hfix2)
      +hwa2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.wa()), Lg.Reg(s1, Mc.R.wa()), Some{c}, cl.reg_set_ne(s1, Mc.R.wh(), c1, Mc.R.wa(), lt_wh1, {==}), hwa1)
      +lt_fr2 = {(%Equal.sym(Nat, Lg.St.nregs(s2), Mc.Mach.regs(), hn2) : {Nat.is_lt(Mc.R.fr(), _) && Nat.is_lt(Mc.R.free(), _) && Bool.not(Nat.is_eq(Mc.R.fr(), Mc.R.free())) == True{} : Bool}; {==}) :
        {Nat.is_lt(Mc.R.fr(), Lg.St.nregs(s2)) && Nat.is_lt(Mc.R.free(), Lg.St.nregs(s2)) && Bool.not(Nat.is_eq(Mc.R.fr(), Mc.R.free())) == True{} : Bool}}
      +hfr3 = R.alloc.regs(s2, Mc.R.fr(), Mc.R.fr(), lt_fr2)
      +hwa3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.wa()), Lg.Reg(s2, Mc.R.wa()), Some{c}, R.alloc.regs(s2, Mc.R.fr(), Mc.R.wa(), lt_fr2), hwa2)
      +hsp3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()), Some{sp},
        Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.sp()), Lg.Reg(s2, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
          R.alloc.regs(s2, Mc.R.fr(), Mc.R.sp(), lt_fr2), cl.cf_st2_reg(st, c, Mc.R.sp(), hn, {==}, {==})),
        Lg.reg.some(st, Mc.R.sp(), cl.reg_lt(x, st, Mc.R.sp(), hfix, {==})))
      +hcell_p3 = R.alloc.cell(x, s2, L, Mc.R.fr(), hroom2, {==})
      +em3 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s3), Cr.Cir.Cells.set(Lg.St.cells(s2), p, Cr.Cir.Cell.zero()),
        Cr.Cir.Cells.set(Lg.St.cells(st), p, Cr.Cir.Cell.zero()), cl.alloc_st_cells(s2, Mc.R.fr()),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, p, Cr.Cir.Cell.zero()), Lg.St.cells(s2), Lg.St.cells(st), cl.cf_st2_cells(st, c)))
      +hp_ne_c = Equal.trans(Bool, U32.is_eq(p, c), U32.is_eq(c, R.Alloc.cell(st)), False{},
        Equal.trans(Bool, U32.is_eq(p, c), U32.is_eq(R.Alloc.cell(st), c), U32.is_eq(c, R.Alloc.cell(st)),
          Equal.cong(U32, Bool, z => U32.is_eq(z, c), p, R.Alloc.cell(st), ep), cl.u32_eq_sym(R.Alloc.cell(st), c)), hcnp)
      +ecell_c3 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(s3), c), Cr.Cir.Cells.get(Cr.Cir.Cells.set(Lg.St.cells(st), p, Cr.Cir.Cell.zero()), c), Cr.Cir.Cells.get(Lg.St.cells(st), c),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), Lg.St.cells(s3), Cr.Cir.Cells.set(Lg.St.cells(st), p, Cr.Cir.Cell.zero()), em3),
        cl.cells_get_set_ne(Lg.St.cells(st), p, Cr.Cir.Cell.zero(), c, hp_ne_c))
      +hnx3_ge = {(%Equal.sym(U32, Lg.St.next(s3), Lg.St.next(st_end), Equal.sym(U32, Lg.St.next(st_end), Lg.St.next(s3), cl.cf_end_next_eq_s3(st, c, hfr, t_c))) : {U32.is_le(Lg.St.next(st), _) == True{} : Bool};
        cl.cf_end_next_ge(st, c, hfr, t_c, hn, cl.fix_elim(x, st, hfix, {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool}, +_ => +_ => +_ => +_ => +_ => +hl => +_ => +_ => +_ => +_ => hl))) :
        {U32.is_le(Lg.St.next(st), Lg.St.next(s3)) == True{} : Bool}}
      +efi3 = Equal.trans(U32, Lg.St.first(s3), Lg.St.first(s2), Lg.St.first(st), cl.alloc_st_first(s2, Mc.R.fr()), cl.cf_st2_first(st, c))
      +hcell_c3 = cl.fix_elim(x, st, hfix, {Lg.St.is_cell(s3, c) == True{} : Bool},
        +_ => +_ => +efi => +_ => +_ => +_ => +_ => +_ => +_ => +_ =>
          K.bool.or_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(s3)), U32.is_le(Lg.St.first(s3), c) && U32.is_lt(c, Lg.St.next(s3)),
            K.bool.and_i(U32.is_le(Lg.St.first(s3), c), U32.is_lt(c, Lg.St.next(s3)),
              (%Equal.sym(U32, Lg.St.first(s3), Lg.St.first(st), efi3) : {U32.is_le(_, c) == True{} : Bool};
              (%efi : {U32.is_le(_, c) == True{} : Bool}; K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown_c))),
              cl.u32_lt_le(c, Lg.St.next(st), Lg.St.next(s3), K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown_c), hnx3_ge))))
      +ehdr3 = cl.cf_eval_hdr(s3, c, q, k, hwa3, hcell_c3,
        Equal.trans(U32, Hp.Qn(Lg.St.cells(s3), c), Hp.Qn(Lg.St.cells(st), c), Mc.Img.quan(q),
          Equal.cong(Cr.Cir.Cell, U32, z => U32.and(U32.shrn(Cr.Cir.Cell.get(0n, z), 6n), 3), Cr.Cir.Cells.get(Lg.St.cells(s3), c), Cr.Cir.Cells.get(Lg.St.cells(st), c), ecell_c3), eqn_c),
        Equal.trans(Bool, Hp.Fl(Lg.St.cells(s3), c, Mc.F.known()), Hp.Fl(Lg.St.cells(st), c, Mc.F.known()), k,
          Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.known()), 0), Cr.Cir.Cells.get(Lg.St.cells(s3), c), Cr.Cir.Cells.get(Lg.St.cells(st), c), ecell_c3), ekn_c))
      +hcell_p4 = {(%Equal.sym(U32, Lg.St.image(s4), Lg.St.image(s3), cl.st_image_store(s3, 0n, p, hfr)) : {Cr.Cir.is_cell(p, _, Lg.St.first(s4), Lg.St.next(s4)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.first(s4), Lg.St.first(s3), cl.st_first_store(s3, 0n, p, hfr)) : {Cr.Cir.is_cell(p, Lg.St.image(s3), _, Lg.St.next(s4)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.next(s4), Lg.St.next(s3), Lg.next.store(s3, 0n, p, hfr)) : {Cr.Cir.is_cell(p, Lg.St.image(s3), Lg.St.first(s3), _) == True{} : Bool}; hcell_p3))) : {Lg.St.is_cell(s4, p) == True{} : Bool}}
      +hcell_p5 = {(%Equal.sym(U32, Lg.St.image(s5), Lg.St.image(s4), cl.st_image_store(s4, 1n, p, sp)) : {Cr.Cir.is_cell(p, _, Lg.St.first(s5), Lg.St.next(s5)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.first(s5), Lg.St.first(s4), cl.st_first_store(s4, 1n, p, sp)) : {Cr.Cir.is_cell(p, Lg.St.image(s4), _, Lg.St.next(s5)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.next(s5), Lg.St.next(s4), Lg.next.store(s4, 1n, p, sp)) : {Cr.Cir.is_cell(p, Lg.St.image(s4), Lg.St.first(s4), _) == True{} : Bool}; hcell_p4))) : {Lg.St.is_cell(s5, p) == True{} : Bool}}
      +hcell_p6 = {(%Equal.sym(U32, Lg.St.image(s6), Lg.St.image(s5), cl.st_image_store(s5, 2n, p, t_c)) : {Cr.Cir.is_cell(p, _, Lg.St.first(s6), Lg.St.next(s6)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.first(s6), Lg.St.first(s5), cl.st_first_store(s5, 2n, p, t_c)) : {Cr.Cir.is_cell(p, Lg.St.image(s5), _, Lg.St.next(s6)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.next(s6), Lg.St.next(s5), Lg.next.store(s5, 2n, p, t_c)) : {Cr.Cir.is_cell(p, Lg.St.image(s5), Lg.St.first(s5), _) == True{} : Bool}; hcell_p5))) : {Lg.St.is_cell(s6, p) == True{} : Bool}}
      +hcell_c4 = {(%Equal.sym(U32, Lg.St.image(s4), Lg.St.image(s3), cl.st_image_store(s3, 0n, p, hfr)) : {Cr.Cir.is_cell(c, _, Lg.St.first(s4), Lg.St.next(s4)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.first(s4), Lg.St.first(s3), cl.st_first_store(s3, 0n, p, hfr)) : {Cr.Cir.is_cell(c, Lg.St.image(s3), _, Lg.St.next(s4)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.next(s4), Lg.St.next(s3), Lg.next.store(s3, 0n, p, hfr)) : {Cr.Cir.is_cell(c, Lg.St.image(s3), Lg.St.first(s3), _) == True{} : Bool}; hcell_c3))) : {Lg.St.is_cell(s4, c) == True{} : Bool}}
      +hcell_c5 = {(%Equal.sym(U32, Lg.St.image(s5), Lg.St.image(s4), cl.st_image_store(s4, 1n, p, sp)) : {Cr.Cir.is_cell(c, _, Lg.St.first(s5), Lg.St.next(s5)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.first(s5), Lg.St.first(s4), cl.st_first_store(s4, 1n, p, sp)) : {Cr.Cir.is_cell(c, Lg.St.image(s4), _, Lg.St.next(s5)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.next(s5), Lg.St.next(s4), Lg.next.store(s4, 1n, p, sp)) : {Cr.Cir.is_cell(c, Lg.St.image(s4), Lg.St.first(s4), _) == True{} : Bool}; hcell_c4))) : {Lg.St.is_cell(s5, c) == True{} : Bool}}
      +hcell_c6 = {(%Equal.sym(U32, Lg.St.image(s6), Lg.St.image(s5), cl.st_image_store(s5, 2n, p, t_c)) : {Cr.Cir.is_cell(c, _, Lg.St.first(s6), Lg.St.next(s6)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.first(s6), Lg.St.first(s5), cl.st_first_store(s5, 2n, p, t_c)) : {Cr.Cir.is_cell(c, Lg.St.image(s5), _, Lg.St.next(s6)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.next(s6), Lg.St.next(s5), Lg.next.store(s5, 2n, p, t_c)) : {Cr.Cir.is_cell(c, Lg.St.image(s5), Lg.St.first(s5), _) == True{} : Bool}; hcell_c5))) : {Lg.St.is_cell(s6, c) == True{} : Bool}}
      +hcell_c7 = {(%Equal.sym(U32, Lg.St.image(s7), Lg.St.image(s6), cl.st_image_store(s6, 3n, p, 0)) : {Cr.Cir.is_cell(c, _, Lg.St.first(s7), Lg.St.next(s7)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.first(s7), Lg.St.first(s6), cl.st_first_store(s6, 3n, p, 0)) : {Cr.Cir.is_cell(c, Lg.St.image(s6), _, Lg.St.next(s7)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.next(s7), Lg.St.next(s6), Lg.next.store(s6, 3n, p, 0)) : {Cr.Cir.is_cell(c, Lg.St.image(s6), Lg.St.first(s6), _) == True{} : Bool}; hcell_c6))) : {Lg.St.is_cell(s7, c) == True{} : Bool}}
      +hcell_c8 = {(%Equal.sym(U32, Lg.St.image(s8), Lg.St.image(s7), cl.st_image_set(s7, Mc.R.sp(), p)) : {Cr.Cir.is_cell(c, _, Lg.St.first(s8), Lg.St.next(s8)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.first(s8), Lg.St.first(s7), cl.st_first_set(s7, Mc.R.sp(), p)) : {Cr.Cir.is_cell(c, Lg.St.image(s7), _, Lg.St.next(s8)) == True{} : Bool};
        (%Equal.sym(U32, Lg.St.next(s8), Lg.St.next(s7), Lg.next.set(s7, Mc.R.sp(), p)) : {Cr.Cir.is_cell(c, Lg.St.image(s7), Lg.St.first(s7), _) == True{} : Bool}; hcell_c7))) : {Lg.St.is_cell(s8, c) == True{} : Bool}}
      +hfr4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.fr()), Lg.Reg(s3, Mc.R.fr()), Some{p}, Lg.reg.store(s3, 0n, p, hfr, Mc.R.fr()), hfr3)
      +hfr5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.fr()), Lg.Reg(s4, Mc.R.fr()), Some{p}, Lg.reg.store(s4, 1n, p, sp, Mc.R.fr()), hfr4)
      +hfr6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.fr()), Lg.Reg(s5, Mc.R.fr()), Some{p}, Lg.reg.store(s5, 2n, p, t_c, Mc.R.fr()), hfr5)
      +hfr7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.fr()), Lg.Reg(s6, Mc.R.fr()), Some{p}, Lg.reg.store(s6, 3n, p, 0, Mc.R.fr()), hfr6)
      +hsp4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.sp()), Lg.Reg(s3, Mc.R.sp()), Some{sp}, Lg.reg.store(s3, 0n, p, hfr, Mc.R.sp()), hsp3)
      +hwa4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wa()), Lg.Reg(s3, Mc.R.wa()), Some{c}, Lg.reg.store(s3, 0n, p, hfr, Mc.R.wa()), hwa3)
      +hwa5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.wa()), Lg.Reg(s4, Mc.R.wa()), Some{c}, Lg.reg.store(s4, 1n, p, sp, Mc.R.wa()), hwa4)
      +hwa6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.wa()), Lg.Reg(s5, Mc.R.wa()), Some{c}, Lg.reg.store(s5, 2n, p, t_c, Mc.R.wa()), hwa5)
      +hwa7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.wa()), Lg.Reg(s6, Mc.R.wa()), Some{c}, Lg.reg.store(s6, 3n, p, 0, Mc.R.wa()), hwa6)
      +hn7 = Equal.trans(Nat, Lg.St.nregs(s7), Lg.St.nregs(s3), Mc.Mach.regs(),
        Equal.trans(Nat, Lg.St.nregs(s7), Lg.St.nregs(s5), Lg.St.nregs(s3),
          Equal.trans(Nat, Lg.St.nregs(s7), Lg.St.nregs(s6), Lg.St.nregs(s5), cl.st_nregs_store(s6, 3n, p, 0), cl.st_nregs_store(s5, 2n, p, t_c)),
          Equal.trans(Nat, Lg.St.nregs(s5), Lg.St.nregs(s4), Lg.St.nregs(s3), cl.st_nregs_store(s4, 1n, p, sp), cl.st_nregs_store(s3, 0n, p, hfr))),
        Equal.trans(Nat, Lg.St.nregs(s3), Lg.St.nregs(s2), Mc.Mach.regs(), cl.alloc_st_nregs(s2, Mc.R.fr()), hn2))
      +lt_sp7 = {(%Equal.sym(Nat, Lg.St.nregs(s7), Mc.Mach.regs(), hn7) : {Nat.is_lt(Mc.R.sp(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.sp(), Lg.St.nregs(s7)) == True{} : Bool}}
      +hwa8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.wa()), Lg.Reg(s7, Mc.R.wa()), Some{c}, cl.reg_set_ne(s7, Mc.R.sp(), p, Mc.R.wa(), lt_sp7, {==}), hwa7)
      +hn8 = Equal.trans(Nat, Lg.St.nregs(s8), Lg.St.nregs(s7), Mc.Mach.regs(), Lg.nregs.set(s7, Mc.R.sp(), p), hn7)
      +ecell_c5 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(s5), c), Cr.Cir.Cells.get(Lg.St.cells(s4), c), Cr.Cir.Cells.get(Lg.St.cells(st), c),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(s5), c), Cr.Cir.Cells.get(Cr.Cir.Cells.set(Lg.St.cells(s4), p, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(s4), p), sp)), c), Cr.Cir.Cells.get(Lg.St.cells(s4), c),
          Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), Lg.St.cells(s5), Cr.Cir.Cells.set(Lg.St.cells(s4), p, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(s4), p), sp)), cl.store_cells_eq(s4, 1n, p, sp)),
          cl.cells_get_set_ne(Lg.St.cells(s4), p, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(s4), p), sp), c, hp_ne_c)),
        Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(s4), c), Cr.Cir.Cells.get(Lg.St.cells(s3), c), Cr.Cir.Cells.get(Lg.St.cells(st), c),
          Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(s4), c), Cr.Cir.Cells.get(Cr.Cir.Cells.set(Lg.St.cells(s3), p, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(Lg.St.cells(s3), p), hfr)), c), Cr.Cir.Cells.get(Lg.St.cells(s3), c),
            Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), Lg.St.cells(s4), Cr.Cir.Cells.set(Lg.St.cells(s3), p, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(Lg.St.cells(s3), p), hfr)), cl.store_cells_eq(s3, 0n, p, hfr)),
            cl.cells_get_set_ne(Lg.St.cells(s3), p, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(Lg.St.cells(s3), p), hfr), c, hp_ne_c)), ecell_c3))
      +etc5 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.wa())), s5), Some{Hp.Fd(2n, Lg.St.cells(s5), c)}, Some{t_c},
        cl.eval_field(2n, Mc.M.g(Mc.R.wa()), s5, c, hwa5, hcell_c5),
        Equal.cong(Cr.Cir.Cell, Maybe<&2, U32>, z => Some{Cr.Cir.Cell.get(2n, z)}, Cr.Cir.Cells.get(Lg.St.cells(s5), c), Cr.Cir.Cells.get(Lg.St.cells(st), c), ecell_c5))
      +hr_rel = K.bool.and_i(Lg.St.is_cell(s8, c), Nat.is_lt(Mc.R.free(), Lg.St.nregs(s8)), hcell_c8,
        (%Equal.sym(Nat, Lg.St.nregs(s8), Mc.Mach.regs(), hn8) : {Nat.is_lt(Mc.R.free(), _) == True{} : Bool}; {==}))
      h_rel = R.release.spec(s8, Mc.R.wa(), c, hwa8, hr_rel)
      +st_push = Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.q(Mc.M.g(Mc.R.wa())), Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.wa())), Mc.M.c(Mc.F.known()))), Mc.M.f(2n, Mc.M.g(Mc.R.wa())), Mc.M.c(0))
      +st_push_rest = Mc.M.do([
        Mc.M.st(0n, Mc.M.g(Mc.R.fr()), Mc.M.header(Mc.K.app_val(), Mc.M.q(Mc.M.g(Mc.R.wa())), Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.wa())), Mc.M.c(Mc.F.known())))),
        Mc.M.st(1n, Mc.M.g(Mc.R.fr()), Mc.M.g(Mc.R.sp())),
        Mc.M.st(2n, Mc.M.g(Mc.R.fr()), Mc.M.f(2n, Mc.M.g(Mc.R.wa()))),
        Mc.M.st(3n, Mc.M.g(Mc.R.fr()), Mc.M.c(0)),
        Mc.M.set(Mc.R.sp(), Mc.M.g(Mc.R.fr()))])
      h_push = cl.tot_bind_dup(Mc.M.alloc(Mc.R.fr()), st_push_rest, s2, bud, bud,
        st2 => {st2 == s3 : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool},
        Q8, Lg.No, cl.le_refl(bud), R.alloc.spec(x, s2, L, Mc.R.fr(), hroom2, {==}),
        +x3 => hx3 => cl.pair_elim({x3 == s3 : Cr.Cir.State}, {U32.is_le(Lg.St.next(x3), 214748364) == True{} : Bool},
          Lg.Tot(st_push_rest, x3, bud, Q8, Lg.No), hx3,
          ex3 => hnx =>
            +ex3p = {ex3 : {x3 == s3 : Cr.Cir.State}}
            +hnx3 = {(%ex3p : {U32.is_le(Lg.St.next(_), 214748364) == True{} : Bool}; hnx) : {U32.is_le(Lg.St.next(s3), 214748364) == True{} : Bool}}
            %Equal.sym(Cr.Cir.State, x3, s3, ex3p) : Lg.Tot(st_push_rest, _, bud, Q8, Lg.No)
            cl.tot_seq_store(0n, Mc.M.g(Mc.R.fr()), Mc.M.header(Mc.K.app_val(), Mc.M.q(Mc.M.g(Mc.R.wa())), Mc.M.and(Mc.M.f(0n, Mc.M.g(Mc.R.wa())), Mc.M.c(Mc.F.known()))),
              Mc.M.do([Mc.M.st(1n, Mc.M.g(Mc.R.fr()), Mc.M.g(Mc.R.sp())), Mc.M.st(2n, Mc.M.g(Mc.R.fr()), Mc.M.f(2n, Mc.M.g(Mc.R.wa()))),
                Mc.M.st(3n, Mc.M.g(Mc.R.fr()), Mc.M.c(0)), Mc.M.set(Mc.R.sp(), Mc.M.g(Mc.R.fr()))]),
              s3, bud, Q8, Lg.No, p, hfr, hfr3, ehdr3, hcell_p3,
              cl.tot_seq_store(1n, Mc.M.g(Mc.R.fr()), Mc.M.g(Mc.R.sp()),
                Mc.M.do([Mc.M.st(2n, Mc.M.g(Mc.R.fr()), Mc.M.f(2n, Mc.M.g(Mc.R.wa()))), Mc.M.st(3n, Mc.M.g(Mc.R.fr()), Mc.M.c(0)), Mc.M.set(Mc.R.sp(), Mc.M.g(Mc.R.fr()))]),
                s4, bud, Q8, Lg.No, p, sp, hfr4, hsp4, hcell_p4,
                cl.tot_seq_store(2n, Mc.M.g(Mc.R.fr()), Mc.M.f(2n, Mc.M.g(Mc.R.wa())),
                  Mc.M.do([Mc.M.st(3n, Mc.M.g(Mc.R.fr()), Mc.M.c(0)), Mc.M.set(Mc.R.sp(), Mc.M.g(Mc.R.fr()))]),
                  s5, bud, Q8, Lg.No, p, t_c, hfr5, etc5, hcell_p5,
                  cl.tot_seq_store(3n, Mc.M.g(Mc.R.fr()), Mc.M.c(0), Mc.M.do([Mc.M.set(Mc.R.sp(), Mc.M.g(Mc.R.fr()))]),
                    s6, bud, Q8, Lg.No, p, 0, hfr6, {==}, hcell_p6,
                    cl.tot_seq_set(Mc.R.sp(), Mc.M.g(Mc.R.fr()), Mc.M.do([]), s7, bud, Q8, Lg.No, p, hfr7, lt_sp7,
                      cl.tot_nop(s8, bud, Q8, Lg.No, Tuple{{==}, hnx3}))))))))
      cl.tot_seq_set(Mc.R.wa(), Mc.M.g(Mc.R.wh()),
        Mc.M.do([Mc.M.set(Mc.R.wh(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))), st_push, Mc.M.release(Mc.R.wa())]),
        st, bud, Q, Lg.No, c, hw, lt_wa,
        cl.tot_seq_set(Mc.R.wh(), Mc.M.f(1n, Mc.M.g(Mc.R.wa())),
          Mc.M.do([st_push, Mc.M.release(Mc.R.wa())]),
          s1, bud, Q, Lg.No, c1, ec1_s1, lt_wh1,
          cl.tot_bind_dup(st_push, Mc.M.do([Mc.M.release(Mc.R.wa())]), s2, bud, bud, Q8, Q, Lg.No, cl.le_refl(bud), h_push,
            +s8v => hx8 => cl.pair_elim({s8v == s8 : Cr.Cir.State}, {U32.is_le(Lg.St.next(s3), 214748364) == True{} : Bool},
              Lg.Tot(Mc.M.do([Mc.M.release(Mc.R.wa())]), s8v, bud, Q, Lg.No), hx8,
              e8 => hnx3 =>
                +hnx3p = {hnx3 : {U32.is_le(Lg.St.next(s3), 214748364) == True{} : Bool}}
                %Equal.sym(Cr.Cir.State, s8v, s8, e8) : Lg.Tot(Mc.M.do([Mc.M.release(Mc.R.wa())]), _, bud, Q, Lg.No)
                cl.tot_seq_nop(Mc.M.release(Mc.R.wa()), s8, bud, Q, Lg.No,
                  cl.tot_wk_no(Mc.M.release(Mc.R.wa()), s8, 0n, bud, st2 => {st2 == st_end : Cr.Cir.State}, Q, Lg.No, cl.le_zero(bud), h_rel,
                    +xf => hxf => Tuple{hxf, hnx3p})))))))

# =============================================================================
# Law 1: Mv.call.frames
# =============================================================================

def cl.call_frames_go(ys: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{c, ys}, chs}) == True{} : Bool},
  +hw: {Lg.Reg(st, Mc.R.wh()) == Some{c} : Maybe<&2, U32>}) ->
  Lg.Tot(Mv.Call.frames(), st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, Mv.Call.fs(ys, fs), chs) && I.Mb.is(Lg.Reg(st2, Mc.R.wh()), 0) &&
      R.Same(st, st2, Mv.Call.frames.scr()) && Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)) &&
      R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(Me.Stat(st2), Me.Stat(st)) == True{} : Bool},
    Lg.No):
  match ys:
    case Nil{}:
      +bud = I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
      -Q = {st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && I.Mb.is(Lg.Reg(st2, Mc.R.wh()), 0) &&
        R.Same(st, st2, Mv.Call.frames.scr()) && Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)) &&
        R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(Me.Stat(st2), Me.Stat(st)) == True{} : Bool} : Cr.Cir.State -> Type}
      +hc0 = cl.h_elim(x, st, L, rs, fs, Con{Hp.Ch{c, []}, chs}, hs, {U32.is_zero(c) == True{} : Bool},
        +_ => +_ => +_ => +_ => +_ => +hchs => +_ =>
          +hall = K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{c, []}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{c, []}, chs}, Lg.St.cells(st))), hchs)
          K.bool.and_l(U32.is_zero(c), Hp.Chs.all(chs, x, st), hall))
      +ec0 = cl.u32_eq_ok(c, 0, hc0)
      +hcond = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.g(Mc.R.wh()), Mc.M.c(0)), st), Some{Bool.to_u32(U32.is_ne(c, 0))}, Some{0},
        Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.op(Wa.Wasm.Op.ne{}, z, Some{0}), Lg.Reg(st, Mc.R.wh()), Some{c}, hw),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{Bool.to_u32(U32.is_ne(z, 0))}, c, 0, ec0))
      +hdrop = cl.h_drop_empty_ch(x, st, L, rs, fs, chs, c, hs)
      +hwh0 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(st, Mc.R.wh()), Some{c}, hw) : {I.Mb.is(_, 0) == True{} : Bool};
        (%Equal.sym(U32, c, 0, ec0) : {U32.is_eq(_, 0) == True{} : Bool}; {==})) : {I.Mb.is(Lg.Reg(st, Mc.R.wh()), 0) == True{} : Bool}}
      +post = K.bool.and_i(Hp.H(x, st, L, rs, fs, chs) && I.Mb.is(Lg.Reg(st, Mc.R.wh()), 0) && R.Same(st, st, Mv.Call.frames.scr()) &&
          Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, L)) && R.Hw(st, st, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
        Nat.is_le(Me.Stat(st), Me.Stat(st)),
        K.bool.and_i(Hp.H(x, st, L, rs, fs, chs) && I.Mb.is(Lg.Reg(st, Mc.R.wh()), 0) && R.Same(st, st, Mv.Call.frames.scr()) &&
            Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, L)),
          R.Hw(st, st, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
          K.bool.and_i(Hp.H(x, st, L, rs, fs, chs) && I.Mb.is(Lg.Reg(st, Mc.R.wh()), 0) && R.Same(st, st, Mv.Call.frames.scr()),
            Nat.is_le(List.length(&2, U32, L), List.length(&2, U32, L)),
            K.bool.and_i(Hp.H(x, st, L, rs, fs, chs) && I.Mb.is(Lg.Reg(st, Mc.R.wh()), 0), R.Same(st, st, Mv.Call.frames.scr()),
              K.bool.and_i(Hp.H(x, st, L, rs, fs, chs), I.Mb.is(Lg.Reg(st, Mc.R.wh()), 0), hdrop, hwh0),
              cl.same_refl(st, Mv.Call.frames.scr())),
            cl.nat_le_refl(List.length(&2, U32, L))),
          cl.hw_refl(st, Hp.Cx.fi(x), 1n+List.length(&2, U32, L))),
        cl.nat_le_refl(Me.Stat(st)))
      Lg.tot.while.done(Mc.M.ne(Mc.M.g(Mc.R.wh()), Mc.M.c(0)), cl.cf_body(), st, bud, Q, Lg.No, 0, hcond, {==}, Tuple{L, post})
    case Con{A.Ag{+q, +k, +t}, +rest}:
      +bud = I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
      +ag = {A.Ag{q, k, t} : A.Ag}
      +chs0 = {Con{Hp.Ch{c, Con{ag, rest}}, chs} : List<&2, Hp.Ch>}
      +hfr = U32.or(U32.or(33, U32.shln(Mc.Img.quan(q), 6n)), Bool.pick(U32, k, 2048, 0))
      +t_c = Hp.Fd(2n, Lg.St.cells(st), c)
      +c1 = Hp.Fd(1n, Lg.St.cells(st), c)
      +st_mid = cl.cf_st_end(st, c, hfr, t_c)
      +L1 = {Con{R.Alloc.cell(st), cl.remove(L, c)} : List<&2, U32>}
      +fs1 = {Con{A.AF{A.FK.val{}, q, k, t, t}, fs} : List<&2, A.AF>}
      -Q = {st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, Mv.Call.fs(rest, fs1), chs) && I.Mb.is(Lg.Reg(st2, Mc.R.wh()), 0) &&
        R.Same(st, st2, Mv.Call.frames.scr()) && Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)) &&
        R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(Me.Stat(st2), Me.Stat(st)) == True{} : Bool} : Cr.Cir.State -> Type}
      +hroom = cl.h_room(x, st, L, rs, fs, chs0, hs)
      +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
      +hn = cl.fix_nregs(x, st, hfix)
      +hmc = cl.cf_c_in_L(x, st, L, rs, fs, chs, c, q, k, t, rest, hs)
      +eL1_len = cl.remove_len(L, c, hmc)
      +h_chs = cl.h_elim(x, st, L, rs, fs, chs0, hs, {Hp.Chs(chs0, x, st) == True{} : Bool}, +_ => +_ => +_ => +_ => +_ => +h => +_ => h)
      +hcz = cl.chs_head_elim(x, st, c, q, k, t, rest, chs, h_chs, {U32.is_zero(c) == False{} : Bool},
        +hown_c => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ =>
          cl.fix_elim(x, st, hfix, {U32.is_zero(c) == False{} : Bool},
            +himg => +_ => +_ => +himfi => +_ => +_ => +_ => +_ => +_ => +_ =>
              +himg_le = cl.imgok_im_le(x, Lg.St.cells(st), himg)
              cl.u32_nz_of_lt(0, c, cl.u32_lt_le(0, Hp.Cx.im(x), c, cl.u32_lt_le(0, 290, Hp.Cx.im(x), {==}, himg_le),
                cl.u32_le_trans(Hp.Cx.im(x), Hp.Cx.fi(x), c, cl.u32_le_of_lt(Hp.Cx.im(x), Hp.Cx.fi(x), himfi),
                  K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown_c))))))
      +hne0 = Equal.trans(Bool, U32.is_ne(c, 0), Bool.not(U32.is_zero(c)), True{}, {==},
        (%Equal.sym(Bool, U32.is_zero(c), False{}, hcz) : {Bool.not(_) == True{} : Bool}; {==}))
      +hcond = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.g(Mc.R.wh()), Mc.M.c(0)), st), Some{Bool.to_u32(U32.is_ne(c, 0))}, Some{1},
        Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.op(Wa.Wasm.Op.ne{}, z, Some{0}), Lg.Reg(st, Mc.R.wh()), Some{c}, hw),
        Equal.cong(Bool, Maybe<&2, U32>, b => Some{Bool.to_u32(b)}, U32.is_ne(c, 0), True{}, hne0))
      -Qmid = {st2 => {st2 == st_mid : Cr.Cir.State} & {U32.is_le(Lg.St.next(cl.cf_st3(st, c)), 214748364) == True{} : Bool} : Cr.Cir.State -> Type}
      Lg.tot.while.step(Mc.M.ne(Mc.M.g(Mc.R.wh()), Mc.M.c(0)), cl.cf_body(), st, bud, Q, Lg.No, 1, hcond, {==},
        cl.tot_wk_no(cl.cf_body(), st, bud, bud, Qmid, xm => Lg.Tot(Mv.Call.frames(), xm, bud, Q, Lg.No), Lg.No, cl.le_refl(bud),
          cl.cf_step_tot(x, st, L, rs, fs, chs, c, q, k, t, rest, hs, hw),
          +sm => hxm => cl.pair_elim({sm == st_mid : Cr.Cir.State}, {U32.is_le(Lg.St.next(cl.cf_st3(st, c)), 214748364) == True{} : Bool},
            Lg.Tot(Mv.Call.frames(), sm, bud, Q, Lg.No), hxm,
            emid => hnx214 =>
              +hnx214p = {hnx214 : {U32.is_le(Lg.St.next(cl.cf_st3(st, c)), 214748364) == True{} : Bool}}
              %Equal.sym(Cr.Cir.State, sm, st_mid, emid) : Lg.Tot(Mv.Call.frames(), _, bud, Q, Lg.No)
              +hs_mid = cl.cf_step_H(x, st, L, rs, fs, chs, c, q, k, t, rest, hs, hnx214p)
              +hsame1 = cl.cf_end_same(st, c, hfr, t_c)
              +hhw1 = cl.cf_step_hw(x, st, L, c, hfr, t_c, hroom)
              +hstat1 = cl.cf_step_stat(x, st, L, c, q, k, t_c, hroom, hmc)
              +hwh_mid = cl.cf_end_regs(st, c, hfr, t_c, hn, {Lg.Reg(st_mid, Mc.R.wh()) == Some{c1} : Maybe<&2, U32>}, +hw1 => +_ => +_ => hw1)
              ih0 = cl.call_frames_go(rest, x, st_mid, L1, rs, fs1, chs, c1, hs_mid, hwh_mid)
              ih1 = {(%eL1_len :
                Lg.Tot(Mv.Call.frames(), st_mid, I.Cells.bytes(Hp.Cx.fi(x), 1n+_),
                  st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, Mv.Call.fs(rest, fs1), chs) && I.Mb.is(Lg.Reg(st2, Mc.R.wh()), 0) &&
                    R.Same(st_mid, st2, Mv.Call.frames.scr()) && Nat.is_le(List.length(&2, U32, L2), _) &&
                    R.Hw(st_mid, st2, Hp.Cx.fi(x), 1n+_) && Nat.is_le(Me.Stat(st2), Me.Stat(st_mid)) == True{} : Bool}, Lg.No); ih0) :
                Lg.Tot(Mv.Call.frames(), st_mid, bud,
                  st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, Mv.Call.fs(rest, fs1), chs) && I.Mb.is(Lg.Reg(st2, Mc.R.wh()), 0) &&
                    R.Same(st_mid, st2, Mv.Call.frames.scr()) && Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)) &&
                    R.Hw(st_mid, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(Me.Stat(st2), Me.Stat(st_mid)) == True{} : Bool}, Lg.No)}
              cl.tot_wk_no(Mv.Call.frames(), st_mid, bud, bud,
                st2 => &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, Mv.Call.fs(rest, fs1), chs) && I.Mb.is(Lg.Reg(st2, Mc.R.wh()), 0) &&
                  R.Same(st_mid, st2, Mv.Call.frames.scr()) && Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)) &&
                  R.Hw(st_mid, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(Me.Stat(st2), Me.Stat(st_mid)) == True{} : Bool},
                Q, Lg.No, cl.le_refl(bud), ih1,
                +st2 => hpost => cl.ex_elim(List<&2, U32>,
                  L2 => {Hp.H(x, st2, L2, rs, Mv.Call.fs(rest, fs1), chs) && I.Mb.is(Lg.Reg(st2, Mc.R.wh()), 0) &&
                    R.Same(st_mid, st2, Mv.Call.frames.scr()) && Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)) &&
                    R.Hw(st_mid, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(Me.Stat(st2), Me.Stat(st_mid)) == True{} : Bool},
                  Q(st2), hpost,
                  +L2 => hp =>
                    +p1 = Hp.H(x, st2, L2, rs, Mv.Call.fs(rest, fs1), chs)
                    +p2 = I.Mb.is(Lg.Reg(st2, Mc.R.wh()), 0)
                    +p3 = R.Same(st_mid, st2, Mv.Call.frames.scr())
                    +p4 = Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L))
                    +p5 = R.Hw(st_mid, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
                    +p6 = Nat.is_le(Me.Stat(st2), Me.Stat(st_mid))
                    +hpp = {hp : {p1 && p2 && p3 && p4 && p5 && p6 == True{} : Bool}}
                    +h15 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, hpp)
                    +h6 = K.bool.and_r(p1 && p2 && p3 && p4 && p5, p6, hpp)
                    +h14 = K.bool.and_l(p1 && p2 && p3 && p4, p5, h15)
                    +h5 = K.bool.and_r(p1 && p2 && p3 && p4, p5, h15)
                    +h13 = K.bool.and_l(p1 && p2 && p3, p4, h14)
                    +h4 = K.bool.and_r(p1 && p2 && p3, p4, h14)
                    +h12 = K.bool.and_l(p1 && p2, p3, h13)
                    +h3 = K.bool.and_r(p1 && p2, p3, h13)
                    +h1 = K.bool.and_l(p1, p2, h12)
                    +h2 = K.bool.and_r(p1, p2, h12)
                    Tuple{L2, K.bool.and_i(p1 && p2 && R.Same(st, st2, Mv.Call.frames.scr()) && p4 && R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
                      Nat.is_le(Me.Stat(st2), Me.Stat(st)),
                      K.bool.and_i(p1 && p2 && R.Same(st, st2, Mv.Call.frames.scr()) && p4, R.Hw(st, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
                        K.bool.and_i(p1 && p2 && R.Same(st, st2, Mv.Call.frames.scr()), p4,
                          K.bool.and_i(p1 && p2, R.Same(st, st2, Mv.Call.frames.scr()),
                            K.bool.and_i(p1, p2, h1, h2), cl.same_trans(st, st_mid, st2, Mv.Call.frames.scr(), hsame1, h3)), h4),
                        cl.hw_trans(st, st_mid, st2, Hp.Cx.fi(x), 1n+List.length(&2, U32, L), 1n+List.length(&2, U32, L), 1n+List.length(&2, U32, L), hhw1, h5, cl.le_refl(1n+List.length(&2, U32, L)), cl.le_refl(1n+List.length(&2, U32, L)))),
                      cl.nat_le_trans(Me.Stat(st2), Me.Stat(st_mid), Me.Stat(st), h6, hstat1))})))))

def Mv.call.frames(x, st, L, rs, fs, chs, c, ys, hs, hw):
  cl.call_frames_go(ys, x, st, L, rs, fs, chs, c, hs, hw)

# =============================================================================
# Section 5: Move Helpers, Budget/Need, Kid Extraction, and M.ret Preambles
# =============================================================================

def cl.beq_ok(a: Bool, b: Bool, +h: {Hp.V.beq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.bool.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)

def cl.eval_flag(+e: Cr.Cir.Expr, +fl: U32, +st: Cr.Cir.State, +i: U32,
  +he: {Cr.Cir.eval(e, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.flag(e, fl), st) == Some{Bool.to_u32(Hp.Fl(Lg.St.cells(st), i, fl))} : Maybe<&2, U32>}:
  +hf0 = cl.eval_field(0n, e, st, i, he, hi)
  +hand = cl.eval_op(Wa.Wasm.Op.and{}, Mc.M.f(0n, e), Mc.M.c(fl), st, Hp.Fd(0n, Lg.St.cells(st), i), fl, hf0, {==})
  cl.eval_op(Wa.Wasm.Op.ne{}, Mc.M.and(Mc.M.f(0n, e), Mc.M.c(fl)), Mc.M.c(0), st,
    U32.and(Hp.Fd(0n, Lg.St.cells(st), i), fl), 0, hand, {==})

def cl.eval_fv(+e: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32,
  +he: {Cr.Cir.eval(e, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.fv(e), st) == Some{Hp.Fv(Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  cl.eval_op(Wa.Wasm.Op.shr_u{}, Mc.M.f(0n, e), Mc.M.c(13), st, Hp.Fd(0n, Lg.St.cells(st), i), 13,
    cl.eval_field(0n, e, st, i, he, hi), {==})

def cl.tot_set1(+r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>}, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  q: Q(Lg.St.set(st, r, v))) -> Lg.Tot(Mc.M.do([Mc.M.set(r, e)]), st, b, Q, H):
  cl.tot_seq_set(r, e, Cr.Cir.Stmt.nop{}, st, b, Q, H, v, he, hr, cl.tot_nop(Lg.St.set(st, r, v), b, Q, H, q))

def cl.halt2(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +st_cur: Cr.Cir.State) ->
  Lg.Tot(Mc.M.halt(2), st_cur, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AO.halt{2, []}), Mv.Halt(A.AO.halt{2, []})):
  cl.tot_halt(2, st_cur, Me.Budget(x, st, s0), Mv.Next(x, st, s0, A.AO.halt{2, []}), Mv.Halt(A.AO.halt{2, []}), {==})

def cl.fix_img(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool}:
  cl.fix_elim(x, st, hf, {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool},
    +h => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => h)

def cl.fix_im(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.Cx.im(x) == Lg.St.image(st) : U32}:
  cl.fix_elim(x, st, hf, {Hp.Cx.im(x) == Lg.St.image(st) : U32},
    +_ => +e => +_ => +_ => +_ => +_ => +_ => +_ => +_ => +_ => e)

def cl.fix_fi(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.Cx.fi(x) == Lg.St.first(st) : U32}:
  cl.fix_elim(x, st, hf, {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
    +_ => +_ => +e => +_ => +_ => +_ => +_ => +_ => +_ => +_ => e)

def cl.fix_im_lt_fi(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}:
  cl.fix_elim(x, st, hf, {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
    +_ => +_ => +_ => +h => +_ => +_ => +_ => +_ => +_ => +_ => h)

def cl.fix_fi_le_nx(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool}:
  cl.fix_elim(x, st, hf, {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
    +_ => +_ => +_ => +_ => +h => +_ => +_ => +_ => +_ => +_ => h)

def cl.fix_nx_le(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool}:
  cl.fix_elim(x, st, hf, {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool},
    +_ => +_ => +_ => +_ => +_ => +h => +_ => +_ => +_ => +_ => h)

def cl.fix_own_nz(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool}, +hge: {U32.is_le(Hp.Cx.fi(x), c) == True{} : Bool}) ->
  {U32.is_zero(c) == False{} : Bool}:
  +him = cl.imgok_im_le(x, Lg.St.cells(st), cl.fix_img(x, st, hf))
  +hlt = cl.u32_lt_le(0, Hp.Cx.im(x), c, cl.u32_lt_le(0, 290, Hp.Cx.im(x), {==}, him),
    cl.u32_le_trans(Hp.Cx.im(x), Hp.Cx.fi(x), c, cl.u32_le_of_lt(Hp.Cx.im(x), Hp.Cx.fi(x), cl.fix_im_lt_fi(x, st, hf)), hge))
  cl.u32_nz_of_lt(0, c, hlt)

def cl.fix_nx_pos(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Nat.is_lt(0n, U32.to_nat(Lg.St.next(st))) == True{} : Bool}:
  +him = cl.imgok_im_le(x, Lg.St.cells(st), cl.fix_img(x, st, hf))
  +hlt = cl.u32_lt_le(0, Hp.Cx.im(x), Lg.St.next(st), cl.u32_lt_le(0, 290, Hp.Cx.im(x), {==}, him),
    cl.u32_le_trans(Hp.Cx.im(x), Hp.Cx.fi(x), Lg.St.next(st),
      cl.u32_le_of_lt(Hp.Cx.im(x), Hp.Cx.fi(x), cl.fix_im_lt_fi(x, st, hf)), cl.fix_fi_le_nx(x, st, hf)))
  cl.u32_lt_nat(0, Lg.St.next(st), hlt)

def cl.h_add_empty_ch(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{0, []}, chs}) == True{} : Bool}:
  cl.h_elim(x, st, L, rs, fs, chs, hs, {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{0, []}, chs}) == True{} : Bool},
    +hroom => +hcnt => +hclo => +hrts => +hfrs => +hchs => +hcov =>
      cl.h_intro(x, st, L, rs, fs, Con{Hp.Ch{0, []}, chs}, hroom, hcnt, hclo, hrts, hfrs, hchs, hcov))

def cl.h_rts(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Rts(rs, x, st) == True{} : Bool}:
  cl.h_elim(x, st, L, rs, fs, chs, hs, {Hp.Rts(rs, x, st) == True{} : Bool}, +_ => +_ => +_ => +h => +_ => +_ => +_ => h)

def cl.h_frs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Frs(fs, x, st) == True{} : Bool}:
  cl.h_elim(x, st, L, rs, fs, chs, hs, {Hp.Frs(fs, x, st) == True{} : Bool}, +_ => +_ => +_ => +_ => +h => +_ => +_ => h)

def cl.h_cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool}:
  cl.h_elim(x, st, L, rs, fs, chs, hs, {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool}, +_ => +_ => +_ => +_ => +_ => +_ => +h => h)

# Budget, Need, Next.mem, and MInv helpers
# ----------------------------------------

def cl.plug_size_le(fr: A.AF, +t: Bk.Term) -> N.Le(Pg.Term.size(t), Pg.Term.size(A.AF.plug(fr, t))):
  match fr:
    case A.AF{A.FK.arg{}, _, _, +a, _}:
      N.le_succ(Pg.Term.size(t), Nat.add(Pg.Term.size(t), Pg.Term.size(a)), N.le_add_r(Pg.Term.size(t), Pg.Term.size(a)))
    case A.AF{A.FK.val{}, _, _, +a, _}:
      N.le_succ(Pg.Term.size(t), Nat.add(Pg.Term.size(t), Pg.Term.size(a)), N.le_add_r(Pg.Term.size(t), Pg.Term.size(a)))
    case A.AF{A.FK.fun{}, _, _, +a, _}:
      N.le_succ(Pg.Term.size(t), Nat.add(Pg.Term.size(a), Pg.Term.size(t)), N.le_add_l(Pg.Term.size(a), Pg.Term.size(t)))
    case A.AF{A.FK.let{}, _, _, +a, _}:
      N.le_succ(Pg.Term.size(t), Nat.add(Pg.Term.size(t), Pg.Term.size(a)), N.le_add_r(Pg.Term.size(t), Pg.Term.size(a)))
    case A.AF{A.FK.tupb{}, _, _, +a, _}:
      N.le_succ(Pg.Term.size(t), Nat.add(Pg.Term.size(t), Pg.Term.size(a)), N.le_add_r(Pg.Term.size(t), Pg.Term.size(a)))
    case A.AF{A.FK.tupa{}, _, _, +a, _}:
      N.le_succ(Pg.Term.size(t), Nat.add(Pg.Term.size(a), Pg.Term.size(t)), N.le_add_l(Pg.Term.size(a), Pg.Term.size(t)))
    case A.AF{A.FK.rwt{}, _, _, +a, +b}:
      N.le_succ(Pg.Term.size(t), Nat.add(Pg.Term.size(t), Nat.add(Pg.Term.size(a), Pg.Term.size(b))),
        N.le_add_r(Pg.Term.size(t), Nat.add(Pg.Term.size(a), Pg.Term.size(b))))
    case A.AF{A.FK.minb{}, _, _, +a, _}:
      N.le_succ(Pg.Term.size(t), Nat.add(Pg.Term.size(t), Pg.Term.size(a)), N.le_add_r(Pg.Term.size(t), Pg.Term.size(a)))
    case A.AF{A.FK.mina{}, _, _, +a, _}:
      N.le_succ(Pg.Term.size(t), Nat.add(Pg.Term.size(a), Pg.Term.size(t)), N.le_add_l(Pg.Term.size(a), Pg.Term.size(t)))

def cl.plugs_size_le(fs: List<&2, A.AF>, +t: Bk.Term) -> N.Le(Pg.Term.size(t), Pg.Term.size(A.AF.plugs(fs, t))):
  match fs:
    case Nil{}:
      N.le_refl(Pg.Term.size(t))
    case Con{+fr, +rest}:
      N.le_trans(Pg.Term.size(t), Pg.Term.size(A.AF.plug(fr, t)), Pg.Term.size(A.AF.plugs(rest, A.AF.plug(fr, t))),
        cl.plug_size_le(fr, t), cl.plugs_size_le(rest, A.AF.plug(fr, t)))

def cl.mul_mono_l(a: Nat, b: Nat, +c: Nat, h: N.Le(a, b)) -> N.Le(Nat.mul(a, c), Nat.mul(b, c)):
  match a b:
    case 0n _:
      N.le_zero(Nat.mul(b, c))
    case 1n+p 0n:
      Empty.absurd(N.Le(Nat.mul(1n+p, c), 0n), h)
    case 1n++p 1n++q:
      N.add_mono(c, c, Nat.mul(p, c), Nat.mul(q, c), N.le_refl(c), cl.mul_mono_l(p, q, c, h))

def cl.need_ge_formula(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +c: Nat, +a: Nat, +b: Nat,
  hc: N.Le(c, 16n), ha: N.Le(a, 3n), hb: N.Le(b, 3n)) ->
  N.Le(Nat.add(Me.Stat(st), Nat.add(c, Nat.add(Nat.mul(a, Pg.Term.size(A.AS.term(s))), Nat.mul(b, Me.Defs.big(Hp.Cx.ds(x)))))),
    Me.Need(Hp.Cx.ds(x), st, s)):
  +ds = Hp.Cx.ds(x)
  +sz = Pg.Term.size(A.AS.term(s))
  +mx = Nat.max(sz, Me.StepSize(ds, A.AS.term(s)))
  +bg = Me.Defs.big(ds)
  +hm1 = N.le_trans(Nat.mul(a, sz), Nat.mul(3n, sz), Nat.mul(3n, mx),
    cl.mul_mono_l(a, 3n, sz, ha), N.mul_mono_r(3n, sz, mx, N.toLe(sz, mx, cl.le_max_l(sz, Me.StepSize(ds, A.AS.term(s))))))
  +hm2 = cl.mul_mono_l(b, 3n, bg, hb)
  N.add_mono(Me.Stat(st), Me.Stat(st),
    Nat.add(c, Nat.add(Nat.mul(a, sz), Nat.mul(b, bg))),
    Nat.add(16n, Nat.add(Nat.mul(3n, mx), Nat.mul(3n, bg))),
    N.le_refl(Me.Stat(st)),
    N.add_mono(c, 16n, Nat.add(Nat.mul(a, sz), Nat.mul(b, bg)), Nat.add(Nat.mul(3n, mx), Nat.mul(3n, bg)),
      hc, N.add_mono(Nat.mul(a, sz), Nat.mul(3n, mx), Nat.mul(b, bg), Nat.mul(3n, bg), hm1, hm2)))

def cl.live_plus_need(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +c: Nat, +extra_sz: Nat, +extra_bg: Nat,
  +iv: {R.MInv(x, st, s) == True{} : Bool},
  hc: N.Le(c, 16n),
  hsz: N.Le(extra_sz, Nat.mul(2n, Pg.Term.size(A.AS.term(s)))),
  hbg: N.Le(extra_bg, Nat.mul(3n, Me.Defs.big(Hp.Cx.ds(x))))) ->
  N.Le(Nat.add(List.length(&2, U32, Hp.V.Live(st)), Nat.add(c, Nat.add(extra_sz, extra_bg))), Me.Need(Hp.Cx.ds(x), st, s)):
  +sz = Pg.Term.size(A.AS.term(s))
  +bg = Me.Defs.big(Hp.Cx.ds(x))
  +S = Me.Stat(st)
  +hlive = N.toLe(List.length(&2, U32, Hp.V.Live(st)), Nat.add(S, sz), Me.live.le(x, st, s, iv))
  +h1 = N.add_mono(List.length(&2, U32, Hp.V.Live(st)), Nat.add(S, sz),
    Nat.add(c, Nat.add(extra_sz, extra_bg)), Nat.add(c, Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg))),
    hlive, N.add_mono(c, c, Nat.add(extra_sz, extra_bg), Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg)),
      N.le_refl(c), N.add_mono(extra_sz, Nat.mul(2n, sz), extra_bg, Nat.mul(3n, bg), hsz, hbg)))
  # (S + sz) + (c + (2*sz + 3*bg)) == S + (c + (3*sz + 3*bg))
  +e1 = Equal.trans(Nat, Nat.add(Nat.add(S, sz), Nat.add(c, Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg)))),
    Nat.add(S, Nat.add(sz, Nat.add(c, Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg))))),
    Nat.add(S, Nat.add(c, Nat.add(Nat.mul(3n, sz), Nat.mul(3n, bg)))),
    cl.add_assoc(S, sz, Nat.add(c, Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg)))),
    Equal.cong(Nat, Nat, z => Nat.add(S, z),
      Nat.add(sz, Nat.add(c, Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg)))),
      Nat.add(c, Nat.add(Nat.mul(3n, sz), Nat.mul(3n, bg))),
      Equal.trans(Nat, Nat.add(sz, Nat.add(c, Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg)))),
        Nat.add(Nat.add(sz, c), Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg))),
        Nat.add(c, Nat.add(Nat.mul(3n, sz), Nat.mul(3n, bg))),
        Equal.sym(Nat, Nat.add(Nat.add(sz, c), Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg))),
          Nat.add(sz, Nat.add(c, Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg)))),
          cl.add_assoc(sz, c, Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg)))),
        Equal.trans(Nat, Nat.add(Nat.add(sz, c), Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg))),
          Nat.add(Nat.add(c, sz), Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg))),
          Nat.add(c, Nat.add(Nat.mul(3n, sz), Nat.mul(3n, bg))),
          Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg))),
            Nat.add(sz, c), Nat.add(c, sz), cl.add_comm(sz, c)),
          Equal.trans(Nat, Nat.add(Nat.add(c, sz), Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg))),
            Nat.add(c, Nat.add(sz, Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg)))),
            Nat.add(c, Nat.add(Nat.mul(3n, sz), Nat.mul(3n, bg))),
            cl.add_assoc(c, sz, Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg))),
            Equal.cong(Nat, Nat, z => Nat.add(c, z),
              Nat.add(sz, Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg))),
              Nat.add(Nat.mul(3n, sz), Nat.mul(3n, bg)),
              Equal.sym(Nat, Nat.add(Nat.add(sz, Nat.mul(2n, sz)), Nat.mul(3n, bg)),
                Nat.add(sz, Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg))),
                cl.add_assoc(sz, Nat.mul(2n, sz), Nat.mul(3n, bg)))))))))
  N.le_trans(Nat.add(List.length(&2, U32, Hp.V.Live(st)), Nat.add(c, Nat.add(extra_sz, extra_bg))),
    Nat.add(S, Nat.add(c, Nat.add(Nat.mul(3n, sz), Nat.mul(3n, bg)))), Me.Need(Hp.Cx.ds(x), st, s),
    N.le_rw_r(Nat.add(List.length(&2, U32, Hp.V.Live(st)), Nat.add(c, Nat.add(extra_sz, extra_bg))),
      Nat.add(Nat.add(S, sz), Nat.add(c, Nat.add(Nat.mul(2n, sz), Nat.mul(3n, bg)))),
      Nat.add(S, Nat.add(c, Nat.add(Nat.mul(3n, sz), Nat.mul(3n, bg)))), e1, h1),
    cl.need_ge_formula(x, st, s, c, 3n, 3n, hc, Unit{}, Unit{}))

def cl.bytes_le_budget(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +k: Nat,
  hk: N.Le(k, Me.Need(Hp.Cx.ds(x), st, s))) ->
  {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), k), Me.Budget(x, st, s)) == True{} : Bool}:
  +fi = U32.to_nat(Hp.Cx.fi(x))
  +nd = Me.Need(Hp.Cx.ds(x), st, s)
  +n = Pg.Term.size(A.AS.term(s))
  +h1 = N.mul_mono_r(20n, Nat.add(fi, k), Nat.add(fi, nd), N.add_mono(fi, fi, k, nd, N.le_refl(fi), hk))
  +h2 = N.le_trans(I.Cells.bytes(Hp.Cx.fi(x), k), I.Cells.bytes(Hp.Cx.fi(x), nd), Nat.add(I.Cells.bytes(Hp.Cx.fi(x), nd), n),
    h1, N.le_add_r(I.Cells.bytes(Hp.Cx.fi(x), nd), n))
  cl.fromT(Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), k), Me.Budget(x, st, s)),
    N.le_trans(I.Cells.bytes(Hp.Cx.fi(x), k), Nat.add(I.Cells.bytes(Hp.Cx.fi(x), nd), n), Me.Budget(x, st, s),
      h2, N.toLe(Nat.add(I.Cells.bytes(Hp.Cx.fi(x), nd), n), Me.Budget(x, st, s),
        cl.le_max_l(Nat.add(I.Cells.bytes(Hp.Cx.fi(x), nd), n), Nat.add(Nat.mul(20n, U32.to_nat(Lg.St.next(st))), n)))))

def cl.hw_of_eq_next(+st: Cr.Cir.State, +st2: Cr.Cir.State, +fi: U32, +k: Nat,
  +en: {Lg.St.next(st2) == Lg.St.next(st) : U32}) -> {R.Hw(st, st2, fi, k) == True{} : Bool}:
  %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), en) : {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), k))) == True{} : Bool}
  cl.le_max_l(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), k))

def cl.hw_to_next_mem(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +s: A.AS, +k: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef2: {Lg.St.first(st2) == Lg.St.first(st) : U32},
  +hhw: {R.Hw(st, st2, Hp.Cx.fi(x), k) == True{} : Bool},
  hk: N.Le(k, Me.Need(Hp.Cx.ds(x), st, s)),
  +hstat: {Nat.is_le(Me.Stat(st2), Me.Stat(st)) == True{} : Bool}) ->
  {Mv.Next.mem(x, st, s, st2) == True{} : Bool}:
  +fi = U32.to_nat(Hp.Cx.fi(x))
  +n0 = U32.to_nat(Lg.St.next(st))
  +n2 = U32.to_nat(Lg.St.next(st2))
  +nd = Me.Need(Hp.Cx.ds(x), st, s)
  +h1 = cl.le_sub_mono(fi, n2, Nat.max(n0, Nat.add(fi, k)), hhw)
  +e1 = Equal.trans(Nat, Nat.sub(Nat.max(n0, Nat.add(fi, k)), fi),
    Nat.max(Nat.sub(n0, fi), Nat.sub(Nat.add(fi, k), fi)), Nat.max(Nat.sub(n0, fi), k),
    cl.sub_max(fi, n0, Nat.add(fi, k)),
    Equal.cong(Nat, Nat, z => Nat.max(Nat.sub(n0, fi), z), Nat.sub(Nat.add(fi, k), fi), k, cl.sub_add_cancel(fi, k)))
  +h2 = cl.le_trans(Nat.sub(n2, fi), Nat.max(Nat.sub(n0, fi), k), Nat.max(Nat.sub(n0, fi), nd),
    (%e1 : {Nat.is_le(Nat.sub(n2, fi), _) == True{} : Bool}; h1),
    cl.max_mono(Nat.sub(n0, fi), k, Nat.sub(n0, fi), nd, cl.le_refl(Nat.sub(n0, fi)), cl.fromT(Nat.is_le(k, nd), hk)))
  +h3 = {(%ef1 : {Nat.is_le(Nat.sub(n2, U32.to_nat(_)), Nat.max(Nat.sub(n0, U32.to_nat(_)), nd)) == True{} : Bool}; h2) :
    {Nat.is_le(Nat.sub(n2, U32.to_nat(Lg.St.first(st))), Nat.max(Me.Mem.cells(st), nd)) == True{} : Bool}}
  +h4 = {(%Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), ef2) :
    {Nat.is_le(Nat.sub(n2, U32.to_nat(_)), Nat.max(Me.Mem.cells(st), nd)) == True{} : Bool}; h3) :
    {Nat.is_le(Me.Mem.cells(st2), Nat.max(Me.Mem.cells(st), nd)) == True{} : Bool}}
  K.bool.and_i(Nat.is_le(Me.Stat(st2), Me.Stat(st)), Nat.is_le(Me.Mem.cells(st2), Nat.max(Me.Mem.cells(st), nd)), hstat, h4)

def cl.finish_next(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +st2: Cr.Cir.State, +L2: List<&2, U32>,
  +ret: Bool, +ft: Bk.Term, +fs: List<&2, A.AF>, +cf: U32, +k: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef2: {Lg.St.first(st2) == Lg.St.first(st) : U32},
  +hhw: {R.Hw(st, st2, Hp.Cx.fi(x), k) == True{} : Bool},
  hk: N.Le(k, Me.Need(Hp.Cx.ds(x), st, s0)),
  +hstat: {Nat.is_le(Me.Stat(st2), Me.Stat(st)) == True{} : Bool},
  +hmod: {Lg.Reg(st2, Mc.R.mode()) == Some{Bool.pick(U32, ret, 1, 0)} : Maybe<&2, U32>},
  +hfoc: {Lg.Reg(st2, Mc.R.focus()) == Some{cf} : Maybe<&2, U32>},
  +hH: {Hp.H(x, st2, L2, [Hp.Rt{cf, 0n, ft}], fs, []) == True{} : Bool}) ->
  Mv.Next(x, st, s0, A.AO.next{A.AS{ret, ft, fs}}, st2):
  +hmod_ok = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.mode()), Some{Bool.pick(U32, ret, 1, 0)}, hmod) :
    {I.Mb.is(_, Bool.pick(U32, ret, 1, 0)) == True{} : Bool};
    cl.u32_eq_refl(Bool.pick(U32, ret, 1, 0))) : {R.MInv.mode(st2, ret) == True{} : Bool}}
  +efoc = cl.reg_val(st2, Mc.R.focus(), cf, hfoc)
  +hH_live = {(%Equal.sym(U32, Lg.St.reg(st2, Mc.R.focus()), cf, efoc) :
    {Hp.H(x, st2, Hp.V.Live(st2), [Hp.Rt{_, 0n, ft}], fs, []) == True{} : Bool};
    Hp.h.live(x, st2, L2, [Hp.Rt{cf, 0n, ft}], fs, [], hH)) :
    {Hp.H(x, st2, Hp.V.Live(st2), [Hp.Rt{Lg.St.reg(st2, Mc.R.focus()), 0n, ft}], fs, []) == True{} : Bool}}
  K.bool.and_i(R.MInv(x, st2, A.AS{ret, ft, fs}), Mv.Next.mem(x, st, s0, st2),
    K.bool.and_i(R.MInv.mode(st2, ret), Hp.H(x, st2, Hp.V.Live(st2), [Hp.Rt{Lg.St.reg(st2, Mc.R.focus()), 0n, ft}], fs, []), hmod_ok, hH_live),
    cl.hw_to_next_mem(x, st, st2, s0, k, ef1, ef2, hhw, hk, hstat))

# Root and child view extraction helpers
# --------------------------------------

def cl.all_in_app_l(+xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(xs, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +ha = K.bool.and_l(Hp.V.in(x, st, L, a), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, a), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h)
      K.bool.and_i(Hp.V.in(x, st, L, a), Hp.V.all.in(rest, x, st, L), ha, cl.all_in_app_l(rest, ys, x, st, L, hr))

def cl.all_in_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(ys, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+a, +rest}:
      cl.all_in_app_r(rest, ys, x, st, L, K.bool.and_r(Hp.V.in(x, st, L, a), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h))

def cl.all_in_vapp_l(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hz: {U32.is_zero(b) == False{} : Bool},
  +h: {Hp.V.all.in(Hp.V.app(b, xs, rest), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(xs, x, st, L) == True{} : Bool}:
  +h2 = {(%hz : {Hp.V.all.in(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), x, st, L) == True{} : Bool}; h) :
    {Hp.V.all.in(List.append(&2, U32, xs, rest), x, st, L) == True{} : Bool}}
  cl.all_in_app_l(xs, rest, x, st, L, h2)

def cl.all_in_vapp_r(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(Hp.V.app(b, xs, rest), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(rest, x, st, L) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {Hp.V.all.in(rest, x, st, L) == True{} : Bool},
    hz => (%hz : {Hp.V.all.in(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), x, st, L) == True{} : Bool}; h),
    hnz =>
      +h2 = {(%hnz : {Hp.V.all.in(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), x, st, L) == True{} : Bool}; h) :
        {Hp.V.all.in(List.append(&2, U32, xs, rest), x, st, L) == True{} : Bool}}
      cl.all_in_app_r(xs, rest, x, st, L, h2))

def cl.rt_head_elim(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +d: Nat, +t: Bk.Term,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hH: {Hp.H(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool}, -G: Type,
  fn: @+hcell: {Lg.St.is_cell(st, c) == True{} : Bool} ->
      @+eat: {Hp.V.at(x, st, c, d) == Some{t} : Maybe<&2, Bk.Term>} ->
      @+hrc: {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d) == True{} : Bool} ->
      @+hall: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool} -> G) -> G:
  +hrts = cl.h_rts(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hH)
  +h1 = K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t),
    Hp.Rts(rs, x, st), hrts)
  +h1a = K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)), Lg.St.is_cell(st, c),
    K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, d, t), h1))
  +hcell = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)), Lg.St.is_cell(st, c),
    K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, d, t), h1))
  +hheld = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, d, t), h1)
  +eat = cl.v_is_eq(Hp.V.at(x, st, c, d), t, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d), hheld))
  +hrc = K.bool.and_r(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d), hheld)
  +hcov = cl.h_cov(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hH)
  +hheld_in = K.bool.and_r(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs)),
    Hp.V.all.in(Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs), x, st, L),
    K.bool.and_l(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs)) &&
      Hp.V.all.in(Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs), x, st, L), Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov))
  +hrts_in = cl.all_in_app_l(Hp.Rts.cells(Con{Hp.Rt{c, d, t}, rs}, st),
    List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L, hheld_in)
  +hall = cl.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rs, st), x, st, L, hrts_in)
  fn(hcell, eat, hrc, hall)

def cl.vcells_head_in(g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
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
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(4n, Lg.St.cells(st), c)), []))), x, st, L),
        hall)

def cl.kid_vcells_in.go(+g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +k: Nat,
  +hbit: {U32.is_zero(U32.and(Hp.V.mask(Lg.St.cells(st), c), Hp.V.bit(k))) == False{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(1n+g, Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  match k:
    case 2n:
      +m = Lg.St.cells(st)
      +mk = Hp.V.mask(m, c)
      +r2 = Hp.V.cells(g, m, Hp.Fd(2n, m, c))
      +r3 = Hp.V.cells(g, m, Hp.Fd(3n, m, c))
      +r4 = Hp.V.cells(g, m, Hp.Fd(4n, m, c))
      +hrest = K.bool.and_r(Hp.V.in(x, st, L, c),
        Hp.V.all.in(Hp.V.app(U32.and(mk, 1), r2, Hp.V.app(U32.and(mk, 2), r3, Hp.V.app(U32.and(mk, 4), r4, []))), x, st, L), hall)
      cl.all_in_vapp_l(U32.and(mk, 1), r2, Hp.V.app(U32.and(mk, 2), r3, Hp.V.app(U32.and(mk, 4), r4, [])), x, st, L, hbit, hrest)
    case 3n:
      +m = Lg.St.cells(st)
      +mk = Hp.V.mask(m, c)
      +r2 = Hp.V.cells(g, m, Hp.Fd(2n, m, c))
      +r3 = Hp.V.cells(g, m, Hp.Fd(3n, m, c))
      +r4 = Hp.V.cells(g, m, Hp.Fd(4n, m, c))
      +hrest = K.bool.and_r(Hp.V.in(x, st, L, c),
        Hp.V.all.in(Hp.V.app(U32.and(mk, 1), r2, Hp.V.app(U32.and(mk, 2), r3, Hp.V.app(U32.and(mk, 4), r4, []))), x, st, L), hall)
      +h3 = cl.all_in_vapp_r(U32.and(mk, 1), r2, Hp.V.app(U32.and(mk, 2), r3, Hp.V.app(U32.and(mk, 4), r4, [])), x, st, L, hrest)
      cl.all_in_vapp_l(U32.and(mk, 2), r3, Hp.V.app(U32.and(mk, 4), r4, []), x, st, L, hbit, h3)
    case 4n:
      +m = Lg.St.cells(st)
      +mk = Hp.V.mask(m, c)
      +r2 = Hp.V.cells(g, m, Hp.Fd(2n, m, c))
      +r3 = Hp.V.cells(g, m, Hp.Fd(3n, m, c))
      +r4 = Hp.V.cells(g, m, Hp.Fd(4n, m, c))
      +hrest = K.bool.and_r(Hp.V.in(x, st, L, c),
        Hp.V.all.in(Hp.V.app(U32.and(mk, 1), r2, Hp.V.app(U32.and(mk, 2), r3, Hp.V.app(U32.and(mk, 4), r4, []))), x, st, L), hall)
      +h3 = cl.all_in_vapp_r(U32.and(mk, 1), r2, Hp.V.app(U32.and(mk, 2), r3, Hp.V.app(U32.and(mk, 4), r4, [])), x, st, L, hrest)
      +h4 = cl.all_in_vapp_r(U32.and(mk, 2), r3, Hp.V.app(U32.and(mk, 4), r4, []), x, st, L, h3)
      cl.all_in_vapp_l(U32.and(mk, 4), r4, [], x, st, L, hbit, h4)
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
    case 5n+p:
      +m = Lg.St.cells(st)
      +mk = Hp.V.mask(m, c)
      +hz5 = {(%Hs.mask.and_zero(mk) : {U32.is_zero(_) == False{} : Bool}; hbit) : {True{} == False{} : Bool}}
      K.bool.tf({Hp.V.all.in(Hp.V.cells(g, m, Hp.Fd(5n+p, m, c)), x, st, L) == True{} : Bool}, hz5)

def cl.kid_vrc.go(+g: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat,
  +htgnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
  +hbit: {U32.is_zero(U32.and(Hp.V.mask(m, c), Hp.V.bit(k))) == False{} : Bool},
  +hrc: {Hp.V.rc(1n+g, m, c, d) == True{} : Bool}) ->
  {Hp.V.rc(g, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == True{} : Bool}:
  match k:
    case 2n:
      +mk = Hp.V.mask(m, c)
      +p2 = Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(g, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))))
      +p3 = Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(g, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))
      +p4 = Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(g, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))
      +hbody = {(%htgnz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d), p2 && p3 && p4) == True{} : Bool}; hrc) :
        {p2 && p3 && p4 == True{} : Bool}}
      +hp2 = K.bool.and_l(p2, p3, K.bool.and_l(p2 && p3, p4, hbody))
      cl.or_elim_f(U32.is_zero(U32.and(mk, 1)), Hp.V.rc(g, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), hbit, hp2)
    case 3n:
      +mk = Hp.V.mask(m, c)
      +p2 = Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(g, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))))
      +p3 = Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(g, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))
      +p4 = Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(g, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))
      +hbody = {(%htgnz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d), p2 && p3 && p4) == True{} : Bool}; hrc) :
        {p2 && p3 && p4 == True{} : Bool}}
      +hp3 = K.bool.and_r(p2, p3, K.bool.and_l(p2 && p3, p4, hbody))
      cl.or_elim_f(U32.is_zero(U32.and(mk, 2)), Hp.V.rc(g, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), hbit, hp3)
    case 4n:
      +mk = Hp.V.mask(m, c)
      +p2 = Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(g, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))))
      +p3 = Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(g, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))
      +p4 = Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(g, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))
      +hbody = {(%htgnz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d), p2 && p3 && p4) == True{} : Bool}; hrc) :
        {p2 && p3 && p4 == True{} : Bool}}
      +hp4 = K.bool.and_r(p2 && p3, p4, hbody)
      cl.or_elim_f(U32.is_zero(U32.and(mk, 4)), Hp.V.rc(g, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))), hbit, hp4)
    case 0n:
      +mk = Hp.V.mask(m, c)
      +hz0 = {(%Hs.mask.and_zero(mk) : {U32.is_zero(_) == False{} : Bool}; hbit) : {True{} == False{} : Bool}}
      K.bool.tf({Hp.V.rc(g, m, Hp.Fd(0n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 0n))) == True{} : Bool}, hz0)
    case 1n:
      +mk = Hp.V.mask(m, c)
      +hz1 = {(%Hs.mask.and_zero(mk) : {U32.is_zero(_) == False{} : Bool}; hbit) : {True{} == False{} : Bool}}
      K.bool.tf({Hp.V.rc(g, m, Hp.Fd(1n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 1n))) == True{} : Bool}, hz1)
    case 5n+p:
      +mk = Hp.V.mask(m, c)
      +hz5 = {(%Hs.mask.and_zero(mk) : {U32.is_zero(_) == False{} : Bool}; hbit) : {True{} == False{} : Bool}}
      K.bool.tf({Hp.V.rc(g, m, Hp.Fd(5n+p, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 5n+p))) == True{} : Bool}, hz5)

def cl.kid_held_rc.aux(g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term, +k: Nat, +u: Bk.Term, +dk: Nat,
  +eg: {U32.to_nat(Lg.St.next(st)) == g : Nat},
  +eat: {Hp.V.tm(g, x, Lg.St.cells(st), c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +hrc: {Hp.V.rc(g, Lg.St.cells(st), c, 0n) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +htgnz: {U32.is_zero(Hp.V.tag(t)) == False{} : Bool},
  +hbit_t: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))) == False{} : Bool},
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
      +etg = Hp.view.tag(1n+f, x, m, c, 0n, t, eat)
      +hchk = Hp.view.chk(1n+f, x, m, c, 0n, t, eat)
      +hnb = cl.chk_not_build(x, m, c, 0n, t, hchk)
      +emk = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), Hs.Tbl.mask(Hp.V.tag(t)),
        cl.vmask_of_not_build(m, c, hnb), Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), Hp.V.tag(t), etg))
      +hbit_tg = {(%Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(_), Hp.V.bit(k))) == False{} : Bool}; hbit_t) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))) == False{} : Bool}}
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
          Hp.view.kid(f, x, m, c, 0n, k, t, eat, hbit_tg), ekid))
      +ef1 = cl.add_comm(f, 1n)
      +ekid_1 = {(%ef1 : {Hp.V.tm(_, x, m, kid, dk) == Some{u} : Maybe<&2, Bk.Term>};
        Hp.view.more(f, 1n, x, m, kid, dk, u, ekid_f)) : {Hp.V.tm(1n+f, x, m, kid, dk) == Some{u} : Maybe<&2, Bk.Term>}}
      +hrc_f = {(%ebind : {Hp.V.rc(f, m, kid, _) == True{} : Bool}; cl.kid_vrc.go(f, m, c, 0n, k, htgnz_c, hbit_mk, hrc)) :
        {Hp.V.rc(f, m, kid, dk) == True{} : Bool}}
      +hrc_1 = {(%ef1 : {Hp.V.rc(_, m, kid, dk) == True{} : Bool};
        Hp.view.rc_more(f, 1n, m, kid, dk, hrc_f)) : {Hp.V.rc(1n+f, m, kid, dk) == True{} : Bool}}
      +hcells_f = cl.kid_vcells_in.go(f, x, st, L, c, k, hbit_mk, hall)
      +ecells_1 = {(%ef1 : {Hp.V.cells(_, m, kid) == Hp.V.cells(f, m, kid) : List<&2, U32>};
        cl.vcells_more(f, 1n, x, m, kid, dk, u, ekid_f)) : {Hp.V.cells(1n+f, m, kid) == Hp.V.cells(f, m, kid) : List<&2, U32>}}
      +hcells_1 = {(%Equal.sym(List<&2, U32>, Hp.V.cells(1n+f, m, kid), Hp.V.cells(f, m, kid), ecells_1) :
        {Hp.V.all.in(_, x, st, L) == True{} : Bool}; hcells_f) :
        {Hp.V.all.in(Hp.V.cells(1n+f, m, kid), x, st, L) == True{} : Bool}}
      +hkin = cl.vcells_head_in(1n+f, x, st, L, kid, {==}, hcells_1)
      +his = cl.v_is_of_some(Hp.V.tm(1n+f, x, m, kid, dk), u, ekid_1)
      %Equal.sym(Nat, U32.to_nat(Lg.St.next(st)), 1n+f, eg) :
        {Hp.V.in(x, st, L, kid) && Hp.V.is(Hp.V.tm(_, x, m, kid, dk), u) && Hp.V.rc(_, m, kid, dk) &&
          Hp.V.all.in(Hp.V.cells(_, m, kid), x, st, L) == True{} : Bool}
      K.bool.and_i(Hp.V.in(x, st, L, kid) && Hp.V.is(Hp.V.tm(1n+f, x, m, kid, dk), u) && Hp.V.rc(1n+f, m, kid, dk),
        Hp.V.all.in(Hp.V.cells(1n+f, m, kid), x, st, L),
        K.bool.and_i(Hp.V.in(x, st, L, kid) && Hp.V.is(Hp.V.tm(1n+f, x, m, kid, dk), u), Hp.V.rc(1n+f, m, kid, dk),
          K.bool.and_i(Hp.V.in(x, st, L, kid), Hp.V.is(Hp.V.tm(1n+f, x, m, kid, dk), u), hkin, his), hrc_1), hcells_1)

def cl.kid_held_rc(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +k: Nat, +u: Bk.Term, +dk: Nat,
  +hH: {Hp.H(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs) == True{} : Bool},
  +htgnz: {U32.is_zero(Hp.V.tag(t)) == False{} : Bool},
  +hbit_t: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))) == False{} : Bool},
  +ekid: {Hp.V.kid(t, k) == Some{u} : Maybe<&2, Bk.Term>},
  +edk: {Hs.Tbl.bind(Hp.V.tag(t), k) == dk : Nat}) ->
  {Hp.V.Held(x, st, L, Hp.Fd(k, Lg.St.cells(st), c), dk, u) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c), dk) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  cl.rt_head_elim(x, st, L, c, 0n, t, rs, fs, chs, hH,
    {Hp.V.Held(x, st, L, Hp.Fd(k, Lg.St.cells(st), c), dk, u) &&
      Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c), dk) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c)), x, st, L) == True{} : Bool},
    +_ => +eat => +hrc => +hall =>
      cl.kid_held_rc.aux(U32.to_nat(Lg.St.next(st)), x, st, L, c, t, k, u, dk, {==}, eat, hrc, hall, htgnz, hbit_t, ekid, edk))

# M.ret entry and dispatch preambles (app and fun -> M.redex)
# -----------------------------------------------------------

def cl.ret_dispatch() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_arg())), Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_val()))),
    Mc.M.if(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()))),
      Mc.M.swap(Mc.M.header(Mc.K.app_fun(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
      Mc.M.do([
        Mc.M.set(Mc.R.x(), Mc.M.g(Mc.R.focus())),
        Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))),
        Mc.M.pop(),
        Mc.M.redex()])),
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_fun())), Mc.M.do([
    Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))),
    Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())),
    Mc.M.pop(),
    Mc.M.redex()]),
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.let_in())), Mc.M.ret.let(),
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.tup_b())), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.tup_a())), Mc.M.ret.tup(),
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.rwt())), Mc.M.ret.rwt(),
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.min_b())), Mc.M.swap(Mc.M.c(Mc.K.min_a())),
    Mc.M.ret.min())))))))

def cl.ret_st1(+st: Cr.Cir.State) -> Cr.Cir.State:
  Lg.St.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()))

def cl.ret_st2(+st: Cr.Cir.State, +tg: U32) -> Cr.Cir.State:
  Lg.St.set(cl.ret_st1(st), Mc.R.tag(), tg)

def cl.ret_st3(+st: Cr.Cir.State, +tg: U32, +qv: U32) -> Cr.Cir.State:
  Lg.St.set(cl.ret_st2(st, tg), Mc.R.q(), qv)

def cl.ret_st3_cells(+st: Cr.Cir.State, +tg: U32, +qv: U32) ->
  {Lg.St.cells(cl.ret_st3(st, tg, qv)) == Lg.St.cells(st) : Cr.Cir.Cells}:
  Equal.trans(Cr.Cir.Cells, Lg.St.cells(cl.ret_st3(st, tg, qv)), Lg.St.cells(cl.ret_st2(st, tg)), Lg.St.cells(st),
    Lg.cells.set(cl.ret_st2(st, tg), Mc.R.q(), qv),
    Equal.trans(Cr.Cir.Cells, Lg.St.cells(cl.ret_st2(st, tg)), Lg.St.cells(cl.ret_st1(st)), Lg.St.cells(st),
      Lg.cells.set(cl.ret_st1(st), Mc.R.tag(), tg), Lg.cells.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()))))

def cl.ret_st3_next(+st: Cr.Cir.State, +tg: U32, +qv: U32) ->
  {Lg.St.next(cl.ret_st3(st, tg, qv)) == Lg.St.next(st) : U32}:
  Equal.trans(U32, Lg.St.next(cl.ret_st3(st, tg, qv)), Lg.St.next(cl.ret_st2(st, tg)), Lg.St.next(st),
    Lg.next.set(cl.ret_st2(st, tg), Mc.R.q(), qv),
    Equal.trans(U32, Lg.St.next(cl.ret_st2(st, tg)), Lg.St.next(cl.ret_st1(st)), Lg.St.next(st),
      Lg.next.set(cl.ret_st1(st), Mc.R.tag(), tg), Lg.next.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()))))

def cl.ret_st3_first(+st: Cr.Cir.State, +tg: U32, +qv: U32) ->
  {Lg.St.first(cl.ret_st3(st, tg, qv)) == Lg.St.first(st) : U32}:
  Equal.trans(U32, Lg.St.first(cl.ret_st3(st, tg, qv)), Lg.St.first(cl.ret_st2(st, tg)), Lg.St.first(st),
    cl.st_first_set(cl.ret_st2(st, tg), Mc.R.q(), qv),
    Equal.trans(U32, Lg.St.first(cl.ret_st2(st, tg)), Lg.St.first(cl.ret_st1(st)), Lg.St.first(st),
      cl.st_first_set(cl.ret_st1(st), Mc.R.tag(), tg), cl.st_first_set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()))))

def cl.ret_st3_stat(+st: Cr.Cir.State, +tg: U32, +qv: U32) ->
  {R.Stat(cl.ret_st3(st, tg, qv)) == R.Stat(st) : Nat}:
  Equal.trans(Nat, R.Stat(cl.ret_st3(st, tg, qv)), R.Stat(cl.ret_st2(st, tg)), R.Stat(st),
    cl.st_stat_set(cl.ret_st2(st, tg), Mc.R.q(), qv),
    Equal.trans(Nat, R.Stat(cl.ret_st2(st, tg)), R.Stat(cl.ret_st1(st)), R.Stat(st),
      cl.st_stat_set(cl.ret_st1(st), Mc.R.tag(), tg), cl.st_stat_set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()))))

def cl.ret_st3_is_cell(+st: Cr.Cir.State, +tg: U32, +qv: U32, +c: U32) ->
  {Lg.St.is_cell(cl.ret_st3(st, tg, qv), c) == Lg.St.is_cell(st, c) : Bool}:
  Equal.trans(Bool, Lg.St.is_cell(cl.ret_st3(st, tg, qv), c), Lg.St.is_cell(cl.ret_st2(st, tg), c), Lg.St.is_cell(st, c),
    cl.st_is_cell_set(cl.ret_st2(st, tg), Mc.R.q(), qv, c),
    Equal.trans(Bool, Lg.St.is_cell(cl.ret_st2(st, tg), c), Lg.St.is_cell(cl.ret_st1(st), c), Lg.St.is_cell(st, c),
      cl.st_is_cell_set(cl.ret_st1(st), Mc.R.tag(), tg, c), cl.st_is_cell_set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()), c)))

def cl.ret_st3_nregs(+st: Cr.Cir.State, +tg: U32, +qv: U32, +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {Lg.St.nregs(cl.ret_st3(st, tg, qv)) == Mc.Mach.regs() : Nat}:
  +hn1 = Equal.trans(Nat, Lg.St.nregs(cl.ret_st1(st)), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp())), hn)
  +hn2 = Equal.trans(Nat, Lg.St.nregs(cl.ret_st2(st, tg)), Lg.St.nregs(cl.ret_st1(st)), Mc.Mach.regs(), Lg.nregs.set(cl.ret_st1(st), Mc.R.tag(), tg), hn1)
  Equal.trans(Nat, Lg.St.nregs(cl.ret_st3(st, tg, qv)), Lg.St.nregs(cl.ret_st2(st, tg)), Mc.Mach.regs(), Lg.nregs.set(cl.ret_st2(st, tg), Mc.R.q(), qv), hn2)

def cl.ret_st3_reg_other(+st: Cr.Cir.State, +tg: U32, +qv: U32, +r: Nat,
  +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +nh: {Nat.is_eq(Mc.R.h(), r) == False{} : Bool},
  +nt: {Nat.is_eq(Mc.R.tag(), r) == False{} : Bool},
  +nq: {Nat.is_eq(Mc.R.q(), r) == False{} : Bool}) ->
  {Lg.Reg(cl.ret_st3(st, tg, qv), r) == Lg.Reg(st, r) : Maybe<&2, U32>}:
  +s1 = cl.ret_st1(st)
  +s2 = cl.ret_st2(st, tg)
  +hn1 = Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp())), hn)
  +hn2 = Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), Mc.Mach.regs(), Lg.nregs.set(s1, Mc.R.tag(), tg), hn1)
  +lt_h = {(%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), hn) : {Nat.is_lt(Mc.R.h(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.h(), Lg.St.nregs(st)) == True{} : Bool}}
  +lt_t = {(%Equal.sym(Nat, Lg.St.nregs(s1), Mc.Mach.regs(), hn1) : {Nat.is_lt(Mc.R.tag(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.tag(), Lg.St.nregs(s1)) == True{} : Bool}}
  +lt_q = {(%Equal.sym(Nat, Lg.St.nregs(s2), Mc.Mach.regs(), hn2) : {Nat.is_lt(Mc.R.q(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.q(), Lg.St.nregs(s2)) == True{} : Bool}}
  Equal.trans(Maybe<&2, U32>, Lg.Reg(cl.ret_st3(st, tg, qv), r), Lg.Reg(s2, r), Lg.Reg(st, r),
    cl.reg_set_ne(s2, Mc.R.q(), qv, r, lt_q, nq),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, r), Lg.Reg(s1, r), Lg.Reg(st, r),
      cl.reg_set_ne(s1, Mc.R.tag(), tg, r, lt_t, nt),
      cl.reg_set_ne(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()), r, lt_h, nh)))

def cl.ret_st3_regs(+st: Cr.Cir.State, +tg: U32, +qv: U32, +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}, -G: Type,
  fn: @+hrh: {Lg.Reg(cl.ret_st3(st, tg, qv), Mc.R.h()) == Some{Lg.St.reg(st, Mc.R.sp())} : Maybe<&2, U32>} ->
      @+hrt: {Lg.Reg(cl.ret_st3(st, tg, qv), Mc.R.tag()) == Some{tg} : Maybe<&2, U32>} ->
      @+hrq: {Lg.Reg(cl.ret_st3(st, tg, qv), Mc.R.q()) == Some{qv} : Maybe<&2, U32>} -> G) -> G:
  +s1 = cl.ret_st1(st)
  +s2 = cl.ret_st2(st, tg)
  +hn1 = Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp())), hn)
  +hn2 = Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), Mc.Mach.regs(), Lg.nregs.set(s1, Mc.R.tag(), tg), hn1)
  +lt_h = {(%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), hn) : {Nat.is_lt(Mc.R.h(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.h(), Lg.St.nregs(st)) == True{} : Bool}}
  +lt_t = {(%Equal.sym(Nat, Lg.St.nregs(s1), Mc.Mach.regs(), hn1) : {Nat.is_lt(Mc.R.tag(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.tag(), Lg.St.nregs(s1)) == True{} : Bool}}
  +lt_q = {(%Equal.sym(Nat, Lg.St.nregs(s2), Mc.Mach.regs(), hn2) : {Nat.is_lt(Mc.R.q(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.q(), Lg.St.nregs(s2)) == True{} : Bool}}
  +hrh = Equal.trans(Maybe<&2, U32>, Lg.Reg(cl.ret_st3(st, tg, qv), Mc.R.h()), Lg.Reg(s2, Mc.R.h()), Some{Lg.St.reg(st, Mc.R.sp())},
    cl.reg_set_ne(s2, Mc.R.q(), qv, Mc.R.h(), lt_q, {==}),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.h()), Lg.Reg(s1, Mc.R.h()), Some{Lg.St.reg(st, Mc.R.sp())},
      cl.reg_set_ne(s1, Mc.R.tag(), tg, Mc.R.h(), lt_t, {==}), cl.reg_set_eq(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()), lt_h)))
  +hrt = Equal.trans(Maybe<&2, U32>, Lg.Reg(cl.ret_st3(st, tg, qv), Mc.R.tag()), Lg.Reg(s2, Mc.R.tag()), Some{tg},
    cl.reg_set_ne(s2, Mc.R.q(), qv, Mc.R.tag(), lt_q, {==}), cl.reg_set_eq(s1, Mc.R.tag(), tg, lt_t))
  +hrq = cl.reg_set_eq(s2, Mc.R.q(), qv, lt_q)
  fn(hrh, hrt, hrq)

def cl.ret_st3_h(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tg: U32, +qv: U32, +hH: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, cl.ret_st3(st, tg, qv), L, rs, fs, chs) == True{} : Bool}:
  +h1 = Hp.h.set(x, st, L, rs, fs, chs, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()), hH, {==})
  +h2 = Hp.h.set(x, cl.ret_st1(st), L, rs, fs, chs, Mc.R.tag(), tg, h1, {==})
  Hp.h.set(x, cl.ret_st2(st, tg), L, rs, fs, chs, Mc.R.q(), qv, h2, {==})

def cl.top_frame_elim(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>,
  +hH: {Hp.H(x, st, L, rs, Con{A.AF{kind, q, k, a, b}, fs}, []) == True{} : Bool}, -G: Type,
  fn: @+hown: {Hp.V.own(x, st, Lg.St.reg(st, Mc.R.sp())) == True{} : Bool} ->
      @+hcell: {Lg.St.is_cell(st, Lg.St.reg(st, Mc.R.sp())) == True{} : Bool} ->
      @+etg: {Hp.Tg(Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())) == A.FK.tag(kind) : U32} ->
      @+eq: {Hp.Qn(Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())) == Mc.Img.quan(q) : U32} ->
      @+ekn: {Hp.Fl(Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp()), Mc.F.known()) == k : Bool} -> G) -> G:
  +sp = Lg.St.reg(st, Mc.R.sp())
  +m = Lg.St.cells(st)
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +hfrs = cl.h_frs(x, st, L, rs, Con{fr, fs}, [], hH)
  +hgo = K.bool.and_l(Hp.Frs.go(Con{fr, fs}, x, st, sp), Hp.V.nodup(Hp.Frs.nodes(Con{fr, fs}, m, sp)), hfrs)
  +h1 = K.bool.and_l(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp) && Hp.V.frame(x, st, sp, fr), Hp.Frs.go(fs, x, st, Hp.Fd(1n, m, sp)), hgo)
  +h1a = K.bool.and_l(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp), Hp.V.frame(x, st, sp, fr), h1)
  +hown = K.bool.and_l(Hp.V.own(x, st, sp), Lg.St.is_cell(st, sp), h1a)
  +hcell = K.bool.and_r(Hp.V.own(x, st, sp), Lg.St.is_cell(st, sp), h1a)
  +hfr = K.bool.and_r(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp), Hp.V.frame(x, st, sp, fr), h1)
  +p1 = Bool.not(Hp.Fl(m, sp, Mc.F.static()))
  +p2 = U32.is_eq(Hp.Tg(m, sp), A.FK.tag(kind))
  +p3 = U32.is_eq(Hp.Qn(m, sp), Mc.Img.quan(q))
  +p4 = Hp.V.beq(Hp.Fl(m, sp, Mc.F.known()), k)
  +p5 = Hp.V.held.at(x, st, Hp.Fd(2n, m, sp), Hp.V.FK.depth(kind), a)
  +p6 = Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, sp), b)
  +h14 = K.bool.and_l(p1 && p2 && p3 && p4, p5, K.bool.and_l(p1 && p2 && p3 && p4 && p5, p6, hfr))
  +h13 = K.bool.and_l(p1 && p2 && p3, p4, h14)
  +h4 = K.bool.and_r(p1 && p2 && p3, p4, h14)
  +h12 = K.bool.and_l(p1 && p2, p3, h13)
  +h3 = K.bool.and_r(p1 && p2, p3, h13)
  +h2 = K.bool.and_r(p1, p2, h12)
  fn(hown, hcell, cl.u32_eq_ok(Hp.Tg(m, sp), A.FK.tag(kind), h2), cl.u32_eq_ok(Hp.Qn(m, sp), Mc.Img.quan(q), h3),
    cl.beq_ok(Hp.Fl(m, sp, Mc.F.known()), k, h4))

def cl.ret_enter(+x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +bud: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  cont: Lg.Tot(cl.ret_dispatch(), cl.ret_st3(st, A.FK.tag(kind), Mc.Img.quan(q)), bud, Q, H)) ->
  Lg.Tot(Mc.M.ret(), st, bud, Q, H):
  +L = Hp.V.Live(st)
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), iv)
  +hfix = cl.h_fix(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], hh)
  +hn = cl.fix_nregs(x, st, hfix)
  +sp = Lg.St.reg(st, Mc.R.sp())
  cl.top_frame_elim(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], kind, q, k, a, b, fs, hh, Lg.Tot(Mc.M.ret(), st, bud, Q, H),
    +hown => +hcell => +etg => +eq => +_ =>
      +hsp_nz = cl.fix_own_nz(x, st, sp, hfix, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), sp), U32.is_lt(sp, Lg.St.next(st)), hown))
      +hsp_reg = Lg.reg.some(st, Mc.R.sp(), cl.reg_lt(x, st, Mc.R.sp(), hfix, {==}))
      +he_cond = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.sp()), Mc.M.c(0)), st),
        Some{Bool.to_u32(U32.is_zero(sp))}, Some{0},
        cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.sp()), Mc.M.c(0), st, sp, 0, hsp_reg, {==}),
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_zero(sp), False{}, hsp_nz))
      +s1 = cl.ret_st1(st)
      +s2 = cl.ret_st2(st, A.FK.tag(kind))
      +lt_h = cl.reg_lt(x, st, Mc.R.h(), hfix, {==})
      +hn1 = Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.h(), sp), hn)
      +lt_t = {(%Equal.sym(Nat, Lg.St.nregs(s1), Mc.Mach.regs(), hn1) : {Nat.is_lt(Mc.R.tag(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.tag(), Lg.St.nregs(s1)) == True{} : Bool}}
      +hn2 = Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), Mc.Mach.regs(), Lg.nregs.set(s1, Mc.R.tag(), A.FK.tag(kind)), hn1)
      +lt_q = {(%Equal.sym(Nat, Lg.St.nregs(s2), Mc.Mach.regs(), hn2) : {Nat.is_lt(Mc.R.q(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.q(), Lg.St.nregs(s2)) == True{} : Bool}}
      +hh1 = cl.reg_set_eq(st, Mc.R.h(), sp, lt_h)
      +hc1 = {(%Equal.sym(Bool, Lg.St.is_cell(s1, sp), Lg.St.is_cell(st, sp), cl.st_is_cell_set(st, Mc.R.h(), sp, sp)) : {_ == True{} : Bool}; hcell) : {Lg.St.is_cell(s1, sp) == True{} : Bool}}
      +he_tg = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.h())), s1), Some{Hp.Tg(Lg.St.cells(s1), sp)}, Some{A.FK.tag(kind)},
        cl.eval_tag(Mc.M.g(Mc.R.h()), s1, sp, hh1, hc1),
        Equal.trans(Maybe<&2, U32>, Some{Hp.Tg(Lg.St.cells(s1), sp)}, Some{Hp.Tg(Lg.St.cells(st), sp)}, Some{A.FK.tag(kind)},
          Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Tg(z, sp)}, Lg.St.cells(s1), Lg.St.cells(st), Lg.cells.set(st, Mc.R.h(), sp)),
          Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(st), sp), A.FK.tag(kind), etg)))
      +hh2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.h()), Lg.Reg(s1, Mc.R.h()), Some{sp},
        cl.reg_set_ne(s1, Mc.R.tag(), A.FK.tag(kind), Mc.R.h(), lt_t, {==}), hh1)
      +hc2 = {(%Equal.sym(Bool, Lg.St.is_cell(s2, sp), Lg.St.is_cell(s1, sp), cl.st_is_cell_set(s1, Mc.R.tag(), A.FK.tag(kind), sp)) : {_ == True{} : Bool}; hc1) : {Lg.St.is_cell(s2, sp) == True{} : Bool}}
      +ec2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(s1), Lg.St.cells(st), Lg.cells.set(s1, Mc.R.tag(), A.FK.tag(kind)), Lg.cells.set(st, Mc.R.h(), sp))
      +he_q = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.q(Mc.M.g(Mc.R.h())), s2), Some{Hp.Qn(Lg.St.cells(s2), sp)}, Some{Mc.Img.quan(q)},
        cl.eval_q(Mc.M.g(Mc.R.h()), s2, sp, hh2, hc2),
        Equal.trans(Maybe<&2, U32>, Some{Hp.Qn(Lg.St.cells(s2), sp)}, Some{Hp.Qn(Lg.St.cells(st), sp)}, Some{Mc.Img.quan(q)},
          Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Qn(z, sp)}, Lg.St.cells(s2), Lg.St.cells(st), ec2),
          Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Qn(Lg.St.cells(st), sp), Mc.Img.quan(q), eq)))
      cl.tot_if_f(Mc.M.eq(Mc.M.g(Mc.R.sp()), Mc.M.c(0)), Mc.M.out(),
        Mc.M.do([Mc.M.set(Mc.R.h(), Mc.M.g(Mc.R.sp())), Mc.M.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h()))),
          Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), cl.ret_dispatch()]),
        st, bud, Q, H, 0, he_cond, {==},
        cl.tot_seq_set(Mc.R.h(), Mc.M.g(Mc.R.sp()),
          Mc.M.do([Mc.M.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), cl.ret_dispatch()]),
          st, bud, Q, H, sp, hsp_reg, lt_h,
          cl.tot_seq_set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h())),
            Mc.M.do([Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), cl.ret_dispatch()]),
            s1, bud, Q, H, A.FK.tag(kind), he_tg, lt_t,
            cl.tot_seq_set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h())),
              Mc.M.do([cl.ret_dispatch()]),
              s2, bud, Q, H, Mc.Img.quan(q), he_q, lt_q,
              cl.tot_seq_nop(cl.ret_dispatch(), cl.ret_st3(st, A.FK.tag(kind), Mc.Img.quan(q)), bud, Q, H, cont))))))

def cl.kind_app_cond(kind: A.FK, +hk: {Mv.Kind.is_app(kind) == True{} : Bool}) ->
  {U32.is_zero(U32.or(Bool.to_u32(U32.is_eq(A.FK.tag(kind), Mc.K.app_arg())), Bool.to_u32(U32.is_eq(A.FK.tag(kind), Mc.K.app_val())))) == False{} : Bool}:
  match kind:
    case A.FK.arg{}:
      {==}
    case A.FK.val{}:
      {==}
    case A.FK.fun{}:
      K.bool.ff({U32.is_zero(U32.or(Bool.to_u32(U32.is_eq(A.FK.tag(A.FK.fun{}), Mc.K.app_arg())), Bool.to_u32(U32.is_eq(A.FK.tag(A.FK.fun{}), Mc.K.app_val())))) == False{} : Bool}, hk)
    case A.FK.let{}:
      K.bool.ff({U32.is_zero(U32.or(Bool.to_u32(U32.is_eq(A.FK.tag(A.FK.let{}), Mc.K.app_arg())), Bool.to_u32(U32.is_eq(A.FK.tag(A.FK.let{}), Mc.K.app_val())))) == False{} : Bool}, hk)
    case A.FK.tupb{}:
      K.bool.ff({U32.is_zero(U32.or(Bool.to_u32(U32.is_eq(A.FK.tag(A.FK.tupb{}), Mc.K.app_arg())), Bool.to_u32(U32.is_eq(A.FK.tag(A.FK.tupb{}), Mc.K.app_val())))) == False{} : Bool}, hk)
    case A.FK.tupa{}:
      K.bool.ff({U32.is_zero(U32.or(Bool.to_u32(U32.is_eq(A.FK.tag(A.FK.tupa{}), Mc.K.app_arg())), Bool.to_u32(U32.is_eq(A.FK.tag(A.FK.tupa{}), Mc.K.app_val())))) == False{} : Bool}, hk)
    case A.FK.rwt{}:
      K.bool.ff({U32.is_zero(U32.or(Bool.to_u32(U32.is_eq(A.FK.tag(A.FK.rwt{}), Mc.K.app_arg())), Bool.to_u32(U32.is_eq(A.FK.tag(A.FK.rwt{}), Mc.K.app_val())))) == False{} : Bool}, hk)
    case A.FK.minb{}:
      K.bool.ff({U32.is_zero(U32.or(Bool.to_u32(U32.is_eq(A.FK.tag(A.FK.minb{}), Mc.K.app_arg())), Bool.to_u32(U32.is_eq(A.FK.tag(A.FK.minb{}), Mc.K.app_val())))) == False{} : Bool}, hk)
    case A.FK.mina{}:
      K.bool.ff({U32.is_zero(U32.or(Bool.to_u32(U32.is_eq(A.FK.tag(A.FK.mina{}), Mc.K.app_arg())), Bool.to_u32(U32.is_eq(A.FK.tag(A.FK.mina{}), Mc.K.app_val())))) == False{} : Bool}, hk)

def cl.kind_app_depth(kind: A.FK, +hk: {Mv.Kind.is_app(kind) == True{} : Bool}) ->
  {Hp.V.FK.depth(kind) == 0n : Nat}:
  match kind:
    case A.FK.arg{}:
      {==}
    case A.FK.val{}:
      {==}
    case A.FK.fun{}:
      K.bool.ff({Hp.V.FK.depth(A.FK.fun{}) == 0n : Nat}, hk)
    case A.FK.let{}:
      K.bool.ff({Hp.V.FK.depth(A.FK.let{}) == 0n : Nat}, hk)
    case A.FK.tupb{}:
      K.bool.ff({Hp.V.FK.depth(A.FK.tupb{}) == 0n : Nat}, hk)
    case A.FK.tupa{}:
      K.bool.ff({Hp.V.FK.depth(A.FK.tupa{}) == 0n : Nat}, hk)
    case A.FK.rwt{}:
      K.bool.ff({Hp.V.FK.depth(A.FK.rwt{}) == 0n : Nat}, hk)
    case A.FK.minb{}:
      K.bool.ff({Hp.V.FK.depth(A.FK.minb{}) == 0n : Nat}, hk)
    case A.FK.mina{}:
      K.bool.ff({Hp.V.FK.depth(A.FK.mina{}) == 0n : Nat}, hk)

def cl.kind_app_push_rts(kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term, +ca: U32, +cb: U32, +rs: List<&2, Hp.Rt>,
  +hk: {Mv.Kind.is_app(kind) == True{} : Bool}) ->
  {R.Push.rts(A.AF{kind, q, k, a, b}, ca, cb, rs) == Con{Hp.Rt{ca, 0n, a}, rs} : List<&2, Hp.Rt>}:
  match kind:
    case A.FK.arg{}:
      {==}
    case A.FK.val{}:
      {==}
    case A.FK.fun{}:
      K.bool.ff({R.Push.rts(A.AF{A.FK.fun{}, q, k, a, b}, ca, cb, rs) == Con{Hp.Rt{ca, 0n, a}, rs} : List<&2, Hp.Rt>}, hk)
    case A.FK.let{}:
      K.bool.ff({R.Push.rts(A.AF{A.FK.let{}, q, k, a, b}, ca, cb, rs) == Con{Hp.Rt{ca, 0n, a}, rs} : List<&2, Hp.Rt>}, hk)
    case A.FK.tupb{}:
      K.bool.ff({R.Push.rts(A.AF{A.FK.tupb{}, q, k, a, b}, ca, cb, rs) == Con{Hp.Rt{ca, 0n, a}, rs} : List<&2, Hp.Rt>}, hk)
    case A.FK.tupa{}:
      K.bool.ff({R.Push.rts(A.AF{A.FK.tupa{}, q, k, a, b}, ca, cb, rs) == Con{Hp.Rt{ca, 0n, a}, rs} : List<&2, Hp.Rt>}, hk)
    case A.FK.rwt{}:
      K.bool.ff({R.Push.rts(A.AF{A.FK.rwt{}, q, k, a, b}, ca, cb, rs) == Con{Hp.Rt{ca, 0n, a}, rs} : List<&2, Hp.Rt>}, hk)
    case A.FK.minb{}:
      K.bool.ff({R.Push.rts(A.AF{A.FK.minb{}, q, k, a, b}, ca, cb, rs) == Con{Hp.Rt{ca, 0n, a}, rs} : List<&2, Hp.Rt>}, hk)
    case A.FK.mina{}:
      K.bool.ff({R.Push.rts(A.AF{A.FK.mina{}, q, k, a, b}, ca, cb, rs) == Con{Hp.Rt{ca, 0n, a}, rs} : List<&2, Hp.Rt>}, hk)

def cl.kind_app_plug(kind: A.FK, +q: Bk.Quan, +k: Bool, +f: Bk.Term, +a: Bk.Term, +b: Bk.Term,
  +hk: {Mv.Kind.is_app(kind) == True{} : Bool}) ->
  {A.AF.plug(A.AF{kind, q, k, a, b}, f) == Bk.Term.App{q, f, a} : Bk.Term}:
  match kind:
    case A.FK.arg{}:
      {==}
    case A.FK.val{}:
      {==}
    case A.FK.fun{}:
      K.bool.ff({A.AF.plug(A.AF{A.FK.fun{}, q, k, a, b}, f) == Bk.Term.App{q, f, a} : Bk.Term}, hk)
    case A.FK.let{}:
      K.bool.ff({A.AF.plug(A.AF{A.FK.let{}, q, k, a, b}, f) == Bk.Term.App{q, f, a} : Bk.Term}, hk)
    case A.FK.tupb{}:
      K.bool.ff({A.AF.plug(A.AF{A.FK.tupb{}, q, k, a, b}, f) == Bk.Term.App{q, f, a} : Bk.Term}, hk)
    case A.FK.tupa{}:
      K.bool.ff({A.AF.plug(A.AF{A.FK.tupa{}, q, k, a, b}, f) == Bk.Term.App{q, f, a} : Bk.Term}, hk)
    case A.FK.rwt{}:
      K.bool.ff({A.AF.plug(A.AF{A.FK.rwt{}, q, k, a, b}, f) == Bk.Term.App{q, f, a} : Bk.Term}, hk)
    case A.FK.minb{}:
      K.bool.ff({A.AF.plug(A.AF{A.FK.minb{}, q, k, a, b}, f) == Bk.Term.App{q, f, a} : Bk.Term}, hk)
    case A.FK.mina{}:
      K.bool.ff({A.AF.plug(A.AF{A.FK.mina{}, q, k, a, b}, f) == Bk.Term.App{q, f, a} : Bk.Term}, hk)

def cl.swap_cond_zero(q: Bk.Quan, k: Bool, +hs: {El.Quan.live(q) && Bool.not(k) == False{} : Bool}) ->
  {U32.is_zero(U32.and(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), Bool.to_u32(U32.is_zero(Bool.to_u32(k))))) == True{} : Bool}:
  match q k:
    case Bk.Quan.Q0{} False{}:
      {==}
    case Bk.Quan.Q0{} True{}:
      {==}
    case Bk.Quan.Q1{} True{}:
      {==}
    case Bk.Quan.Q2{} True{}:
      {==}
    case Bk.Quan.Q1{} False{}:
      K.bool.tf({U32.is_zero(U32.and(Bool.to_u32(U32.is_ne(Mc.Img.quan(Bk.Quan.Q1{}), 0)), Bool.to_u32(U32.is_zero(Bool.to_u32(False{}))))) == True{} : Bool}, hs)
    case Bk.Quan.Q2{} False{}:
      K.bool.tf({U32.is_zero(U32.and(Bool.to_u32(U32.is_ne(Mc.Img.quan(Bk.Quan.Q2{}), 0)), Bool.to_u32(U32.is_zero(Bool.to_u32(False{}))))) == True{} : Bool}, hs)

# Shared redex entry invariant: after pop, roots are [Rt{cx, 0n, f}, Rt{cy, 0n, a}], x=cx, y=cy, q=Img.quan(q), mode=1
def cl.ret_app_to_redex(+x: Hp.Cx, +st: Cr.Cir.State, +f: Bk.Term, +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +o: A.AO,
  +iv: {R.MInv(x, st, A.AS{True{}, f, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  +hk: {Mv.Kind.is_app(kind) == True{} : Bool},
  +hs: {El.Quan.live(q) && Bool.not(k) == False{} : Bool},
  cont: @+sr: Cr.Cir.State -> @+Lr: List<&2, U32> -> @+cx: U32 -> @+cy: U32 ->
    @+hH: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} ->
    @+hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>} ->
    @+hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>} ->
    @+hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>} ->
    @+hrm: {Lg.Reg(sr, Mc.R.mode()) == Some{1} : Maybe<&2, U32>} ->
    @+hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool} ->
    @+enx: {Lg.St.next(sr) == Lg.St.next(st) : U32} ->
    @+efi: {Lg.St.first(sr) == Lg.St.first(st) : U32} ->
    @+hstat: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool} ->
    Lg.Tot(Mc.M.redex(), sr, Me.Budget(x, st, A.AS{True{}, f, Con{A.AF{kind, q, k, a, b}, fs}}),
      Mv.Next(x, st, A.AS{True{}, f, Con{A.AF{kind, q, k, a, b}, fs}}, o), Mv.Halt(o))) ->
  Lg.Tot(Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, f, Con{A.AF{kind, q, k, a, b}, fs}}),
    Mv.Next(x, st, A.AS{True{}, f, Con{A.AF{kind, q, k, a, b}, fs}}, o), Mv.Halt(o)):
  +L = Hp.V.Live(st)
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +s0 = {A.AS{True{}, f, Con{fr, fs}} : A.AS}
  +bud = Me.Budget(x, st, s0)
  -Q = Mv.Next(x, st, s0, o)
  -H = Mv.Halt(o)
  +tg = A.FK.tag(kind)
  +qv = Mc.Img.quan(q)
  +cx = Lg.St.reg(st, Mc.R.focus())
  +sp = Lg.St.reg(st, Mc.R.sp())
  +m = Lg.St.cells(st)
  +cy = Hp.Fd(2n, m, sp)
  +hmod0 = cl.reg_of_mb(st, Mc.R.mode(), 1, K.bool.and_l(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{cx, 0n, f}], Con{fr, fs}, []), iv))
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{cx, 0n, f}], Con{fr, fs}, []), iv)
  +hfix = cl.h_fix(x, st, L, [Hp.Rt{cx, 0n, f}], Con{fr, fs}, [], hh)
  +hn = cl.fix_nregs(x, st, hfix)
  +s3 = cl.ret_st3(st, tg, qv)
  +hH3 = cl.ret_st3_h(x, st, L, [Hp.Rt{cx, 0n, f}], Con{fr, fs}, [], tg, qv, hh)
  +hn3 = cl.ret_st3_nregs(st, tg, qv, hn)
  +em3 = cl.ret_st3_cells(st, tg, qv)
  cl.top_frame_elim(x, st, L, [Hp.Rt{cx, 0n, f}], kind, q, k, a, b, fs, hh, Lg.Tot(Mc.M.ret(), st, bud, Q, H),
    +_ => +hcell => +_ => +_ => +ekn =>
      cl.ret_st3_regs(st, tg, qv, hn, Lg.Tot(Mc.M.ret(), st, bud, Q, H), +hrh3 => +hrt3 => +hrq3 =>
        +hcell3 = {(%Equal.sym(Bool, Lg.St.is_cell(s3, sp), Lg.St.is_cell(st, sp), cl.ret_st3_is_cell(st, tg, qv, sp)) : {_ == True{} : Bool}; hcell) : {Lg.St.is_cell(s3, sp) == True{} : Bool}}
        +he_tg = cl.eval_op(Wa.Wasm.Op.or{}, Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_arg())),
          Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_val())), s3,
          Bool.to_u32(U32.is_eq(tg, Mc.K.app_arg())), Bool.to_u32(U32.is_eq(tg, Mc.K.app_val())),
          cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_arg()), s3, tg, Mc.K.app_arg(), hrt3, {==}),
          cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_val()), s3, tg, Mc.K.app_val(), hrt3, {==}))
        +he_fl = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()), s3),
          Some{Bool.to_u32(Hp.Fl(Lg.St.cells(s3), sp, Mc.F.known()))}, Some{Bool.to_u32(k)},
          cl.eval_flag(Mc.M.g(Mc.R.h()), Mc.F.known(), s3, sp, hrh3, hcell3),
          Equal.trans(Maybe<&2, U32>, Some{Bool.to_u32(Hp.Fl(Lg.St.cells(s3), sp, Mc.F.known()))},
            Some{Bool.to_u32(Hp.Fl(m, sp, Mc.F.known()))}, Some{Bool.to_u32(k)},
            Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Bool.to_u32(Hp.Fl(z, sp, Mc.F.known()))}, Lg.St.cells(s3), m, em3),
            Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, Hp.Fl(m, sp, Mc.F.known()), k, ekn)))
        +he_sw = cl.eval_op(Wa.Wasm.Op.and{}, Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known())), s3,
          Bool.to_u32(U32.is_ne(qv, 0)), Bool.to_u32(U32.is_zero(Bool.to_u32(k))),
          cl.eval_op(Wa.Wasm.Op.ne{}, Mc.M.g(Mc.R.q()), Mc.M.c(0), s3, qv, 0, hrq3, {==}),
          cl.eval_eqz(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()), s3, Bool.to_u32(k), he_fl))
        +hrfoc3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()), Some{cx},
          cl.ret_st3_reg_other(st, tg, qv, Mc.R.focus(), hn, {==}, {==}, {==}), Lg.reg.some(st, Mc.R.focus(), cl.reg_lt(x, st, Mc.R.focus(), hfix, {==})))
        +lt_x3 = {(%Equal.sym(Nat, Lg.St.nregs(s3), Mc.Mach.regs(), hn3) : {Nat.is_lt(Mc.R.x(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.x(), Lg.St.nregs(s3)) == True{} : Bool}}
        +s4 = Lg.St.set(s3, Mc.R.x(), cx)
        +hn4 = Equal.trans(Nat, Lg.St.nregs(s4), Lg.St.nregs(s3), Mc.Mach.regs(), Lg.nregs.set(s3, Mc.R.x(), cx), hn3)
        +lt_y4 = {(%Equal.sym(Nat, Lg.St.nregs(s4), Mc.Mach.regs(), hn4) : {Nat.is_lt(Mc.R.y(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.y(), Lg.St.nregs(s4)) == True{} : Bool}}
        +hrh4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.h()), Lg.Reg(s3, Mc.R.h()), Some{sp}, cl.reg_set_ne(s3, Mc.R.x(), cx, Mc.R.h(), lt_x3, {==}), hrh3)
        +hcell4 = {(%Equal.sym(Bool, Lg.St.is_cell(s4, sp), Lg.St.is_cell(s3, sp), cl.st_is_cell_set(s3, Mc.R.x(), cx, sp)) : {_ == True{} : Bool}; hcell3) : {Lg.St.is_cell(s4, sp) == True{} : Bool}}
        +em4 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s4), Lg.St.cells(s3), m, Lg.cells.set(s3, Mc.R.x(), cx), em3)
        +he_y4 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.h())), s4), Some{Hp.Fd(2n, Lg.St.cells(s4), sp)}, Some{cy},
          cl.eval_field(2n, Mc.M.g(Mc.R.h()), s4, sp, hrh4, hcell4),
          Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(2n, z, sp)}, Lg.St.cells(s4), m, em4))
        +s5 = Lg.St.set(s4, Mc.R.y(), cy)
        +hH5 = Hp.h.set(x, s4, L, [Hp.Rt{cx, 0n, f}], Con{fr, fs}, [], Mc.R.y(), cy,
          Hp.h.set(x, s3, L, [Hp.Rt{cx, 0n, f}], Con{fr, fs}, [], Mc.R.x(), cx, hH3, {==}), {==})
        +em5 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s5), Lg.St.cells(s4), m, Lg.cells.set(s4, Mc.R.y(), cy), em4)
        +esp5 = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s5, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.sp()), Lg.Reg(s4, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
            cl.reg_set_ne(s4, Mc.R.y(), cy, Mc.R.sp(), lt_y4, {==}),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.sp()), Lg.Reg(s3, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
              cl.reg_set_ne(s3, Mc.R.x(), cx, Mc.R.sp(), lt_x3, {==}), cl.ret_st3_reg_other(st, tg, qv, Mc.R.sp(), hn, {==}, {==}, {==}))))
        +ecy5 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), Hp.Fd(2n, m, Lg.St.reg(s5, Mc.R.sp())), cy,
          Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, Lg.St.reg(s5, Mc.R.sp())), Lg.St.cells(s5), m, em5),
          Equal.cong(U32, U32, z => Hp.Fd(2n, m, z), Lg.St.reg(s5, Mc.R.sp()), sp, esp5))
        +hrx5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.x()), Lg.Reg(s4, Mc.R.x()), Some{cx}, cl.reg_set_ne(s4, Mc.R.y(), cy, Mc.R.x(), lt_y4, {==}), cl.reg_set_eq(s3, Mc.R.x(), cx, lt_x3))
        +hry5 = cl.reg_set_eq(s4, Mc.R.y(), cy, lt_y4)
        +hrq5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.q()), Lg.Reg(s4, Mc.R.q()), Some{qv}, cl.reg_set_ne(s4, Mc.R.y(), cy, Mc.R.q(), lt_y4, {==}),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.q()), Lg.Reg(s3, Mc.R.q()), Some{qv}, cl.reg_set_ne(s3, Mc.R.x(), cx, Mc.R.q(), lt_x3, {==}), hrq3))
        +hrm5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.mode()), Lg.Reg(s4, Mc.R.mode()), Some{1}, cl.reg_set_ne(s4, Mc.R.y(), cy, Mc.R.mode(), lt_y4, {==}),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.mode()), Lg.Reg(s3, Mc.R.mode()), Some{1}, cl.reg_set_ne(s3, Mc.R.x(), cx, Mc.R.mode(), lt_x3, {==}),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.mode()), Lg.Reg(st, Mc.R.mode()), Some{1}, cl.ret_st3_reg_other(st, tg, qv, Mc.R.mode(), hn, {==}, {==}, {==}), hmod0)))
        +enx5 = Equal.trans(U32, Lg.St.next(s5), Lg.St.next(s4), Lg.St.next(st), Lg.next.set(s4, Mc.R.y(), cy),
          Equal.trans(U32, Lg.St.next(s4), Lg.St.next(s3), Lg.St.next(st), Lg.next.set(s3, Mc.R.x(), cx), cl.ret_st3_next(st, tg, qv)))
        +efi5 = Equal.trans(U32, Lg.St.first(s5), Lg.St.first(s4), Lg.St.first(st), cl.st_first_set(s4, Mc.R.y(), cy),
          Equal.trans(U32, Lg.St.first(s4), Lg.St.first(s3), Lg.St.first(st), cl.st_first_set(s3, Mc.R.x(), cx), cl.ret_st3_first(st, tg, qv)))
        +estat5 = Equal.trans(Nat, Me.Stat(s5), Me.Stat(s4), Me.Stat(st), cl.st_stat_set(s4, Mc.R.y(), cy),
          Equal.trans(Nat, Me.Stat(s4), Me.Stat(s3), Me.Stat(st), cl.st_stat_set(s3, Mc.R.x(), cx), cl.ret_st3_stat(st, tg, qv)))
        tpop = cl.tot_bind_dup(Mc.M.pop(), Mc.M.do([Mc.M.redex()]), s5, 0n, bud,
          s6 => &L6:List<&2, U32> -> {Hp.H(x, s6, L6, R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), [Hp.Rt{cx, 0n, f}]), fs, []) &&
            R.Kept(s5, s6, L6, Mc.M.pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(s5)) && Nat.is_le(R.Stat(s6), R.Stat(s5)) == True{} : Bool},
          Q, H, cl.le_zero(bud), R.pop.spec(x, s5, L, [Hp.Rt{cx, 0n, f}], fr, fs, [], hH5),
          +s6 => hp => cl.ex_elim(List<&2, U32>,
            L6 => {Hp.H(x, s6, L6, R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), [Hp.Rt{cx, 0n, f}]), fs, []) &&
              R.Kept(s5, s6, L6, Mc.M.pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(s5)) && Nat.is_le(R.Stat(s6), R.Stat(s5)) == True{} : Bool},
            Lg.Tot(Mc.M.do([Mc.M.redex()]), s6, bud, Q, H), hp,
            +L6 => p =>
              +r_raw = R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), [Hp.Rt{cx, 0n, f}])
              +p1 = Hp.H(x, s6, L6, r_raw, fs, [])
              +p2 = R.Kept(s5, s6, L6, Mc.M.pop.scr())
              +p3 = R.Shrunk(L6, L)
              +p4 = U32.is_eq(Lg.St.next(s6), Lg.St.next(s5))
              +p5 = Nat.is_le(R.Stat(s6), R.Stat(s5))
              +pp = {p : {p1 && p2 && p3 && p4 && p5 == True{} : Bool}}
              +h14 = K.bool.and_l(p1 && p2 && p3 && p4, p5, pp)
              +h5 = K.bool.and_r(p1 && p2 && p3 && p4, p5, pp)
              +h13 = K.bool.and_l(p1 && p2 && p3, p4, h14)
              +h4 = K.bool.and_r(p1 && p2 && p3, p4, h14)
              +h12 = K.bool.and_l(p1 && p2, p3, h13)
              +h3 = K.bool.and_r(p1 && p2, p3, h13)
              +h1 = K.bool.and_l(p1, p2, h12)
              +h2 = K.bool.and_r(p1, p2, h12)
              +er_raw = Equal.trans(List<&2, Hp.Rt>, r_raw,
                [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 0n, a}, Hp.Rt{cx, 0n, f}],
                [Hp.Rt{cy, 0n, a}, Hp.Rt{cx, 0n, f}],
                cl.kind_app_push_rts(kind, q, k, a, b, Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), [Hp.Rt{cx, 0n, f}], hk),
                Equal.cong(U32, List<&2, Hp.Rt>, z => [Hp.Rt{z, 0n, a}, Hp.Rt{cx, 0n, f}], Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), cy, ecy5))
              +hH6a = {(%er_raw : {Hp.H(x, s6, L6, _, fs, []) == True{} : Bool}; h1) : {Hp.H(x, s6, L6, [Hp.Rt{cy, 0n, a}, Hp.Rt{cx, 0n, f}], fs, []) == True{} : Bool}}
              +hH6 = Hp.h.rts_swap(x, s6, L6, [], Hp.Rt{cy, 0n, a}, Hp.Rt{cx, 0n, f}, [], fs, [], hH6a)
              +hsame = K.bool.and_r(Hp.Agree(L6, Lg.St.cells(s5), Lg.St.cells(s6)), R.Same(s5, s6, Mc.M.pop.scr()), h2)
              +hrx6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.x()), Lg.Reg(s5, Mc.R.x()), Some{cx}, cl.same_reg(s5, s6, Mc.M.pop.scr(), Mc.R.x(), hsame, {==}), hrx5)
              +hry6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.y()), Lg.Reg(s5, Mc.R.y()), Some{cy}, cl.same_reg(s5, s6, Mc.M.pop.scr(), Mc.R.y(), hsame, {==}), hry5)
              +hrq6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.q()), Lg.Reg(s5, Mc.R.q()), Some{qv}, cl.same_reg(s5, s6, Mc.M.pop.scr(), Mc.R.q(), hsame, {==}), hrq5)
              +hrm6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.mode()), Lg.Reg(s5, Mc.R.mode()), Some{1}, cl.same_reg(s5, s6, Mc.M.pop.scr(), Mc.R.mode(), hsame, {==}), hrm5)
              +hl6 = K.bool.and_r(R.Live.sub(L6, L), Nat.is_le(List.length(&2, U32, L6), List.length(&2, U32, L)), h3)
              +enx6 = Equal.trans(U32, Lg.St.next(s6), Lg.St.next(s5), Lg.St.next(st), cl.u32_eq_ok(Lg.St.next(s6), Lg.St.next(s5), h4), enx5)
              +efi6 = Equal.trans(U32, Lg.St.first(s6), Lg.St.first(s5), Lg.St.first(st), cl.same_first(s5, s6, Mc.M.pop.scr(), hsame), efi5)
              +hstat6 = {(%estat5 : {Nat.is_le(Me.Stat(s6), _) == True{} : Bool}; h5) : {Nat.is_le(Me.Stat(s6), Me.Stat(st)) == True{} : Bool}}
              cl.tot_seq_nop(Mc.M.redex(), s6, bud, Q, H, cont(s6, L6, cx, cy, hH6, hrx6, hry6, hrq6, hrm6, hl6, enx6, efi6, hstat6))))
        cl.ret_enter(x, st, f, kind, q, k, a, b, fs, bud, Q, H, iv,
          cl.tot_if_t(Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_arg())), Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_val()))),
            Mc.M.if(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()))),
              Mc.M.swap(Mc.M.header(Mc.K.app_fun(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
              Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.g(Mc.R.focus())), Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.redex()])),
            Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_fun())),
              Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.redex()]),
              Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.let_in())), Mc.M.ret.let(),
              Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.tup_b())), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
              Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.tup_a())), Mc.M.ret.tup(),
              Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.rwt())), Mc.M.ret.rwt(),
              Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.min_b())), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min())))))),
            s3, bud, Q, H, U32.or(Bool.to_u32(U32.is_eq(tg, Mc.K.app_arg())), Bool.to_u32(U32.is_eq(tg, Mc.K.app_val()))),
            he_tg, cl.kind_app_cond(kind, hk),
            cl.tot_if_f(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()))),
              Mc.M.swap(Mc.M.header(Mc.K.app_fun(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
              Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.g(Mc.R.focus())), Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.redex()]),
              s3, bud, Q, H, U32.and(Bool.to_u32(U32.is_ne(qv, 0)), Bool.to_u32(U32.is_zero(Bool.to_u32(k)))),
              he_sw, cl.swap_cond_zero(q, k, hs),
              cl.tot_seq_set(Mc.R.x(), Mc.M.g(Mc.R.focus()),
                Mc.M.do([Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.redex()]),
                s3, bud, Q, H, cx, hrfoc3, lt_x3,
                cl.tot_seq_set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h())),
                  Mc.M.do([Mc.M.pop(), Mc.M.redex()]), s4, bud, Q, H, cy, he_y4, lt_y4, tpop)))))))

def cl.ret_fun_to_redex(+x: Hp.Cx, +st: Cr.Cir.State, +a: Bk.Term, +q: Bk.Quan, +k: Bool, +f: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +o: A.AO,
  +iv: {R.MInv(x, st, A.AS{True{}, a, Con{A.AF{A.FK.fun{}, q, k, f, b}, fs}}) == True{} : Bool},
  cont: @+sr: Cr.Cir.State -> @+Lr: List<&2, U32> -> @+cx: U32 -> @+cy: U32 ->
    @+hH: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool} ->
    @+hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>} ->
    @+hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>} ->
    @+hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>} ->
    @+hrm: {Lg.Reg(sr, Mc.R.mode()) == Some{1} : Maybe<&2, U32>} ->
    @+hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool} ->
    @+enx: {Lg.St.next(sr) == Lg.St.next(st) : U32} ->
    @+efi: {Lg.St.first(sr) == Lg.St.first(st) : U32} ->
    @+hstat: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool} ->
    Lg.Tot(Mc.M.redex(), sr, Me.Budget(x, st, A.AS{True{}, a, Con{A.AF{A.FK.fun{}, q, k, f, b}, fs}}),
      Mv.Next(x, st, A.AS{True{}, a, Con{A.AF{A.FK.fun{}, q, k, f, b}, fs}}, o), Mv.Halt(o))) ->
  Lg.Tot(Mc.M.ret(), st, Me.Budget(x, st, A.AS{True{}, a, Con{A.AF{A.FK.fun{}, q, k, f, b}, fs}}),
    Mv.Next(x, st, A.AS{True{}, a, Con{A.AF{A.FK.fun{}, q, k, f, b}, fs}}, o), Mv.Halt(o)):
  +L = Hp.V.Live(st)
  +fr = {A.AF{A.FK.fun{}, q, k, f, b} : A.AF}
  +s0 = {A.AS{True{}, a, Con{fr, fs}} : A.AS}
  +bud = Me.Budget(x, st, s0)
  -Q = Mv.Next(x, st, s0, o)
  -H = Mv.Halt(o)
  +qv = Mc.Img.quan(q)
  +cy = Lg.St.reg(st, Mc.R.focus())
  +sp = Lg.St.reg(st, Mc.R.sp())
  +m = Lg.St.cells(st)
  +cx = Hp.Fd(2n, m, sp)
  +hmod0 = cl.reg_of_mb(st, Mc.R.mode(), 1, K.bool.and_l(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{cy, 0n, a}], Con{fr, fs}, []), iv))
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{cy, 0n, a}], Con{fr, fs}, []), iv)
  +hfix = cl.h_fix(x, st, L, [Hp.Rt{cy, 0n, a}], Con{fr, fs}, [], hh)
  +hn = cl.fix_nregs(x, st, hfix)
  +s3 = cl.ret_st3(st, 34, qv)
  +hH3 = cl.ret_st3_h(x, st, L, [Hp.Rt{cy, 0n, a}], Con{fr, fs}, [], 34, qv, hh)
  +hn3 = cl.ret_st3_nregs(st, 34, qv, hn)
  +em3 = cl.ret_st3_cells(st, 34, qv)
  cl.top_frame_elim(x, st, L, [Hp.Rt{cy, 0n, a}], A.FK.fun{}, q, k, f, b, fs, hh, Lg.Tot(Mc.M.ret(), st, bud, Q, H),
    +_ => +hcell => +_ => +_ => +_ =>
      cl.ret_st3_regs(st, 34, qv, hn, Lg.Tot(Mc.M.ret(), st, bud, Q, H), +hrh3 => +hrt3 => +hrq3 =>
        +hcell3 = {(%Equal.sym(Bool, Lg.St.is_cell(s3, sp), Lg.St.is_cell(st, sp), cl.ret_st3_is_cell(st, 34, qv, sp)) : {_ == True{} : Bool}; hcell) : {Lg.St.is_cell(s3, sp) == True{} : Bool}}
        +he_app = cl.eval_op(Wa.Wasm.Op.or{}, Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_arg())),
          Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_val())), s3, 0, 0,
          cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_arg()), s3, 34, Mc.K.app_arg(), hrt3, {==}),
          cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_val()), s3, 34, Mc.K.app_val(), hrt3, {==}))
        +he_fun = cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_fun()), s3, 34, Mc.K.app_fun(), hrt3, {==})
        +he_x3 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.h())), s3), Some{Hp.Fd(2n, Lg.St.cells(s3), sp)}, Some{cx},
          cl.eval_field(2n, Mc.M.g(Mc.R.h()), s3, sp, hrh3, hcell3),
          Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(2n, z, sp)}, Lg.St.cells(s3), m, em3))
        +lt_x3 = {(%Equal.sym(Nat, Lg.St.nregs(s3), Mc.Mach.regs(), hn3) : {Nat.is_lt(Mc.R.x(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.x(), Lg.St.nregs(s3)) == True{} : Bool}}
        +s4 = Lg.St.set(s3, Mc.R.x(), cx)
        +hn4 = Equal.trans(Nat, Lg.St.nregs(s4), Lg.St.nregs(s3), Mc.Mach.regs(), Lg.nregs.set(s3, Mc.R.x(), cx), hn3)
        +lt_y4 = {(%Equal.sym(Nat, Lg.St.nregs(s4), Mc.Mach.regs(), hn4) : {Nat.is_lt(Mc.R.y(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.y(), Lg.St.nregs(s4)) == True{} : Bool}}
        +hrfoc4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.focus()), Lg.Reg(s3, Mc.R.focus()), Some{cy},
          cl.reg_set_ne(s3, Mc.R.x(), cx, Mc.R.focus(), lt_x3, {==}),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()), Some{cy},
            cl.ret_st3_reg_other(st, 34, qv, Mc.R.focus(), hn, {==}, {==}, {==}), Lg.reg.some(st, Mc.R.focus(), cl.reg_lt(x, st, Mc.R.focus(), hfix, {==}))))
        +s5 = Lg.St.set(s4, Mc.R.y(), cy)
        +hH5 = Hp.h.set(x, s4, L, [Hp.Rt{cy, 0n, a}], Con{fr, fs}, [], Mc.R.y(), cy,
          Hp.h.set(x, s3, L, [Hp.Rt{cy, 0n, a}], Con{fr, fs}, [], Mc.R.x(), cx, hH3, {==}), {==})
        +em5 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s5), Lg.St.cells(s4), m, Lg.cells.set(s4, Mc.R.y(), cy),
          Equal.trans(Cr.Cir.Cells, Lg.St.cells(s4), Lg.St.cells(s3), m, Lg.cells.set(s3, Mc.R.x(), cx), em3))
        +esp5 = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s5, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.sp()), Lg.Reg(s4, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
            cl.reg_set_ne(s4, Mc.R.y(), cy, Mc.R.sp(), lt_y4, {==}),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.sp()), Lg.Reg(s3, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
              cl.reg_set_ne(s3, Mc.R.x(), cx, Mc.R.sp(), lt_x3, {==}), cl.ret_st3_reg_other(st, 34, qv, Mc.R.sp(), hn, {==}, {==}, {==}))))
        +ecx5 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), Hp.Fd(2n, m, Lg.St.reg(s5, Mc.R.sp())), cx,
          Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, Lg.St.reg(s5, Mc.R.sp())), Lg.St.cells(s5), m, em5),
          Equal.cong(U32, U32, z => Hp.Fd(2n, m, z), Lg.St.reg(s5, Mc.R.sp()), sp, esp5))
        +hrx5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.x()), Lg.Reg(s4, Mc.R.x()), Some{cx}, cl.reg_set_ne(s4, Mc.R.y(), cy, Mc.R.x(), lt_y4, {==}), cl.reg_set_eq(s3, Mc.R.x(), cx, lt_x3))
        +hry5 = cl.reg_set_eq(s4, Mc.R.y(), cy, lt_y4)
        +hrq5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.q()), Lg.Reg(s4, Mc.R.q()), Some{qv}, cl.reg_set_ne(s4, Mc.R.y(), cy, Mc.R.q(), lt_y4, {==}),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.q()), Lg.Reg(s3, Mc.R.q()), Some{qv}, cl.reg_set_ne(s3, Mc.R.x(), cx, Mc.R.q(), lt_x3, {==}), hrq3))
        +hrm5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.mode()), Lg.Reg(s4, Mc.R.mode()), Some{1}, cl.reg_set_ne(s4, Mc.R.y(), cy, Mc.R.mode(), lt_y4, {==}),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.mode()), Lg.Reg(s3, Mc.R.mode()), Some{1}, cl.reg_set_ne(s3, Mc.R.x(), cx, Mc.R.mode(), lt_x3, {==}),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.mode()), Lg.Reg(st, Mc.R.mode()), Some{1}, cl.ret_st3_reg_other(st, 34, qv, Mc.R.mode(), hn, {==}, {==}, {==}), hmod0)))
        +enx5 = Equal.trans(U32, Lg.St.next(s5), Lg.St.next(s4), Lg.St.next(st), Lg.next.set(s4, Mc.R.y(), cy),
          Equal.trans(U32, Lg.St.next(s4), Lg.St.next(s3), Lg.St.next(st), Lg.next.set(s3, Mc.R.x(), cx), cl.ret_st3_next(st, 34, qv)))
        +efi5 = Equal.trans(U32, Lg.St.first(s5), Lg.St.first(s4), Lg.St.first(st), cl.st_first_set(s4, Mc.R.y(), cy),
          Equal.trans(U32, Lg.St.first(s4), Lg.St.first(s3), Lg.St.first(st), cl.st_first_set(s3, Mc.R.x(), cx), cl.ret_st3_first(st, 34, qv)))
        +estat5 = Equal.trans(Nat, Me.Stat(s5), Me.Stat(s4), Me.Stat(st), cl.st_stat_set(s4, Mc.R.y(), cy),
          Equal.trans(Nat, Me.Stat(s4), Me.Stat(s3), Me.Stat(st), cl.st_stat_set(s3, Mc.R.x(), cx), cl.ret_st3_stat(st, 34, qv)))
        tpop = cl.tot_bind_dup(Mc.M.pop(), Mc.M.do([Mc.M.redex()]), s5, 0n, bud,
          s6 => &L6:List<&2, U32> -> {Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
            R.Kept(s5, s6, L6, Mc.M.pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(s5)) && Nat.is_le(R.Stat(s6), R.Stat(s5)) == True{} : Bool},
          Q, H, cl.le_zero(bud), R.pop.spec(x, s5, L, [Hp.Rt{cy, 0n, a}], fr, fs, [], hH5),
          +s6 => hp => cl.ex_elim(List<&2, U32>,
            L6 => {Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) &&
              R.Kept(s5, s6, L6, Mc.M.pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(s5)) && Nat.is_le(R.Stat(s6), R.Stat(s5)) == True{} : Bool},
            Lg.Tot(Mc.M.do([Mc.M.redex()]), s6, bud, Q, H), hp,
            +L6 => p =>
              +p1 = Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 0n, f}, Hp.Rt{cy, 0n, a}], fs, [])
              +p2 = R.Kept(s5, s6, L6, Mc.M.pop.scr())
              +p3 = R.Shrunk(L6, L)
              +p4 = U32.is_eq(Lg.St.next(s6), Lg.St.next(s5))
              +p5 = Nat.is_le(R.Stat(s6), R.Stat(s5))
              +pp = {p : {p1 && p2 && p3 && p4 && p5 == True{} : Bool}}
              +h14 = K.bool.and_l(p1 && p2 && p3 && p4, p5, pp)
              +h5 = K.bool.and_r(p1 && p2 && p3 && p4, p5, pp)
              +h13 = K.bool.and_l(p1 && p2 && p3, p4, h14)
              +h4 = K.bool.and_r(p1 && p2 && p3, p4, h14)
              +h12 = K.bool.and_l(p1 && p2, p3, h13)
              +h3 = K.bool.and_r(p1 && p2, p3, h13)
              +h1 = K.bool.and_l(p1, p2, h12)
              +h2 = K.bool.and_r(p1, p2, h12)
              +hH6 = {(%ecx5 : {Hp.H(x, s6, L6, [Hp.Rt{_, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}; h1) :
                {Hp.H(x, s6, L6, [Hp.Rt{cx, 0n, f}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}}
              +hsame = K.bool.and_r(Hp.Agree(L6, Lg.St.cells(s5), Lg.St.cells(s6)), R.Same(s5, s6, Mc.M.pop.scr()), h2)
              +hrx6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.x()), Lg.Reg(s5, Mc.R.x()), Some{cx}, cl.same_reg(s5, s6, Mc.M.pop.scr(), Mc.R.x(), hsame, {==}), hrx5)
              +hry6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.y()), Lg.Reg(s5, Mc.R.y()), Some{cy}, cl.same_reg(s5, s6, Mc.M.pop.scr(), Mc.R.y(), hsame, {==}), hry5)
              +hrq6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.q()), Lg.Reg(s5, Mc.R.q()), Some{qv}, cl.same_reg(s5, s6, Mc.M.pop.scr(), Mc.R.q(), hsame, {==}), hrq5)
              +hrm6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.mode()), Lg.Reg(s5, Mc.R.mode()), Some{1}, cl.same_reg(s5, s6, Mc.M.pop.scr(), Mc.R.mode(), hsame, {==}), hrm5)
              +hl6 = K.bool.and_r(R.Live.sub(L6, L), Nat.is_le(List.length(&2, U32, L6), List.length(&2, U32, L)), h3)
              +enx6 = Equal.trans(U32, Lg.St.next(s6), Lg.St.next(s5), Lg.St.next(st), cl.u32_eq_ok(Lg.St.next(s6), Lg.St.next(s5), h4), enx5)
              +efi6 = Equal.trans(U32, Lg.St.first(s6), Lg.St.first(s5), Lg.St.first(st), cl.same_first(s5, s6, Mc.M.pop.scr(), hsame), efi5)
              +hstat6 = {(%estat5 : {Nat.is_le(Me.Stat(s6), _) == True{} : Bool}; h5) : {Nat.is_le(Me.Stat(s6), Me.Stat(st)) == True{} : Bool}}
              cl.tot_seq_nop(Mc.M.redex(), s6, bud, Q, H, cont(s6, L6, cx, cy, hH6, hrx6, hry6, hrq6, hrm6, hl6, enx6, efi6, hstat6))))
        cl.ret_enter(x, st, a, A.FK.fun{}, q, k, f, b, fs, bud, Q, H, iv,
          cl.tot_if_f(Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_arg())), Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_val()))),
            Mc.M.if(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()))),
              Mc.M.swap(Mc.M.header(Mc.K.app_fun(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
              Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.g(Mc.R.focus())), Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.redex()])),
            Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_fun())),
              Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.redex()]),
              Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.let_in())), Mc.M.ret.let(),
              Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.tup_b())), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
              Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.tup_a())), Mc.M.ret.tup(),
              Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.rwt())), Mc.M.ret.rwt(),
              Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.min_b())), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min())))))),
            s3, bud, Q, H, 0, he_app, {==},
            cl.tot_if_t(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_fun())),
              Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.redex()]),
              Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.let_in())), Mc.M.ret.let(),
              Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.tup_b())), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
              Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.tup_a())), Mc.M.ret.tup(),
              Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.rwt())), Mc.M.ret.rwt(),
              Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.min_b())), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min()))))),
              s3, bud, Q, H, 1, he_fun, {==},
              cl.tot_seq_set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h())),
                Mc.M.do([Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.redex()]),
                s3, bud, Q, H, cx, he_x3, lt_x3,
                cl.tot_seq_set(Mc.R.y(), Mc.M.g(Mc.R.focus()),
                  Mc.M.do([Mc.M.pop(), Mc.M.redex()]), s4, bud, Q, H, cy, hrfoc4, lt_y4, tpop)))))))

# =============================================================================
# Section 6: M.redex — Lam, Prj, Mat (6 open laws)
# =============================================================================

# Shared tail: M.set(R.focus(), M.g(R.n())); M.set(R.mode(), M.c(0))
def cl.finish_focus_mode0(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +sc: Cr.Cir.State, +Lc: List<&2, U32>,
  +cn: U32, +ft: Bk.Term, +fs: List<&2, A.AF>, +k: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efc: {Lg.St.first(sc) == Lg.St.first(st) : U32},
  +hhw: {R.Hw(st, sc, Hp.Cx.fi(x), k) == True{} : Bool},
  hk: N.Le(k, Me.Need(Hp.Cx.ds(x), st, s0)),
  +hstat: {Nat.is_le(Me.Stat(sc), Me.Stat(st)) == True{} : Bool},
  +hrn: {Lg.Reg(sc, Mc.R.n()) == Some{cn} : Maybe<&2, U32>},
  +hH: {Hp.H(x, sc, Lc, [Hp.Rt{cn, 0n, ft}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    sc, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, ft, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, ft, fs}})):
  +bud = Me.Budget(x, st, s0)
  +o = {A.AO.next{A.AS{False{}, ft, fs}} : A.AO}
  +hfix = cl.h_fix(x, sc, Lc, [Hp.Rt{cn, 0n, ft}], fs, [], hH)
  +hn = cl.fix_nregs(x, sc, hfix)
  +lt_f = cl.reg_lt(x, sc, Mc.R.focus(), hfix, {==})
  +s1 = Lg.St.set(sc, Mc.R.focus(), cn)
  +hn1 = Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(sc), Mc.Mach.regs(), Lg.nregs.set(sc, Mc.R.focus(), cn), hn)
  +lt_m1 = {(%Equal.sym(Nat, Lg.St.nregs(s1), Mc.Mach.regs(), hn1) : {Nat.is_lt(Mc.R.mode(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.mode(), Lg.St.nregs(s1)) == True{} : Bool}}
  +s2 = Lg.St.set(s1, Mc.R.mode(), 0)
  +hH2 = Hp.h.set(x, s1, Lc, [Hp.Rt{cn, 0n, ft}], fs, [], Mc.R.mode(), 0,
    Hp.h.set(x, sc, Lc, [Hp.Rt{cn, 0n, ft}], fs, [], Mc.R.focus(), cn, hH, {==}), {==})
  +hfoc2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.focus()), Lg.Reg(s1, Mc.R.focus()), Some{cn},
    cl.reg_set_ne(s1, Mc.R.mode(), 0, Mc.R.focus(), lt_m1, {==}), cl.reg_set_eq(sc, Mc.R.focus(), cn, lt_f))
  +hmod2 = cl.reg_set_eq(s1, Mc.R.mode(), 0, lt_m1)
  +ef2 = Equal.trans(U32, Lg.St.first(s2), Lg.St.first(s1), Lg.St.first(st),
    cl.st_first_set(s1, Mc.R.mode(), 0), Equal.trans(U32, Lg.St.first(s1), Lg.St.first(sc), Lg.St.first(st), cl.st_first_set(sc, Mc.R.focus(), cn), efc))
  +enx2 = Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), Lg.St.next(sc),
    Lg.next.set(s1, Mc.R.mode(), 0), Lg.next.set(sc, Mc.R.focus(), cn))
  +hhw2 = {(%Equal.sym(U32, Lg.St.next(s2), Lg.St.next(sc), enx2) :
    {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), k))) == True{} : Bool}; hhw) :
    {R.Hw(st, s2, Hp.Cx.fi(x), k) == True{} : Bool}}
  +estat2 = Equal.trans(Nat, Me.Stat(s2), Me.Stat(s1), Me.Stat(sc),
    cl.st_stat_set(s1, Mc.R.mode(), 0), cl.st_stat_set(sc, Mc.R.focus(), cn))
  +hstat2 = {(%Equal.sym(Nat, Me.Stat(s2), Me.Stat(sc), estat2) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}; hstat) :
    {Nat.is_le(Me.Stat(s2), Me.Stat(st)) == True{} : Bool}}
  cl.tot_seq_set(Mc.R.focus(), Mc.M.g(Mc.R.n()), Mc.M.do([Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    sc, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), cn, hrn, lt_f,
    cl.tot_set1(Mc.R.mode(), Mc.M.c(0), s1, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), 0, {==}, lt_m1,
      cl.finish_next(x, st, s0, s2, Lc, False{}, ft, fs, cn, k, ef1, ef2, hhw2, hk, hstat2, hmod2, hfoc2, hH2)))

# M.redex Lam helpers
# -------------------

def cl.lam_q_eq(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cx: U32, +p: Bk.Quan, +f: Bk.Term,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hH: {Hp.H(x, st, L, Con{Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}, rs}, fs, chs) == True{} : Bool}) ->
  {Hp.Qn(Lg.St.cells(st), cx) == Mc.Img.quan(p) : U32}:
  cl.rt_head_elim(x, st, L, cx, 0n, Bk.Term.Lam{p, f}, rs, fs, chs, hH, {Hp.Qn(Lg.St.cells(st), cx) == Mc.Img.quan(p) : U32},
    +_ => +eat => +_ => +_ =>
      +m = Lg.St.cells(st)
      +hchk = Hp.view.chk(U32.to_nat(Lg.St.next(st)), x, m, cx, 0n, Bk.Term.Lam{p, f}, eat)
      +p1 = Bool.not(Hp.Fl(m, cx, Mc.F.build()))
      +p2 = Hp.V.beq(Hp.Fl(m, cx, Mc.F.data()), El.Term.is_data(Bk.Term.Lam{p, f}))
      +p3 = Bool.not(Hp.Fl(m, cx, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Lam{p, f}, False{})
      +p4 = Hp.V.q.ok(Hp.Qn(m, cx), Bk.Term.Lam{p, f})
      +p5 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, cx)), Hp.Fd(2n, m, cx), 0n, Bk.Term.Lam{p, f})
      +p6 = Hp.V.fv.ok(m, cx)
      +p7 = Hp.V.st.ok(m, cx)
      cl.and7_e(p1, p2, p3, p4, p5, p6, p7, hchk, {Hp.Qn(m, cx) == Mc.Img.quan(p) : U32},
        +_ => +_ => +_ => +hq => +_ => +_ => +_ => cl.u32_eq_ok(Hp.Qn(m, cx), Mc.Img.quan(p), hq)))

def cl.rt_data_eq(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hH: {Hp.H(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs) == True{} : Bool}) ->
  {Hp.Fl(Lg.St.cells(st), c, Mc.F.data()) == El.Term.is_data(t) : Bool}:
  cl.rt_head_elim(x, st, L, c, 0n, t, rs, fs, chs, hH, {Hp.Fl(Lg.St.cells(st), c, Mc.F.data()) == El.Term.is_data(t) : Bool},
    +_ => +eat => +_ => +_ =>
      +m = Lg.St.cells(st)
      +hchk = Hp.view.chk(U32.to_nat(Lg.St.next(st)), x, m, c, 0n, t, eat)
      +p1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
      +p2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
      +p3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
      +p4 = Hp.V.q.ok(Hp.Qn(m, c), t)
      +p5 = Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), 0n, t)
      +p6 = Hp.V.fv.ok(m, c)
      +p7 = Hp.V.st.ok(m, c)
      cl.and7_e(p1, p2, p3, p4, p5, p6, p7, hchk, {Hp.Fl(m, c, Mc.F.data()) == El.Term.is_data(t) : Bool},
        +_ => +hd => +_ => +_ => +_ => +_ => +_ => cl.beq_ok(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t), hd)))

def cl.lam_body_need(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +p: Bk.Quan, +f: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +fs: List<&2, A.AF>,
  +L1: List<&2, U32>,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Lam{p, f}, a}) : Bk.Term},
  +hl1: {Nat.is_le(List.length(&2, U32, L1), 1n+List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}) ->
  N.Le(Nat.add(List.length(&2, U32, L1), Nat.add(1n, Pg.Term.size(f))), Me.Need(Hp.Cx.ds(x), st, s0)):
  +sz = Pg.Term.size(A.AS.term(s0))
  +hfle_app = N.le_trans(Pg.Term.size(f), Pg.Term.size(Bk.Term.Lam{p, f}), Pg.Term.size(Bk.Term.App{q, Bk.Term.Lam{p, f}, a}),
    N.le_succ(Pg.Term.size(f), Pg.Term.size(f), N.le_refl(Pg.Term.size(f))),
    N.le_succ(Pg.Term.size(Bk.Term.Lam{p, f}), Nat.add(Pg.Term.size(Bk.Term.Lam{p, f}), Pg.Term.size(a)),
      N.le_add_r(Pg.Term.size(Bk.Term.Lam{p, f}), Pg.Term.size(a))))
  +hfle = N.le_rw_r(Pg.Term.size(f), Pg.Term.size(A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Lam{p, f}, a})), sz,
    Equal.cong(Bk.Term, Nat, z => Pg.Term.size(z), A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Lam{p, f}, a}), A.AS.term(s0),
      Equal.sym(Bk.Term, A.AS.term(s0), A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Lam{p, f}, a}), eterm)),
    N.le_trans(Pg.Term.size(f), Pg.Term.size(Bk.Term.App{q, Bk.Term.Lam{p, f}, a}),
      Pg.Term.size(A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Lam{p, f}, a})),
      hfle_app, cl.plugs_size_le(fs, Bk.Term.App{q, Bk.Term.Lam{p, f}, a})))
  +hsum = N.add_mono(List.length(&2, U32, L1), 1n+List.length(&2, U32, Hp.V.Live(st)), 1n+Pg.Term.size(f), 1n+sz,
    N.toLe(List.length(&2, U32, L1), 1n+List.length(&2, U32, Hp.V.Live(st)), hl1), hfle)
  +e1 = Equal.trans(Nat, Nat.add(1n+List.length(&2, U32, Hp.V.Live(st)), 1n+sz),
    1n+Nat.add(List.length(&2, U32, Hp.V.Live(st)), 1n+sz),
    Nat.add(List.length(&2, U32, Hp.V.Live(st)), 2n+Nat.add(sz, 0n)),
    {==},
    Equal.trans(Nat, 1n+Nat.add(List.length(&2, U32, Hp.V.Live(st)), 1n+sz),
      2n+Nat.add(List.length(&2, U32, Hp.V.Live(st)), sz),
      Nat.add(List.length(&2, U32, Hp.V.Live(st)), 2n+Nat.add(sz, 0n)),
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(List.length(&2, U32, Hp.V.Live(st)), 1n+sz),
        1n+Nat.add(List.length(&2, U32, Hp.V.Live(st)), sz), N.add_succ_r(List.length(&2, U32, Hp.V.Live(st)), sz)),
      Equal.trans(Nat, 2n+Nat.add(List.length(&2, U32, Hp.V.Live(st)), sz),
        Nat.add(List.length(&2, U32, Hp.V.Live(st)), 2n+sz),
        Nat.add(List.length(&2, U32, Hp.V.Live(st)), 2n+Nat.add(sz, 0n)),
        Equal.trans(Nat, 2n+Nat.add(List.length(&2, U32, Hp.V.Live(st)), sz),
          1n+Nat.add(List.length(&2, U32, Hp.V.Live(st)), 1n+sz),
          Nat.add(List.length(&2, U32, Hp.V.Live(st)), 2n+sz),
          Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(List.length(&2, U32, Hp.V.Live(st)), sz),
            Nat.add(List.length(&2, U32, Hp.V.Live(st)), 1n+sz),
            Equal.sym(Nat, Nat.add(List.length(&2, U32, Hp.V.Live(st)), 1n+sz), 1n+Nat.add(List.length(&2, U32, Hp.V.Live(st)), sz),
              N.add_succ_r(List.length(&2, U32, Hp.V.Live(st)), sz))),
          Equal.sym(Nat, Nat.add(List.length(&2, U32, Hp.V.Live(st)), 2n+sz),
            1n+Nat.add(List.length(&2, U32, Hp.V.Live(st)), 1n+sz),
            N.add_succ_r(List.length(&2, U32, Hp.V.Live(st)), 1n+sz))),
        Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, U32, Hp.V.Live(st)), 2n+z), sz, Nat.add(sz, 0n),
          Equal.sym(Nat, Nat.add(sz, 0n), sz, cl.add_comm(sz, 0n))))))
  +hsz2 = N.le_add_r(sz, Nat.mul(1n, sz))
  N.le_trans(Nat.add(List.length(&2, U32, L1), 1n+Pg.Term.size(f)),
    Nat.add(List.length(&2, U32, Hp.V.Live(st)), Nat.add(2n, Nat.add(sz, 0n))),
    Me.Need(Hp.Cx.ds(x), st, s0),
    N.le_rw_r(Nat.add(List.length(&2, U32, L1), 1n+Pg.Term.size(f)),
      Nat.add(1n+List.length(&2, U32, Hp.V.Live(st)), 1n+sz),
      Nat.add(List.length(&2, U32, Hp.V.Live(st)), Nat.add(2n, Nat.add(sz, 0n))), e1, hsum),
    cl.live_plus_need(x, st, s0, 2n, sz, 0n, iv, Unit{}, hsz2, N.le_zero(Nat.mul(3n, Me.Defs.big(Hp.Cx.ds(x))))))

def cl.live_plus_c_need(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +c: Nat,
  +iv: {R.MInv(x, st, s0) == True{} : Bool}, hc: N.Le(c, 16n)) ->
  N.Le(Nat.add(c, List.length(&2, U32, Hp.V.Live(st))), Me.Need(Hp.Cx.ds(x), st, s0)):
  +e1 = Equal.trans(Nat, Nat.add(c, List.length(&2, U32, Hp.V.Live(st))),
    Nat.add(List.length(&2, U32, Hp.V.Live(st)), c),
    Nat.add(List.length(&2, U32, Hp.V.Live(st)), Nat.add(c, Nat.add(0n, 0n))),
    cl.add_comm(c, List.length(&2, U32, Hp.V.Live(st))),
    Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, U32, Hp.V.Live(st)), z), c, Nat.add(c, 0n),
      Equal.sym(Nat, Nat.add(c, 0n), c, cl.add_comm(c, 0n))))
  N.le_rw_l(Nat.add(List.length(&2, U32, Hp.V.Live(st)), Nat.add(c, Nat.add(0n, 0n))),
    Nat.add(c, List.length(&2, U32, Hp.V.Live(st))), Me.Need(Hp.Cx.ds(x), st, s0),
    Equal.sym(Nat, Nat.add(c, List.length(&2, U32, Hp.V.Live(st))),
      Nat.add(List.length(&2, U32, Hp.V.Live(st)), Nat.add(c, Nat.add(0n, 0n))), e1),
    cl.live_plus_need(x, st, s0, c, 0n, 0n, iv, hc,
      N.le_zero(Nat.mul(2n, Pg.Term.size(A.AS.term(s0)))), N.le_zero(Nat.mul(3n, Me.Defs.big(Hp.Cx.ds(x))))))

def cl.redex_lam_after_rel(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +p: Bk.Quan, +f: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +s_rel: Cr.Cir.State, +L3: List<&2, U32>, +cx: U32, +cn: U32, +k: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef3: {Lg.St.first(s_rel) == Lg.St.first(st) : U32},
  +hhw3: {R.Hw(st, s_rel, Hp.Cx.fi(x), k) == True{} : Bool},
  hk: N.Le(k, Me.Need(Hp.Cx.ds(x), st, s0)),
  +hstat3: {Nat.is_le(Me.Stat(s_rel), Me.Stat(st)) == True{} : Bool},
  +hrx3: {Lg.Reg(s_rel, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hrn3: {Lg.Reg(s_rel, Mc.R.n()) == Some{cn} : Maybe<&2, U32>},
  +hH3: {Hp.H(x, s_rel, L3, [Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}, Hp.Rt{cn, 0n, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}])}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s_rel, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}}),
    Mv.Halt(A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}})):
  +u = A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}])
  +o = {A.AO.next{A.AS{False{}, u, fs}} : A.AO}
  +bud = Me.Budget(x, st, s0)
  cl.tot_bind_dup(Mc.M.dec(Mc.R.x()), Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s_rel, 0n, bud,
    s4 => &L4:List<&2, U32> -> {Hp.H(x, s4, L4, [Hp.Rt{cn, 0n, u}], fs, []) && R.Kept(s_rel, s4, L4, Mc.M.dec.scr()) &&
      R.Shrunk(L4, L3) && U32.is_eq(Lg.St.next(s4), Lg.St.next(s_rel)) && Nat.is_le(R.Stat(s4), R.Stat(s_rel)) &&
      I.ImgOK.agree(x, Lg.St.cells(s_rel), Lg.St.cells(s4)) == True{} : Bool},
    Mv.Next(x, st, s0, o), Mv.Halt(o), cl.le_zero(bud),
    R.dec.spec(x, s_rel, L3, [Hp.Rt{cn, 0n, u}], fs, [], Mc.R.x(), cx, 0n, Bk.Term.Lam{p, f}, hH3, hrx3, {==}),
    +s4 => hp => cl.ex_elim(List<&2, U32>,
      L4 => {Hp.H(x, s4, L4, [Hp.Rt{cn, 0n, u}], fs, []) && R.Kept(s_rel, s4, L4, Mc.M.dec.scr()) &&
        R.Shrunk(L4, L3) && U32.is_eq(Lg.St.next(s4), Lg.St.next(s_rel)) && Nat.is_le(R.Stat(s4), R.Stat(s_rel)) &&
        I.ImgOK.agree(x, Lg.St.cells(s_rel), Lg.St.cells(s4)) == True{} : Bool},
      Lg.Tot(Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s4, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)), hp,
      +L4 => p4 =>
        +q1 = Hp.H(x, s4, L4, [Hp.Rt{cn, 0n, u}], fs, [])
        +q2 = R.Kept(s_rel, s4, L4, Mc.M.dec.scr())
        +q3 = R.Shrunk(L4, L3)
        +q4 = U32.is_eq(Lg.St.next(s4), Lg.St.next(s_rel))
        +q5 = Nat.is_le(R.Stat(s4), R.Stat(s_rel))
        +q6 = I.ImgOK.agree(x, Lg.St.cells(s_rel), Lg.St.cells(s4))
        +pp = {p4 : {q1 && q2 && q3 && q4 && q5 && q6 == True{} : Bool}}
        +h15 = K.bool.and_l(q1 && q2 && q3 && q4 && q5, q6, pp)
        +h14 = K.bool.and_l(q1 && q2 && q3 && q4, q5, h15)
        +h5 = K.bool.and_r(q1 && q2 && q3 && q4, q5, h15)
        +h13 = K.bool.and_l(q1 && q2 && q3, q4, h14)
        +h4 = K.bool.and_r(q1 && q2 && q3, q4, h14)
        +h12 = K.bool.and_l(q1 && q2, q3, h13)
        +h1 = K.bool.and_l(q1, q2, h12)
        +h2 = K.bool.and_r(q1, q2, h12)
        +hsame = K.bool.and_r(Hp.Agree(L4, Lg.St.cells(s_rel), Lg.St.cells(s4)), R.Same(s_rel, s4, Mc.M.dec.scr()), h2)
        +hrn4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.n()), Lg.Reg(s_rel, Mc.R.n()), Some{cn}, cl.same_reg(s_rel, s4, Mc.M.dec.scr(), Mc.R.n(), hsame, {==}), hrn3)
        +ef4 = Equal.trans(U32, Lg.St.first(s4), Lg.St.first(s_rel), Lg.St.first(st), cl.same_first(s_rel, s4, Mc.M.dec.scr(), hsame), ef3)
        +enx4 = cl.u32_eq_ok(Lg.St.next(s4), Lg.St.next(s_rel), h4)
        +hhw4 = {(%Equal.sym(U32, Lg.St.next(s4), Lg.St.next(s_rel), enx4) :
          {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), k))) == True{} : Bool}; hhw3) :
          {R.Hw(st, s4, Hp.Cx.fi(x), k) == True{} : Bool}}
        +hstat4 = cl.le_trans(Me.Stat(s4), Me.Stat(s_rel), Me.Stat(st), h5, hstat3)
        cl.finish_focus_mode0(x, st, s0, s4, L4, cn, u, fs, k, ef1, ef4, hhw4, hk, hstat4, hrn4, h1)))

def cl.redex_lam_after_copy(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +p: Bk.Quan, +f: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +s_cp: Cr.Cir.State, +L2: List<&2, U32>, +cx: U32, +cn: U32, +n1: U32, +k: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef2: {Lg.St.first(s_cp) == Lg.St.first(st) : U32},
  +hhw2: {R.Hw(st, s_cp, Hp.Cx.fi(x), k) == True{} : Bool},
  hk: N.Le(k, Me.Need(Hp.Cx.ds(x), st, s0)),
  +hstat2: {Nat.is_le(Me.Stat(s_cp), Me.Stat(st)) == True{} : Bool},
  +hrx2: {Lg.Reg(s_cp, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hrn2: {Lg.Reg(s_cp, Mc.R.n()) == Some{cn} : Maybe<&2, U32>},
  +hrwa2: {Lg.Reg(s_cp, Mc.R.wa()) == Some{n1} : Maybe<&2, U32>},
  +hH2: {Hp.H(x, s_cp, L2, [Hp.Rt{cn, 0n, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}])}, Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}],
    fs, [Hp.Ch{n1, [A.Ag{Bk.Quan.Q0{}, False{}, a}]}]) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s_cp, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}}),
    Mv.Halt(A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}})):
  +u = A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}])
  +ag = {A.Ag{Bk.Quan.Q0{}, False{}, a} : A.Ag}
  +o = {A.AO.next{A.AS{False{}, u, fs}} : A.AO}
  +bud = Me.Budget(x, st, s0)
  +rs2 = {[Hp.Rt{cn, 0n, u}, Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}] : List<&2, Hp.Rt>}
  cl.tot_bind_dup(Mc.M.release.arg(Mc.R.wa()),
    Mc.M.do([Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s_cp, 0n, bud,
    s3 => &L3:List<&2, U32> -> {Hp.H(x, s3, L3, rs2, fs, [Hp.Ch{Hp.Fd(1n, Lg.St.cells(s_cp), n1), []}]) &&
      R.Kept(s_cp, s3, L3, Mc.M.release.arg.scr()) && R.Shrunk(L3, L2) &&
      U32.is_eq(Lg.St.next(s3), Lg.St.next(s_cp)) && Nat.is_le(R.Stat(s3), R.Stat(s_cp)) &&
      I.ImgOK.agree(x, Lg.St.cells(s_cp), Lg.St.cells(s3)) == True{} : Bool},
    Mv.Next(x, st, s0, o), Mv.Halt(o), cl.le_zero(bud),
    R.release_arg.spec(x, s_cp, L2, rs2, fs, [], Mc.R.wa(), n1, ag, [], hH2, hrwa2, {==}),
    +s3 => hp => cl.ex_elim(List<&2, U32>,
      L3 => {Hp.H(x, s3, L3, rs2, fs, [Hp.Ch{Hp.Fd(1n, Lg.St.cells(s_cp), n1), []}]) &&
        R.Kept(s_cp, s3, L3, Mc.M.release.arg.scr()) && R.Shrunk(L3, L2) &&
        U32.is_eq(Lg.St.next(s3), Lg.St.next(s_cp)) && Nat.is_le(R.Stat(s3), R.Stat(s_cp)) &&
        I.ImgOK.agree(x, Lg.St.cells(s_cp), Lg.St.cells(s3)) == True{} : Bool},
      Lg.Tot(Mc.M.do([Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s3, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)), hp,
      +L3 => p3 =>
        +q1 = Hp.H(x, s3, L3, rs2, fs, [Hp.Ch{Hp.Fd(1n, Lg.St.cells(s_cp), n1), []}])
        +q2 = R.Kept(s_cp, s3, L3, Mc.M.release.arg.scr())
        +q3 = R.Shrunk(L3, L2)
        +q4 = U32.is_eq(Lg.St.next(s3), Lg.St.next(s_cp))
        +q5 = Nat.is_le(R.Stat(s3), R.Stat(s_cp))
        +q6 = I.ImgOK.agree(x, Lg.St.cells(s_cp), Lg.St.cells(s3))
        +pp = {p3 : {q1 && q2 && q3 && q4 && q5 && q6 == True{} : Bool}}
        +h15 = K.bool.and_l(q1 && q2 && q3 && q4 && q5, q6, pp)
        +h14 = K.bool.and_l(q1 && q2 && q3 && q4, q5, h15)
        +h5 = K.bool.and_r(q1 && q2 && q3 && q4, q5, h15)
        +h13 = K.bool.and_l(q1 && q2 && q3, q4, h14)
        +h4 = K.bool.and_r(q1 && q2 && q3, q4, h14)
        +h12 = K.bool.and_l(q1 && q2, q3, h13)
        +h1 = K.bool.and_l(q1, q2, h12)
        +h2 = K.bool.and_r(q1, q2, h12)
        +hH3a = cl.h_drop_empty_ch(x, s3, L3, rs2, fs, [], Hp.Fd(1n, Lg.St.cells(s_cp), n1), h1)
        +hH3 = Hp.h.rts_swap(x, s3, L3, [], Hp.Rt{cn, 0n, u}, Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}, [], fs, [], hH3a)
        +hsame = K.bool.and_r(Hp.Agree(L3, Lg.St.cells(s_cp), Lg.St.cells(s3)), R.Same(s_cp, s3, Mc.M.release.arg.scr()), h2)
        +hrx3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.x()), Lg.Reg(s_cp, Mc.R.x()), Some{cx}, cl.same_reg(s_cp, s3, Mc.M.release.arg.scr(), Mc.R.x(), hsame, {==}), hrx2)
        +hrn3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.n()), Lg.Reg(s_cp, Mc.R.n()), Some{cn}, cl.same_reg(s_cp, s3, Mc.M.release.arg.scr(), Mc.R.n(), hsame, {==}), hrn2)
        +ef3 = Equal.trans(U32, Lg.St.first(s3), Lg.St.first(s_cp), Lg.St.first(st), cl.same_first(s_cp, s3, Mc.M.release.arg.scr(), hsame), ef2)
        +enx3 = cl.u32_eq_ok(Lg.St.next(s3), Lg.St.next(s_cp), h4)
        +hhw3 = {(%Equal.sym(U32, Lg.St.next(s3), Lg.St.next(s_cp), enx3) :
          {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), k))) == True{} : Bool}; hhw2) :
          {R.Hw(st, s3, Hp.Cx.fi(x), k) == True{} : Bool}}
        +hstat3 = cl.le_trans(Me.Stat(s3), Me.Stat(s_cp), Me.Stat(st), h5, hstat2)
        cl.redex_lam_after_rel(x, st, s0, p, f, a, fs, s3, L3, cx, cn, k, ef1, ef3, hhw3, hk, hstat3, hrx3, hrn3, hH3)))

def cl.redex_lam_after_one(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +p: Bk.Quan, +f: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +fs: List<&2, A.AF>,
  +s1: Cr.Cir.State, +L1: List<&2, U32>, +cx: U32, +n1: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Lam{p, f}, a}) : Bk.Term},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef_1: {Lg.St.first(s1) == Lg.St.first(st) : U32},
  +hl1: {Nat.is_le(List.length(&2, U32, L1), 1n+List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hhw1: {R.Hw(st, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstat1: {Nat.is_le(Me.Stat(s1), Me.Stat(st)) == True{} : Bool},
  +hrx1: {Lg.Reg(s1, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hrwa1: {Lg.Reg(s1, Mc.R.wa()) == Some{n1} : Maybe<&2, U32>},
  +hrcenv1: {Lg.Reg(s1, Mc.R.cenv()) == Some{n1} : Maybe<&2, U32>},
  +hrclen1: {Lg.Reg(s1, Mc.R.clen()) == Some{1} : Maybe<&2, U32>},
  +hH1: {Hp.H(x, s1, L1, [Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}], fs, [Hp.Ch{n1, [A.Ag{Bk.Quan.Q0{}, False{}, a}]}]) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.copy(Mc.R.n(), Mc.R.z()),
    Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s1, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}}),
    Mv.Halt(A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}})):
  +es = {[A.Ag{Bk.Quan.Q0{}, False{}, a}] : List<&2, A.Ag>}
  +u = A.AM.copy(f, es)
  +o = {A.AO.next{A.AS{False{}, u, fs}} : A.AO}
  +bud = Me.Budget(x, st, s0)
  +cz = Hp.Fd(2n, Lg.St.cells(s1), cx)
  +hfix1 = cl.h_fix(x, s1, L1, [Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}], fs, [Hp.Ch{n1, es}], hH1)
  +lt_z1 = cl.reg_lt(x, s1, Mc.R.z(), hfix1, {==})
  +hcx_cell = cl.rt_head_elim(x, s1, L1, cx, 0n, Bk.Term.Lam{p, f}, [], fs, [Hp.Ch{n1, es}], hH1,
    {Lg.St.is_cell(s1, cx) == True{} : Bool}, +hc => +_ => +_ => +_ => hc)
  +he_z = cl.eval_field(2n, Mc.M.g(Mc.R.x()), s1, cx, hrx1, hcx_cell)
  +sz_st = Lg.St.set(s1, Mc.R.z(), cz)
  +hHz = Hp.h.set(x, s1, L1, [Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}], fs, [Hp.Ch{n1, es}], Mc.R.z(), cz, hH1, {==})
  +hrz = cl.reg_set_eq(s1, Mc.R.z(), cz, lt_z1)
  +hrxz = Equal.trans(Maybe<&2, U32>, Lg.Reg(sz_st, Mc.R.x()), Lg.Reg(s1, Mc.R.x()), Some{cx}, cl.reg_set_ne(s1, Mc.R.z(), cz, Mc.R.x(), lt_z1, {==}), hrx1)
  +hrwaz = Equal.trans(Maybe<&2, U32>, Lg.Reg(sz_st, Mc.R.wa()), Lg.Reg(s1, Mc.R.wa()), Some{n1}, cl.reg_set_ne(s1, Mc.R.z(), cz, Mc.R.wa(), lt_z1, {==}), hrwa1)
  +hrcenvz = Equal.trans(Maybe<&2, U32>, Lg.Reg(sz_st, Mc.R.cenv()), Lg.Reg(s1, Mc.R.cenv()), Some{n1}, cl.reg_set_ne(s1, Mc.R.z(), cz, Mc.R.cenv(), lt_z1, {==}), hrcenv1)
  +hrclenz = Equal.trans(Maybe<&2, U32>, Lg.Reg(sz_st, Mc.R.clen()), Lg.Reg(s1, Mc.R.clen()), Some{1}, cl.reg_set_ne(s1, Mc.R.z(), cz, Mc.R.clen(), lt_z1, {==}), hrclen1)
  +hkid_raw = cl.kid_held_rc(x, sz_st, L1, cx, Bk.Term.Lam{p, f}, [], fs, [Hp.Ch{n1, es}], 2n, f, 1n, hHz, {==}, {==}, {==}, {==})
  +ecz_z = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, cx), Lg.St.cells(sz_st), Lg.St.cells(s1), Lg.cells.set(s1, Mc.R.z(), cz))
  +hkid = {(%ecz_z : {Hp.V.Held(x, sz_st, L1, _, 1n, f) && Hp.V.rc(U32.to_nat(Lg.St.next(sz_st)), Lg.St.cells(sz_st), _, 1n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sz_st)), Lg.St.cells(sz_st), _), x, sz_st, L1) == True{} : Bool}; hkid_raw) :
    {Hp.V.Held(x, sz_st, L1, cz, 1n, f) && Hp.V.rc(U32.to_nat(Lg.St.next(sz_st)), Lg.St.cells(sz_st), cz, 1n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sz_st)), Lg.St.cells(sz_st), cz), x, sz_st, L1) == True{} : Bool}}
  +hmb_z = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(sz_st, Mc.R.z()), Some{cz}, hrz) : {I.Mb.is(_, cz) == True{} : Bool}; cl.u32_eq_refl(cz)) : {I.Mb.is(Lg.Reg(sz_st, Mc.R.z()), cz) == True{} : Bool}}
  +hheld_z = K.bool.and_l(Hp.V.Held(x, sz_st, L1, cz, 1n, f), Hp.V.rc(U32.to_nat(Lg.St.next(sz_st)), Lg.St.cells(sz_st), cz, 1n),
    K.bool.and_l(Hp.V.Held(x, sz_st, L1, cz, 1n, f) && Hp.V.rc(U32.to_nat(Lg.St.next(sz_st)), Lg.St.cells(sz_st), cz, 1n),
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sz_st)), Lg.St.cells(sz_st), cz), x, sz_st, L1), hkid))
  +hall_z = K.bool.and_r(Hp.V.Held(x, sz_st, L1, cz, 1n, f) && Hp.V.rc(U32.to_nat(Lg.St.next(sz_st)), Lg.St.cells(sz_st), cz, 1n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sz_st)), Lg.St.cells(sz_st), cz), x, sz_st, L1), hkid)
  +hc_cp = K.bool.and_i(I.Mb.is(Lg.Reg(sz_st, Mc.R.z()), cz) && Hp.V.Held(x, sz_st, L1, cz, 1n, f) && Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sz_st)), Lg.St.cells(sz_st), cz), x, sz_st, L1),
    True{} || Hp.Fl(Lg.St.cells(sz_st), cz, Mc.F.static()),
    K.bool.and_i(I.Mb.is(Lg.Reg(sz_st, Mc.R.z()), cz) && Hp.V.Held(x, sz_st, L1, cz, 1n, f),
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sz_st)), Lg.St.cells(sz_st), cz), x, sz_st, L1),
      K.bool.and_i(I.Mb.is(Lg.Reg(sz_st, Mc.R.z()), cz), Hp.V.Held(x, sz_st, L1, cz, 1n, f), hmb_z, hheld_z), hall_z), {==})
  +he_cp = K.bool.and_i(I.Mb.is(Lg.Reg(sz_st, Mc.R.cenv()), n1), I.Mb.is(Lg.Reg(sz_st, Mc.R.clen()), 1),
    (%Equal.sym(Maybe<&2, U32>, Lg.Reg(sz_st, Mc.R.cenv()), Some{n1}, hrcenvz) : {I.Mb.is(_, n1) == True{} : Bool}; cl.u32_eq_refl(n1)),
    (%Equal.sym(Maybe<&2, U32>, Lg.Reg(sz_st, Mc.R.clen()), Some{1}, hrclenz) : {I.Mb.is(_, 1) == True{} : Bool}; {==}))
  +k_cp = Nat.add(List.length(&2, U32, L1), Nat.add(1n, Pg.Term.size(f)))
  +hk_cp = cl.lam_body_need(x, st, s0, p, f, q, a, fs, L1, iv, eterm, hl1)
  +hbud_cp = cl.bytes_le_budget(x, st, s0, k_cp, hk_cp)
  +ef_z = Equal.trans(U32, Lg.St.first(sz_st), Lg.St.first(s1), Lg.St.first(st), cl.st_first_set(s1, Mc.R.z(), cz), ef_1)
  +hhw_z = {(%Equal.sym(U32, Lg.St.next(sz_st), Lg.St.next(s1), Lg.next.set(s1, Mc.R.z(), cz)) :
    {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, Hp.V.Live(st))))) == True{} : Bool}; hhw1) :
    {R.Hw(st, sz_st, Hp.Cx.fi(x), 1n+List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}}
  +hstat_z = {(%Equal.sym(Nat, Me.Stat(sz_st), Me.Stat(s1), cl.st_stat_set(s1, Mc.R.z(), cz)) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}; hstat1) :
    {Nat.is_le(Me.Stat(sz_st), Me.Stat(st)) == True{} : Bool}}
  +k_max = Nat.max(1n+List.length(&2, U32, Hp.V.Live(st)), k_cp)
  +hk_1 = cl.live_plus_c_need(x, st, s0, 1n, iv, Unit{})
  +hk_max = N.toLe(k_max, Me.Need(Hp.Cx.ds(x), st, s0),
    cl.max_le(1n+List.length(&2, U32, Hp.V.Live(st)), k_cp, Me.Need(Hp.Cx.ds(x), st, s0),
      cl.fromT(Nat.is_le(1n+List.length(&2, U32, Hp.V.Live(st)), Me.Need(Hp.Cx.ds(x), st, s0)), hk_1),
      cl.fromT(Nat.is_le(k_cp, Me.Need(Hp.Cx.ds(x), st, s0)), hk_cp)))
  tcp = cl.tot_bind_dup(Mc.M.copy(Mc.R.n(), Mc.R.z()),
    Mc.M.do([Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    sz_st, R.Copy.budget(x, L1, f, es), bud,
    s2 => &cn:U32 -> &L2:List<&2, U32> -> {I.Mb.is(Lg.Reg(s2, Mc.R.n()), cn) &&
      Hp.H(x, s2, L2, [Hp.Rt{cn, 0n, u}, Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}], fs, [Hp.Ch{n1, es}]) &&
      R.Kept(sz_st, s2, L1, Con{Mc.R.n(), Mc.M.copy.scr()}) &&
      Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L1), Pg.Term.size(f))) &&
      R.Hw(sz_st, s2, Hp.Cx.fi(x), k_cp) && Nat.is_le(R.Stat(s2), R.Stat(sz_st)) == True{} : Bool},
    Mv.Next(x, st, s0, o), Mv.Halt(o), hbud_cp,
    R.copy.spec(x, sz_st, L1, [Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}], fs, [], False{}, cz, f, n1, es, hHz, hc_cp, he_cp, {==}),
    +s2 => hp => cl.ex_elim(U32,
      cn => &L2:List<&2, U32> -> {I.Mb.is(Lg.Reg(s2, Mc.R.n()), cn) &&
        Hp.H(x, s2, L2, [Hp.Rt{cn, 0n, u}, Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}], fs, [Hp.Ch{n1, es}]) &&
        R.Kept(sz_st, s2, L1, Con{Mc.R.n(), Mc.M.copy.scr()}) &&
        Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L1), Pg.Term.size(f))) &&
        R.Hw(sz_st, s2, Hp.Cx.fi(x), k_cp) && Nat.is_le(R.Stat(s2), R.Stat(sz_st)) == True{} : Bool},
      Lg.Tot(Mc.M.do([Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s2, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)), hp,
      +cn => hp2 => cl.ex_elim(List<&2, U32>,
        L2 => {I.Mb.is(Lg.Reg(s2, Mc.R.n()), cn) &&
          Hp.H(x, s2, L2, [Hp.Rt{cn, 0n, u}, Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}], fs, [Hp.Ch{n1, es}]) &&
          R.Kept(sz_st, s2, L1, Con{Mc.R.n(), Mc.M.copy.scr()}) &&
          Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L1), Pg.Term.size(f))) &&
          R.Hw(sz_st, s2, Hp.Cx.fi(x), k_cp) && Nat.is_le(R.Stat(s2), R.Stat(sz_st)) == True{} : Bool},
        Lg.Tot(Mc.M.do([Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s2, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)), hp2,
        +L2 => p2 =>
          +q1 = I.Mb.is(Lg.Reg(s2, Mc.R.n()), cn)
          +q2 = Hp.H(x, s2, L2, [Hp.Rt{cn, 0n, u}, Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}], fs, [Hp.Ch{n1, es}])
          +q3 = R.Kept(sz_st, s2, L1, Con{Mc.R.n(), Mc.M.copy.scr()})
          +q4 = Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L1), Pg.Term.size(f)))
          +q5 = R.Hw(sz_st, s2, Hp.Cx.fi(x), k_cp)
          +q6 = Nat.is_le(R.Stat(s2), R.Stat(sz_st))
          +pp = {p2 : {q1 && q2 && q3 && q4 && q5 && q6 == True{} : Bool}}
          +h15 = K.bool.and_l(q1 && q2 && q3 && q4 && q5, q6, pp)
          +h6 = K.bool.and_r(q1 && q2 && q3 && q4 && q5, q6, pp)
          +h14 = K.bool.and_l(q1 && q2 && q3 && q4, q5, h15)
          +h5 = K.bool.and_r(q1 && q2 && q3 && q4, q5, h15)
          +h13 = K.bool.and_l(q1 && q2 && q3, q4, h14)
          +h12 = K.bool.and_l(q1 && q2, q3, h13)
          +h3 = K.bool.and_r(q1 && q2, q3, h13)
          +h1 = K.bool.and_l(q1, q2, h12)
          +h2 = K.bool.and_r(q1, q2, h12)
          +hsame = K.bool.and_r(Hp.Agree(L1, Lg.St.cells(sz_st), Lg.St.cells(s2)), R.Same(sz_st, s2, Con{Mc.R.n(), Mc.M.copy.scr()}), h3)
          +hrn2 = cl.reg_of_mb(s2, Mc.R.n(), cn, h1)
          +hrx2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.x()), Lg.Reg(sz_st, Mc.R.x()), Some{cx}, cl.same_reg(sz_st, s2, Con{Mc.R.n(), Mc.M.copy.scr()}, Mc.R.x(), hsame, {==}), hrxz)
          +hrwa2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.wa()), Lg.Reg(sz_st, Mc.R.wa()), Some{n1}, cl.same_reg(sz_st, s2, Con{Mc.R.n(), Mc.M.copy.scr()}, Mc.R.wa(), hsame, {==}), hrwaz)
          +ef2 = Equal.trans(U32, Lg.St.first(s2), Lg.St.first(sz_st), Lg.St.first(st), cl.same_first(sz_st, s2, Con{Mc.R.n(), Mc.M.copy.scr()}, hsame), ef_z)
          +hhw2 = cl.hw_trans(st, sz_st, s2, Hp.Cx.fi(x), 1n+List.length(&2, U32, Hp.V.Live(st)), k_cp, k_max,
            hhw_z, h5, cl.le_max_l(1n+List.length(&2, U32, Hp.V.Live(st)), k_cp), cl.le_max_r(1n+List.length(&2, U32, Hp.V.Live(st)), k_cp))
          +hstat2 = cl.le_trans(Me.Stat(s2), Me.Stat(sz_st), Me.Stat(st), h6, hstat_z)
          cl.redex_lam_after_copy(x, st, s0, p, f, a, fs, s2, L2, cx, cn, n1, k_max, ef1, ef2, hhw2, hk_max, hstat2, hrx2, hrn2, hrwa2, h2))))
  cl.tot_seq_set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.x())),
    Mc.M.do([Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()),
      Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s1, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), cz, he_z, lt_z1, tcp)

def cl.redex_lam_body(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +p: Bk.Quan, +f: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sc: Cr.Cir.State, +Lc: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Lam{p, f}, a}) : Bk.Term},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efc: {Lg.St.first(sc) == Lg.St.first(st) : U32},
  +enxc: {Lg.St.next(sc) == Lg.St.next(st) : U32},
  +hlc: {Nat.is_le(List.length(&2, U32, Lc), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatc: {Nat.is_le(Me.Stat(sc), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sc, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sc, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hHc: {Hp.H(x, sc, Lc, [Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([Mc.M.one(Mc.R.y()), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.copy(Mc.R.n(), Mc.R.z()),
    Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    sc, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}}),
    Mv.Halt(A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}})):
  +es = {[A.Ag{Bk.Quan.Q0{}, False{}, a}] : List<&2, A.Ag>}
  +u = A.AM.copy(f, es)
  +o = {A.AO.next{A.AS{False{}, u, fs}} : A.AO}
  +bud = Me.Budget(x, st, s0)
  +hH_sw = Hp.h.rts_swap(x, sc, Lc, [], Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}, Hp.Rt{cy, 0n, a}, [], fs, [], hHc)
  +hk1 = N.le_trans(1n+List.length(&2, U32, Lc), 1n+List.length(&2, U32, Hp.V.Live(st)), Me.Need(Hp.Cx.ds(x), st, s0),
    N.toLe(1n+List.length(&2, U32, Lc), 1n+List.length(&2, U32, Hp.V.Live(st)), hlc),
    cl.live_plus_c_need(x, st, s0, 1n, iv, Unit{}))
  +hbud1 = cl.bytes_le_budget(x, st, s0, 1n+List.length(&2, U32, Lc), hk1)
  cl.tot_bind_dup(Mc.M.one(Mc.R.y()),
    Mc.M.do([Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.copy(Mc.R.n(), Mc.R.z()),
      Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    sc, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, Lc)), bud,
    s1 => &n1:U32 -> &L1:List<&2, U32> -> {I.Mb.is(Lg.Reg(s1, Mc.R.wa()), n1) && I.Mb.is(Lg.Reg(s1, Mc.R.cenv()), n1) &&
      I.Mb.is(Lg.Reg(s1, Mc.R.clen()), 1) && Hp.H(x, s1, L1, [Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}], fs, [Hp.Ch{n1, es}]) &&
      R.Kept(sc, s1, Lc, Mc.M.one.scr()) && Nat.is_le(List.length(&2, U32, L1), 1n+List.length(&2, U32, Lc)) &&
      R.Hw(sc, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, Lc)) && Nat.is_le(R.Stat(s1), R.Stat(sc)) == True{} : Bool},
    Mv.Next(x, st, s0, o), Mv.Halt(o), hbud1,
    R.one.spec(x, sc, Lc, [Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}], fs, [], Mc.R.y(), cy, a, hH_sw, hry, {==}),
    +s1 => hp => cl.ex_elim(U32,
      n1 => &L1:List<&2, U32> -> {I.Mb.is(Lg.Reg(s1, Mc.R.wa()), n1) && I.Mb.is(Lg.Reg(s1, Mc.R.cenv()), n1) &&
        I.Mb.is(Lg.Reg(s1, Mc.R.clen()), 1) && Hp.H(x, s1, L1, [Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}], fs, [Hp.Ch{n1, es}]) &&
        R.Kept(sc, s1, Lc, Mc.M.one.scr()) && Nat.is_le(List.length(&2, U32, L1), 1n+List.length(&2, U32, Lc)) &&
        R.Hw(sc, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, Lc)) && Nat.is_le(R.Stat(s1), R.Stat(sc)) == True{} : Bool},
      Lg.Tot(Mc.M.do([Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.copy(Mc.R.n(), Mc.R.z()),
        Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        s1, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)), hp,
      +n1 => hp1 => cl.ex_elim(List<&2, U32>,
        L1 => {I.Mb.is(Lg.Reg(s1, Mc.R.wa()), n1) && I.Mb.is(Lg.Reg(s1, Mc.R.cenv()), n1) &&
          I.Mb.is(Lg.Reg(s1, Mc.R.clen()), 1) && Hp.H(x, s1, L1, [Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}], fs, [Hp.Ch{n1, es}]) &&
          R.Kept(sc, s1, Lc, Mc.M.one.scr()) && Nat.is_le(List.length(&2, U32, L1), 1n+List.length(&2, U32, Lc)) &&
          R.Hw(sc, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, Lc)) && Nat.is_le(R.Stat(s1), R.Stat(sc)) == True{} : Bool},
        Lg.Tot(Mc.M.do([Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.copy(Mc.R.n(), Mc.R.z()),
          Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
          s1, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)), hp1,
        +L1 => p1 =>
          +q1 = I.Mb.is(Lg.Reg(s1, Mc.R.wa()), n1)
          +q2 = I.Mb.is(Lg.Reg(s1, Mc.R.cenv()), n1)
          +q3 = I.Mb.is(Lg.Reg(s1, Mc.R.clen()), 1)
          +q4 = Hp.H(x, s1, L1, [Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}], fs, [Hp.Ch{n1, es}])
          +q5 = R.Kept(sc, s1, Lc, Mc.M.one.scr())
          +q6 = Nat.is_le(List.length(&2, U32, L1), 1n+List.length(&2, U32, Lc))
          +q7 = R.Hw(sc, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, Lc))
          +q8 = Nat.is_le(R.Stat(s1), R.Stat(sc))
          +pp = {p1 : {q1 && q2 && q3 && q4 && q5 && q6 && q7 && q8 == True{} : Bool}}
          +h17 = K.bool.and_l(q1 && q2 && q3 && q4 && q5 && q6 && q7, q8, pp)
          +h8 = K.bool.and_r(q1 && q2 && q3 && q4 && q5 && q6 && q7, q8, pp)
          +h16 = K.bool.and_l(q1 && q2 && q3 && q4 && q5 && q6, q7, h17)
          +h7 = K.bool.and_r(q1 && q2 && q3 && q4 && q5 && q6, q7, h17)
          +h15 = K.bool.and_l(q1 && q2 && q3 && q4 && q5, q6, h16)
          +h6 = K.bool.and_r(q1 && q2 && q3 && q4 && q5, q6, h16)
          +h14 = K.bool.and_l(q1 && q2 && q3 && q4, q5, h15)
          +h5 = K.bool.and_r(q1 && q2 && q3 && q4, q5, h15)
          +h13 = K.bool.and_l(q1 && q2 && q3, q4, h14)
          +h4 = K.bool.and_r(q1 && q2 && q3, q4, h14)
          +h12 = K.bool.and_l(q1 && q2, q3, h13)
          +h3 = K.bool.and_r(q1 && q2, q3, h13)
          +h1 = K.bool.and_l(q1, q2, h12)
          +h2 = K.bool.and_r(q1, q2, h12)
          +hsame = K.bool.and_r(Hp.Agree(Lc, Lg.St.cells(sc), Lg.St.cells(s1)), R.Same(sc, s1, Mc.M.one.scr()), h5)
          +hrx1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.x()), Lg.Reg(sc, Mc.R.x()), Some{cx}, cl.same_reg(sc, s1, Mc.M.one.scr(), Mc.R.x(), hsame, {==}), hrx)
          +hrwa1 = cl.reg_of_mb(s1, Mc.R.wa(), n1, h1)
          +hrcenv1 = cl.reg_of_mb(s1, Mc.R.cenv(), n1, h2)
          +hrclen1 = cl.reg_of_mb(s1, Mc.R.clen(), 1, h3)
          +ef_1 = Equal.trans(U32, Lg.St.first(s1), Lg.St.first(sc), Lg.St.first(st), cl.same_first(sc, s1, Mc.M.one.scr(), hsame), efc)
          +hl1 = cl.le_trans(List.length(&2, U32, L1), 1n+List.length(&2, U32, Lc), 1n+List.length(&2, U32, Hp.V.Live(st)), h6, hlc)
          +hhw1 = cl.hw_trans(st, sc, s1, Hp.Cx.fi(x), 1n+List.length(&2, U32, Lc), 1n+List.length(&2, U32, Lc), 1n+List.length(&2, U32, Hp.V.Live(st)),
            cl.hw_of_eq_next(st, sc, Hp.Cx.fi(x), 1n+List.length(&2, U32, Lc), enxc), h7, hlc, hlc)
          +hstat1 = cl.le_trans(Me.Stat(s1), Me.Stat(sc), Me.Stat(st), h8, hstatc)
          cl.redex_lam_after_one(x, st, s0, p, f, q, a, fs, s1, L1, cx, n1, iv, eterm, ef1, ef_1, hl1, hhw1, hstat1, hrx1, hrwa1, hrcenv1, hrclen1, h4))))

def cl.lam_case_halt(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +p: Bk.Quan, +f: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +s1: Cr.Cir.State,
  +ebinds: {El.Quan.binds(p, q, a) == False{} : Bool},
  +es1: {s1 == Lg.St.set(sr, Mc.R.wok(), 0) : Cr.Cir.State},
  +lt_w: {Nat.is_lt(Mc.R.wok(), Lg.St.nregs(sr)) == True{} : Bool},
  +he_w0: {Cr.Cir.eval(Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), sr) == Some{0} : Maybe<&2, U32>},
  +he_wh: {Cr.Cir.eval(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2))), s1) == Some{0} : Maybe<&2, U32>},
  +hrw1: {Lg.Reg(s1, Mc.R.wok()) == Some{0} : Maybe<&2, U32>}) ->
  Lg.Tot(Mc.M.do([
    Mc.M.set(Mc.R.wok(), Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)))),
    Mc.M.when(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2))),
      Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.y()), Mc.F.data()))),
    Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
      Mc.M.one(Mc.R.y()), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.copy(Mc.R.n(), Mc.R.z()),
      Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
    sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AM.need(El.Quan.binds(p, q, a), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})),
    Mv.Halt(A.AM.need(El.Quan.binds(p, q, a), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}))):
  +bud = Me.Budget(x, st, s0)
  +st_body = {Mc.M.do([Mc.M.one(Mc.R.y()), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.copy(Mc.R.n(), Mc.R.z()),
    Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]) : Cr.Cir.Stmt}
  +st_wh = {Mc.M.when(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2))),
    Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.y()), Mc.F.data()))) : Cr.Cir.Stmt}
  +st_need = {Mc.M.need(Mc.M.g(Mc.R.wok()), st_body) : Cr.Cir.Stmt}
  %Equal.sym(Bool, El.Quan.binds(p, q, a), False{}, ebinds) : Lg.Tot(Mc.M.do([
    Mc.M.set(Mc.R.wok(), Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)))),
    st_wh, st_need]), sr, bud,
    Mv.Next(x, st, s0, A.AM.need(_, A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})),
    Mv.Halt(A.AM.need(_, A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})))
  +o = {A.AO.halt{2, []} : A.AO}
  cl.tot_seq_set(Mc.R.wok(), Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))),
    Mc.M.do([st_wh, st_need]), sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), 0, he_w0, lt_w,
    {(%es1 : Lg.Tot(Mc.M.do([st_wh, st_need]), _, bud, Mv.Next(x, st, s0, o), Mv.Halt(o));
      cl.tot_bind_dup(st_wh, Mc.M.do([st_need]), s1, bud, bud, s2 => {s2 == s1 : Cr.Cir.State}, Mv.Next(x, st, s0, o), Mv.Halt(o), cl.le_refl(bud),
        cl.tot_if_f(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2))), Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.y()), Mc.F.data())), Cr.Cir.Stmt.nop{},
          s1, bud, s2 => {s2 == s1 : Cr.Cir.State}, Lg.No, 0, he_wh, {==}, cl.tot_nop(s1, bud, s2 => {s2 == s1 : Cr.Cir.State}, Lg.No, {==})),
        +s2 => e2 =>
          %Equal.sym(Cr.Cir.State, s2, s1, e2) : Lg.Tot(Mc.M.do([st_need]), _, bud, Mv.Next(x, st, s0, o), Mv.Halt(o))
          cl.tot_seq_nop(st_need, s1, bud, Mv.Next(x, st, s0, o), Mv.Halt(o),
            cl.tot_if_f(Mc.M.g(Mc.R.wok()), st_body, Mc.M.halt(2), s1, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), 0, hrw1, {==}, cl.halt2(x, st, s0, s1))))) :
      Lg.Tot(Mc.M.do([st_wh, st_need]), Lg.St.set(sr, Mc.R.wok(), 0), bud, Mv.Next(x, st, s0, o), Mv.Halt(o))})

def cl.lam_case_run(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +p: Bk.Quan, +f: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +s1: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +ebinds: {El.Quan.binds(p, q, a) == True{} : Bool},
  +es1: {s1 == Lg.St.set(sr, Mc.R.wok(), 1) : Cr.Cir.State},
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Lam{p, f}, a}) : Bk.Term},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef_1: {Lg.St.first(s1) == Lg.St.first(st) : U32},
  +enx_1: {Lg.St.next(s1) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstat_1: {Nat.is_le(Me.Stat(s1), Me.Stat(st)) == True{} : Bool},
  +lt_w: {Nat.is_lt(Mc.R.wok(), Lg.St.nregs(sr)) == True{} : Bool},
  +he_w0: {Cr.Cir.eval(Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), sr) == Some{1} : Maybe<&2, U32>},
  +he_wh: {Cr.Cir.eval(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2))), s1) == Some{0} : Maybe<&2, U32>},
  +hrw1: {Lg.Reg(s1, Mc.R.wok()) == Some{1} : Maybe<&2, U32>},
  +hrx1: {Lg.Reg(s1, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry1: {Lg.Reg(s1, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hH1: {Hp.H(x, s1, Lr, [Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([
    Mc.M.set(Mc.R.wok(), Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)))),
    Mc.M.when(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2))),
      Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.y()), Mc.F.data()))),
    Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
      Mc.M.one(Mc.R.y()), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.copy(Mc.R.n(), Mc.R.z()),
      Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
    sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AM.need(El.Quan.binds(p, q, a), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})),
    Mv.Halt(A.AM.need(El.Quan.binds(p, q, a), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}))):
  +bud = Me.Budget(x, st, s0)
  +st_body = {Mc.M.do([Mc.M.one(Mc.R.y()), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.copy(Mc.R.n(), Mc.R.z()),
    Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]) : Cr.Cir.Stmt}
  +st_wh = {Mc.M.when(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2))),
    Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.y()), Mc.F.data()))) : Cr.Cir.Stmt}
  +st_need = {Mc.M.need(Mc.M.g(Mc.R.wok()), st_body) : Cr.Cir.Stmt}
  %Equal.sym(Bool, El.Quan.binds(p, q, a), True{}, ebinds) : Lg.Tot(Mc.M.do([
    Mc.M.set(Mc.R.wok(), Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)))),
    st_wh, st_need]), sr, bud,
    Mv.Next(x, st, s0, A.AM.need(_, A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})),
    Mv.Halt(A.AM.need(_, A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})))
  +o = {A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}} : A.AO}
  cl.tot_seq_set(Mc.R.wok(), Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))),
    Mc.M.do([st_wh, st_need]), sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), 1, he_w0, lt_w,
    {(%es1 : Lg.Tot(Mc.M.do([st_wh, st_need]), _, bud, Mv.Next(x, st, s0, o), Mv.Halt(o));
      cl.tot_bind_dup(st_wh, Mc.M.do([st_need]), s1, bud, bud, s2 => {s2 == s1 : Cr.Cir.State}, Mv.Next(x, st, s0, o), Mv.Halt(o), cl.le_refl(bud),
        cl.tot_if_f(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2))), Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.y()), Mc.F.data())), Cr.Cir.Stmt.nop{},
          s1, bud, s2 => {s2 == s1 : Cr.Cir.State}, Lg.No, 0, he_wh, {==}, cl.tot_nop(s1, bud, s2 => {s2 == s1 : Cr.Cir.State}, Lg.No, {==})),
        +s2 => e2 =>
          %Equal.sym(Cr.Cir.State, s2, s1, e2) : Lg.Tot(Mc.M.do([st_need]), _, bud, Mv.Next(x, st, s0, o), Mv.Halt(o))
          cl.tot_seq_nop(st_need, s1, bud, Mv.Next(x, st, s0, o), Mv.Halt(o),
            cl.tot_if_t(Mc.M.g(Mc.R.wok()), st_body, Mc.M.halt(2), s1, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), 1, hrw1, {==},
              cl.redex_lam_body(x, st, s0, p, f, q, a, fs, s1, Lr, cx, cy, iv, eterm, ef1, ef_1, enx_1, hlr, hstat_1, hrx1, hry1, hH1))))) :
      Lg.Tot(Mc.M.do([st_wh, st_need]), Lg.St.set(sr, Mc.R.wok(), 1), bud, Mv.Next(x, st, s0, o), Mv.Halt(o))})

def cl.lam_case_q2(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +f: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +s1: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +ebinds: {El.Quan.binds(Bk.Quan.Q2{}, q, a) == El.Term.is_data(a) : Bool},
  +es1: {s1 == Lg.St.set(sr, Mc.R.wok(), 1) : Cr.Cir.State},
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Lam{Bk.Quan.Q2{}, f}, a}) : Bk.Term},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef_1: {Lg.St.first(s1) == Lg.St.first(st) : U32},
  +enx_1: {Lg.St.next(s1) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstat_1: {Nat.is_le(Me.Stat(s1), Me.Stat(st)) == True{} : Bool},
  +hn: {Lg.St.nregs(sr) == Mc.Mach.regs() : Nat},
  +lt_w: {Nat.is_lt(Mc.R.wok(), Lg.St.nregs(sr)) == True{} : Bool},
  +he_w0: {Cr.Cir.eval(Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), sr) == Some{1} : Maybe<&2, U32>},
  +he_wh: {Cr.Cir.eval(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2))), s1) == Some{1} : Maybe<&2, U32>},
  +hrx1: {Lg.Reg(s1, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry1: {Lg.Reg(s1, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hH1: {Hp.H(x, s1, Lr, [Hp.Rt{cx, 0n, Bk.Term.Lam{Bk.Quan.Q2{}, f}}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([
    Mc.M.set(Mc.R.wok(), Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)))),
    Mc.M.when(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2))),
      Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.y()), Mc.F.data()))),
    Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
      Mc.M.one(Mc.R.y()), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.copy(Mc.R.n(), Mc.R.z()),
      Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
    sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AM.need(El.Quan.binds(Bk.Quan.Q2{}, q, a), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})),
    Mv.Halt(A.AM.need(El.Quan.binds(Bk.Quan.Q2{}, q, a), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}))):
  +bud = Me.Budget(x, st, s0)
  +st_body = {Mc.M.do([Mc.M.one(Mc.R.y()), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.copy(Mc.R.n(), Mc.R.z()),
    Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]) : Cr.Cir.Stmt}
  +st_wh = {Mc.M.when(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2))),
    Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.y()), Mc.F.data()))) : Cr.Cir.Stmt}
  +st_need = {Mc.M.need(Mc.M.g(Mc.R.wok()), st_body) : Cr.Cir.Stmt}
  +db = El.Term.is_data(a)
  %Equal.sym(Bool, El.Quan.binds(Bk.Quan.Q2{}, q, a), db, ebinds) : Lg.Tot(Mc.M.do([
    Mc.M.set(Mc.R.wok(), Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)))),
    st_wh, st_need]), sr, bud,
    Mv.Next(x, st, s0, A.AM.need(_, A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})),
    Mv.Halt(A.AM.need(_, A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})))
  +o = A.AM.need(db, A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})
  +hH1_sw = Hp.h.rts_swap(x, s1, Lr, [], Hp.Rt{cx, 0n, Bk.Term.Lam{Bk.Quan.Q2{}, f}}, Hp.Rt{cy, 0n, a}, [], fs, [], hH1)
  +hcy_cell1 = cl.rt_head_elim(x, s1, Lr, cy, 0n, a, [Hp.Rt{cx, 0n, Bk.Term.Lam{Bk.Quan.Q2{}, f}}], fs, [], hH1_sw, {Lg.St.is_cell(s1, cy) == True{} : Bool}, +hc => +_ => +_ => +_ => hc)
  +ed1 = cl.rt_data_eq(x, s1, Lr, cy, a, [Hp.Rt{cx, 0n, Bk.Term.Lam{Bk.Quan.Q2{}, f}}], fs, [], hH1_sw)
  +he_fl = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.flag(Mc.M.g(Mc.R.y()), Mc.F.data()), s1),
    Some{Bool.to_u32(Hp.Fl(Lg.St.cells(s1), cy, Mc.F.data()))}, Some{Bool.to_u32(db)},
    cl.eval_flag(Mc.M.g(Mc.R.y()), Mc.F.data(), s1, cy, hry1, hcy_cell1),
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, Hp.Fl(Lg.St.cells(s1), cy, Mc.F.data()), db, ed1))
  +hn1 = Equal.trans(Nat, Lg.St.nregs(s1), Lg.St.nregs(Lg.St.set(sr, Mc.R.wok(), 1)), Mc.Mach.regs(),
    Equal.cong(Cr.Cir.State, Nat, z => Lg.St.nregs(z), s1, Lg.St.set(sr, Mc.R.wok(), 1), es1),
    Equal.trans(Nat, Lg.St.nregs(Lg.St.set(sr, Mc.R.wok(), 1)), Lg.St.nregs(sr), Mc.Mach.regs(), Lg.nregs.set(sr, Mc.R.wok(), 1), hn))
  +lt_w1 = {(%Equal.sym(Nat, Lg.St.nregs(s1), Mc.Mach.regs(), hn1) : {Nat.is_lt(Mc.R.wok(), _) == True{} : Bool}; {==}) : {Nat.is_lt(Mc.R.wok(), Lg.St.nregs(s1)) == True{} : Bool}}
  +s2 = Lg.St.set(s1, Mc.R.wok(), Bool.to_u32(db))
  +hH2 = Hp.h.set(x, s1, Lr, [Hp.Rt{cx, 0n, Bk.Term.Lam{Bk.Quan.Q2{}, f}}, Hp.Rt{cy, 0n, a}], fs, [], Mc.R.wok(), Bool.to_u32(db), hH1, {==})
  +hrw2 = cl.reg_set_eq(s1, Mc.R.wok(), Bool.to_u32(db), lt_w1)
  +hrx2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.x()), Lg.Reg(s1, Mc.R.x()), Some{cx}, cl.reg_set_ne(s1, Mc.R.wok(), Bool.to_u32(db), Mc.R.x(), lt_w1, {==}), hrx1)
  +hry2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.y()), Lg.Reg(s1, Mc.R.y()), Some{cy}, cl.reg_set_ne(s1, Mc.R.wok(), Bool.to_u32(db), Mc.R.y(), lt_w1, {==}), hry1)
  +ef_2 = Equal.trans(U32, Lg.St.first(s2), Lg.St.first(s1), Lg.St.first(st), cl.st_first_set(s1, Mc.R.wok(), Bool.to_u32(db)), ef_1)
  +enx_2 = Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), Lg.St.next(st), Lg.next.set(s1, Mc.R.wok(), Bool.to_u32(db)), enx_1)
  +hstat_2 = {(%Equal.sym(Nat, Me.Stat(s2), Me.Stat(s1), cl.st_stat_set(s1, Mc.R.wok(), Bool.to_u32(db))) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}; hstat_1) : {Nat.is_le(Me.Stat(s2), Me.Stat(st)) == True{} : Bool}}
  cl.tot_seq_set(Mc.R.wok(), Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))),
    Mc.M.do([st_wh, st_need]), sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), 1, he_w0, lt_w,
    {(%es1 : Lg.Tot(Mc.M.do([st_wh, st_need]), _, bud, Mv.Next(x, st, s0, o), Mv.Halt(o));
      cl.tot_bind_dup(st_wh, Mc.M.do([st_need]), s1, bud, bud, sx => {sx == s2 : Cr.Cir.State}, Mv.Next(x, st, s0, o), Mv.Halt(o), cl.le_refl(bud),
        cl.tot_if_t(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2))), Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.y()), Mc.F.data())), Cr.Cir.Stmt.nop{},
          s1, bud, sx => {sx == s2 : Cr.Cir.State}, Lg.No, 1, he_wh, {==},
          cl.tot_set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.y()), Mc.F.data()), s1, bud, sx => {sx == s2 : Cr.Cir.State}, Lg.No, Bool.to_u32(db), he_fl, lt_w1, {==})),
        +sx => ex =>
          %Equal.sym(Cr.Cir.State, sx, s2, ex) : Lg.Tot(Mc.M.do([st_need]), _, bud, Mv.Next(x, st, s0, o), Mv.Halt(o))
          cl.tot_seq_nop(st_need, s2, bud, Mv.Next(x, st, s0, o), Mv.Halt(o),
            K.bool.case(db, Lg.Tot(st_need, s2, bud, Mv.Next(x, st, s0, A.AM.need(db, A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})),
              Mv.Halt(A.AM.need(db, A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}))),
              ht =>
                %Equal.sym(Bool, db, True{}, ht) : Lg.Tot(st_need, s2, bud, Mv.Next(x, st, s0, A.AM.need(_, A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})),
                  Mv.Halt(A.AM.need(_, A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})))
                +hrw2t = {(%ht : {Lg.Reg(s2, Mc.R.wok()) == Some{Bool.to_u32(_)} : Maybe<&2, U32>}; hrw2) : {Lg.Reg(s2, Mc.R.wok()) == Some{1} : Maybe<&2, U32>}}
                cl.tot_if_t(Mc.M.g(Mc.R.wok()), st_body, Mc.M.halt(2), s2, bud,
                  Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}}),
                  Mv.Halt(A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}}), 1, hrw2t, {==},
                  cl.redex_lam_body(x, st, s0, Bk.Quan.Q2{}, f, q, a, fs, s2, Lr, cx, cy, iv, eterm, ef1, ef_2, enx_2, hlr, hstat_2, hrx2, hry2, hH2)),
              hf =>
                %Equal.sym(Bool, db, False{}, hf) : Lg.Tot(st_need, s2, bud, Mv.Next(x, st, s0, A.AM.need(_, A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})),
                  Mv.Halt(A.AM.need(_, A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})))
                +hrw2f = {(%hf : {Lg.Reg(s2, Mc.R.wok()) == Some{Bool.to_u32(_)} : Maybe<&2, U32>}; hrw2) : {Lg.Reg(s2, Mc.R.wok()) == Some{0} : Maybe<&2, U32>}}
                cl.tot_if_f(Mc.M.g(Mc.R.wok()), st_body, Mc.M.halt(2), s2, bud,
                  Mv.Next(x, st, s0, A.AO.halt{2, []}), Mv.Halt(A.AO.halt{2, []}), 0, hrw2f, {==}, cl.halt2(x, st, s0, s2)))))) :
      Lg.Tot(Mc.M.do([st_wh, st_need]), Lg.St.set(sr, Mc.R.wok(), 1), bud, Mv.Next(x, st, s0, o), Mv.Halt(o))})

def cl.lam_when_dispatch(p: Bk.Quan, q: Bk.Quan, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +f: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +s1: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Lam{p, f}, a}) : Bk.Term},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef_1: {Lg.St.first(s1) == Lg.St.first(st) : U32},
  +enx_1: {Lg.St.next(s1) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstat_1: {Nat.is_le(Me.Stat(s1), Me.Stat(st)) == True{} : Bool},
  +hn: {Lg.St.nregs(sr) == Mc.Mach.regs() : Nat},
  +lt_w: {Nat.is_lt(Mc.R.wok(), Lg.St.nregs(sr)) == True{} : Bool},
  +es1: {s1 == Lg.St.set(sr, Mc.R.wok(), Bool.to_u32(U32.is_eq(Bool.to_u32(U32.is_ne(Mc.Img.quan(p), 0)), Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))) : Cr.Cir.State},
  +he_w0: {Cr.Cir.eval(Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))), sr)
    == Some{Bool.to_u32(U32.is_eq(Bool.to_u32(U32.is_ne(Mc.Img.quan(p), 0)), Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))} : Maybe<&2, U32>},
  +he_wh: {Cr.Cir.eval(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2))), s1)
    == Some{U32.and(Bool.to_u32(U32.is_eq(Bool.to_u32(U32.is_ne(Mc.Img.quan(p), 0)), Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)))), Bool.to_u32(U32.is_eq(Mc.Img.quan(p), 2)))} : Maybe<&2, U32>},
  +hrw1: {Lg.Reg(s1, Mc.R.wok()) == Some{Bool.to_u32(U32.is_eq(Bool.to_u32(U32.is_ne(Mc.Img.quan(p), 0)), Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))} : Maybe<&2, U32>},
  +hrx1: {Lg.Reg(s1, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry1: {Lg.Reg(s1, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hH1: {Hp.H(x, s1, Lr, [Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([
    Mc.M.set(Mc.R.wok(), Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)))),
    Mc.M.when(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2))),
      Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.y()), Mc.F.data()))),
    Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
      Mc.M.one(Mc.R.y()), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.copy(Mc.R.n(), Mc.R.z()),
      Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
    sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AM.need(El.Quan.binds(p, q, a), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})),
    Mv.Halt(A.AM.need(El.Quan.binds(p, q, a), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}))):
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      cl.lam_case_run(x, st, s0, Bk.Quan.Q0{}, f, Bk.Quan.Q0{}, a, fs, sr, s1, Lr, cx, cy, {==}, es1, iv, eterm, ef1, ef_1, enx_1, hlr, hstat_1, lt_w, he_w0, he_wh, hrw1, hrx1, hry1, hH1)
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      cl.lam_case_halt(x, st, s0, Bk.Quan.Q0{}, f, Bk.Quan.Q1{}, a, fs, sr, s1, {==}, es1, lt_w, he_w0, he_wh, hrw1)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      cl.lam_case_halt(x, st, s0, Bk.Quan.Q0{}, f, Bk.Quan.Q2{}, a, fs, sr, s1, {==}, es1, lt_w, he_w0, he_wh, hrw1)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      cl.lam_case_halt(x, st, s0, Bk.Quan.Q1{}, f, Bk.Quan.Q0{}, a, fs, sr, s1, {==}, es1, lt_w, he_w0, he_wh, hrw1)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      cl.lam_case_run(x, st, s0, Bk.Quan.Q1{}, f, Bk.Quan.Q1{}, a, fs, sr, s1, Lr, cx, cy, {==}, es1, iv, eterm, ef1, ef_1, enx_1, hlr, hstat_1, lt_w, he_w0, he_wh, hrw1, hrx1, hry1, hH1)
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      cl.lam_case_run(x, st, s0, Bk.Quan.Q1{}, f, Bk.Quan.Q2{}, a, fs, sr, s1, Lr, cx, cy, {==}, es1, iv, eterm, ef1, ef_1, enx_1, hlr, hstat_1, lt_w, he_w0, he_wh, hrw1, hrx1, hry1, hH1)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      cl.lam_case_halt(x, st, s0, Bk.Quan.Q2{}, f, Bk.Quan.Q0{}, a, fs, sr, s1, {==}, es1, lt_w, he_w0, he_wh, hrw1)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      cl.lam_case_q2(x, st, s0, f, Bk.Quan.Q1{}, a, fs, sr, s1, Lr, cx, cy, {==}, es1, iv, eterm, ef1, ef_1, enx_1, hlr, hstat_1, hn, lt_w, he_w0, he_wh, hrx1, hry1, hH1)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      cl.lam_case_q2(x, st, s0, f, Bk.Quan.Q2{}, a, fs, sr, s1, Lr, cx, cy, {==}, es1, iv, eterm, ef1, ef_1, enx_1, hlr, hstat_1, hn, lt_w, he_w0, he_wh, hrx1, hry1, hH1)

def cl.lam_when_branch(+p: Bk.Quan, +q: Bk.Quan, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +f: Bk.Term, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Lam{p, f}, a}) : Bk.Term},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([
    Mc.M.set(Mc.R.wok(), Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)))),
    Mc.M.when(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2))),
      Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.y()), Mc.F.data()))),
    Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
      Mc.M.one(Mc.R.y()), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.copy(Mc.R.n(), Mc.R.z()),
      Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
    sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AM.need(El.Quan.binds(p, q, a), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})),
    Mv.Halt(A.AM.need(El.Quan.binds(p, q, a), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}))):
  +pv = Mc.Img.quan(p)
  +qv = Mc.Img.quan(q)
  +w0 = Bool.to_u32(U32.is_eq(Bool.to_u32(U32.is_ne(pv, 0)), Bool.to_u32(U32.is_ne(qv, 0))))
  +hfix = cl.h_fix(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}, Hp.Rt{cy, 0n, a}], fs, [], hHr)
  +hn = cl.fix_nregs(x, sr, hfix)
  +lt_w = cl.reg_lt(x, sr, Mc.R.wok(), hfix, {==})
  +hcx_cell = cl.rt_head_elim(x, sr, Lr, cx, 0n, Bk.Term.Lam{p, f}, [Hp.Rt{cy, 0n, a}], fs, [], hHr, {Lg.St.is_cell(sr, cx) == True{} : Bool}, +hc => +_ => +_ => +_ => hc)
  +eqx = cl.lam_q_eq(x, sr, Lr, cx, p, f, [Hp.Rt{cy, 0n, a}], fs, [], hHr)
  +he_qx = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.q(Mc.M.g(Mc.R.x())), sr), Some{Hp.Qn(Lg.St.cells(sr), cx)}, Some{pv},
    cl.eval_q(Mc.M.g(Mc.R.x()), sr, cx, hrx, hcx_cell), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Qn(Lg.St.cells(sr), cx), pv, eqx))
  +he_w0 = cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), sr,
    Bool.to_u32(U32.is_ne(pv, 0)), Bool.to_u32(U32.is_ne(qv, 0)),
    cl.eval_op(Wa.Wasm.Op.ne{}, Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0), sr, pv, 0, he_qx, {==}),
    cl.eval_op(Wa.Wasm.Op.ne{}, Mc.M.g(Mc.R.q()), Mc.M.c(0), sr, qv, 0, hrq, {==}))
  +s1 = Lg.St.set(sr, Mc.R.wok(), w0)
  +hH1 = Hp.h.set(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}, Hp.Rt{cy, 0n, a}], fs, [], Mc.R.wok(), w0, hHr, {==})
  +hrw1 = cl.reg_set_eq(sr, Mc.R.wok(), w0, lt_w)
  +hrx1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.x()), Lg.Reg(sr, Mc.R.x()), Some{cx}, cl.reg_set_ne(sr, Mc.R.wok(), w0, Mc.R.x(), lt_w, {==}), hrx)
  +hry1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.y()), Lg.Reg(sr, Mc.R.y()), Some{cy}, cl.reg_set_ne(sr, Mc.R.wok(), w0, Mc.R.y(), lt_w, {==}), hry)
  +hcx_cell1 = {(%Equal.sym(Bool, Lg.St.is_cell(s1, cx), Lg.St.is_cell(sr, cx), cl.st_is_cell_set(sr, Mc.R.wok(), w0, cx)) : {_ == True{} : Bool}; hcx_cell) : {Lg.St.is_cell(s1, cx) == True{} : Bool}}
  +he_qx1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.q(Mc.M.g(Mc.R.x())), s1), Some{Hp.Qn(Lg.St.cells(s1), cx)}, Some{pv},
    cl.eval_q(Mc.M.g(Mc.R.x()), s1, cx, hrx1, hcx_cell1),
    Equal.trans(Maybe<&2, U32>, Some{Hp.Qn(Lg.St.cells(s1), cx)}, Some{Hp.Qn(Lg.St.cells(sr), cx)}, Some{pv},
      Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Qn(z, cx)}, Lg.St.cells(s1), Lg.St.cells(sr), Lg.cells.set(sr, Mc.R.wok(), w0)),
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Qn(Lg.St.cells(sr), cx), pv, eqx)))
  +he_wh = cl.eval_op(Wa.Wasm.Op.and{}, Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2)), s1,
    w0, Bool.to_u32(U32.is_eq(pv, 2)), hrw1, cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2), s1, pv, 2, he_qx1, {==}))
  +ef_1 = Equal.trans(U32, Lg.St.first(s1), Lg.St.first(sr), Lg.St.first(st), cl.st_first_set(sr, Mc.R.wok(), w0), efr)
  +enx_1 = Equal.trans(U32, Lg.St.next(s1), Lg.St.next(sr), Lg.St.next(st), Lg.next.set(sr, Mc.R.wok(), w0), enxr)
  +hstat_1 = {(%Equal.sym(Nat, Me.Stat(s1), Me.Stat(sr), cl.st_stat_set(sr, Mc.R.wok(), w0)) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}; hstatr) : {Nat.is_le(Me.Stat(s1), Me.Stat(st)) == True{} : Bool}}
  cl.lam_when_dispatch(p, q, x, st, s0, f, a, fs, sr, s1, Lr, cx, cy, iv, eterm, ef1, ef_1, enx_1, hlr, hstat_1, hn, lt_w, {==}, he_w0, he_wh, hrw1, hrx1, hry1, hH1)

def cl.redex_lam(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +p: Bk.Quan, +f: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +eterm: {A.AS.term(s0) == A.AF.plugs(fs, Bk.Term.App{q, Bk.Term.Lam{p, f}, a}) : Bk.Term},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Lam{p, f}}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.redex(), sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AM.need(El.Quan.binds(p, q, a), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})),
    Mv.Halt(A.AM.need(El.Quan.binds(p, q, a), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs}))):
  +o = A.AM.need(El.Quan.binds(p, q, a), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})
  +bud = Me.Budget(x, st, s0)
  cl.rt_head_elim(x, sr, Lr, cx, 0n, Bk.Term.Lam{p, f}, [Hp.Rt{cy, 0n, a}], fs, [], hHr,
    Lg.Tot(Mc.M.redex(), sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
    +hcell => +eat => +_ => +_ =>
      +etg = Hp.view.tag(U32.to_nat(Lg.St.next(sr)), x, Lg.St.cells(sr), cx, 0n, Bk.Term.Lam{p, f}, eat)
      +he_tg = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.x())), sr), Some{Hp.Tg(Lg.St.cells(sr), cx)}, Some{Mc.T.lam()},
        cl.eval_tag(Mc.M.g(Mc.R.x()), sr, cx, hrx, hcell), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(sr), cx), Mc.T.lam(), etg))
      +he_eq = cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lam()), sr, Mc.T.lam(), Mc.T.lam(), he_tg, {==})
      cl.tot_if_t(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lam())),
        Mc.M.do([
          Mc.M.set(Mc.R.wok(), Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)))),
          Mc.M.when(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2))),
            Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.y()), Mc.F.data()))),
          Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
            Mc.M.one(Mc.R.y()), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.copy(Mc.R.n(), Mc.R.z()),
            Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.prj())),
          Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()))), Mc.M.do([
            Mc.M.set(Mc.R.p(), Mc.M.q(Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
            Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
            Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
            Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
              Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
            Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
            Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.mat())),
          Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))),
            Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.do([
              Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
            Mc.M.do([
              Mc.M.set(Mc.R.n(), Mc.M.f(4n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()),
              Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
              Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))),
        Mc.M.do([
          Mc.M.inc(Mc.R.y()),
          Mc.M.make(Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.q()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))))),
            Mc.M.g(Mc.R.y()), Mc.M.c(0), Mc.M.c(0)),
          Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.c(0)), Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())),
          Mc.M.while(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.app())), Mc.M.do([
            Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))), Mc.M.inc(Mc.R.t1()),
            Mc.M.make(Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(Mc.R.wh())),
              Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))), Mc.M.g(Mc.R.t1()), Mc.M.c(0), Mc.M.c(0)),
            Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wargs())), Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wh(), Mc.M.f(2n, Mc.M.g(Mc.R.wh())))])),
          Mc.M.need(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.ref())), Mc.M.do([
            Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wh()))),
            Mc.M.need(Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)),
              Mc.M.call(
                Mc.M.do([
                  Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.header(Mc.T.app(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())),
                    Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.y()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
                  Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
                Mc.M.do([Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x())])))]))]))),
        sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), 1, he_eq, {==},
        cl.lam_when_branch(p, q, x, st, s0, f, a, fs, sr, Lr, cx, cy, iv, eterm, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr)))

# =============================================================================
# Section 6b: Shared Ev, exact inc, redex skip helpers, and M.redex Prj case
# =============================================================================

def cl.ev_op(+o: Wa.Wasm.Op, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ws: List<&2, Nat>,
  +av: U32, +bv: U32,
  +ha: {R.Ev(a, x, st, L, ws) == Some{av} : Maybe<&2, U32>},
  +hb: {R.Ev(b, x, st, L, ws) == Some{bv} : Maybe<&2, U32>}) ->
  {R.Ev(Cr.Cir.Expr.op{o, a, b}, x, st, L, ws) == Some{Wa.Wasm.op(o, av, bv)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, R.Ev(a, x, st, L, ws), Some{av}, ha) :
    {Cr.Cir.eval.op(o, _, R.Ev(b, x, st, L, ws)) == Some{Wa.Wasm.op(o, av, bv)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, R.Ev(b, x, st, L, ws), Some{bv}, hb) :
    {Cr.Cir.eval.op(o, Some{av}, _) == Some{Wa.Wasm.op(o, av, bv)} : Maybe<&2, U32>}
  {==}

def cl.ev_get(+r: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ws: List<&2, Nat>, +v: U32,
  +hnw: {K.Has(ws, r) == False{} : Bool},
  +hr: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {R.Ev(Cr.Cir.Expr.get{r}, x, st, L, ws) == Some{v} : Maybe<&2, U32>}:
  %Equal.sym(Bool, K.Has(ws, r), False{}, hnw) : {Bool.pick(Maybe<&2, U32>, _, None{}, Lg.Reg(st, r)) == Some{v} : Maybe<&2, U32>}
  hr

def cl.ev_field(+k: Nat, +c: Cr.Cir.Expr, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ws: List<&2, Nat>, +i: U32,
  +hc: {R.Ev(c, x, st, L, ws) == Some{i} : Maybe<&2, U32>},
  +hin: {Hp.V.in(x, st, L, i) == True{} : Bool}) ->
  {R.Ev(Cr.Cir.Expr.field{k, c}, x, st, L, ws) == Some{Hp.Fd(k, Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, R.Ev(c, x, st, L, ws), Some{i}, hc) :
    {R.Ev.field(k, _, x, st, L) == Some{Hp.Fd(k, Lg.St.cells(st), i)} : Maybe<&2, U32>}
  %Equal.sym(Bool, Hp.V.in(x, st, L, i), True{}, hin) :
    {Bool.pick(Maybe<&2, U32>, _, Some{Hp.Fd(k, Lg.St.cells(st), i)}, None{}) == Some{Hp.Fd(k, Lg.St.cells(st), i)} : Maybe<&2, U32>}
  {==}

def cl.ev_shl6(q: Bk.Quan) -> {Wa.Wasm.op(Wa.Wasm.Op.shl{}, Mc.Img.quan(q), 6) == U32.shln(Mc.Img.quan(q), 6n) : U32}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

def cl.ev_fld_u32(r: Bk.Quan, q: Bk.Quan) ->
  {U32.or(U32.and(Mc.Img.quan(q), U32.sub(0, Bool.to_u32(U32.is_eq(Mc.Img.quan(r), 1)))),
    U32.and(Mc.Img.quan(r), U32.sub(Bool.to_u32(U32.is_eq(Mc.Img.quan(r), 1)), 1))) == Mc.Img.quan(El.Quan.fld(r, q)) : U32}:
  match r q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q0{} Bk.Quan.Q2{}: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}: {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}: {==}

def cl.ev_live_known(r: Bk.Quan) ->
  {U32.and(Mc.F.known(), U32.sub(0, Bool.to_u32(U32.is_ne(Mc.Img.quan(r), 0)))) == Bool.pick(U32, El.Quan.live(r), Mc.F.known(), 0) : U32}:
  match r:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

def cl.ev_header_q(+k: U32, +qe: Cr.Cir.Expr, +fle: Cr.Cir.Expr, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ws: List<&2, Nat>,
  +q: Bk.Quan, +flv: U32,
  +hq: {R.Ev(qe, x, st, L, ws) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hfl: {R.Ev(fle, x, st, L, ws) == Some{flv} : Maybe<&2, U32>}) ->
  {R.Ev(Mc.M.header(k, qe, fle), x, st, L, ws) == Some{U32.or(U32.or(k, U32.shln(Mc.Img.quan(q), 6n)), flv)} : Maybe<&2, U32>}:
  +hsh = Equal.trans(Maybe<&2, U32>, R.Ev(Mc.M.shl(qe, Mc.M.c(6)), x, st, L, ws),
    Some{Wa.Wasm.op(Wa.Wasm.Op.shl{}, Mc.Img.quan(q), 6)}, Some{U32.shln(Mc.Img.quan(q), 6n)},
    cl.ev_op(Wa.Wasm.Op.shl{}, qe, Mc.M.c(6), x, st, L, ws, Mc.Img.quan(q), 6, hq, {==}),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Wa.Wasm.op(Wa.Wasm.Op.shl{}, Mc.Img.quan(q), 6), U32.shln(Mc.Img.quan(q), 6n), cl.ev_shl6(q)))
  +ho1 = cl.ev_op(Wa.Wasm.Op.or{}, Mc.M.c(k), Mc.M.shl(qe, Mc.M.c(6)), x, st, L, ws, k, U32.shln(Mc.Img.quan(q), 6n), {==}, hsh)
  cl.ev_op(Wa.Wasm.Op.or{}, Mc.M.or(Mc.M.c(k), Mc.M.shl(qe, Mc.M.c(6))), fle, x, st, L, ws, U32.or(k, U32.shln(Mc.Img.quan(q), 6n)), flv, ho1, hfl)

def cl.evs_3(+e1: Cr.Cir.Expr, +e2: Cr.Cir.Expr, +e3: Cr.Cir.Expr, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ws: List<&2, Nat>,
  +v1: U32, +v2: U32, +v3: U32,
  +h1: {R.Ev(e1, x, st, L, ws) == Some{v1} : Maybe<&2, U32>},
  +h2: {R.Ev(e2, x, st, L, ws) == Some{v2} : Maybe<&2, U32>},
  +h3: {R.Ev(e3, x, st, L, ws) == Some{v3} : Maybe<&2, U32>}) ->
  {R.Evs([e1, e2, e3], x, st, L, ws) == Some{[v1, v2, v3]} : Maybe<&2, List<&2, U32>>}:
  %Equal.sym(Maybe<&2, U32>, R.Ev(e1, x, st, L, ws), Some{v1}, h1) :
    {R.Evs.con(_, R.Evs.con(R.Ev(e2, x, st, L, ws), R.Evs.con(R.Ev(e3, x, st, L, ws), Some{[]}))) == Some{[v1, v2, v3]} : Maybe<&2, List<&2, U32>>}
  %Equal.sym(Maybe<&2, U32>, R.Ev(e2, x, st, L, ws), Some{v2}, h2) :
    {R.Evs.con(Some{v1}, R.Evs.con(_, R.Evs.con(R.Ev(e3, x, st, L, ws), Some{[]}))) == Some{[v1, v2, v3]} : Maybe<&2, List<&2, U32>>}
  %Equal.sym(Maybe<&2, U32>, R.Ev(e3, x, st, L, ws), Some{v3}, h3) :
    {R.Evs.con(Some{v1}, R.Evs.con(Some{v2}, R.Evs.con(_, Some{[]}))) == Some{[v1, v2, v3]} : Maybe<&2, List<&2, U32>>}
  {==}

def cl.evs_4(+e1: Cr.Cir.Expr, +e2: Cr.Cir.Expr, +e3: Cr.Cir.Expr, +e4: Cr.Cir.Expr,
  +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +ws: List<&2, Nat>,
  +v1: U32, +v2: U32, +v3: U32, +v4: U32,
  +h1: {R.Ev(e1, x, st, L, ws) == Some{v1} : Maybe<&2, U32>},
  +h2: {R.Ev(e2, x, st, L, ws) == Some{v2} : Maybe<&2, U32>},
  +h3: {R.Ev(e3, x, st, L, ws) == Some{v3} : Maybe<&2, U32>},
  +h4: {R.Ev(e4, x, st, L, ws) == Some{v4} : Maybe<&2, U32>}) ->
  {R.Evs([e1, e2, e3, e4], x, st, L, ws) == Some{[v1, v2, v3, v4]} : Maybe<&2, List<&2, U32>>}:
  %Equal.sym(Maybe<&2, U32>, R.Ev(e1, x, st, L, ws), Some{v1}, h1) :
    {R.Evs.con(_, R.Evs.con(R.Ev(e2, x, st, L, ws), R.Evs.con(R.Ev(e3, x, st, L, ws), R.Evs.con(R.Ev(e4, x, st, L, ws), Some{[]})))) == Some{[v1, v2, v3, v4]} : Maybe<&2, List<&2, U32>>}
  %Equal.sym(Maybe<&2, U32>, R.Ev(e2, x, st, L, ws), Some{v2}, h2) :
    {R.Evs.con(Some{v1}, R.Evs.con(_, R.Evs.con(R.Ev(e3, x, st, L, ws), R.Evs.con(R.Ev(e4, x, st, L, ws), Some{[]})))) == Some{[v1, v2, v3, v4]} : Maybe<&2, List<&2, U32>>}
  %Equal.sym(Maybe<&2, U32>, R.Ev(e3, x, st, L, ws), Some{v3}, h3) :
    {R.Evs.con(Some{v1}, R.Evs.con(Some{v2}, R.Evs.con(_, R.Evs.con(R.Ev(e4, x, st, L, ws), Some{[]})))) == Some{[v1, v2, v3, v4]} : Maybe<&2, List<&2, U32>>}
  %Equal.sym(Maybe<&2, U32>, R.Ev(e4, x, st, L, ws), Some{v4}, h4) :
    {R.Evs.con(Some{v1}, R.Evs.con(Some{v2}, R.Evs.con(Some{v3}, R.Evs.con(_, Some{[]})))) == Some{[v1, v2, v3, v4]} : Maybe<&2, List<&2, U32>>}
  {==}

def cl.out_is_next(o: Cr.Cir.Out) -> Type:
  match o:
    case Cr.Cir.Out.next{_}: Unit
    case _: Empty

def cl.ok_both(o: Cr.Cir.Out, +lim: Nat, -Q1: Cr.Cir.State -> Type, -Q2: Cr.Cir.State -> Type,
  ok1: Lg.Ok(o, lim, 0n, Q1, Lg.No),
  a2: Or({o == Cr.Cir.Out.not_done{} : Cr.Cir.Out}, Lg.Ok(o, lim, 0n, Q2, Lg.No))) ->
  Lg.Ok(o, lim, 0n, u => Q1(u) & Q2(u), Lg.No):
  match o:
    case Cr.Cir.Out.next{u}:
      match a2:
        case Inl{e}: Empty.absurd(Q1(u) & Q2(u), (%e : cl.out_is_next(_); Unit{}))
        case Inr{q2}: (ok1, q2)
    case Cr.Cir.Out.halt{_, _}: Empty.absurd(Empty, ok1)
    case Cr.Cir.Out.out_of_memory{}: ok1
    case Cr.Cir.Out.trap{}: Empty.absurd(Empty, ok1)
    case Cr.Cir.Out.not_done{}: Empty.absurd(Empty, ok1)

def cl.tot_both(+s: Cr.Cir.Stmt, +st: Cr.Cir.State, -Q1: Cr.Cir.State -> Type, -Q2: Cr.Cir.State -> Type,
  t1: Lg.Tot(s, st, 0n, Q1, Lg.No), t2: Lg.Tot(s, st, 0n, Q2, Lg.No)) ->
  Lg.Tot(s, st, 0n, u => Q1(u) & Q2(u), Lg.No):
  match t1:
    case (+f1, ok1):
      (f1, cl.ok_both(Cr.Cir.exec(f1, s, st), Lg.Lim(st), Q1, Q2, ok1, Lg.tot.any(s, st, 0n, Q2, Lg.No, t2, f1)))

def cl.ex_l(-P: List<&2, U32> -> Type, -G: Type, ex: &L:List<&2, U32> -> P(L), fn: @+L: List<&2, U32> -> P(L) -> G) -> G:
  match ex:
    case (+L, p):
      fn(L, p)

def cl.tot_bind_ex(+a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b1: Nat, +b2: Nat,
  -P: Cr.Cir.State -> List<&2, U32> -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hb: {Nat.is_le(b1, b2) == True{} : Bool},
  ta: Lg.Tot(a, st, b1, u => &L:List<&2, U32> -> P(u, L), Lg.No),
  fn: @+u: Cr.Cir.State -> @+L: List<&2, U32> -> P(u, L) -> Lg.Tot(c, u, b2, Q, H)) ->
  Lg.Tot(Cr.Cir.Stmt.seq{a, c}, st, b2, Q, H):
  cl.tot_bind_dup(a, c, st, b1, b2, u => &L:List<&2, U32> -> P(u, L), Q, H, hb, ta,
    +u => ex => cl.ex_l(L => P(u, L), Lg.Tot(c, u, b2, Q, H), ex, +L => p => fn(u, L, p)))

def cl.tot_bind_pr(+a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b1: Nat, +b2: Nat,
  -P1: Cr.Cir.State -> Type, -P2: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hb: {Nat.is_le(b1, b2) == True{} : Bool},
  ta: Lg.Tot(a, st, b1, u => P1(u) & P2(u), Lg.No),
  fn: @+u: Cr.Cir.State -> P1(u) -> P2(u) -> Lg.Tot(c, u, b2, Q, H)) ->
  Lg.Tot(Cr.Cir.Stmt.seq{a, c}, st, b2, Q, H):
  cl.tot_bind_dup(a, c, st, b1, b2, u => P1(u) & P2(u), Q, H, hb, ta,
    +u => pr => cl.pair_elim(P1(u), P2(u), Lg.Tot(c, u, b2, Q, H), pr, p1 => p2 => fn(u, p1, p2)))

def cl.inc_st(+st: Cr.Cir.State, +c: U32) -> Cr.Cir.State:
  Bool.pick(Cr.Cir.State, U32.is_zero(c) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), st,
    Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)))

def cl.inc_st_tot(+r: Nat, +st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hnz: {U32.is_zero(c) == False{} : Bool}) ->
  Lg.Tot(Mc.M.inc(r), st, 0n, u => {u == cl.inc_st(st, c) : Cr.Cir.State}, Lg.No):
  +fl = Hp.Fl(Lg.St.cells(st), c, Mc.F.static())
  +he_ne = cl.eval_op(Wa.Wasm.Op.ne{}, Mc.M.g(r), Mc.M.c(0), st, c, 0, hr, {==})
  +hne1 = Equal.trans(Bool, U32.is_ne(c, 0), Bool.not(U32.is_zero(c)), True{},
    {==}, Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_zero(c), False{}, hnz))
  +he_ne1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.g(r), Mc.M.c(0)), st), Some{Bool.to_u32(U32.is_ne(c, 0))}, Some{1},
    he_ne, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_ne(c, 0), True{}, hne1))
  +he_fl = cl.eval_flag(Mc.M.g(r), Mc.F.static(), st, c, hr, hc)
  +he_not = cl.eval_eqz(Mc.M.flag(Mc.M.g(r), Mc.F.static()), st, Bool.to_u32(fl), he_fl)
  cl.tot_if_t(Mc.M.ne(Mc.M.g(r), Mc.M.c(0)),
    Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))),
    Cr.Cir.Stmt.nop{}, st, 0n, u => {u == cl.inc_st(st, c) : Cr.Cir.State}, Lg.No, 1, he_ne1, {==},
    K.bool.case(fl, Lg.Tot(Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
        Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st, 0n, u => {u == cl.inc_st(st, c) : Cr.Cir.State}, Lg.No),
      ht =>
        +he_n0 = {(%ht : {Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st) == Some{Bool.to_u32(U32.is_zero(Bool.to_u32(_)))} : Maybe<&2, U32>}; he_not) :
          {Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st) == Some{0} : Maybe<&2, U32>}}
        +einc = {(%Equal.sym(Bool, U32.is_zero(c), False{}, hnz) : {st == Bool.pick(Cr.Cir.State, _ || fl, st, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))) : Cr.Cir.State};
          (%Equal.sym(Bool, fl, True{}, ht) : {st == Bool.pick(Cr.Cir.State, False{} || _, st, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))) : Cr.Cir.State}; {==})) :
          {st == cl.inc_st(st, c) : Cr.Cir.State}}
        cl.tot_if_f(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), Cr.Cir.Stmt.nop{},
          st, 0n, u => {u == cl.inc_st(st, c) : Cr.Cir.State}, Lg.No, 0, he_n0, {==},
          cl.tot_nop(st, 0n, u => {u == cl.inc_st(st, c) : Cr.Cir.State}, Lg.No, einc)),
      hf =>
        +he_n1 = {(%hf : {Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st) == Some{Bool.to_u32(U32.is_zero(Bool.to_u32(_)))} : Maybe<&2, U32>}; he_not) :
          {Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st) == Some{1} : Maybe<&2, U32>}}
        +he_add = cl.eval_op(Wa.Wasm.Op.add{}, Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1), st, Hp.Fd(1n, Lg.St.cells(st), c), 1,
          cl.eval_field(1n, Mc.M.g(r), st, c, hr, hc), {==})
        +einc = {(%Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
            {Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)) == Bool.pick(Cr.Cir.State, _ || fl, st, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))) : Cr.Cir.State};
          (%Equal.sym(Bool, fl, False{}, hf) :
            {Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)) == Bool.pick(Cr.Cir.State, False{} || _, st, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))) : Cr.Cir.State}; {==})) :
          {Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)) == cl.inc_st(st, c) : Cr.Cir.State}}
        cl.tot_if_t(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), Cr.Cir.Stmt.nop{},
          st, 0n, u => {u == cl.inc_st(st, c) : Cr.Cir.State}, Lg.No, 1, he_n1, {==},
          cl.tot_store(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)), st, 0n,
            u => {u == cl.inc_st(st, c) : Cr.Cir.State}, Lg.No, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1), hr, he_add, hc, einc))))

def cl.inc_st_same(+st: Cr.Cir.State, +c: U32, +q: U32) ->
  {Hp.V.same(Lg.St.cells(st), Lg.St.cells(cl.inc_st(st, c)), q) == True{} : Bool}:
  K.bool.case(U32.is_zero(c) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()),
    {Hp.V.same(Lg.St.cells(st), Lg.St.cells(cl.inc_st(st, c)), q) == True{} : Bool},
    ht =>
      %Equal.sym(Bool, U32.is_zero(c) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), True{}, ht) :
        {Hp.V.same(Lg.St.cells(st), Lg.St.cells(Bool.pick(Cr.Cir.State, _, st, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)))), q) == True{} : Bool}
      K.bool.and_i(U32.is_eq(Hp.Fd(0n, Lg.St.cells(st), q), Hp.Fd(0n, Lg.St.cells(st), q)) && U32.is_eq(Hp.Fd(2n, Lg.St.cells(st), q), Hp.Fd(2n, Lg.St.cells(st), q)) &&
        U32.is_eq(Hp.Fd(3n, Lg.St.cells(st), q), Hp.Fd(3n, Lg.St.cells(st), q)), U32.is_eq(Hp.Fd(4n, Lg.St.cells(st), q), Hp.Fd(4n, Lg.St.cells(st), q)),
        K.bool.and_i(U32.is_eq(Hp.Fd(0n, Lg.St.cells(st), q), Hp.Fd(0n, Lg.St.cells(st), q)) && U32.is_eq(Hp.Fd(2n, Lg.St.cells(st), q), Hp.Fd(2n, Lg.St.cells(st), q)),
          U32.is_eq(Hp.Fd(3n, Lg.St.cells(st), q), Hp.Fd(3n, Lg.St.cells(st), q)),
          K.bool.and_i(U32.is_eq(Hp.Fd(0n, Lg.St.cells(st), q), Hp.Fd(0n, Lg.St.cells(st), q)), U32.is_eq(Hp.Fd(2n, Lg.St.cells(st), q), Hp.Fd(2n, Lg.St.cells(st), q)),
            cl.u32_eq_refl(Hp.Fd(0n, Lg.St.cells(st), q)), cl.u32_eq_refl(Hp.Fd(2n, Lg.St.cells(st), q))),
          cl.u32_eq_refl(Hp.Fd(3n, Lg.St.cells(st), q))),
        cl.u32_eq_refl(Hp.Fd(4n, Lg.St.cells(st), q))),
    hf =>
      %Equal.sym(Bool, U32.is_zero(c) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), False{}, hf) :
        {Hp.V.same(Lg.St.cells(st), Lg.St.cells(Bool.pick(Cr.Cir.State, _, st, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)))), q) == True{} : Bool}
      +v = U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)
      +h1 = K.bool.and_l(Hp.V.same(Lg.St.cells(st), Cr.Cir.Cells.set(Lg.St.cells(st), c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(st), c), v)), q),
        True{}, Hp.agree.store1([q], Lg.St.cells(st), c, v))
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(Lg.St.store(st, 1n, c, v)),
        Cr.Cir.Cells.set(Lg.St.cells(st), c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(st), c), v)),
        cl.store_cells_eq(st, 1n, c, v)) : {Hp.V.same(Lg.St.cells(st), _, q) == True{} : Bool}
      h1)

def cl.v_in_is_cell(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +c: U32, +hH: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}, +hin: {Hp.V.in(x, st, L, c) == True{} : Bool}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  +hroom = cl.h_room(x, st, L, rs, fs, chs, hH)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +efi = cl.fix_fi(x, st, hfix)
  +eim = cl.fix_im(x, st, hfix)
  cl.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {Lg.St.is_cell(st, c) == True{} : Bool}, hin,
    +hm =>
      cl.part_elim(x, st, L, hpart, {Lg.St.is_cell(st, c) == True{} : Bool},
        +F => +_ => +_ => +hown => +_ =>
          +hco = cl.all_own_mem(List.append(&2, U32, L, F), x, st, c, hown, cl.mem_app_l(L, F, c, hm))
          +hco2 = {(%efi : {U32.is_le(_, c) && U32.is_lt(c, Lg.St.next(st)) == True{} : Bool}; hco) :
            {U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)) == True{} : Bool}}
          K.bool.or_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)), U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)), hco2)),
    +hi =>
      +hi1 = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), hi)
      +hi2 = {(%eim : {Bool.not(U32.is_zero(c)) && U32.is_le(c, _) == True{} : Bool}; hi1) :
        {Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)) == True{} : Bool}}
      K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)), U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)), hi2))

def cl.v_at_nz(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {U32.is_zero(c) == False{} : Bool}:
  match g:
    case 0n:
      Empty.absurd({U32.is_zero(c) == False{} : Bool}, (%h : K.maybe.T(Bk.Term, _); Unit{}))
    case 1n++f:
      K.bool.case(U32.is_zero(c), {U32.is_zero(c) == False{} : Bool},
        ht =>
          +hnone = {(%ht : {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
            e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e)), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}; h) :
            {None{} == Some{t} : Maybe<&2, Bk.Term>}}
          Empty.absurd({U32.is_zero(c) == False{} : Bool}, (%hnone : K.maybe.T(Bk.Term, _); Unit{})),
        hf => hf)

# Redex skip helpers (reused by Prj, Mat, Call)

def cl.redex_skip_lam(+sr: Cr.Cir.State, +bud: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +cx: U32, +tg: U32,
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hcell: {Lg.St.is_cell(sr, cx) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(sr), cx) == tg : U32},
  +hne: {U32.is_eq(tg, Mc.T.lam()) == False{} : Bool},
  trest: Lg.Tot(
    Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.prj())),
      Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()))), Mc.M.do([
        Mc.M.set(Mc.R.p(), Mc.M.q(Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
        Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
        Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
        Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
          Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
        Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
        Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
    Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.mat())),
      Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))),
        Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.do([
          Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
          Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        Mc.M.do([
          Mc.M.set(Mc.R.n(), Mc.M.f(4n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()),
          Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
          Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))),
    Mc.M.do([
      Mc.M.inc(Mc.R.y()),
      Mc.M.make(Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.q()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))))),
        Mc.M.g(Mc.R.y()), Mc.M.c(0), Mc.M.c(0)),
      Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.c(0)), Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())),
      Mc.M.while(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.app())), Mc.M.do([
        Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))), Mc.M.inc(Mc.R.t1()),
        Mc.M.make(Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(Mc.R.wh())),
          Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))), Mc.M.g(Mc.R.t1()), Mc.M.c(0), Mc.M.c(0)),
        Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wargs())), Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wh(), Mc.M.f(2n, Mc.M.g(Mc.R.wh())))])),
      Mc.M.need(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.ref())), Mc.M.do([
        Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wh()))),
        Mc.M.need(Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)),
          Mc.M.call(
            Mc.M.do([
              Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.header(Mc.T.app(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())),
                Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.y()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
            Mc.M.do([Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x())])))]))])))
    , sr, bud, Q, H)) -> Lg.Tot(Mc.M.redex(), sr, bud, Q, H):
  +he_tg = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.x())), sr), Some{Hp.Tg(Lg.St.cells(sr), cx)}, Some{tg},
    cl.eval_tag(Mc.M.g(Mc.R.x()), sr, cx, hrx, hcell), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(sr), cx), tg, etg))
  +he_eq = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lam())), sr),
    Some{Bool.to_u32(U32.is_eq(tg, Mc.T.lam()))}, Some{0},
    cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lam()), sr, tg, Mc.T.lam(), he_tg, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(tg, Mc.T.lam()), False{}, hne))
  cl.tot_if_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lam())),
    Mc.M.do([
      Mc.M.set(Mc.R.wok(), Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)))),
      Mc.M.when(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.x())), Mc.M.c(2))),
        Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.y()), Mc.F.data()))),
      Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
        Mc.M.one(Mc.R.y()), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.copy(Mc.R.n(), Mc.R.z()),
        Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
    Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.prj())),
      Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()))), Mc.M.do([
        Mc.M.set(Mc.R.p(), Mc.M.q(Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
        Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
        Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
        Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
          Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
        Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
        Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
    Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.mat())),
      Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))),
        Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.do([
          Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
          Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        Mc.M.do([
          Mc.M.set(Mc.R.n(), Mc.M.f(4n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()),
          Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
          Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))),
    Mc.M.do([
      Mc.M.inc(Mc.R.y()),
      Mc.M.make(Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.q()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))))),
        Mc.M.g(Mc.R.y()), Mc.M.c(0), Mc.M.c(0)),
      Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.c(0)), Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())),
      Mc.M.while(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.app())), Mc.M.do([
        Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))), Mc.M.inc(Mc.R.t1()),
        Mc.M.make(Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(Mc.R.wh())),
          Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))), Mc.M.g(Mc.R.t1()), Mc.M.c(0), Mc.M.c(0)),
        Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wargs())), Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wh(), Mc.M.f(2n, Mc.M.g(Mc.R.wh())))])),
      Mc.M.need(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.ref())), Mc.M.do([
        Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wh()))),
        Mc.M.need(Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)),
          Mc.M.call(
            Mc.M.do([
              Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.header(Mc.T.app(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())),
                Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.y()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
            Mc.M.do([Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x())])))]))])))
    , sr, bud, Q, H, 0, he_eq, {==}, trest)

def cl.redex_skip_prj(+sr: Cr.Cir.State, +bud: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +cx: U32, +tg: U32,
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hcell: {Lg.St.is_cell(sr, cx) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(sr), cx) == tg : U32},
  +hne1: {U32.is_eq(tg, Mc.T.lam()) == False{} : Bool},
  +hne2: {U32.is_eq(tg, Mc.T.prj()) == False{} : Bool},
  trest: Lg.Tot(
    Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.mat())),
      Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))),
        Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.do([
          Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
          Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        Mc.M.do([
          Mc.M.set(Mc.R.n(), Mc.M.f(4n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()),
          Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
          Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))),
    Mc.M.do([
      Mc.M.inc(Mc.R.y()),
      Mc.M.make(Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.q()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))))),
        Mc.M.g(Mc.R.y()), Mc.M.c(0), Mc.M.c(0)),
      Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.c(0)), Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())),
      Mc.M.while(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.app())), Mc.M.do([
        Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))), Mc.M.inc(Mc.R.t1()),
        Mc.M.make(Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(Mc.R.wh())),
          Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))), Mc.M.g(Mc.R.t1()), Mc.M.c(0), Mc.M.c(0)),
        Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wargs())), Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wh(), Mc.M.f(2n, Mc.M.g(Mc.R.wh())))])),
      Mc.M.need(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.ref())), Mc.M.do([
        Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wh()))),
        Mc.M.need(Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)),
          Mc.M.call(
            Mc.M.do([
              Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.header(Mc.T.app(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())),
                Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.y()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
            Mc.M.do([Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x())])))]))]))
    , sr, bud, Q, H)) -> Lg.Tot(Mc.M.redex(), sr, bud, Q, H):
  +he_tg = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.x())), sr), Some{Hp.Tg(Lg.St.cells(sr), cx)}, Some{tg},
    cl.eval_tag(Mc.M.g(Mc.R.x()), sr, cx, hrx, hcell), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(sr), cx), tg, etg))
  +he_eq = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.prj())), sr),
    Some{Bool.to_u32(U32.is_eq(tg, Mc.T.prj()))}, Some{0},
    cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.prj()), sr, tg, Mc.T.prj(), he_tg, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(tg, Mc.T.prj()), False{}, hne2))
  cl.redex_skip_lam(sr, bud, Q, H, cx, tg, hrx, hcell, etg, hne1,
    cl.tot_if_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.prj())),
      Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()))), Mc.M.do([
        Mc.M.set(Mc.R.p(), Mc.M.q(Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
        Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
        Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
        Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
          Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
        Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
        Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
    Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.mat())),
      Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))),
        Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.do([
          Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
          Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        Mc.M.do([
          Mc.M.set(Mc.R.n(), Mc.M.f(4n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()),
          Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
          Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))),
    Mc.M.do([
      Mc.M.inc(Mc.R.y()),
      Mc.M.make(Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.q()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))))),
        Mc.M.g(Mc.R.y()), Mc.M.c(0), Mc.M.c(0)),
      Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.c(0)), Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())),
      Mc.M.while(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.app())), Mc.M.do([
        Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))), Mc.M.inc(Mc.R.t1()),
        Mc.M.make(Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(Mc.R.wh())),
          Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))), Mc.M.g(Mc.R.t1()), Mc.M.c(0), Mc.M.c(0)),
        Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wargs())), Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wh(), Mc.M.f(2n, Mc.M.g(Mc.R.wh())))])),
      Mc.M.need(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.ref())), Mc.M.do([
        Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wh()))),
        Mc.M.need(Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)),
          Mc.M.call(
            Mc.M.do([
              Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.header(Mc.T.app(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())),
                Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.y()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
            Mc.M.do([Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x())])))]))]))
    , sr, bud, Q, H, 0, he_eq, {==}, trest))

def cl.redex_skip_mat(+sr: Cr.Cir.State, +bud: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +cx: U32, +tg: U32,
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hcell: {Lg.St.is_cell(sr, cx) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(sr), cx) == tg : U32},
  +hne1: {U32.is_eq(tg, Mc.T.lam()) == False{} : Bool},
  +hne2: {U32.is_eq(tg, Mc.T.prj()) == False{} : Bool},
  +hne3: {U32.is_eq(tg, Mc.T.mat()) == False{} : Bool},
  trest: Lg.Tot(
    Mc.M.do([
      Mc.M.inc(Mc.R.y()),
      Mc.M.make(Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.q()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))))),
        Mc.M.g(Mc.R.y()), Mc.M.c(0), Mc.M.c(0)),
      Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.c(0)), Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())),
      Mc.M.while(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.app())), Mc.M.do([
        Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))), Mc.M.inc(Mc.R.t1()),
        Mc.M.make(Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(Mc.R.wh())),
          Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))), Mc.M.g(Mc.R.t1()), Mc.M.c(0), Mc.M.c(0)),
        Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wargs())), Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wh(), Mc.M.f(2n, Mc.M.g(Mc.R.wh())))])),
      Mc.M.need(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.ref())), Mc.M.do([
        Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wh()))),
        Mc.M.need(Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)),
          Mc.M.call(
            Mc.M.do([
              Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.header(Mc.T.app(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())),
                Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.y()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
            Mc.M.do([Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x())])))]))])
    , sr, bud, Q, H)) -> Lg.Tot(Mc.M.redex(), sr, bud, Q, H):
  +he_tg = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.x())), sr), Some{Hp.Tg(Lg.St.cells(sr), cx)}, Some{tg},
    cl.eval_tag(Mc.M.g(Mc.R.x()), sr, cx, hrx, hcell), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(sr), cx), tg, etg))
  +he_eq = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.mat())), sr),
    Some{Bool.to_u32(U32.is_eq(tg, Mc.T.mat()))}, Some{0},
    cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.mat()), sr, tg, Mc.T.mat(), he_tg, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(tg, Mc.T.mat()), False{}, hne3))
  cl.redex_skip_prj(sr, bud, Q, H, cx, tg, hrx, hcell, etg, hne1, hne2,
    cl.tot_if_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.mat())),
      Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))),
        Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.do([
          Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
          Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        Mc.M.do([
          Mc.M.set(Mc.R.n(), Mc.M.f(4n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()),
          Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
          Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))),
    Mc.M.do([
      Mc.M.inc(Mc.R.y()),
      Mc.M.make(Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.q()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))))),
        Mc.M.g(Mc.R.y()), Mc.M.c(0), Mc.M.c(0)),
      Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.c(0)), Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())),
      Mc.M.while(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.app())), Mc.M.do([
        Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))), Mc.M.inc(Mc.R.t1()),
        Mc.M.make(Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(Mc.R.wh())),
          Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))), Mc.M.g(Mc.R.t1()), Mc.M.c(0), Mc.M.c(0)),
        Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wargs())), Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wh(), Mc.M.f(2n, Mc.M.g(Mc.R.wh())))])),
      Mc.M.need(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.ref())), Mc.M.do([
        Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wh()))),
        Mc.M.need(Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)),
          Mc.M.call(
            Mc.M.do([
              Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.header(Mc.T.app(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())),
                Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.y()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
            Mc.M.do([Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x())])))]))])
    , sr, bud, Q, H, 0, he_eq, {==}, trest))

# Prj helpers

def cl.tup_q_eq(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +cy: U32, +r: Bk.Quan, +a1: Bk.Term, +a2: Bk.Term,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hH: {Hp.H(x, st, L, Con{Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}, rs}, fs, chs) == True{} : Bool}) ->
  {Hp.Qn(Lg.St.cells(st), cy) == Mc.Img.quan(r) : U32}:
  cl.rt_head_elim(x, st, L, cy, 0n, Bk.Term.Tup{r, a1, a2}, rs, fs, chs, hH,
    {Hp.Qn(Lg.St.cells(st), cy) == Mc.Img.quan(r) : U32},
    +_ => +eat => +_ => +_ =>
      +hchk = Hp.view.chk(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), cy, 0n, Bk.Term.Tup{r, a1, a2}, eat)
      +t = {Bk.Term.Tup{r, a1, a2} : Bk.Term}
      +p1 = Bool.not(Hp.Fl(Lg.St.cells(st), cy, Mc.F.build())) && Hp.V.beq(Hp.Fl(Lg.St.cells(st), cy, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(Lg.St.cells(st), cy, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}))
      +p2 = p1 && Hp.V.q.ok(Hp.Qn(Lg.St.cells(st), cy), t)
      +p3 = p2 && Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(Lg.St.cells(st), cy)), Hp.Fd(2n, Lg.St.cells(st), cy), 0n, t)
      +p4 = p3 && Hp.V.fv.ok(Lg.St.cells(st), cy)
      cl.u32_eq_ok(Hp.Qn(Lg.St.cells(st), cy), Mc.Img.quan(r),
        K.bool.and_r(p1, Hp.V.q.ok(Hp.Qn(Lg.St.cells(st), cy), t),
          K.bool.and_l(p2, Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(Lg.St.cells(st), cy)), Hp.Fd(2n, Lg.St.cells(st), cy), 0n, t),
            K.bool.and_l(p3, Hp.V.fv.ok(Lg.St.cells(st), cy), K.bool.and_l(p4, Hp.V.st.ok(Lg.St.cells(st), cy), hchk))))))

def cl.redex_prj_after_push2(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +h: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +a1: Bk.Term, +a2: Bk.Term,
  +fs: List<&2, A.AF>, +s7: Cr.Cir.State, +L7: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef7: {Lg.St.first(s7) == Lg.St.first(st) : U32},
  +hhw7: {R.Hw(st, s7, Hp.Cx.fi(x), 2n+List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstat7: {Nat.is_le(Me.Stat(s7), Me.Stat(st)) == True{} : Bool},
  +hrx7: {Lg.Reg(s7, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry7: {Lg.Reg(s7, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hH7: {Hp.H(x, s7, L7, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}],
    Con{A.AF{A.FK.val{}, El.Quan.fld(r, q), El.Quan.live(r), a1, a1}, Con{A.AF{A.FK.val{}, q, True{}, a2, a2}, fs}}, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([
    Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s7, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, h, Con{A.AF{A.FK.val{}, El.Quan.fld(r, q), El.Quan.live(r), a1, a1}, Con{A.AF{A.FK.val{}, q, True{}, a2, a2}, fs}}}}),
    Mv.Halt(A.AO.next{A.AS{False{}, h, Con{A.AF{A.FK.val{}, El.Quan.fld(r, q), El.Quan.live(r), a1, a1}, Con{A.AF{A.FK.val{}, q, True{}, a2, a2}, fs}}}})):
  +bud = Me.Budget(x, st, s0)
  +fs2 = {Con{A.AF{A.FK.val{}, El.Quan.fld(r, q), El.Quan.live(r), a1, a1}, Con{A.AF{A.FK.val{}, q, True{}, a2, a2}, fs}} : List<&2, A.AF>}
  +o = {A.AO.next{A.AS{False{}, h, fs2}} : A.AO}
  +hfix7 = cl.h_fix(x, s7, L7, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs2, [], hH7)
  +lt_n = cl.reg_lt(x, s7, Mc.R.n(), hfix7, {==})
  +hcx_cell = cl.rt_head_elim(x, s7, L7, cx, 0n, Bk.Term.Prj{h}, [Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs2, [], hH7,
    {Lg.St.is_cell(s7, cx) == True{} : Bool}, +hc => +_ => +_ => +_ => hc)
  +cn = Hp.Fd(2n, Lg.St.cells(s7), cx)
  +he_n = cl.eval_field(2n, Mc.M.g(Mc.R.x()), s7, cx, hrx7, hcx_cell)
  +s8 = Lg.St.set(s7, Mc.R.n(), cn)
  +hH8 = Hp.h.set(x, s7, L7, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs2, [], Mc.R.n(), cn, hH7, {==})
  +hrn8 = cl.reg_set_eq(s7, Mc.R.n(), cn, lt_n)
  +hrx8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.x()), Lg.Reg(s7, Mc.R.x()), Some{cx}, cl.reg_set_ne(s7, Mc.R.n(), cn, Mc.R.x(), lt_n, {==}), hrx7)
  +hry8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.y()), Lg.Reg(s7, Mc.R.y()), Some{cy}, cl.reg_set_ne(s7, Mc.R.n(), cn, Mc.R.y(), lt_n, {==}), hry7)
  +ef8 = Equal.trans(U32, Lg.St.first(s8), Lg.St.first(s7), Lg.St.first(st), cl.st_first_set(s7, Mc.R.n(), cn), ef7)
  +hhw8 = {(%Equal.sym(U32, Lg.St.next(s8), Lg.St.next(s7), Lg.next.set(s7, Mc.R.n(), cn)) : {R.Hw(st, s7, Hp.Cx.fi(x), 2n+List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool};
    cl.hw_trans(st, s7, s8, Hp.Cx.fi(x), 2n+List.length(&2, U32, Hp.V.Live(st)), 2n+List.length(&2, U32, Hp.V.Live(st)), 2n+List.length(&2, U32, Hp.V.Live(st)),
      hhw7, cl.hw_of_eq_next(s7, s8, Hp.Cx.fi(x), 2n+List.length(&2, U32, Hp.V.Live(st)), Lg.next.set(s7, Mc.R.n(), cn)),
      cl.le_refl(2n+List.length(&2, U32, Hp.V.Live(st))), cl.le_refl(2n+List.length(&2, U32, Hp.V.Live(st))))) :
    {R.Hw(st, s8, Hp.Cx.fi(x), 2n+List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}}
  +hstat8 = {(%Equal.sym(Nat, Me.Stat(s8), Me.Stat(s7), cl.st_stat_set(s7, Mc.R.n(), cn)) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}; hstat7) :
    {Nat.is_le(Me.Stat(s8), Me.Stat(st)) == True{} : Bool}}
  +ecn8 = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, cx), Lg.St.cells(s8), Lg.St.cells(s7), Lg.cells.set(s7, Mc.R.n(), cn))
  +hkid8 = {(%ecn8 : {Hp.V.Held(x, s8, L7, _, 0n, h) && Hp.V.rc(U32.to_nat(Lg.St.next(s8)), Lg.St.cells(s8), _, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s8)), Lg.St.cells(s8), _), x, s8, L7) == True{} : Bool};
    cl.kid_held_rc(x, s8, L7, cx, Bk.Term.Prj{h}, [Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs2, [], 2n, h, 0n, hH8, {==}, {==}, {==}, {==})) :
    {Hp.V.Held(x, s8, L7, cn, 0n, h) && Hp.V.rc(U32.to_nat(Lg.St.next(s8)), Lg.St.cells(s8), cn, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s8)), Lg.St.cells(s8), cn), x, s8, L7) == True{} : Bool}}
  tinc = R.inc.spec(x, s8, L7, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs2, [], Mc.R.n(), cn, 0n, h, hH8, hrn8, hkid8, {==})
  cl.tot_seq_set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x())),
    Mc.M.do([Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s7, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), cn, he_n, lt_n,
    cl.tot_bind_dup(Mc.M.inc(Mc.R.n()),
      Mc.M.do([Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
      s8, 0n, bud,
      s9 => {Hp.H(x, s9, L7, [Hp.Rt{cn, 0n, h}, Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs2, []) &&
        R.Kept(s8, s9, L7, []) && U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)) && Nat.is_le(Me.Stat(s9), Me.Stat(s8)) &&
        I.ImgOK.agree(x, Lg.St.cells(s8), Lg.St.cells(s9)) == True{} : Bool},
      Mv.Next(x, st, s0, o), Mv.Halt(o), {==}, tinc,
      +s9 => +hq9 =>
        +q1 = Hp.H(x, s9, L7, [Hp.Rt{cn, 0n, h}, Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs2, [])
        +q2 = R.Kept(s8, s9, L7, [])
        +q3 = U32.is_eq(Lg.St.next(s9), Lg.St.next(s8))
        +q4 = Nat.is_le(Me.Stat(s9), Me.Stat(s8))
        +h1234 = K.bool.and_l(q1 && q2 && q3 && q4, I.ImgOK.agree(x, Lg.St.cells(s8), Lg.St.cells(s9)), hq9)
        +h123 = K.bool.and_l(q1 && q2 && q3, q4, h1234)
        +h12 = K.bool.and_l(q1 && q2, q3, h123)
        +hH9 = K.bool.and_l(q1, q2, h12)
        +hkept9 = K.bool.and_r(q1, q2, h12)
        +hsame9 = K.bool.and_r(Hp.Agree(L7, Lg.St.cells(s8), Lg.St.cells(s9)), R.Same(s8, s9, []), hkept9)
        +enx9 = cl.u32_eq_ok(Lg.St.next(s9), Lg.St.next(s8), K.bool.and_r(q1 && q2, q3, h123))
        +hstat9 = cl.le_trans(Me.Stat(s9), Me.Stat(s8), Me.Stat(st), K.bool.and_r(q1 && q2 && q3, q4, h1234), hstat8)
        +ef9 = Equal.trans(U32, Lg.St.first(s9), Lg.St.first(s8), Lg.St.first(st), cl.same_first(s8, s9, [], hsame9), ef8)
        +hhw9 = cl.hw_trans(st, s8, s9, Hp.Cx.fi(x), 2n+List.length(&2, U32, Hp.V.Live(st)), 2n+List.length(&2, U32, Hp.V.Live(st)), 2n+List.length(&2, U32, Hp.V.Live(st)),
          hhw8, cl.hw_of_eq_next(s8, s9, Hp.Cx.fi(x), 2n+List.length(&2, U32, Hp.V.Live(st)), enx9),
          cl.le_refl(2n+List.length(&2, U32, Hp.V.Live(st))), cl.le_refl(2n+List.length(&2, U32, Hp.V.Live(st))))
        +hrn9 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s9, Mc.R.n()), Lg.Reg(s8, Mc.R.n()), Some{cn}, cl.same_reg(s8, s9, [], Mc.R.n(), hsame9, {==}), hrn8)
        +hrx9 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s9, Mc.R.x()), Lg.Reg(s8, Mc.R.x()), Some{cx}, cl.same_reg(s8, s9, [], Mc.R.x(), hsame9, {==}), hrx8)
        +hry9 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s9, Mc.R.y()), Lg.Reg(s8, Mc.R.y()), Some{cy}, cl.same_reg(s8, s9, [], Mc.R.y(), hsame9, {==}), hry8)
        +hH9a = Hp.h.rts_swap(x, s9, L7, [Hp.Rt{cn, 0n, h}], Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}, [], fs2, [], hH9)
        +hH9b = Hp.h.rts_swap(x, s9, L7, [], Hp.Rt{cn, 0n, h}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}], fs2, [], hH9a)
        tdec1 = R.dec.spec(x, s9, L7, [Hp.Rt{cn, 0n, h}, Hp.Rt{cx, 0n, Bk.Term.Prj{h}}], fs2, [], Mc.R.y(), cy, 0n, Bk.Term.Tup{r, a1, a2}, hH9b, hry9, {==})
        cl.tot_bind_ex(Mc.M.dec(Mc.R.y()),
          Mc.M.do([Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
          s9, 0n, bud,
          s10 => L10 => {Hp.H(x, s10, L10, [Hp.Rt{cn, 0n, h}, Hp.Rt{cx, 0n, Bk.Term.Prj{h}}], fs2, []) &&
            R.Kept(s9, s10, L10, Mc.M.dec.scr()) && R.Shrunk(L10, L7) && U32.is_eq(Lg.St.next(s10), Lg.St.next(s9)) &&
            Nat.is_le(Me.Stat(s10), Me.Stat(s9)) && I.ImgOK.agree(x, Lg.St.cells(s9), Lg.St.cells(s10)) == True{} : Bool},
          Mv.Next(x, st, s0, o), Mv.Halt(o), {==}, tdec1,
          +s10 => +L10 => +hq10 =>
              +p1 = Hp.H(x, s10, L10, [Hp.Rt{cn, 0n, h}, Hp.Rt{cx, 0n, Bk.Term.Prj{h}}], fs2, [])
              +p2 = R.Kept(s9, s10, L10, Mc.M.dec.scr())
              +p3 = R.Shrunk(L10, L7)
              +p4 = U32.is_eq(Lg.St.next(s10), Lg.St.next(s9))
              +p5 = Nat.is_le(Me.Stat(s10), Me.Stat(s9))
              +hp15 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, I.ImgOK.agree(x, Lg.St.cells(s9), Lg.St.cells(s10)), hq10)
              +hp14 = K.bool.and_l(p1 && p2 && p3 && p4, p5, hp15)
              +hp13 = K.bool.and_l(p1 && p2 && p3, p4, hp14)
              +hp12 = K.bool.and_l(p1 && p2, p3, hp13)
              +hH10 = K.bool.and_l(p1, p2, hp12)
              +hsame10 = K.bool.and_r(Hp.Agree(L10, Lg.St.cells(s9), Lg.St.cells(s10)), R.Same(s9, s10, Mc.M.dec.scr()), K.bool.and_r(p1, p2, hp12))
              +enx10 = cl.u32_eq_ok(Lg.St.next(s10), Lg.St.next(s9), K.bool.and_r(p1 && p2 && p3, p4, hp14))
              +hstat10 = cl.le_trans(Me.Stat(s10), Me.Stat(s9), Me.Stat(st), K.bool.and_r(p1 && p2 && p3 && p4, p5, hp15), hstat9)
              +ef10 = Equal.trans(U32, Lg.St.first(s10), Lg.St.first(s9), Lg.St.first(st), cl.same_first(s9, s10, Mc.M.dec.scr(), hsame10), ef9)
              +hhw10 = cl.hw_trans(st, s9, s10, Hp.Cx.fi(x), 2n+List.length(&2, U32, Hp.V.Live(st)), 2n+List.length(&2, U32, Hp.V.Live(st)), 2n+List.length(&2, U32, Hp.V.Live(st)),
                hhw9, cl.hw_of_eq_next(s9, s10, Hp.Cx.fi(x), 2n+List.length(&2, U32, Hp.V.Live(st)), enx10),
                cl.le_refl(2n+List.length(&2, U32, Hp.V.Live(st))), cl.le_refl(2n+List.length(&2, U32, Hp.V.Live(st))))
              +hrn10 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s10, Mc.R.n()), Lg.Reg(s9, Mc.R.n()), Some{cn}, cl.same_reg(s9, s10, Mc.M.dec.scr(), Mc.R.n(), hsame10, {==}), hrn9)
              +hrx10 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s10, Mc.R.x()), Lg.Reg(s9, Mc.R.x()), Some{cx}, cl.same_reg(s9, s10, Mc.M.dec.scr(), Mc.R.x(), hsame10, {==}), hrx9)
              +hH10s = Hp.h.rts_swap(x, s10, L10, [], Hp.Rt{cn, 0n, h}, Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, [], fs2, [], hH10)
              tdec2 = R.dec.spec(x, s10, L10, [Hp.Rt{cn, 0n, h}], fs2, [], Mc.R.x(), cx, 0n, Bk.Term.Prj{h}, hH10s, hrx10, {==})
              cl.tot_bind_ex(Mc.M.dec(Mc.R.x()),
                Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
                s10, 0n, bud,
                s11 => L11 => {Hp.H(x, s11, L11, [Hp.Rt{cn, 0n, h}], fs2, []) &&
                  R.Kept(s10, s11, L11, Mc.M.dec.scr()) && R.Shrunk(L11, L10) && U32.is_eq(Lg.St.next(s11), Lg.St.next(s10)) &&
                  Nat.is_le(Me.Stat(s11), Me.Stat(s10)) && I.ImgOK.agree(x, Lg.St.cells(s10), Lg.St.cells(s11)) == True{} : Bool},
                Mv.Next(x, st, s0, o), Mv.Halt(o), {==}, tdec2,
                +s11 => +L11 => +hq11 =>
                    +r1 = Hp.H(x, s11, L11, [Hp.Rt{cn, 0n, h}], fs2, [])
                    +r2 = R.Kept(s10, s11, L11, Mc.M.dec.scr())
                    +r3 = R.Shrunk(L11, L10)
                    +r4 = U32.is_eq(Lg.St.next(s11), Lg.St.next(s10))
                    +r5 = Nat.is_le(Me.Stat(s11), Me.Stat(s10))
                    +hr15 = K.bool.and_l(r1 && r2 && r3 && r4 && r5, I.ImgOK.agree(x, Lg.St.cells(s10), Lg.St.cells(s11)), hq11)
                    +hr14 = K.bool.and_l(r1 && r2 && r3 && r4, r5, hr15)
                    +hr13 = K.bool.and_l(r1 && r2 && r3, r4, hr14)
                    +hr12 = K.bool.and_l(r1 && r2, r3, hr13)
                    +hH11 = K.bool.and_l(r1, r2, hr12)
                    +hsame11 = K.bool.and_r(Hp.Agree(L11, Lg.St.cells(s10), Lg.St.cells(s11)), R.Same(s10, s11, Mc.M.dec.scr()), K.bool.and_r(r1, r2, hr12))
                    +enx11 = cl.u32_eq_ok(Lg.St.next(s11), Lg.St.next(s10), K.bool.and_r(r1 && r2 && r3, r4, hr14))
                    +hstat11 = cl.le_trans(Me.Stat(s11), Me.Stat(s10), Me.Stat(st), K.bool.and_r(r1 && r2 && r3 && r4, r5, hr15), hstat10)
                    +ef11 = Equal.trans(U32, Lg.St.first(s11), Lg.St.first(s10), Lg.St.first(st), cl.same_first(s10, s11, Mc.M.dec.scr(), hsame11), ef10)
                    +hhw11 = cl.hw_trans(st, s10, s11, Hp.Cx.fi(x), 2n+List.length(&2, U32, Hp.V.Live(st)), 2n+List.length(&2, U32, Hp.V.Live(st)), 2n+List.length(&2, U32, Hp.V.Live(st)),
                      hhw10, cl.hw_of_eq_next(s10, s11, Hp.Cx.fi(x), 2n+List.length(&2, U32, Hp.V.Live(st)), enx11),
                      cl.le_refl(2n+List.length(&2, U32, Hp.V.Live(st))), cl.le_refl(2n+List.length(&2, U32, Hp.V.Live(st))))
                    +hrn11 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s11, Mc.R.n()), Lg.Reg(s10, Mc.R.n()), Some{cn}, cl.same_reg(s10, s11, Mc.M.dec.scr(), Mc.R.n(), hsame11, {==}), hrn10)
                    cl.finish_focus_mode0(x, st, s0, s11, L11, cn, h, fs2, 2n+List.length(&2, U32, Hp.V.Live(st)),
                      ef1, ef11, hhw11, cl.live_plus_c_need(x, st, s0, 2n, iv, N.toLe(2n, 16n, {==})), hstat11, hrn11, hH11)))))

def cl.redex_prj_after_inc(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +h: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +a1: Bk.Term, +a2: Bk.Term,
  +fs: List<&2, A.AF>, +s5: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32, +cz: U32, +ck: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef5: {Lg.St.first(s5) == Lg.St.first(st) : U32},
  +enx5: {Lg.St.next(s5) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstat5: {Nat.is_le(Me.Stat(s5), Me.Stat(st)) == True{} : Bool},
  +hrx5: {Lg.Reg(s5, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry5: {Lg.Reg(s5, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq5: {Lg.Reg(s5, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hrp5: {Lg.Reg(s5, Mc.R.p()) == Some{Mc.Img.quan(r)} : Maybe<&2, U32>},
  +hrz5: {Lg.Reg(s5, Mc.R.z()) == Some{cz} : Maybe<&2, U32>},
  +hrk5: {Lg.Reg(s5, Mc.R.k()) == Some{ck} : Maybe<&2, U32>},
  +hH5: {Hp.H(x, s5, Lr, [Hp.Rt{ck, 0n, a2}, Hp.Rt{cz, 0n, a1}, Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([
    Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
    Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
      Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
    Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s5, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, h, Con{A.AF{A.FK.val{}, El.Quan.fld(r, q), El.Quan.live(r), a1, a1}, Con{A.AF{A.FK.val{}, q, True{}, a2, a2}, fs}}}}),
    Mv.Halt(A.AO.next{A.AS{False{}, h, Con{A.AF{A.FK.val{}, El.Quan.fld(r, q), El.Quan.live(r), a1, a1}, Con{A.AF{A.FK.val{}, q, True{}, a2, a2}, fs}}}})):
  +bud = Me.Budget(x, st, s0)
  +fr1 = {A.AF{A.FK.val{}, q, True{}, a2, a2} : A.AF}
  +fr2 = {A.AF{A.FK.val{}, El.Quan.fld(r, q), El.Quan.live(r), a1, a1} : A.AF}
  +o = {A.AO.next{A.AS{False{}, h, Con{fr2, Con{fr1, fs}}}} : A.AO}
  +ws = {[Mc.R.fr(), Mc.R.free()] : List<&2, Nat>}
  +he_h1 = cl.ev_header_q(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known()), x, s5, Lr, ws, q, Mc.F.known(),
    cl.ev_get(Mc.R.q(), x, s5, Lr, ws, Mc.Img.quan(q), {==}, hrq5), {==})
  +hevs1 = cl.evs_3(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0),
    x, s5, Lr, ws, R.Fr.header(fr1), ck, 0, he_h1, cl.ev_get(Mc.R.k(), x, s5, Lr, ws, ck, {==}, hrk5), {==})
  tpush1 = R.push.spec(x, s5, Lr, [Hp.Rt{cz, 0n, a1}, Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, [],
    fr1, Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0), ck, 0, hH5, hevs1)
  +hbud1 = cl.bytes_le_budget(x, st, s0, 1n+List.length(&2, U32, Lr),
    N.le_trans(1n+List.length(&2, U32, Lr), 1n+List.length(&2, U32, Hp.V.Live(st)), Me.Need(Hp.Cx.ds(x), st, s0),
      N.toLe(1n+List.length(&2, U32, Lr), 1n+List.length(&2, U32, Hp.V.Live(st)), hlr),
      cl.live_plus_c_need(x, st, s0, 1n, iv, N.toLe(1n, 16n, {==}))))
  cl.tot_bind_ex(Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
    Mc.M.do([
      Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
        Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
      Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
      Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s5, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, Lr)), bud,
    s6 => L6 => {Hp.H(x, s6, L6, [Hp.Rt{cz, 0n, a1}, Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], Con{fr1, fs}, []) &&
      R.Kept(s5, s6, Lr, Mc.M.push.scr()) && Nat.is_le(List.length(&2, U32, L6), 1n+List.length(&2, U32, Lr)) &&
      R.Hw(s5, s6, Hp.Cx.fi(x), 1n+List.length(&2, U32, Lr)) && Nat.is_le(Me.Stat(s6), Me.Stat(s5)) == True{} : Bool},
    Mv.Next(x, st, s0, o), Mv.Halt(o), hbud1, tpush1,
    +s6 => +L6 => +hq6 =>
        +p1 = Hp.H(x, s6, L6, [Hp.Rt{cz, 0n, a1}, Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], Con{fr1, fs}, [])
        +p2 = R.Kept(s5, s6, Lr, Mc.M.push.scr())
        +p3 = Nat.is_le(List.length(&2, U32, L6), 1n+List.length(&2, U32, Lr))
        +p4 = R.Hw(s5, s6, Hp.Cx.fi(x), 1n+List.length(&2, U32, Lr))
        +h1234 = K.bool.and_l(p1 && p2 && p3 && p4, Nat.is_le(Me.Stat(s6), Me.Stat(s5)), hq6)
        +h123 = K.bool.and_l(p1 && p2 && p3, p4, h1234)
        +h12 = K.bool.and_l(p1 && p2, p3, h123)
        +hH6 = K.bool.and_l(p1, p2, h12)
        +hsame6 = K.bool.and_r(Hp.Agree(Lr, Lg.St.cells(s5), Lg.St.cells(s6)), R.Same(s5, s6, Mc.M.push.scr()), K.bool.and_r(p1, p2, h12))
        +hl6 = cl.le_trans(List.length(&2, U32, L6), 1n+List.length(&2, U32, Lr), 1n+List.length(&2, U32, Hp.V.Live(st)),
          K.bool.and_r(p1 && p2, p3, h123), hlr)
        +hhw6 = cl.hw_trans(st, s5, s6, Hp.Cx.fi(x), 1n+List.length(&2, U32, Lr), 1n+List.length(&2, U32, Lr), 1n+List.length(&2, U32, Hp.V.Live(st)),
          cl.hw_of_eq_next(st, s5, Hp.Cx.fi(x), 1n+List.length(&2, U32, Lr), enx5), K.bool.and_r(p1 && p2 && p3, p4, h1234), hlr, hlr)
        +hstat6 = cl.le_trans(Me.Stat(s6), Me.Stat(s5), Me.Stat(st), K.bool.and_r(p1 && p2 && p3 && p4, Nat.is_le(Me.Stat(s6), Me.Stat(s5)), hq6), hstat5)
        +ef6 = Equal.trans(U32, Lg.St.first(s6), Lg.St.first(s5), Lg.St.first(st), cl.same_first(s5, s6, Mc.M.push.scr(), hsame6), ef5)
        +hrx6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.x()), Lg.Reg(s5, Mc.R.x()), Some{cx}, cl.same_reg(s5, s6, Mc.M.push.scr(), Mc.R.x(), hsame6, {==}), hrx5)
        +hry6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.y()), Lg.Reg(s5, Mc.R.y()), Some{cy}, cl.same_reg(s5, s6, Mc.M.push.scr(), Mc.R.y(), hsame6, {==}), hry5)
        +hrq6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.q()), Lg.Reg(s5, Mc.R.q()), Some{Mc.Img.quan(q)}, cl.same_reg(s5, s6, Mc.M.push.scr(), Mc.R.q(), hsame6, {==}), hrq5)
        +hrp6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.p()), Lg.Reg(s5, Mc.R.p()), Some{Mc.Img.quan(r)}, cl.same_reg(s5, s6, Mc.M.push.scr(), Mc.R.p(), hsame6, {==}), hrp5)
        +hrz6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.z()), Lg.Reg(s5, Mc.R.z()), Some{cz}, cl.same_reg(s5, s6, Mc.M.push.scr(), Mc.R.z(), hsame6, {==}), hrz5)
        +hev_p6 = cl.ev_get(Mc.R.p(), x, s6, L6, ws, Mc.Img.quan(r), {==}, hrp6)
        +hev_q6 = cl.ev_get(Mc.R.q(), x, s6, L6, ws, Mc.Img.quan(q), {==}, hrq6)
        +hev_eq1 = cl.ev_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(1), x, s6, L6, ws, Mc.Img.quan(r), 1, hev_p6, {==})
        +hev_fld_raw = cl.ev_op(Wa.Wasm.Op.or{},
          Mc.M.and(Mc.M.g(Mc.R.q()), Mc.M.sub(Mc.M.c(0), Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(1)))),
          Mc.M.and(Mc.M.g(Mc.R.p()), Mc.M.sub(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(1)), Mc.M.c(1))),
          x, s6, L6, ws,
          U32.and(Mc.Img.quan(q), U32.sub(0, Bool.to_u32(U32.is_eq(Mc.Img.quan(r), 1)))),
          U32.and(Mc.Img.quan(r), U32.sub(Bool.to_u32(U32.is_eq(Mc.Img.quan(r), 1)), 1)),
          cl.ev_op(Wa.Wasm.Op.and{}, Mc.M.g(Mc.R.q()), Mc.M.sub(Mc.M.c(0), Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(1))), x, s6, L6, ws,
            Mc.Img.quan(q), U32.sub(0, Bool.to_u32(U32.is_eq(Mc.Img.quan(r), 1))), hev_q6,
            cl.ev_op(Wa.Wasm.Op.sub{}, Mc.M.c(0), Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(1)), x, s6, L6, ws, 0, Bool.to_u32(U32.is_eq(Mc.Img.quan(r), 1)), {==}, hev_eq1)),
          cl.ev_op(Wa.Wasm.Op.and{}, Mc.M.g(Mc.R.p()), Mc.M.sub(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(1)), Mc.M.c(1)), x, s6, L6, ws,
            Mc.Img.quan(r), U32.sub(Bool.to_u32(U32.is_eq(Mc.Img.quan(r), 1)), 1), hev_p6,
            cl.ev_op(Wa.Wasm.Op.sub{}, Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(1)), Mc.M.c(1), x, s6, L6, ws, Bool.to_u32(U32.is_eq(Mc.Img.quan(r), 1)), 1, hev_eq1, {==})))
        +hev_fld = Equal.trans(Maybe<&2, U32>, R.Ev(Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())), x, s6, L6, ws),
          Some{U32.or(U32.and(Mc.Img.quan(q), U32.sub(0, Bool.to_u32(U32.is_eq(Mc.Img.quan(r), 1)))), U32.and(Mc.Img.quan(r), U32.sub(Bool.to_u32(U32.is_eq(Mc.Img.quan(r), 1)), 1)))},
          Some{Mc.Img.quan(El.Quan.fld(r, q))}, hev_fld_raw,
          Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
            U32.or(U32.and(Mc.Img.quan(q), U32.sub(0, Bool.to_u32(U32.is_eq(Mc.Img.quan(r), 1)))), U32.and(Mc.Img.quan(r), U32.sub(Bool.to_u32(U32.is_eq(Mc.Img.quan(r), 1)), 1))),
            Mc.Img.quan(El.Quan.fld(r, q)), cl.ev_fld_u32(r, q)))
        +hev_kn = Equal.trans(Maybe<&2, U32>,
          R.Ev(Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0)))), x, s6, L6, ws),
          Some{U32.and(Mc.F.known(), U32.sub(0, Bool.to_u32(U32.is_ne(Mc.Img.quan(r), 0))))},
          Some{Bool.pick(U32, El.Quan.live(r), Mc.F.known(), 0)},
          cl.ev_op(Wa.Wasm.Op.and{}, Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))), x, s6, L6, ws,
            Mc.F.known(), U32.sub(0, Bool.to_u32(U32.is_ne(Mc.Img.quan(r), 0))), {==},
            cl.ev_op(Wa.Wasm.Op.sub{}, Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0)), x, s6, L6, ws, 0, Bool.to_u32(U32.is_ne(Mc.Img.quan(r), 0)), {==},
              cl.ev_op(Wa.Wasm.Op.ne{}, Mc.M.g(Mc.R.p()), Mc.M.c(0), x, s6, L6, ws, Mc.Img.quan(r), 0, hev_p6, {==}))),
          Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
            U32.and(Mc.F.known(), U32.sub(0, Bool.to_u32(U32.is_ne(Mc.Img.quan(r), 0)))),
            Bool.pick(U32, El.Quan.live(r), Mc.F.known(), 0), cl.ev_live_known(r)))
        +he_h2 = cl.ev_header_q(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
          Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0)))),
          x, s6, L6, ws, El.Quan.fld(r, q), Bool.pick(U32, El.Quan.live(r), Mc.F.known(), 0), hev_fld, hev_kn)
        +hevs2 = cl.evs_3(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
            Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))),
          Mc.M.g(Mc.R.z()), Mc.M.c(0), x, s6, L6, ws, R.Fr.header(fr2), cz, 0, he_h2, cl.ev_get(Mc.R.z(), x, s6, L6, ws, cz, {==}, hrz6), {==})
        tpush2 = R.push.spec(x, s6, L6, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], Con{fr1, fs}, [],
          fr2, Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
            Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))),
          Mc.M.g(Mc.R.z()), Mc.M.c(0), cz, 0, hH6, hevs2)
        +hbud2 = cl.bytes_le_budget(x, st, s0, 1n+List.length(&2, U32, L6),
          N.le_trans(1n+List.length(&2, U32, L6), 2n+List.length(&2, U32, Hp.V.Live(st)), Me.Need(Hp.Cx.ds(x), st, s0),
            N.toLe(1n+List.length(&2, U32, L6), 2n+List.length(&2, U32, Hp.V.Live(st)), hl6),
            cl.live_plus_c_need(x, st, s0, 2n, iv, N.toLe(2n, 16n, {==}))))
        cl.tot_bind_ex(Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
            Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
          Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
            Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
          s6, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L6)), bud,
          s7 => L7 => {Hp.H(x, s7, L7, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], Con{fr2, Con{fr1, fs}}, []) &&
            R.Kept(s6, s7, L6, Mc.M.push.scr()) && Nat.is_le(List.length(&2, U32, L7), 1n+List.length(&2, U32, L6)) &&
            R.Hw(s6, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L6)) && Nat.is_le(Me.Stat(s7), Me.Stat(s6)) == True{} : Bool},
          Mv.Next(x, st, s0, o), Mv.Halt(o), hbud2, tpush2,
          +s7 => +L7 => +hq7 =>
              +q1 = Hp.H(x, s7, L7, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], Con{fr2, Con{fr1, fs}}, [])
              +q2 = R.Kept(s6, s7, L6, Mc.M.push.scr())
              +q3 = Nat.is_le(List.length(&2, U32, L7), 1n+List.length(&2, U32, L6))
              +q4 = R.Hw(s6, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L6))
              +hq14 = K.bool.and_l(q1 && q2 && q3 && q4, Nat.is_le(Me.Stat(s7), Me.Stat(s6)), hq7)
              +hq13 = K.bool.and_l(q1 && q2 && q3, q4, hq14)
              +hq12 = K.bool.and_l(q1 && q2, q3, hq13)
              +hH7 = K.bool.and_l(q1, q2, hq12)
              +hsame7 = K.bool.and_r(Hp.Agree(L6, Lg.St.cells(s6), Lg.St.cells(s7)), R.Same(s6, s7, Mc.M.push.scr()), K.bool.and_r(q1, q2, hq12))
              +hhw7 = cl.hw_trans(st, s6, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, Hp.V.Live(st)), 1n+List.length(&2, U32, L6), 2n+List.length(&2, U32, Hp.V.Live(st)),
                hhw6, K.bool.and_r(q1 && q2 && q3, q4, hq14),
                cl.le_succ_r(1n+List.length(&2, U32, Hp.V.Live(st))), hl6)
              +hstat7 = cl.le_trans(Me.Stat(s7), Me.Stat(s6), Me.Stat(st), K.bool.and_r(q1 && q2 && q3 && q4, Nat.is_le(Me.Stat(s7), Me.Stat(s6)), hq7), hstat6)
              +ef7 = Equal.trans(U32, Lg.St.first(s7), Lg.St.first(s6), Lg.St.first(st), cl.same_first(s6, s7, Mc.M.push.scr(), hsame7), ef6)
              +hrx7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.x()), Lg.Reg(s6, Mc.R.x()), Some{cx}, cl.same_reg(s6, s7, Mc.M.push.scr(), Mc.R.x(), hsame7, {==}), hrx6)
              +hry7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.y()), Lg.Reg(s6, Mc.R.y()), Some{cy}, cl.same_reg(s6, s7, Mc.M.push.scr(), Mc.R.y(), hsame7, {==}), hry6)
              cl.redex_prj_after_push2(x, st, s0, h, q, r, a1, a2, fs, s7, L7, cx, cy, iv, ef1, ef7, hhw7, hstat7, hrx7, hry7, hH7)))

def cl.redex_prj_body(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +h: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +a1: Bk.Term, +a2: Bk.Term,
  +fs: List<&2, A.AF>, +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([
    Mc.M.set(Mc.R.p(), Mc.M.q(Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
    Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
    Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
    Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
      Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
    Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, h, Con{A.AF{A.FK.val{}, El.Quan.fld(r, q), El.Quan.live(r), a1, a1}, Con{A.AF{A.FK.val{}, q, True{}, a2, a2}, fs}}}}),
    Mv.Halt(A.AO.next{A.AS{False{}, h, Con{A.AF{A.FK.val{}, El.Quan.fld(r, q), El.Quan.live(r), a1, a1}, Con{A.AF{A.FK.val{}, q, True{}, a2, a2}, fs}}}})):
  +bud = Me.Budget(x, st, s0)
  +o = {A.AO.next{A.AS{False{}, h, Con{A.AF{A.FK.val{}, El.Quan.fld(r, q), El.Quan.live(r), a1, a1}, Con{A.AF{A.FK.val{}, q, True{}, a2, a2}, fs}}}} : A.AO}
  +hfix0 = cl.h_fix(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, [], hHr)
  +lt_p = cl.reg_lt(x, sr, Mc.R.p(), hfix0, {==})
  +hHr_sw = Hp.h.rts_swap(x, sr, Lr, [], Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}, [], fs, [], hHr)
  +hcy_cell = cl.rt_head_elim(x, sr, Lr, cy, 0n, Bk.Term.Tup{r, a1, a2}, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}], fs, [], hHr_sw,
    {Lg.St.is_cell(sr, cy) == True{} : Bool}, +hc => +_ => +_ => +_ => hc)
  +eqy = cl.tup_q_eq(x, sr, Lr, cy, r, a1, a2, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}], fs, [], hHr_sw)
  +he_p = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.q(Mc.M.g(Mc.R.y())), sr), Some{Hp.Qn(Lg.St.cells(sr), cy)}, Some{Mc.Img.quan(r)},
    cl.eval_q(Mc.M.g(Mc.R.y()), sr, cy, hry, hcy_cell), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Qn(Lg.St.cells(sr), cy), Mc.Img.quan(r), eqy))
  +s1 = Lg.St.set(sr, Mc.R.p(), Mc.Img.quan(r))
  +hH1 = Hp.h.set(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, [], Mc.R.p(), Mc.Img.quan(r), hHr, {==})
  +lt_z = cl.reg_lt(x, s1, Mc.R.z(), cl.h_fix(x, s1, Lr, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, [], hH1), {==})
  +hrp1 = cl.reg_set_eq(sr, Mc.R.p(), Mc.Img.quan(r), lt_p)
  +hrx1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.x()), Lg.Reg(sr, Mc.R.x()), Some{cx}, cl.reg_set_ne(sr, Mc.R.p(), Mc.Img.quan(r), Mc.R.x(), lt_p, {==}), hrx)
  +hry1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.y()), Lg.Reg(sr, Mc.R.y()), Some{cy}, cl.reg_set_ne(sr, Mc.R.p(), Mc.Img.quan(r), Mc.R.y(), lt_p, {==}), hry)
  +hrq1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.q()), Lg.Reg(sr, Mc.R.q()), Some{Mc.Img.quan(q)}, cl.reg_set_ne(sr, Mc.R.p(), Mc.Img.quan(r), Mc.R.q(), lt_p, {==}), hrq)
  +hcy_cell1 = {(%Equal.sym(Bool, Lg.St.is_cell(s1, cy), Lg.St.is_cell(sr, cy), cl.st_is_cell_set(sr, Mc.R.p(), Mc.Img.quan(r), cy)) : {_ == True{} : Bool}; hcy_cell) : {Lg.St.is_cell(s1, cy) == True{} : Bool}}
  +cz = Hp.Fd(2n, Lg.St.cells(s1), cy)
  +he_z = cl.eval_field(2n, Mc.M.g(Mc.R.y()), s1, cy, hry1, hcy_cell1)
  +s2 = Lg.St.set(s1, Mc.R.z(), cz)
  +hH2 = Hp.h.set(x, s1, Lr, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, [], Mc.R.z(), cz, hH1, {==})
  +lt_k = cl.reg_lt(x, s2, Mc.R.k(), cl.h_fix(x, s2, Lr, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, [], hH2), {==})
  +hrz2 = cl.reg_set_eq(s1, Mc.R.z(), cz, lt_z)
  +hrp2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.p()), Lg.Reg(s1, Mc.R.p()), Some{Mc.Img.quan(r)}, cl.reg_set_ne(s1, Mc.R.z(), cz, Mc.R.p(), lt_z, {==}), hrp1)
  +hrx2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.x()), Lg.Reg(s1, Mc.R.x()), Some{cx}, cl.reg_set_ne(s1, Mc.R.z(), cz, Mc.R.x(), lt_z, {==}), hrx1)
  +hry2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.y()), Lg.Reg(s1, Mc.R.y()), Some{cy}, cl.reg_set_ne(s1, Mc.R.z(), cz, Mc.R.y(), lt_z, {==}), hry1)
  +hrq2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.q()), Lg.Reg(s1, Mc.R.q()), Some{Mc.Img.quan(q)}, cl.reg_set_ne(s1, Mc.R.z(), cz, Mc.R.q(), lt_z, {==}), hrq1)
  +hcy_cell2 = {(%Equal.sym(Bool, Lg.St.is_cell(s2, cy), Lg.St.is_cell(s1, cy), cl.st_is_cell_set(s1, Mc.R.z(), cz, cy)) : {_ == True{} : Bool}; hcy_cell1) : {Lg.St.is_cell(s2, cy) == True{} : Bool}}
  +ck = Hp.Fd(3n, Lg.St.cells(s2), cy)
  +he_k = cl.eval_field(3n, Mc.M.g(Mc.R.y()), s2, cy, hry2, hcy_cell2)
  +s3 = Lg.St.set(s2, Mc.R.k(), ck)
  +hH3 = Hp.h.set(x, s2, Lr, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, [], Mc.R.k(), ck, hH2, {==})
  +hrk3 = cl.reg_set_eq(s2, Mc.R.k(), ck, lt_k)
  +hrz3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.z()), Lg.Reg(s2, Mc.R.z()), Some{cz}, cl.reg_set_ne(s2, Mc.R.k(), ck, Mc.R.z(), lt_k, {==}), hrz2)
  +hrp3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.p()), Lg.Reg(s2, Mc.R.p()), Some{Mc.Img.quan(r)}, cl.reg_set_ne(s2, Mc.R.k(), ck, Mc.R.p(), lt_k, {==}), hrp2)
  +hrx3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.x()), Lg.Reg(s2, Mc.R.x()), Some{cx}, cl.reg_set_ne(s2, Mc.R.k(), ck, Mc.R.x(), lt_k, {==}), hrx2)
  +hry3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.y()), Lg.Reg(s2, Mc.R.y()), Some{cy}, cl.reg_set_ne(s2, Mc.R.k(), ck, Mc.R.y(), lt_k, {==}), hry2)
  +hrq3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.q()), Lg.Reg(s2, Mc.R.q()), Some{Mc.Img.quan(q)}, cl.reg_set_ne(s2, Mc.R.k(), ck, Mc.R.q(), lt_k, {==}), hrq2)
  +ef3 = Equal.trans(U32, Lg.St.first(s3), Lg.St.first(s2), Lg.St.first(st), cl.st_first_set(s2, Mc.R.k(), ck),
    Equal.trans(U32, Lg.St.first(s2), Lg.St.first(s1), Lg.St.first(st), cl.st_first_set(s1, Mc.R.z(), cz),
      Equal.trans(U32, Lg.St.first(s1), Lg.St.first(sr), Lg.St.first(st), cl.st_first_set(sr, Mc.R.p(), Mc.Img.quan(r)), efr)))
  +enx3 = Equal.trans(U32, Lg.St.next(s3), Lg.St.next(s2), Lg.St.next(st), Lg.next.set(s2, Mc.R.k(), ck),
    Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), Lg.St.next(st), Lg.next.set(s1, Mc.R.z(), cz),
      Equal.trans(U32, Lg.St.next(s1), Lg.St.next(sr), Lg.St.next(st), Lg.next.set(sr, Mc.R.p(), Mc.Img.quan(r)), enxr)))
  +hstat3 = {(%Equal.sym(Nat, Me.Stat(s3), Me.Stat(s2), cl.st_stat_set(s2, Mc.R.k(), ck)) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool};
    (%Equal.sym(Nat, Me.Stat(s2), Me.Stat(s1), cl.st_stat_set(s1, Mc.R.z(), cz)) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool};
    (%Equal.sym(Nat, Me.Stat(s1), Me.Stat(sr), cl.st_stat_set(sr, Mc.R.p(), Mc.Img.quan(r))) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}; hstatr))) :
    {Nat.is_le(Me.Stat(s3), Me.Stat(st)) == True{} : Bool}}
  +hH3_sw = Hp.h.rts_swap(x, s3, Lr, [], Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}, [], fs, [], hH3)
  +ecells31 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s3), Lg.St.cells(s2), Lg.St.cells(s1), Lg.cells.set(s2, Mc.R.k(), ck), Lg.cells.set(s1, Mc.R.z(), cz))
  +ecz3 = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, cy), Lg.St.cells(s3), Lg.St.cells(s1), ecells31)
  +hkid_z = {(%ecz3 : {Hp.V.Held(x, s3, Lr, _, 0n, a1) && Hp.V.rc(U32.to_nat(Lg.St.next(s3)), Lg.St.cells(s3), _, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s3)), Lg.St.cells(s3), _), x, s3, Lr) == True{} : Bool};
    cl.kid_held_rc(x, s3, Lr, cy, Bk.Term.Tup{r, a1, a2}, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}], fs, [], 2n, a1, 0n, hH3_sw, {==}, {==}, {==}, {==})) :
    {Hp.V.Held(x, s3, Lr, cz, 0n, a1) && Hp.V.rc(U32.to_nat(Lg.St.next(s3)), Lg.St.cells(s3), cz, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s3)), Lg.St.cells(s3), cz), x, s3, Lr) == True{} : Bool}}
  +hhz12 = K.bool.and_l(Hp.V.Held(x, s3, Lr, cz, 0n, a1) && Hp.V.rc(U32.to_nat(Lg.St.next(s3)), Lg.St.cells(s3), cz, 0n),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s3)), Lg.St.cells(s3), cz), x, s3, Lr), hkid_z)
  +hhz = K.bool.and_l(Hp.V.Held(x, s3, Lr, cz, 0n, a1), Hp.V.rc(U32.to_nat(Lg.St.next(s3)), Lg.St.cells(s3), cz, 0n), hhz12)
  +hcz_cell = cl.v_in_is_cell(x, s3, Lr, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, [], cz, hH3,
    K.bool.and_l(Hp.V.in(x, s3, Lr, cz), Hp.V.is(Hp.V.at(x, s3, cz, 0n), a1), hhz))
  +hcz_nz = cl.v_at_nz(U32.to_nat(Lg.St.next(s3)), x, Lg.St.cells(s3), cz, 0n, a1,
    cl.v_is_eq(Hp.V.at(x, s3, cz, 0n), a1, K.bool.and_r(Hp.V.in(x, s3, Lr, cz), Hp.V.is(Hp.V.at(x, s3, cz, 0n), a1), hhz)))
  tinc1 = cl.tot_both(Mc.M.inc(Mc.R.z()), s3,
    s4 => {Hp.H(x, s4, Lr, [Hp.Rt{cz, 0n, a1}, Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, []) &&
      R.Kept(s3, s4, Lr, []) && U32.is_eq(Lg.St.next(s4), Lg.St.next(s3)) && Nat.is_le(Me.Stat(s4), Me.Stat(s3)) &&
      I.ImgOK.agree(x, Lg.St.cells(s3), Lg.St.cells(s4)) == True{} : Bool},
    s4 => {s4 == cl.inc_st(s3, cz) : Cr.Cir.State},
    R.inc.spec(x, s3, Lr, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, [], Mc.R.z(), cz, 0n, a1, hH3, hrz3, hkid_z, {==}),
    cl.inc_st_tot(Mc.R.z(), s3, cz, hrz3, hcz_cell, hcz_nz))
  cl.tot_seq_set(Mc.R.p(), Mc.M.q(Mc.M.g(Mc.R.y())),
    Mc.M.do([
      Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
      Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
      Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
      Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
        Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
      Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
      Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), Mc.Img.quan(r), he_p, lt_p,
    cl.tot_seq_set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.y())),
      Mc.M.do([
        Mc.M.set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
        Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
        Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
        Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
          Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
        Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
        Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
      s1, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), cz, he_z, lt_z,
      cl.tot_seq_set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y())),
        Mc.M.do([
          Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
          Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
          Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
            Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
          Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
          Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        s2, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), ck, he_k, lt_k,
        cl.tot_bind_pr(Mc.M.inc(Mc.R.z()),
          Mc.M.do([
            Mc.M.inc(Mc.R.k()),
            Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
            Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
              Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
            Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
            Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
          s3, 0n, bud,
          s4 => {Hp.H(x, s4, Lr, [Hp.Rt{cz, 0n, a1}, Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, []) &&
            R.Kept(s3, s4, Lr, []) && U32.is_eq(Lg.St.next(s4), Lg.St.next(s3)) && Nat.is_le(Me.Stat(s4), Me.Stat(s3)) &&
            I.ImgOK.agree(x, Lg.St.cells(s3), Lg.St.cells(s4)) == True{} : Bool},
          s4 => {s4 == cl.inc_st(s3, cz) : Cr.Cir.State},
          Mv.Next(x, st, s0, o), Mv.Halt(o), {==}, tinc1,
          +s4 => +hq4 => +es4 =>
              +p1 = Hp.H(x, s4, Lr, [Hp.Rt{cz, 0n, a1}, Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, [])
              +p2 = R.Kept(s3, s4, Lr, [])
              +p3 = U32.is_eq(Lg.St.next(s4), Lg.St.next(s3))
              +p4 = Nat.is_le(Me.Stat(s4), Me.Stat(s3))
              +h1234 = K.bool.and_l(p1 && p2 && p3 && p4, I.ImgOK.agree(x, Lg.St.cells(s3), Lg.St.cells(s4)), hq4)
              +h123 = K.bool.and_l(p1 && p2 && p3, p4, h1234)
              +h12 = K.bool.and_l(p1 && p2, p3, h123)
              +hH4 = K.bool.and_l(p1, p2, h12)
              +hsame4 = K.bool.and_r(Hp.Agree(Lr, Lg.St.cells(s3), Lg.St.cells(s4)), R.Same(s3, s4, []), K.bool.and_r(p1, p2, h12))
              +enx4 = Equal.trans(U32, Lg.St.next(s4), Lg.St.next(s3), Lg.St.next(st), cl.u32_eq_ok(Lg.St.next(s4), Lg.St.next(s3), K.bool.and_r(p1 && p2, p3, h123)), enx3)
              +ef4 = Equal.trans(U32, Lg.St.first(s4), Lg.St.first(s3), Lg.St.first(st), cl.same_first(s3, s4, [], hsame4), ef3)
              +hstat4 = cl.le_trans(Me.Stat(s4), Me.Stat(s3), Me.Stat(st), K.bool.and_r(p1 && p2 && p3, p4, h1234), hstat3)
              +hrx4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.x()), Lg.Reg(s3, Mc.R.x()), Some{cx}, cl.same_reg(s3, s4, [], Mc.R.x(), hsame4, {==}), hrx3)
              +hry4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.y()), Lg.Reg(s3, Mc.R.y()), Some{cy}, cl.same_reg(s3, s4, [], Mc.R.y(), hsame4, {==}), hry3)
              +hrq4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.q()), Lg.Reg(s3, Mc.R.q()), Some{Mc.Img.quan(q)}, cl.same_reg(s3, s4, [], Mc.R.q(), hsame4, {==}), hrq3)
              +hrp4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.p()), Lg.Reg(s3, Mc.R.p()), Some{Mc.Img.quan(r)}, cl.same_reg(s3, s4, [], Mc.R.p(), hsame4, {==}), hrp3)
              +hrz4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.z()), Lg.Reg(s3, Mc.R.z()), Some{cz}, cl.same_reg(s3, s4, [], Mc.R.z(), hsame4, {==}), hrz3)
              +hrk4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.k()), Lg.Reg(s3, Mc.R.k()), Some{ck}, cl.same_reg(s3, s4, [], Mc.R.k(), hsame4, {==}), hrk3)
              +hH4a = Hp.h.rts_swap(x, s4, Lr, [Hp.Rt{cz, 0n, a1}], Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}, [], fs, [], hH4)
              +hH4b = Hp.h.rts_swap(x, s4, Lr, [], Hp.Rt{cz, 0n, a1}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}], fs, [], hH4a)
              +ef3_43 = Equal.trans(U32, Hp.Fd(3n, Lg.St.cells(s4), cy), Hp.Fd(3n, Lg.St.cells(cl.inc_st(s3, cz)), cy), Hp.Fd(3n, Lg.St.cells(s3), cy),
                Equal.cong(Cr.Cir.State, U32, z => Hp.Fd(3n, Lg.St.cells(z), cy), s4, cl.inc_st(s3, cz), es4),
                cl.vsame_f3(Lg.St.cells(s3), Lg.St.cells(cl.inc_st(s3, cz)), cy, cl.inc_st_same(s3, cz, cy)))
              +ef3_4 = Equal.trans(U32, Hp.Fd(3n, Lg.St.cells(s4), cy), Hp.Fd(3n, Lg.St.cells(s3), cy), ck, ef3_43,
                Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(3n, z, cy), Lg.St.cells(s3), Lg.St.cells(s2), Lg.cells.set(s2, Mc.R.k(), ck)))
              +hkid_k = {(%ef3_4 : {Hp.V.Held(x, s4, Lr, _, 0n, a2) && Hp.V.rc(U32.to_nat(Lg.St.next(s4)), Lg.St.cells(s4), _, 0n) &&
                  Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s4)), Lg.St.cells(s4), _), x, s4, Lr) == True{} : Bool};
                cl.kid_held_rc(x, s4, Lr, cy, Bk.Term.Tup{r, a1, a2}, [Hp.Rt{cz, 0n, a1}, Hp.Rt{cx, 0n, Bk.Term.Prj{h}}], fs, [], 3n, a2, 0n, hH4b, {==}, {==}, {==}, {==})) :
                {Hp.V.Held(x, s4, Lr, ck, 0n, a2) && Hp.V.rc(U32.to_nat(Lg.St.next(s4)), Lg.St.cells(s4), ck, 0n) &&
                  Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s4)), Lg.St.cells(s4), ck), x, s4, Lr) == True{} : Bool}}
              tinc2 = R.inc.spec(x, s4, Lr, [Hp.Rt{cz, 0n, a1}, Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, [], Mc.R.k(), ck, 0n, a2, hH4, hrk4, hkid_k, {==})
              cl.tot_bind_dup(Mc.M.inc(Mc.R.k()),
                Mc.M.do([
                  Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
                  Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
                    Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
                  Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
                  Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
                s4, 0n, bud,
                s5 => {Hp.H(x, s5, Lr, [Hp.Rt{ck, 0n, a2}, Hp.Rt{cz, 0n, a1}, Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, []) &&
                  R.Kept(s4, s5, Lr, []) && U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)) && Nat.is_le(Me.Stat(s5), Me.Stat(s4)) &&
                  I.ImgOK.agree(x, Lg.St.cells(s4), Lg.St.cells(s5)) == True{} : Bool},
                Mv.Next(x, st, s0, o), Mv.Halt(o), {==}, tinc2,
                +s5 => +hq5 =>
                  +r1 = Hp.H(x, s5, Lr, [Hp.Rt{ck, 0n, a2}, Hp.Rt{cz, 0n, a1}, Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, [])
                  +r2 = R.Kept(s4, s5, Lr, [])
                  +r3 = U32.is_eq(Lg.St.next(s5), Lg.St.next(s4))
                  +r4 = Nat.is_le(Me.Stat(s5), Me.Stat(s4))
                  +hr14 = K.bool.and_l(r1 && r2 && r3 && r4, I.ImgOK.agree(x, Lg.St.cells(s4), Lg.St.cells(s5)), hq5)
                  +hr13 = K.bool.and_l(r1 && r2 && r3, r4, hr14)
                  +hr12 = K.bool.and_l(r1 && r2, r3, hr13)
                  +hH5 = K.bool.and_l(r1, r2, hr12)
                  +hsame5 = K.bool.and_r(Hp.Agree(Lr, Lg.St.cells(s4), Lg.St.cells(s5)), R.Same(s4, s5, []), K.bool.and_r(r1, r2, hr12))
                  +enx5 = Equal.trans(U32, Lg.St.next(s5), Lg.St.next(s4), Lg.St.next(st), cl.u32_eq_ok(Lg.St.next(s5), Lg.St.next(s4), K.bool.and_r(r1 && r2, r3, hr13)), enx4)
                  +ef5 = Equal.trans(U32, Lg.St.first(s5), Lg.St.first(s4), Lg.St.first(st), cl.same_first(s4, s5, [], hsame5), ef4)
                  +hstat5 = cl.le_trans(Me.Stat(s5), Me.Stat(s4), Me.Stat(st), K.bool.and_r(r1 && r2 && r3, r4, hr14), hstat4)
                  +hrx5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.x()), Lg.Reg(s4, Mc.R.x()), Some{cx}, cl.same_reg(s4, s5, [], Mc.R.x(), hsame5, {==}), hrx4)
                  +hry5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.y()), Lg.Reg(s4, Mc.R.y()), Some{cy}, cl.same_reg(s4, s5, [], Mc.R.y(), hsame5, {==}), hry4)
                  +hrq5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.q()), Lg.Reg(s4, Mc.R.q()), Some{Mc.Img.quan(q)}, cl.same_reg(s4, s5, [], Mc.R.q(), hsame5, {==}), hrq4)
                  +hrp5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.p()), Lg.Reg(s4, Mc.R.p()), Some{Mc.Img.quan(r)}, cl.same_reg(s4, s5, [], Mc.R.p(), hsame5, {==}), hrp4)
                  +hrz5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.z()), Lg.Reg(s4, Mc.R.z()), Some{cz}, cl.same_reg(s4, s5, [], Mc.R.z(), hsame5, {==}), hrz4)
                  +hrk5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.k()), Lg.Reg(s4, Mc.R.k()), Some{ck}, cl.same_reg(s4, s5, [], Mc.R.k(), hsame5, {==}), hrk4)
                  cl.redex_prj_after_inc(x, st, s0, h, q, r, a1, a2, fs, s5, Lr, cx, cy, cz, ck, iv, ef1, ef5, enx5, hlr, hstat5, hrx5, hry5, hrq5, hrp5, hrz5, hrk5, hH5))))))

def cl.redex_prj_halt(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +h: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +he_o: {A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h}, a, fs) == A.AO.halt{2, []} : A.AO},
  +hcond0: {U32.and(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), Bool.to_u32(U32.is_eq(Hp.V.tag(a), Mc.T.tup()))) == 0 : U32}) ->
  Lg.Tot(Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()))), Mc.M.do([
    Mc.M.set(Mc.R.p(), Mc.M.q(Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
    Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
    Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
    Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
      Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
    Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
    sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h}, a, fs)),
    Mv.Halt(A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h}, a, fs))):
  +bud = Me.Budget(x, st, s0)
  %Equal.sym(A.AO, A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h}, a, fs), A.AO.halt{2, []}, he_o) :
    Lg.Tot(Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()))), Mc.M.do([
      Mc.M.set(Mc.R.p(), Mc.M.q(Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
      Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
      Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
      Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
        Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
      Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
      Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
      sr, bud, Mv.Next(x, st, s0, _), Mv.Halt(_))
  +hHr_sw = Hp.h.rts_swap(x, sr, Lr, [], Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, a}, [], fs, [], hHr)
  cl.rt_head_elim(x, sr, Lr, cy, 0n, a, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}], fs, [], hHr_sw,
    Lg.Tot(Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()))), Mc.M.do([
      Mc.M.set(Mc.R.p(), Mc.M.q(Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
      Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
      Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
      Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
        Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
      Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
      Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
      sr, bud, Mv.Next(x, st, s0, A.AO.halt{2, []}), Mv.Halt(A.AO.halt{2, []})),
    +hcy_cell => +eat => +_ => +_ =>
      +etg = Hp.view.tag(U32.to_nat(Lg.St.next(sr)), x, Lg.St.cells(sr), cy, 0n, a, eat)
      +he_tgy = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.y())), sr), Some{Hp.Tg(Lg.St.cells(sr), cy)}, Some{Hp.V.tag(a)},
        cl.eval_tag(Mc.M.g(Mc.R.y()), sr, cy, hry, hcy_cell), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(sr), cy), Hp.V.tag(a), etg))
      +he_and = Equal.trans(Maybe<&2, U32>,
        Cr.Cir.eval(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()))), sr),
        Some{U32.and(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), Bool.to_u32(U32.is_eq(Hp.V.tag(a), Mc.T.tup())))}, Some{0},
        cl.eval_op(Wa.Wasm.Op.and{}, Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup())), sr,
          Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), Bool.to_u32(U32.is_eq(Hp.V.tag(a), Mc.T.tup())),
          cl.eval_op(Wa.Wasm.Op.ne{}, Mc.M.g(Mc.R.q()), Mc.M.c(0), sr, Mc.Img.quan(q), 0, hrq, {==}),
          cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()), sr, Hp.V.tag(a), Mc.T.tup(), he_tgy, {==})),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
          U32.and(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), Bool.to_u32(U32.is_eq(Hp.V.tag(a), Mc.T.tup()))), 0, hcond0))
      cl.tot_if_f(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()))), Mc.M.do([
        Mc.M.set(Mc.R.p(), Mc.M.q(Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
        Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
        Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
        Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
          Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
        Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
        Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        Mc.M.halt(2), sr, bud, Mv.Next(x, st, s0, A.AO.halt{2, []}), Mv.Halt(A.AO.halt{2, []}), 0, he_and, {==}, cl.halt2(x, st, s0, sr)))

def cl.redex_prj_tup_run(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +h: Bk.Term, +q: Bk.Quan, +r: Bk.Quan, +a1: Bk.Term, +a2: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, []) == True{} : Bool},
  +hlive: {El.Quan.live(q) == True{} : Bool},
  +hcond1: {U32.and(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), 1) == 1 : U32}) ->
  Lg.Tot(Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()))), Mc.M.do([
    Mc.M.set(Mc.R.p(), Mc.M.q(Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
    Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
    Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
    Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
      Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
    Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
    sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AM.need(El.Quan.live(q), A.AS{False{}, h, Con{A.AF{A.FK.val{}, El.Quan.fld(r, q), El.Quan.live(r), a1, a1}, Con{A.AF{A.FK.val{}, q, True{}, a2, a2}, fs}}})),
    Mv.Halt(A.AM.need(El.Quan.live(q), A.AS{False{}, h, Con{A.AF{A.FK.val{}, El.Quan.fld(r, q), El.Quan.live(r), a1, a1}, Con{A.AF{A.FK.val{}, q, True{}, a2, a2}, fs}}}))):
  +bud = Me.Budget(x, st, s0)
  +fs2 = Con{A.AF{A.FK.val{}, El.Quan.fld(r, q), El.Quan.live(r), a1, a1}, Con{A.AF{A.FK.val{}, q, True{}, a2, a2}, fs}}
  %Equal.sym(Bool, El.Quan.live(q), True{}, hlive) :
    Lg.Tot(Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()))), Mc.M.do([
      Mc.M.set(Mc.R.p(), Mc.M.q(Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
      Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
      Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
      Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
        Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
      Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
      Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
      sr, bud, Mv.Next(x, st, s0, A.AM.need(_, A.AS{False{}, h, fs2})), Mv.Halt(A.AM.need(_, A.AS{False{}, h, fs2})))
  +o = A.AO.next{A.AS{False{}, h, fs2}}
  +hHr_sw = Hp.h.rts_swap(x, sr, Lr, [], Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}, [], fs, [], hHr)
  cl.rt_head_elim(x, sr, Lr, cy, 0n, Bk.Term.Tup{r, a1, a2}, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}], fs, [], hHr_sw,
    Lg.Tot(Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()))), Mc.M.do([
      Mc.M.set(Mc.R.p(), Mc.M.q(Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
      Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
      Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
      Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
        Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
      Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
      Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
      sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
    +hcy_cell => +eat => +_ => +_ =>
      +etg = Hp.view.tag(U32.to_nat(Lg.St.next(sr)), x, Lg.St.cells(sr), cy, 0n, Bk.Term.Tup{r, a1, a2}, eat)
      +he_tgy = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.y())), sr), Some{Hp.Tg(Lg.St.cells(sr), cy)}, Some{Mc.T.tup()},
        cl.eval_tag(Mc.M.g(Mc.R.y()), sr, cy, hry, hcy_cell), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(sr), cy), Mc.T.tup(), etg))
      +he_and = Equal.trans(Maybe<&2, U32>,
        Cr.Cir.eval(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()))), sr),
        Some{U32.and(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), 1)}, Some{1},
        cl.eval_op(Wa.Wasm.Op.and{}, Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup())), sr,
          Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), 1,
          cl.eval_op(Wa.Wasm.Op.ne{}, Mc.M.g(Mc.R.q()), Mc.M.c(0), sr, Mc.Img.quan(q), 0, hrq, {==}),
          cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()), sr, Mc.T.tup(), Mc.T.tup(), he_tgy, {==})),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), 1), 1, hcond1))
      cl.tot_if_t(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()))), Mc.M.do([
        Mc.M.set(Mc.R.p(), Mc.M.q(Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
        Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
        Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
        Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
          Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
        Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
        Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        Mc.M.halt(2), sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), 1, he_and, {==},
        cl.redex_prj_body(x, st, s0, h, q, r, a1, a2, fs, sr, Lr, cx, cy, iv, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr)))

def cl.redex_prj_tup(q: Bk.Quan, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +h: Bk.Term, +r: Bk.Quan, +a1: Bk.Term, +a2: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, Bk.Term.Tup{r, a1, a2}}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()))), Mc.M.do([
    Mc.M.set(Mc.R.p(), Mc.M.q(Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
    Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
    Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
    Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
      Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
    Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
    sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a1, a2}, fs)),
    Mv.Halt(A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h}, Bk.Term.Tup{r, a1, a2}, fs))):
  match q:
    case Bk.Quan.Q0{}:
      cl.redex_prj_halt(x, st, s0, h, Bk.Quan.Q0{}, Bk.Term.Tup{r, a1, a2}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, {==})
    case Bk.Quan.Q1{}:
      cl.redex_prj_tup_run(x, st, s0, h, Bk.Quan.Q1{}, r, a1, a2, fs, sr, Lr, cx, cy, iv, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr, {==}, {==})
    case Bk.Quan.Q2{}:
      cl.redex_prj_tup_run(x, st, s0, h, Bk.Quan.Q2{}, r, a1, a2, fs, sr, Lr, cx, cy, iv, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr, {==}, {==})

def cl.bool_and_f(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def cl.u32_and_0_r.go(n: Nat, w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n+p:
      match w:
        case WCon{+b, +r}:
          Equal.trans(Word(1n+p), WCon{Bool.and(b, False{}), Word.and(p, r, Word.zero(p))},
            WCon{False{}, Word.and(p, r, Word.zero(p))}, WCon{False{}, Word.zero(p)},
            Equal.cong(Bool, Word(1n+p), z => WCon{z, Word.and(p, r, Word.zero(p))}, Bool.and(b, False{}), False{}, cl.bool_and_f(b)),
            Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, r, Word.zero(p)), Word.zero(p), cl.u32_and_0_r.go(p, r)))

def cl.u32_and_0_r(+a: U32) -> {U32.and(a, 0) == 0 : U32}:
  cl.u32_and_0_r.go(32n, a)

def cl.redex_prj_match_a(a: Bk.Term, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +h: Bk.Term, +q: Bk.Quan, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()))), Mc.M.do([
    Mc.M.set(Mc.R.p(), Mc.M.q(Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
    Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
    Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
    Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
      Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
    Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
    sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h}, a, fs)),
    Mv.Halt(A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h}, a, fs))):
  match a:
    case Bk.Term.Tup{r, a1, a2}:
      cl.redex_prj_tup(q, x, st, s0, h, r, a1, a2, fs, sr, Lr, cx, cy, iv, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr)
    case Bk.Term.Var{i}:
      cl.redex_prj_halt(x, st, s0, h, q, Bk.Term.Var{i}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Ref{k}:
      cl.redex_prj_halt(x, st, s0, h, q, Bk.Term.Ref{k}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Ann{a1, a2}:
      cl.redex_prj_halt(x, st, s0, h, q, Bk.Term.Ann{a1, a2}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Let{p, a1, a2}:
      cl.redex_prj_halt(x, st, s0, h, q, Bk.Term.Let{p, a1, a2}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Typ{a1}:
      cl.redex_prj_halt(x, st, s0, h, q, Bk.Term.Typ{a1}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Min{a1, a2}:
      cl.redex_prj_halt(x, st, s0, h, q, Bk.Term.Min{a1, a2}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.All{p, a1, a2}:
      cl.redex_prj_halt(x, st, s0, h, q, Bk.Term.All{p, a1, a2}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Lam{p, a1}:
      cl.redex_prj_halt(x, st, s0, h, q, Bk.Term.Lam{p, a1}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.App{p, a1, a2}:
      cl.redex_prj_halt(x, st, s0, h, q, Bk.Term.App{p, a1, a2}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Sig{p, a1, a2}:
      cl.redex_prj_halt(x, st, s0, h, q, Bk.Term.Sig{p, a1, a2}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Prj{a1}:
      cl.redex_prj_halt(x, st, s0, h, q, Bk.Term.Prj{a1}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Enu{ks}:
      cl.redex_prj_halt(x, st, s0, h, q, Bk.Term.Enu{ks}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Lab{l}:
      cl.redex_prj_halt(x, st, s0, h, q, Bk.Term.Lab{l}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Mat{j, a1, a2}:
      cl.redex_prj_halt(x, st, s0, h, q, Bk.Term.Mat{j, a1, a2}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Efq{}:
      cl.redex_prj_halt(x, st, s0, h, q, Bk.Term.Efq{}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Eql{a1, a2, a3}:
      cl.redex_prj_halt(x, st, s0, h, q, Bk.Term.Eql{a1, a2, a3}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Rfl{}:
      cl.redex_prj_halt(x, st, s0, h, q, Bk.Term.Rfl{}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Rwt{a1, a2, a3}:
      cl.redex_prj_halt(x, st, s0, h, q, Bk.Term.Rwt{a1, a2, a3}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))

def cl.redex_prj(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +h: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Prj{h}}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.redex(), sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h}, a, fs)),
    Mv.Halt(A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h}, a, fs))):
  +o = A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h}, a, fs)
  +bud = Me.Budget(x, st, s0)
  cl.rt_head_elim(x, sr, Lr, cx, 0n, Bk.Term.Prj{h}, [Hp.Rt{cy, 0n, a}], fs, [], hHr,
    Lg.Tot(Mc.M.redex(), sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
    +hcell => +eat => +_ => +_ =>
      +etg = Hp.view.tag(U32.to_nat(Lg.St.next(sr)), x, Lg.St.cells(sr), cx, 0n, Bk.Term.Prj{h}, eat)
      +he_tg = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.x())), sr), Some{Hp.Tg(Lg.St.cells(sr), cx)}, Some{Mc.T.prj()},
        cl.eval_tag(Mc.M.g(Mc.R.x()), sr, cx, hrx, hcell), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(sr), cx), Mc.T.prj(), etg))
      +he_eq = cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.prj()), sr, Mc.T.prj(), Mc.T.prj(), he_tg, {==})
      cl.redex_skip_lam(sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), cx, Mc.T.prj(), hrx, hcell, etg, {==},
        cl.tot_if_t(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.prj())),
          Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.tup()))), Mc.M.do([
            Mc.M.set(Mc.R.p(), Mc.M.q(Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.y()))), Mc.M.set(Mc.R.k(), Mc.M.f(3n, Mc.M.g(Mc.R.y()))),
            Mc.M.inc(Mc.R.z()), Mc.M.inc(Mc.R.k()),
            Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.k()), Mc.M.c(0)),
            Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.fld(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.q())),
              Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.p()), Mc.M.c(0))))), Mc.M.g(Mc.R.z()), Mc.M.c(0)),
            Mc.M.set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
            Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.mat())),
            Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))),
              Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.do([
                Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
                Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
              Mc.M.do([
                Mc.M.set(Mc.R.n(), Mc.M.f(4n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()),
                Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
                Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))),
          Mc.M.do([
            Mc.M.inc(Mc.R.y()),
            Mc.M.make(Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.q()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))))),
              Mc.M.g(Mc.R.y()), Mc.M.c(0), Mc.M.c(0)),
            Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.c(0)), Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())),
            Mc.M.while(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.app())), Mc.M.do([
              Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))), Mc.M.inc(Mc.R.t1()),
              Mc.M.make(Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(Mc.R.wh())),
                Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))), Mc.M.g(Mc.R.t1()), Mc.M.c(0), Mc.M.c(0)),
              Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wargs())), Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wh(), Mc.M.f(2n, Mc.M.g(Mc.R.wh())))])),
            Mc.M.need(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.ref())), Mc.M.do([
              Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wh()))),
              Mc.M.need(Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)),
                Mc.M.call(
                  Mc.M.do([
                    Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.header(Mc.T.app(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())),
                      Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.y()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
                    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
                  Mc.M.do([Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x())])))]))])),
          sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), 1, he_eq, {==},
          cl.redex_prj_match_a(a, x, st, s0, h, q, fs, sr, Lr, cx, cy, iv, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr))))

# =============================================================================
# Section 6c: M.redex Mat case (Mv.mv.ret.app.mat & Mv.mv.ret.fun.mat)
# =============================================================================

def cl.v_keep_some(z: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.keep(z, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {r == Some{t} : Maybe<&2, Bk.Term>}:
  match z r:
    case False{} Some{+u}:
      K.bool.case(Hp.V.chk(x, m, c, d, u), {Some{u} == Some{t} : Maybe<&2, Bk.Term>},
        ht => {(%ht : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; h) : {Some{u} == Some{t} : Maybe<&2, Bk.Term>}},
        hf =>
          +hnone = {(%hf : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; h) : {None{} == Some{t} : Maybe<&2, Bk.Term>}}
          Empty.absurd({Some{u} == Some{t} : Maybe<&2, Bk.Term>}, (%hnone : K.maybe.T(Bk.Term, _); Unit{})))
    case False{} None{}:
      Empty.absurd({None{} == Some{t} : Maybe<&2, Bk.Term>}, (%h : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} _:
      Empty.absurd({r == Some{t} : Maybe<&2, Bk.Term>}, (%h : K.maybe.T(Bk.Term, _); Unit{}))

def cl.unlab(r: Maybe<&2, Bk.Term>) -> Maybe<&2, List<&2, Word(8n)>>:
  match r:
    case Some{Bk.Term.Lab{k}}: Some{k}
    case _: None{}

def cl.v_lab_some(n: Maybe<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>,
  +h: {Hp.V.lab(n) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}) -> {n == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match n:
    case Some{+j}:
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, List<&2, Word(8n)>>, cl.unlab, Some{Bk.Term.Lab{j}}, Some{Bk.Term.Lab{k}}, h)
    case None{}:
      Empty.absurd({None{} == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, (%h : K.maybe.T(Bk.Term, _); Unit{}))

def cl.unmat_name(r: Maybe<&2, Bk.Term>) -> Maybe<&2, List<&2, Word(8n)>>:
  match r:
    case Some{Bk.Term.Mat{k, _, _}}: Some{k}
    case _: None{}

def cl.v_mat_some(n: Maybe<&2, List<&2, Word(8n)>>, r: Maybe<&2, Bk.Term>, s: Maybe<&2, Bk.Term>,
  +j: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +he: {Hp.V.mat(n, r, s) == Some{Bk.Term.Mat{j, h, m}} : Maybe<&2, Bk.Term>}) -> {n == Some{j} : Maybe<&2, List<&2, Word(8n)>>}:
  match n r s:
    case Some{+k} Some{a} Some{b}:
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, List<&2, Word(8n)>>, cl.unmat_name, Some{Bk.Term.Mat{k, a, b}}, Some{Bk.Term.Mat{j, h, m}}, he)
    case None{} _ _:
      Empty.absurd({None{} == Some{j} : Maybe<&2, List<&2, Word(8n)>>}, (%he : K.maybe.T(Bk.Term, _); Unit{}))
    case Some{k} None{} _:
      Empty.absurd({Some{k} == Some{j} : Maybe<&2, List<&2, Word(8n)>>}, (%he : K.maybe.T(Bk.Term, _); Unit{}))
    case Some{k} Some{_} None{}:
      Empty.absurd({Some{k} == Some{j} : Maybe<&2, List<&2, Word(8n)>>}, (%he : K.maybe.T(Bk.Term, _); Unit{}))

def cl.tm_lab_info(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>,
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}, -G: Type,
  cont: @+hn: {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>} ->
        @+hid: {Hp.Fd(2n, m, c) == Mc.Img.id(Hp.Cx.ks(x), k, 0) : U32} -> G) -> G:
  match g:
    case 0n:
      Empty.absurd(G, (%htm : K.maybe.T(Bk.Term, _); Unit{}))
    case 1n++f:
      +etg = Hp.view.tag(1n+f, x, m, c, 0n, Bk.Term.Lab{k}, htm)
      +hchk = Hp.view.chk(1n+f, x, m, c, 0n, Bk.Term.Lab{k}, htm)
      +hbld = cl.v_keep_some(U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e)),
        x, m, c, 0n, Bk.Term.Lab{k}, htm)
      +hlab = {(%etg : {Hp.V.build(U32.to_nat(_), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e)) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}; hbld) :
        {Hp.V.lab(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c))) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}}
      +hn = cl.v_lab_some(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), k, hlab)
      +t = Bk.Term.Lab{k}
      +p1 = Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t)
      +p2 = p1 && Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), 0n, t)
      +p3 = p2 && Hp.V.fv.ok(m, c)
      +hleaf = K.bool.and_r(p1, Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), 0n, t),
        K.bool.and_l(p2, Hp.V.fv.ok(m, c), K.bool.and_l(p3, Hp.V.st.ok(m, c), hchk)))
      cont(hn, cl.u32_eq_ok(Hp.Fd(2n, m, c), Mc.Img.id(Hp.Cx.ks(x), k, 0), hleaf))

def cl.tm_mat_info(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +j: List<&2, Word(8n)>, +h: Bk.Term, +mh: Bk.Term,
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Mat{j, h, mh}} : Maybe<&2, Bk.Term>}, -G: Type,
  cont: @+hn: {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{j} : Maybe<&2, List<&2, Word(8n)>>} ->
        @+hid: {Hp.Fd(2n, m, c) == Mc.Img.id(Hp.Cx.ks(x), j, 0) : U32} -> G) -> G:
  match g:
    case 0n:
      Empty.absurd(G, (%htm : K.maybe.T(Bk.Term, _); Unit{}))
    case 1n++f:
      +etg = Hp.view.tag(1n+f, x, m, c, 0n, Bk.Term.Mat{j, h, mh}, htm)
      +hchk = Hp.view.chk(1n+f, x, m, c, 0n, Bk.Term.Mat{j, h, mh}, htm)
      +hbld = cl.v_keep_some(U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e)),
        x, m, c, 0n, Bk.Term.Mat{j, h, mh}, htm)
      +hmat = {(%etg : {Hp.V.build(U32.to_nat(_), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e)) == Some{Bk.Term.Mat{j, h, mh}} : Maybe<&2, Bk.Term>}; hbld) :
        {Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 0n), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), 0n)) == Some{Bk.Term.Mat{j, h, mh}} : Maybe<&2, Bk.Term>}}
      +hn = cl.v_mat_some(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 0n), Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), 0n), j, h, mh, hmat)
      +t = Bk.Term.Mat{j, h, mh}
      +p1 = Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t)
      +p2 = p1 && Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), 0n, t)
      +p3 = p2 && Hp.V.fv.ok(m, c)
      +hleaf = K.bool.and_r(p1, Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), 0n, t),
        K.bool.and_l(p2, Hp.V.fv.ok(m, c), K.bool.and_l(p3, Hp.V.st.ok(m, c), hchk)))
      cont(hn, cl.u32_eq_ok(Hp.Fd(2n, m, c), Mc.Img.id(Hp.Cx.ks(x), j, 0), hleaf))

def cl.some_name_inj(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +h: {Some{a} == Some{b} : Maybe<&2, List<&2, Word(8n)>>}) -> {a == b : List<&2, Word(8n)>}:
  Equal.cong(Maybe<&2, List<&2, Word(8n)>>, List<&2, Word(8n)>, z => Maybe.unwrap(&2, List<&2, Word(8n)>, z, a), Some{a}, Some{b}, h)

def cl.mat_lab_eq(+ks: List<&2, List<&2, Word(8n)>>, +ny: U32, +nx: U32, +l: List<&2, Word(8n)>, +j: List<&2, Word(8n)>,
  +hny: {Hp.V.name(ks, ny) == Some{l} : Maybe<&2, List<&2, Word(8n)>>},
  +hidy: {ny == Mc.Img.id(ks, l, 0) : U32},
  +hnx: {Hp.V.name(ks, nx) == Some{j} : Maybe<&2, List<&2, Word(8n)>>},
  +hidx: {nx == Mc.Img.id(ks, j, 0) : U32}) -> {U32.is_eq(ny, nx) == Sd.Name.is_eq(l, j) : Bool}:
  K.bool.case(U32.is_eq(ny, nx), {U32.is_eq(ny, nx) == Sd.Name.is_eq(l, j) : Bool},
    ht =>
      +eny = cl.u32_eq_ok(ny, nx, ht)
      +es = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Some{l}, Hp.V.name(ks, ny), Some{j},
        Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(ks, ny), Some{l}, hny),
        Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(ks, ny), Hp.V.name(ks, nx), Some{j},
          Equal.cong(U32, Maybe<&2, List<&2, Word(8n)>>, z => Hp.V.name(ks, z), ny, nx, eny), hnx))
      +elj = cl.some_name_inj(l, j, es)
      +hneq = {(%elj : {Sd.Name.is_eq(l, _) == True{} : Bool}; cl.name_eq_refl(l)) : {Sd.Name.is_eq(l, j) == True{} : Bool}}
      Equal.trans(Bool, U32.is_eq(ny, nx), True{}, Sd.Name.is_eq(l, j), ht, Equal.sym(Bool, Sd.Name.is_eq(l, j), True{}, hneq)),
    hf =>
      K.bool.case(Sd.Name.is_eq(l, j), {U32.is_eq(ny, nx) == Sd.Name.is_eq(l, j) : Bool},
        hnt =>
          +elj = cl.name_eq_ok(l, j, hnt)
          +eny = Equal.trans(U32, ny, Mc.Img.id(ks, l, 0), nx, hidy,
            Equal.trans(U32, Mc.Img.id(ks, l, 0), Mc.Img.id(ks, j, 0), nx,
              Equal.cong(List<&2, Word(8n)>, U32, z => Mc.Img.id(ks, z, 0), l, j, elj),
              Equal.sym(U32, nx, Mc.Img.id(ks, j, 0), hidx)))
          +heqt = {(%eny : {U32.is_eq(ny, _) == True{} : Bool}; cl.u32_eq_refl(ny)) : {U32.is_eq(ny, nx) == True{} : Bool}}
          K.bool.ff({U32.is_eq(ny, nx) == Sd.Name.is_eq(l, j) : Bool},
            Equal.trans(Bool, False{}, U32.is_eq(ny, nx), True{}, Equal.sym(Bool, U32.is_eq(ny, nx), False{}, hf), heqt)),
        hnf =>
          Equal.trans(Bool, U32.is_eq(ny, nx), False{}, Sd.Name.is_eq(l, j), hf, Equal.sym(Bool, Sd.Name.is_eq(l, j), False{}, hnf))))

def cl.redex_mat_hit(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +j: List<&2, Word(8n)>, +h: Bk.Term, +mh: Bk.Term, +l: List<&2, Word(8n)>,
  +fs: List<&2, A.AF>, +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([
    Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, h, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, h, fs}})):
  +bud = Me.Budget(x, st, s0)
  +o = {A.AO.next{A.AS{False{}, h, fs}} : A.AO}
  +hfix0 = cl.h_fix(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, [], hHr)
  +lt_n = cl.reg_lt(x, sr, Mc.R.n(), hfix0, {==})
  +hcx_cell = cl.rt_head_elim(x, sr, Lr, cx, 0n, Bk.Term.Mat{j, h, mh}, [Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, [], hHr,
    {Lg.St.is_cell(sr, cx) == True{} : Bool}, +hc => +_ => +_ => +_ => hc)
  +cn = Hp.Fd(3n, Lg.St.cells(sr), cx)
  +he_n = cl.eval_field(3n, Mc.M.g(Mc.R.x()), sr, cx, hrx, hcx_cell)
  +s1 = Lg.St.set(sr, Mc.R.n(), cn)
  +hH1 = Hp.h.set(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, [], Mc.R.n(), cn, hHr, {==})
  +hrn1 = cl.reg_set_eq(sr, Mc.R.n(), cn, lt_n)
  +hrx1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.x()), Lg.Reg(sr, Mc.R.x()), Some{cx}, cl.reg_set_ne(sr, Mc.R.n(), cn, Mc.R.x(), lt_n, {==}), hrx)
  +hry1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.y()), Lg.Reg(sr, Mc.R.y()), Some{cy}, cl.reg_set_ne(sr, Mc.R.n(), cn, Mc.R.y(), lt_n, {==}), hry)
  +ef_1 = Equal.trans(U32, Lg.St.first(s1), Lg.St.first(sr), Lg.St.first(st), cl.st_first_set(sr, Mc.R.n(), cn), efr)
  +enx_1 = Equal.trans(U32, Lg.St.next(s1), Lg.St.next(sr), Lg.St.next(st), Lg.next.set(sr, Mc.R.n(), cn), enxr)
  +hstat_1 = {(%Equal.sym(Nat, Me.Stat(s1), Me.Stat(sr), cl.st_stat_set(sr, Mc.R.n(), cn)) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}; hstatr) :
    {Nat.is_le(Me.Stat(s1), Me.Stat(st)) == True{} : Bool}}
  +ecn1 = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(3n, z, cx), Lg.St.cells(s1), Lg.St.cells(sr), Lg.cells.set(sr, Mc.R.n(), cn))
  +hkid1 = {(%ecn1 : {Hp.V.Held(x, s1, Lr, _, 0n, h) && Hp.V.rc(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), _, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), _), x, s1, Lr) == True{} : Bool};
    cl.kid_held_rc(x, s1, Lr, cx, Bk.Term.Mat{j, h, mh}, [Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, [], 3n, h, 0n, hH1, {==}, {==}, {==}, {==})) :
    {Hp.V.Held(x, s1, Lr, cn, 0n, h) && Hp.V.rc(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), cn, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), cn), x, s1, Lr) == True{} : Bool}}
  tinc = R.inc.spec(x, s1, Lr, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, [], Mc.R.n(), cn, 0n, h, hH1, hrn1, hkid1, {==})
  cl.tot_seq_set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.x())),
    Mc.M.do([Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), cn, he_n, lt_n,
    cl.tot_bind_dup(Mc.M.inc(Mc.R.n()),
      Mc.M.do([Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
      s1, 0n, bud,
      s2 => {Hp.H(x, s2, Lr, [Hp.Rt{cn, 0n, h}, Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, []) &&
        R.Kept(s1, s2, Lr, []) && U32.is_eq(Lg.St.next(s2), Lg.St.next(s1)) && Nat.is_le(Me.Stat(s2), Me.Stat(s1)) &&
        I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(s2)) == True{} : Bool},
      Mv.Next(x, st, s0, o), Mv.Halt(o), {==}, tinc,
      +s2 => +hq2 =>
        +q1 = Hp.H(x, s2, Lr, [Hp.Rt{cn, 0n, h}, Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, [])
        +q2 = R.Kept(s1, s2, Lr, [])
        +q3 = U32.is_eq(Lg.St.next(s2), Lg.St.next(s1))
        +q4 = Nat.is_le(Me.Stat(s2), Me.Stat(s1))
        +h14 = K.bool.and_l(q1 && q2 && q3 && q4, I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(s2)), hq2)
        +h13 = K.bool.and_l(q1 && q2 && q3, q4, h14)
        +h12 = K.bool.and_l(q1 && q2, q3, h13)
        +hH2 = K.bool.and_l(q1, q2, h12)
        +hsame2 = K.bool.and_r(Hp.Agree(Lr, Lg.St.cells(s1), Lg.St.cells(s2)), R.Same(s1, s2, []), K.bool.and_r(q1, q2, h12))
        +enx2 = Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), Lg.St.next(st), cl.u32_eq_ok(Lg.St.next(s2), Lg.St.next(s1), K.bool.and_r(q1 && q2, q3, h13)), enx_1)
        +ef2 = Equal.trans(U32, Lg.St.first(s2), Lg.St.first(s1), Lg.St.first(st), cl.same_first(s1, s2, [], hsame2), ef_1)
        +hstat2 = cl.le_trans(Me.Stat(s2), Me.Stat(s1), Me.Stat(st), K.bool.and_r(q1 && q2 && q3, q4, h14), hstat_1)
        +hrn2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.n()), Lg.Reg(s1, Mc.R.n()), Some{cn}, cl.same_reg(s1, s2, [], Mc.R.n(), hsame2, {==}), hrn1)
        +hrx2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.x()), Lg.Reg(s1, Mc.R.x()), Some{cx}, cl.same_reg(s1, s2, [], Mc.R.x(), hsame2, {==}), hrx1)
        +hry2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.y()), Lg.Reg(s1, Mc.R.y()), Some{cy}, cl.same_reg(s1, s2, [], Mc.R.y(), hsame2, {==}), hry1)
        +hH2a = Hp.h.rts_swap(x, s2, Lr, [Hp.Rt{cn, 0n, h}], Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}, [], fs, [], hH2)
        +hH2b = Hp.h.rts_swap(x, s2, Lr, [], Hp.Rt{cn, 0n, h}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}], fs, [], hH2a)
        tdec1 = R.dec.spec(x, s2, Lr, [Hp.Rt{cn, 0n, h}, Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}], fs, [], Mc.R.y(), cy, 0n, Bk.Term.Lab{l}, hH2b, hry2, {==})
        cl.tot_bind_ex(Mc.M.dec(Mc.R.y()),
          Mc.M.do([Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
          s2, 0n, bud,
          s3 => L3 => {Hp.H(x, s3, L3, [Hp.Rt{cn, 0n, h}, Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}], fs, []) &&
            R.Kept(s2, s3, L3, Mc.M.dec.scr()) && R.Shrunk(L3, Lr) && U32.is_eq(Lg.St.next(s3), Lg.St.next(s2)) &&
            Nat.is_le(Me.Stat(s3), Me.Stat(s2)) && I.ImgOK.agree(x, Lg.St.cells(s2), Lg.St.cells(s3)) == True{} : Bool},
          Mv.Next(x, st, s0, o), Mv.Halt(o), {==}, tdec1,
          +s3 => +L3 => +hq3 =>
              +p1 = Hp.H(x, s3, L3, [Hp.Rt{cn, 0n, h}, Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}], fs, [])
              +p2 = R.Kept(s2, s3, L3, Mc.M.dec.scr())
              +p3 = R.Shrunk(L3, Lr)
              +p4 = U32.is_eq(Lg.St.next(s3), Lg.St.next(s2))
              +p5 = Nat.is_le(Me.Stat(s3), Me.Stat(s2))
              +hp15 = K.bool.and_l(p1 && p2 && p3 && p4 && p5, I.ImgOK.agree(x, Lg.St.cells(s2), Lg.St.cells(s3)), hq3)
              +hp14 = K.bool.and_l(p1 && p2 && p3 && p4, p5, hp15)
              +hp13 = K.bool.and_l(p1 && p2 && p3, p4, hp14)
              +hp12 = K.bool.and_l(p1 && p2, p3, hp13)
              +hH3 = K.bool.and_l(p1, p2, hp12)
              +hsame3 = K.bool.and_r(Hp.Agree(L3, Lg.St.cells(s2), Lg.St.cells(s3)), R.Same(s2, s3, Mc.M.dec.scr()), K.bool.and_r(p1, p2, hp12))
              +enx3 = Equal.trans(U32, Lg.St.next(s3), Lg.St.next(s2), Lg.St.next(st), cl.u32_eq_ok(Lg.St.next(s3), Lg.St.next(s2), K.bool.and_r(p1 && p2 && p3, p4, hp14)), enx2)
              +ef3 = Equal.trans(U32, Lg.St.first(s3), Lg.St.first(s2), Lg.St.first(st), cl.same_first(s2, s3, Mc.M.dec.scr(), hsame3), ef2)
              +hstat3 = cl.le_trans(Me.Stat(s3), Me.Stat(s2), Me.Stat(st), K.bool.and_r(p1 && p2 && p3 && p4, p5, hp15), hstat2)
              +hrn3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.n()), Lg.Reg(s2, Mc.R.n()), Some{cn}, cl.same_reg(s2, s3, Mc.M.dec.scr(), Mc.R.n(), hsame3, {==}), hrn2)
              +hrx3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.x()), Lg.Reg(s2, Mc.R.x()), Some{cx}, cl.same_reg(s2, s3, Mc.M.dec.scr(), Mc.R.x(), hsame3, {==}), hrx2)
              +hH3s = Hp.h.rts_swap(x, s3, L3, [], Hp.Rt{cn, 0n, h}, Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, [], fs, [], hH3)
              tdec2 = R.dec.spec(x, s3, L3, [Hp.Rt{cn, 0n, h}], fs, [], Mc.R.x(), cx, 0n, Bk.Term.Mat{j, h, mh}, hH3s, hrx3, {==})
              cl.tot_bind_ex(Mc.M.dec(Mc.R.x()),
                Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
                s3, 0n, bud,
                s4 => L4 => {Hp.H(x, s4, L4, [Hp.Rt{cn, 0n, h}], fs, []) &&
                  R.Kept(s3, s4, L4, Mc.M.dec.scr()) && R.Shrunk(L4, L3) && U32.is_eq(Lg.St.next(s4), Lg.St.next(s3)) &&
                  Nat.is_le(Me.Stat(s4), Me.Stat(s3)) && I.ImgOK.agree(x, Lg.St.cells(s3), Lg.St.cells(s4)) == True{} : Bool},
                Mv.Next(x, st, s0, o), Mv.Halt(o), {==}, tdec2,
                +s4 => +L4 => +hq4 =>
                    +r1 = Hp.H(x, s4, L4, [Hp.Rt{cn, 0n, h}], fs, [])
                    +r2 = R.Kept(s3, s4, L4, Mc.M.dec.scr())
                    +r3 = R.Shrunk(L4, L3)
                    +r4 = U32.is_eq(Lg.St.next(s4), Lg.St.next(s3))
                    +r5 = Nat.is_le(Me.Stat(s4), Me.Stat(s3))
                    +hr15 = K.bool.and_l(r1 && r2 && r3 && r4 && r5, I.ImgOK.agree(x, Lg.St.cells(s3), Lg.St.cells(s4)), hq4)
                    +hr14 = K.bool.and_l(r1 && r2 && r3 && r4, r5, hr15)
                    +hr13 = K.bool.and_l(r1 && r2 && r3, r4, hr14)
                    +hr12 = K.bool.and_l(r1 && r2, r3, hr13)
                    +hH4 = K.bool.and_l(r1, r2, hr12)
                    +hsame4 = K.bool.and_r(Hp.Agree(L4, Lg.St.cells(s3), Lg.St.cells(s4)), R.Same(s3, s4, Mc.M.dec.scr()), K.bool.and_r(r1, r2, hr12))
                    +enx4 = Equal.trans(U32, Lg.St.next(s4), Lg.St.next(s3), Lg.St.next(st), cl.u32_eq_ok(Lg.St.next(s4), Lg.St.next(s3), K.bool.and_r(r1 && r2 && r3, r4, hr14)), enx3)
                    +ef4 = Equal.trans(U32, Lg.St.first(s4), Lg.St.first(s3), Lg.St.first(st), cl.same_first(s3, s4, Mc.M.dec.scr(), hsame4), ef3)
                    +hstat4 = cl.le_trans(Me.Stat(s4), Me.Stat(s3), Me.Stat(st), K.bool.and_r(r1 && r2 && r3 && r4, r5, hr15), hstat3)
                    +hrn4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.n()), Lg.Reg(s3, Mc.R.n()), Some{cn}, cl.same_reg(s3, s4, Mc.M.dec.scr(), Mc.R.n(), hsame4, {==}), hrn3)
                    cl.finish_focus_mode0(x, st, s0, s4, L4, cn, h, fs, List.length(&2, U32, Hp.V.Live(st)),
                      ef1, ef4, cl.hw_of_eq_next(st, s4, Hp.Cx.fi(x), List.length(&2, U32, Hp.V.Live(st)), enx4),
                      cl.live_plus_c_need(x, st, s0, 0n, iv, N.toLe(0n, 16n, {==})), hstat4, hrn4, hH4)))))

def cl.redex_mat_miss(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +j: List<&2, Word(8n)>, +h: Bk.Term, +mh: Bk.Term, +l: List<&2, Word(8n)>,
  +fs: List<&2, A.AF>, +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([
    Mc.M.set(Mc.R.n(), Mc.M.f(4n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()),
    Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
    Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, mh, Con{A.AF{A.FK.val{}, q, True{}, Bk.Term.Lab{l}, Bk.Term.Lab{l}}, fs}}}),
    Mv.Halt(A.AO.next{A.AS{False{}, mh, Con{A.AF{A.FK.val{}, q, True{}, Bk.Term.Lab{l}, Bk.Term.Lab{l}}, fs}}})):
  +bud = Me.Budget(x, st, s0)
  +fr = {A.AF{A.FK.val{}, q, True{}, Bk.Term.Lab{l}, Bk.Term.Lab{l}} : A.AF}
  +o = {A.AO.next{A.AS{False{}, mh, Con{fr, fs}}} : A.AO}
  +hfix0 = cl.h_fix(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, [], hHr)
  +lt_n = cl.reg_lt(x, sr, Mc.R.n(), hfix0, {==})
  +hcx_cell = cl.rt_head_elim(x, sr, Lr, cx, 0n, Bk.Term.Mat{j, h, mh}, [Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, [], hHr,
    {Lg.St.is_cell(sr, cx) == True{} : Bool}, +hc => +_ => +_ => +_ => hc)
  +cn = Hp.Fd(4n, Lg.St.cells(sr), cx)
  +he_n = cl.eval_field(4n, Mc.M.g(Mc.R.x()), sr, cx, hrx, hcx_cell)
  +s1 = Lg.St.set(sr, Mc.R.n(), cn)
  +hH1 = Hp.h.set(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, [], Mc.R.n(), cn, hHr, {==})
  +hrn1 = cl.reg_set_eq(sr, Mc.R.n(), cn, lt_n)
  +hrx1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.x()), Lg.Reg(sr, Mc.R.x()), Some{cx}, cl.reg_set_ne(sr, Mc.R.n(), cn, Mc.R.x(), lt_n, {==}), hrx)
  +hry1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.y()), Lg.Reg(sr, Mc.R.y()), Some{cy}, cl.reg_set_ne(sr, Mc.R.n(), cn, Mc.R.y(), lt_n, {==}), hry)
  +hrq1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.q()), Lg.Reg(sr, Mc.R.q()), Some{Mc.Img.quan(q)}, cl.reg_set_ne(sr, Mc.R.n(), cn, Mc.R.q(), lt_n, {==}), hrq)
  +ef_1 = Equal.trans(U32, Lg.St.first(s1), Lg.St.first(sr), Lg.St.first(st), cl.st_first_set(sr, Mc.R.n(), cn), efr)
  +enx_1 = Equal.trans(U32, Lg.St.next(s1), Lg.St.next(sr), Lg.St.next(st), Lg.next.set(sr, Mc.R.n(), cn), enxr)
  +hstat_1 = {(%Equal.sym(Nat, Me.Stat(s1), Me.Stat(sr), cl.st_stat_set(sr, Mc.R.n(), cn)) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}; hstatr) :
    {Nat.is_le(Me.Stat(s1), Me.Stat(st)) == True{} : Bool}}
  +ecn1 = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(4n, z, cx), Lg.St.cells(s1), Lg.St.cells(sr), Lg.cells.set(sr, Mc.R.n(), cn))
  +hkid1 = {(%ecn1 : {Hp.V.Held(x, s1, Lr, _, 0n, mh) && Hp.V.rc(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), _, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), _), x, s1, Lr) == True{} : Bool};
    cl.kid_held_rc(x, s1, Lr, cx, Bk.Term.Mat{j, h, mh}, [Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, [], 4n, mh, 0n, hH1, {==}, {==}, {==}, {==})) :
    {Hp.V.Held(x, s1, Lr, cn, 0n, mh) && Hp.V.rc(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), cn, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s1)), Lg.St.cells(s1), cn), x, s1, Lr) == True{} : Bool}}
  tinc = R.inc.spec(x, s1, Lr, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, [], Mc.R.n(), cn, 0n, mh, hH1, hrn1, hkid1, {==})
  cl.tot_seq_set(Mc.R.n(), Mc.M.f(4n, Mc.M.g(Mc.R.x())),
    Mc.M.do([Mc.M.inc(Mc.R.n()), Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
      Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), cn, he_n, lt_n,
    cl.tot_bind_dup(Mc.M.inc(Mc.R.n()),
      Mc.M.do([Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
        Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
      s1, 0n, bud,
      s2 => {Hp.H(x, s2, Lr, [Hp.Rt{cn, 0n, mh}, Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, []) &&
        R.Kept(s1, s2, Lr, []) && U32.is_eq(Lg.St.next(s2), Lg.St.next(s1)) && Nat.is_le(Me.Stat(s2), Me.Stat(s1)) &&
        I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(s2)) == True{} : Bool},
      Mv.Next(x, st, s0, o), Mv.Halt(o), {==}, tinc,
      +s2 => +hq2 =>
        +q1 = Hp.H(x, s2, Lr, [Hp.Rt{cn, 0n, mh}, Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, [])
        +q2 = R.Kept(s1, s2, Lr, [])
        +q3 = U32.is_eq(Lg.St.next(s2), Lg.St.next(s1))
        +q4 = Nat.is_le(Me.Stat(s2), Me.Stat(s1))
        +h14 = K.bool.and_l(q1 && q2 && q3 && q4, I.ImgOK.agree(x, Lg.St.cells(s1), Lg.St.cells(s2)), hq2)
        +h13 = K.bool.and_l(q1 && q2 && q3, q4, h14)
        +h12 = K.bool.and_l(q1 && q2, q3, h13)
        +hH2 = K.bool.and_l(q1, q2, h12)
        +hsame2 = K.bool.and_r(Hp.Agree(Lr, Lg.St.cells(s1), Lg.St.cells(s2)), R.Same(s1, s2, []), K.bool.and_r(q1, q2, h12))
        +enx2 = Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), Lg.St.next(st), cl.u32_eq_ok(Lg.St.next(s2), Lg.St.next(s1), K.bool.and_r(q1 && q2, q3, h13)), enx_1)
        +ef2 = Equal.trans(U32, Lg.St.first(s2), Lg.St.first(s1), Lg.St.first(st), cl.same_first(s1, s2, [], hsame2), ef_1)
        +hstat2 = cl.le_trans(Me.Stat(s2), Me.Stat(s1), Me.Stat(st), K.bool.and_r(q1 && q2 && q3, q4, h14), hstat_1)
        +hrn2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.n()), Lg.Reg(s1, Mc.R.n()), Some{cn}, cl.same_reg(s1, s2, [], Mc.R.n(), hsame2, {==}), hrn1)
        +hrx2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.x()), Lg.Reg(s1, Mc.R.x()), Some{cx}, cl.same_reg(s1, s2, [], Mc.R.x(), hsame2, {==}), hrx1)
        +hry2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.y()), Lg.Reg(s1, Mc.R.y()), Some{cy}, cl.same_reg(s1, s2, [], Mc.R.y(), hsame2, {==}), hry1)
        +hrq2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.q()), Lg.Reg(s1, Mc.R.q()), Some{Mc.Img.quan(q)}, cl.same_reg(s1, s2, [], Mc.R.q(), hsame2, {==}), hrq1)
        +hH2a = Hp.h.rts_swap(x, s2, Lr, [Hp.Rt{cn, 0n, mh}], Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}, [], fs, [], hH2)
        +hH2b = Hp.h.rts_swap(x, s2, Lr, [], Hp.Rt{cn, 0n, mh}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}], fs, [], hH2a)
        +ws = {[Mc.R.fr(), Mc.R.free()] : List<&2, Nat>}
        +he_h = cl.ev_header_q(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known()), x, s2, Lr, ws, q, Mc.F.known(),
          cl.ev_get(Mc.R.q(), x, s2, Lr, ws, Mc.Img.quan(q), {==}, hrq2), {==})
        +hevs = cl.evs_3(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0),
          x, s2, Lr, ws, R.Fr.header(fr), cy, 0, he_h, cl.ev_get(Mc.R.y(), x, s2, Lr, ws, cy, {==}, hry2), {==})
        tpush = R.push.spec(x, s2, Lr, [Hp.Rt{cn, 0n, mh}, Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}], fs, [],
          fr, Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0), cy, 0, hH2b, hevs)
        +hbud = cl.bytes_le_budget(x, st, s0, 1n+List.length(&2, U32, Lr),
          N.le_trans(1n+List.length(&2, U32, Lr), 1n+List.length(&2, U32, Hp.V.Live(st)), Me.Need(Hp.Cx.ds(x), st, s0),
            N.toLe(1n+List.length(&2, U32, Lr), 1n+List.length(&2, U32, Hp.V.Live(st)), hlr),
            cl.live_plus_c_need(x, st, s0, 1n, iv, N.toLe(1n, 16n, {==}))))
        cl.tot_bind_ex(Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
          Mc.M.do([Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
          s2, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, Lr)), bud,
          s3 => L3 => {Hp.H(x, s3, L3, [Hp.Rt{cn, 0n, mh}, Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}], Con{fr, fs}, []) &&
            R.Kept(s2, s3, Lr, Mc.M.push.scr()) && Nat.is_le(List.length(&2, U32, L3), 1n+List.length(&2, U32, Lr)) &&
            R.Hw(s2, s3, Hp.Cx.fi(x), 1n+List.length(&2, U32, Lr)) && Nat.is_le(Me.Stat(s3), Me.Stat(s2)) == True{} : Bool},
          Mv.Next(x, st, s0, o), Mv.Halt(o), hbud, tpush,
          +s3 => +L3 => +hq3 =>
              +p1 = Hp.H(x, s3, L3, [Hp.Rt{cn, 0n, mh}, Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}], Con{fr, fs}, [])
              +p2 = R.Kept(s2, s3, Lr, Mc.M.push.scr())
              +p3 = Nat.is_le(List.length(&2, U32, L3), 1n+List.length(&2, U32, Lr))
              +p4 = R.Hw(s2, s3, Hp.Cx.fi(x), 1n+List.length(&2, U32, Lr))
              +hp14 = K.bool.and_l(p1 && p2 && p3 && p4, Nat.is_le(Me.Stat(s3), Me.Stat(s2)), hq3)
              +hp13 = K.bool.and_l(p1 && p2 && p3, p4, hp14)
              +hp12 = K.bool.and_l(p1 && p2, p3, hp13)
              +hH3 = K.bool.and_l(p1, p2, hp12)
              +hsame3 = K.bool.and_r(Hp.Agree(Lr, Lg.St.cells(s2), Lg.St.cells(s3)), R.Same(s2, s3, Mc.M.push.scr()), K.bool.and_r(p1, p2, hp12))
              +hhw3 = cl.hw_trans(st, s2, s3, Hp.Cx.fi(x), 1n+List.length(&2, U32, Lr), 1n+List.length(&2, U32, Lr), 1n+List.length(&2, U32, Hp.V.Live(st)),
                cl.hw_of_eq_next(st, s2, Hp.Cx.fi(x), 1n+List.length(&2, U32, Lr), enx2), K.bool.and_r(p1 && p2 && p3, p4, hp14), hlr, hlr)
              +hstat3 = cl.le_trans(Me.Stat(s3), Me.Stat(s2), Me.Stat(st), K.bool.and_r(p1 && p2 && p3 && p4, Nat.is_le(Me.Stat(s3), Me.Stat(s2)), hq3), hstat2)
              +ef3 = Equal.trans(U32, Lg.St.first(s3), Lg.St.first(s2), Lg.St.first(st), cl.same_first(s2, s3, Mc.M.push.scr(), hsame3), ef2)
              +hrn3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.n()), Lg.Reg(s2, Mc.R.n()), Some{cn}, cl.same_reg(s2, s3, Mc.M.push.scr(), Mc.R.n(), hsame3, {==}), hrn2)
              +hrx3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.x()), Lg.Reg(s2, Mc.R.x()), Some{cx}, cl.same_reg(s2, s3, Mc.M.push.scr(), Mc.R.x(), hsame3, {==}), hrx2)
              +hH3s = Hp.h.rts_swap(x, s3, L3, [], Hp.Rt{cn, 0n, mh}, Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, [], Con{fr, fs}, [], hH3)
              tdec = R.dec.spec(x, s3, L3, [Hp.Rt{cn, 0n, mh}], Con{fr, fs}, [], Mc.R.x(), cx, 0n, Bk.Term.Mat{j, h, mh}, hH3s, hrx3, {==})
              cl.tot_bind_ex(Mc.M.dec(Mc.R.x()),
                Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
                s3, 0n, bud,
                s4 => L4 => {Hp.H(x, s4, L4, [Hp.Rt{cn, 0n, mh}], Con{fr, fs}, []) &&
                  R.Kept(s3, s4, L4, Mc.M.dec.scr()) && R.Shrunk(L4, L3) && U32.is_eq(Lg.St.next(s4), Lg.St.next(s3)) &&
                  Nat.is_le(Me.Stat(s4), Me.Stat(s3)) && I.ImgOK.agree(x, Lg.St.cells(s3), Lg.St.cells(s4)) == True{} : Bool},
                Mv.Next(x, st, s0, o), Mv.Halt(o), {==}, tdec,
                +s4 => +L4 => +hq4 =>
                    +r1 = Hp.H(x, s4, L4, [Hp.Rt{cn, 0n, mh}], Con{fr, fs}, [])
                    +r2 = R.Kept(s3, s4, L4, Mc.M.dec.scr())
                    +r3 = R.Shrunk(L4, L3)
                    +r4 = U32.is_eq(Lg.St.next(s4), Lg.St.next(s3))
                    +r5 = Nat.is_le(Me.Stat(s4), Me.Stat(s3))
                    +hr15 = K.bool.and_l(r1 && r2 && r3 && r4 && r5, I.ImgOK.agree(x, Lg.St.cells(s3), Lg.St.cells(s4)), hq4)
                    +hr14 = K.bool.and_l(r1 && r2 && r3 && r4, r5, hr15)
                    +hr13 = K.bool.and_l(r1 && r2 && r3, r4, hr14)
                    +hr12 = K.bool.and_l(r1 && r2, r3, hr13)
                    +hH4 = K.bool.and_l(r1, r2, hr12)
                    +hsame4 = K.bool.and_r(Hp.Agree(L4, Lg.St.cells(s3), Lg.St.cells(s4)), R.Same(s3, s4, Mc.M.dec.scr()), K.bool.and_r(r1, r2, hr12))
                    +enx4 = cl.u32_eq_ok(Lg.St.next(s4), Lg.St.next(s3), K.bool.and_r(r1 && r2 && r3, r4, hr14))
                    +hhw4 = cl.hw_trans(st, s3, s4, Hp.Cx.fi(x), 1n+List.length(&2, U32, Hp.V.Live(st)), 1n+List.length(&2, U32, Hp.V.Live(st)), 1n+List.length(&2, U32, Hp.V.Live(st)),
                      hhw3, cl.hw_of_eq_next(s3, s4, Hp.Cx.fi(x), 1n+List.length(&2, U32, Hp.V.Live(st)), enx4),
                      cl.le_refl(1n+List.length(&2, U32, Hp.V.Live(st))), cl.le_refl(1n+List.length(&2, U32, Hp.V.Live(st))))
                    +hstat4 = cl.le_trans(Me.Stat(s4), Me.Stat(s3), Me.Stat(st), K.bool.and_r(r1 && r2 && r3 && r4, r5, hr15), hstat3)
                    +ef4 = Equal.trans(U32, Lg.St.first(s4), Lg.St.first(s3), Lg.St.first(st), cl.same_first(s3, s4, Mc.M.dec.scr(), hsame4), ef3)
                    +hrn4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.n()), Lg.Reg(s3, Mc.R.n()), Some{cn}, cl.same_reg(s3, s4, Mc.M.dec.scr(), Mc.R.n(), hsame4, {==}), hrn3)
                    cl.finish_focus_mode0(x, st, s0, s4, L4, cn, mh, Con{fr, fs}, 1n+List.length(&2, U32, Hp.V.Live(st)),
                      ef1, ef4, hhw4, cl.live_plus_c_need(x, st, s0, 1n, iv, N.toLe(1n, 16n, {==})), hstat4, hrn4, hH4)))))

def cl.redex_mat_branch(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +q: Bk.Quan, +j: List<&2, Word(8n)>, +h: Bk.Term, +mh: Bk.Term, +l: List<&2, Word(8n)>,
  +fs: List<&2, A.AF>, +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))),
    Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
      Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.f(4n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()),
      Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
      Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
    sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AO.next{A.AM.mat(Sd.Name.is_eq(l, j), q, l, h, mh, fs)}),
    Mv.Halt(A.AO.next{A.AM.mat(Sd.Name.is_eq(l, j), q, l, h, mh, fs)})):
  +bud = Me.Budget(x, st, s0)
  +o = {A.AO.next{A.AM.mat(Sd.Name.is_eq(l, j), q, l, h, mh, fs)} : A.AO}
  +st_hit = {Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]) : Cr.Cir.Stmt}
  +st_miss = {Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.f(4n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()),
    Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
    Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]) : Cr.Cir.Stmt}
  +hHr_sw = Hp.h.rts_swap(x, sr, Lr, [], Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}, [], fs, [], hHr)
  cl.rt_head_elim(x, sr, Lr, cx, 0n, Bk.Term.Mat{j, h, mh}, [Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, [], hHr,
    Lg.Tot(Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), st_hit, st_miss), sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
    +hcx_cell => +eat_x => +_ => +_ =>
      cl.rt_head_elim(x, sr, Lr, cy, 0n, Bk.Term.Lab{l}, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}], fs, [], hHr_sw,
        Lg.Tot(Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), st_hit, st_miss), sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
        +hcy_cell => +eat_y => +_ => +_ =>
          cl.tm_mat_info(U32.to_nat(Lg.St.next(sr)), x, Lg.St.cells(sr), cx, j, h, mh, eat_x,
            Lg.Tot(Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), st_hit, st_miss), sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
            +hnx => +hidx =>
              cl.tm_lab_info(U32.to_nat(Lg.St.next(sr)), x, Lg.St.cells(sr), cy, l, eat_y,
                Lg.Tot(Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), st_hit, st_miss), sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
                +hny => +hidy =>
                  +ee = cl.mat_lab_eq(Hp.Cx.ks(x), Hp.Fd(2n, Lg.St.cells(sr), cy), Hp.Fd(2n, Lg.St.cells(sr), cx), l, j, hny, hidy, hnx, hidx)
                  +he_eq = Equal.trans(Maybe<&2, U32>,
                    Cr.Cir.eval(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), sr),
                    Some{Bool.to_u32(U32.is_eq(Hp.Fd(2n, Lg.St.cells(sr), cy), Hp.Fd(2n, Lg.St.cells(sr), cx)))},
                    Some{Bool.to_u32(Sd.Name.is_eq(l, j))},
                    cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x())), sr,
                      Hp.Fd(2n, Lg.St.cells(sr), cy), Hp.Fd(2n, Lg.St.cells(sr), cx),
                      cl.eval_field(2n, Mc.M.g(Mc.R.y()), sr, cy, hry, hcy_cell),
                      cl.eval_field(2n, Mc.M.g(Mc.R.x()), sr, cx, hrx, hcx_cell)),
                    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)},
                      U32.is_eq(Hp.Fd(2n, Lg.St.cells(sr), cy), Hp.Fd(2n, Lg.St.cells(sr), cx)), Sd.Name.is_eq(l, j), ee))
                  K.bool.case(Sd.Name.is_eq(l, j),
                    Lg.Tot(Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), st_hit, st_miss), sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
                    ht =>
                      %Equal.sym(Bool, Sd.Name.is_eq(l, j), True{}, ht) :
                        Lg.Tot(Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), st_hit, st_miss), sr, bud,
                          Mv.Next(x, st, s0, A.AO.next{A.AM.mat(_, q, l, h, mh, fs)}), Mv.Halt(A.AO.next{A.AM.mat(_, q, l, h, mh, fs)}))
                      +he1 = {(%ht : {Cr.Cir.eval(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), sr) == Some{Bool.to_u32(_)} : Maybe<&2, U32>}; he_eq) :
                        {Cr.Cir.eval(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), sr) == Some{1} : Maybe<&2, U32>}}
                      cl.tot_if_t(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), st_hit, st_miss, sr, bud,
                        Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, h, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, h, fs}}), 1, he1, {==},
                        cl.redex_mat_hit(x, st, s0, j, h, mh, l, fs, sr, Lr, cx, cy, iv, ef1, efr, enxr, hstatr, hrx, hry, hHr)),
                    hf =>
                      %Equal.sym(Bool, Sd.Name.is_eq(l, j), False{}, hf) :
                        Lg.Tot(Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), st_hit, st_miss), sr, bud,
                          Mv.Next(x, st, s0, A.AO.next{A.AM.mat(_, q, l, h, mh, fs)}), Mv.Halt(A.AO.next{A.AM.mat(_, q, l, h, mh, fs)}))
                      +he0 = {(%hf : {Cr.Cir.eval(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), sr) == Some{Bool.to_u32(_)} : Maybe<&2, U32>}; he_eq) :
                        {Cr.Cir.eval(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), sr) == Some{0} : Maybe<&2, U32>}}
                      cl.tot_if_f(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), st_hit, st_miss, sr, bud,
                        Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, mh, Con{A.AF{A.FK.val{}, q, True{}, Bk.Term.Lab{l}, Bk.Term.Lab{l}}, fs}}}),
                        Mv.Halt(A.AO.next{A.AS{False{}, mh, Con{A.AF{A.FK.val{}, q, True{}, Bk.Term.Lab{l}, Bk.Term.Lab{l}}, fs}}}), 0, he0, {==},
                        cl.redex_mat_miss(x, st, s0, q, j, h, mh, l, fs, sr, Lr, cx, cy, iv, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr)))))))

def cl.redex_mat_halt(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +j: List<&2, Word(8n)>, +h: Bk.Term, +mh: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool},
  +he_o: {A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j, h, mh}, a, fs) == A.AO.halt{2, []} : A.AO},
  +hcond0: {U32.and(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), Bool.to_u32(U32.is_eq(Hp.V.tag(a), Mc.T.lab()))) == 0 : U32}) ->
  Lg.Tot(Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))),
    Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))),
      Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
        Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.f(4n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()),
        Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
        Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))),
    sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j, h, mh}, a, fs)),
    Mv.Halt(A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j, h, mh}, a, fs))):
  +bud = Me.Budget(x, st, s0)
  +st_body = {Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))),
    Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
      Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.f(4n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()),
      Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
      Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])) : Cr.Cir.Stmt}
  %Equal.sym(A.AO, A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j, h, mh}, a, fs), A.AO.halt{2, []}, he_o) :
    Lg.Tot(Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))), st_body),
      sr, bud, Mv.Next(x, st, s0, _), Mv.Halt(_))
  +hHr_sw = Hp.h.rts_swap(x, sr, Lr, [], Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, a}, [], fs, [], hHr)
  cl.rt_head_elim(x, sr, Lr, cy, 0n, a, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}], fs, [], hHr_sw,
    Lg.Tot(Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))), st_body),
      sr, bud, Mv.Next(x, st, s0, A.AO.halt{2, []}), Mv.Halt(A.AO.halt{2, []})),
    +hcy_cell => +eat => +_ => +_ =>
      +etg = Hp.view.tag(U32.to_nat(Lg.St.next(sr)), x, Lg.St.cells(sr), cy, 0n, a, eat)
      +he_tgy = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.y())), sr), Some{Hp.Tg(Lg.St.cells(sr), cy)}, Some{Hp.V.tag(a)},
        cl.eval_tag(Mc.M.g(Mc.R.y()), sr, cy, hry, hcy_cell), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(sr), cy), Hp.V.tag(a), etg))
      +he_and = Equal.trans(Maybe<&2, U32>,
        Cr.Cir.eval(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))), sr),
        Some{U32.and(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), Bool.to_u32(U32.is_eq(Hp.V.tag(a), Mc.T.lab())))}, Some{0},
        cl.eval_op(Wa.Wasm.Op.and{}, Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab())), sr,
          Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), Bool.to_u32(U32.is_eq(Hp.V.tag(a), Mc.T.lab())),
          cl.eval_op(Wa.Wasm.Op.ne{}, Mc.M.g(Mc.R.q()), Mc.M.c(0), sr, Mc.Img.quan(q), 0, hrq, {==}),
          cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()), sr, Hp.V.tag(a), Mc.T.lab(), he_tgy, {==})),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
          U32.and(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), Bool.to_u32(U32.is_eq(Hp.V.tag(a), Mc.T.lab()))), 0, hcond0))
      cl.tot_if_f(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))),
        st_body, Mc.M.halt(2), sr, bud, Mv.Next(x, st, s0, A.AO.halt{2, []}), Mv.Halt(A.AO.halt{2, []}), 0, he_and, {==}, cl.halt2(x, st, s0, sr)))

def cl.redex_mat_lab_run(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +j: List<&2, Word(8n)>, +h: Bk.Term, +mh: Bk.Term, +q: Bk.Quan, +l: List<&2, Word(8n)>, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, []) == True{} : Bool},
  +hlive: {El.Quan.live(q) == True{} : Bool},
  +hcond1: {U32.and(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), 1) == 1 : U32}) ->
  Lg.Tot(Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))),
    Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))),
      Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
        Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.f(4n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()),
        Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
        Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))),
    sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AM.need(El.Quan.live(q), A.AM.mat(Sd.Name.is_eq(l, j), q, l, h, mh, fs))),
    Mv.Halt(A.AM.need(El.Quan.live(q), A.AM.mat(Sd.Name.is_eq(l, j), q, l, h, mh, fs)))):
  +bud = Me.Budget(x, st, s0)
  +st_body = {Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))),
    Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
      Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.f(4n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()),
      Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
      Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])) : Cr.Cir.Stmt}
  %Equal.sym(Bool, El.Quan.live(q), True{}, hlive) :
    Lg.Tot(Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))), st_body),
      sr, bud, Mv.Next(x, st, s0, A.AM.need(_, A.AM.mat(Sd.Name.is_eq(l, j), q, l, h, mh, fs))),
      Mv.Halt(A.AM.need(_, A.AM.mat(Sd.Name.is_eq(l, j), q, l, h, mh, fs))))
  +o = {A.AO.next{A.AM.mat(Sd.Name.is_eq(l, j), q, l, h, mh, fs)} : A.AO}
  +hHr_sw = Hp.h.rts_swap(x, sr, Lr, [], Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}, [], fs, [], hHr)
  cl.rt_head_elim(x, sr, Lr, cy, 0n, Bk.Term.Lab{l}, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}], fs, [], hHr_sw,
    Lg.Tot(Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))), st_body),
      sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
    +hcy_cell => +eat => +_ => +_ =>
      +etg = Hp.view.tag(U32.to_nat(Lg.St.next(sr)), x, Lg.St.cells(sr), cy, 0n, Bk.Term.Lab{l}, eat)
      +he_tgy = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.y())), sr), Some{Hp.Tg(Lg.St.cells(sr), cy)}, Some{Mc.T.lab()},
        cl.eval_tag(Mc.M.g(Mc.R.y()), sr, cy, hry, hcy_cell), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(sr), cy), Mc.T.lab(), etg))
      +he_and = Equal.trans(Maybe<&2, U32>,
        Cr.Cir.eval(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))), sr),
        Some{U32.and(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), 1)}, Some{1},
        cl.eval_op(Wa.Wasm.Op.and{}, Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab())), sr,
          Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), 1,
          cl.eval_op(Wa.Wasm.Op.ne{}, Mc.M.g(Mc.R.q()), Mc.M.c(0), sr, Mc.Img.quan(q), 0, hrq, {==}),
          cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()), sr, Mc.T.lab(), Mc.T.lab(), he_tgy, {==})),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), 1), 1, hcond1))
      cl.tot_if_t(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))),
        st_body, Mc.M.halt(2), sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), 1, he_and, {==},
        cl.redex_mat_branch(x, st, s0, q, j, h, mh, l, fs, sr, Lr, cx, cy, iv, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr)))

def cl.redex_mat_lab(q: Bk.Quan, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +j: List<&2, Word(8n)>, +h: Bk.Term, +mh: Bk.Term, +l: List<&2, Word(8n)>, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, Bk.Term.Lab{l}}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))),
    Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))),
      Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
        Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.f(4n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()),
        Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
        Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))),
    sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j, h, mh}, Bk.Term.Lab{l}, fs)),
    Mv.Halt(A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j, h, mh}, Bk.Term.Lab{l}, fs))):
  match q:
    case Bk.Quan.Q0{}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, Bk.Quan.Q0{}, Bk.Term.Lab{l}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, {==})
    case Bk.Quan.Q1{}:
      cl.redex_mat_lab_run(x, st, s0, j, h, mh, Bk.Quan.Q1{}, l, fs, sr, Lr, cx, cy, iv, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr, {==}, {==})
    case Bk.Quan.Q2{}:
      cl.redex_mat_lab_run(x, st, s0, j, h, mh, Bk.Quan.Q2{}, l, fs, sr, Lr, cx, cy, iv, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr, {==}, {==})

def cl.redex_mat_match_a(a: Bk.Term, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +j: List<&2, Word(8n)>, +h: Bk.Term, +mh: Bk.Term, +q: Bk.Quan, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))),
    Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))),
      Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
        Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
      Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.f(4n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()),
        Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
        Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))),
    sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j, h, mh}, a, fs)),
    Mv.Halt(A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j, h, mh}, a, fs))):
  match a:
    case Bk.Term.Lab{l}:
      cl.redex_mat_lab(q, x, st, s0, j, h, mh, l, fs, sr, Lr, cx, cy, iv, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr)
    case Bk.Term.Var{i}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, q, Bk.Term.Var{i}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Ref{k}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, q, Bk.Term.Ref{k}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Ann{a1, a2}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, q, Bk.Term.Ann{a1, a2}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Let{p, a1, a2}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, q, Bk.Term.Let{p, a1, a2}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Typ{a1}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, q, Bk.Term.Typ{a1}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Min{a1, a2}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, q, Bk.Term.Min{a1, a2}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.All{p, a1, a2}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, q, Bk.Term.All{p, a1, a2}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Lam{p, a1}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, q, Bk.Term.Lam{p, a1}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.App{p, a1, a2}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, q, Bk.Term.App{p, a1, a2}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Sig{p, a1, a2}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, q, Bk.Term.Sig{p, a1, a2}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Tup{p, a1, a2}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, q, Bk.Term.Tup{p, a1, a2}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Prj{a1}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, q, Bk.Term.Prj{a1}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Enu{ks}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, q, Bk.Term.Enu{ks}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Mat{j2, a1, a2}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, q, Bk.Term.Mat{j2, a1, a2}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Efq{}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, q, Bk.Term.Efq{}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Eql{a1, a2, a3}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, q, Bk.Term.Eql{a1, a2, a3}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Rfl{}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, q, Bk.Term.Rfl{}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))
    case Bk.Term.Rwt{a1, a2, a3}:
      cl.redex_mat_halt(x, st, s0, j, h, mh, q, Bk.Term.Rwt{a1, a2, a3}, fs, sr, Lr, cx, cy, hry, hrq, hHr, {==}, cl.u32_and_0_r(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))

def cl.redex_mat(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +j: List<&2, Word(8n)>, +h: Bk.Term, +mh: Bk.Term, +q: Bk.Quan, +a: Bk.Term, +fs: List<&2, A.AF>,
  +sr: Cr.Cir.State, +Lr: List<&2, U32>, +cx: U32, +cy: U32,
  +iv: {R.MInv(x, st, s0) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efr: {Lg.St.first(sr) == Lg.St.first(st) : U32},
  +enxr: {Lg.St.next(sr) == Lg.St.next(st) : U32},
  +hlr: {Nat.is_le(List.length(&2, U32, Lr), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hstatr: {Nat.is_le(Me.Stat(sr), Me.Stat(st)) == True{} : Bool},
  +hrx: {Lg.Reg(sr, Mc.R.x()) == Some{cx} : Maybe<&2, U32>},
  +hry: {Lg.Reg(sr, Mc.R.y()) == Some{cy} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(sr, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hHr: {Hp.H(x, sr, Lr, [Hp.Rt{cx, 0n, Bk.Term.Mat{j, h, mh}}, Hp.Rt{cy, 0n, a}], fs, []) == True{} : Bool}) ->
  Lg.Tot(Mc.M.redex(), sr, Me.Budget(x, st, s0),
    Mv.Next(x, st, s0, A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j, h, mh}, a, fs)),
    Mv.Halt(A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j, h, mh}, a, fs))):
  +o = A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j, h, mh}, a, fs)
  +bud = Me.Budget(x, st, s0)
  cl.rt_head_elim(x, sr, Lr, cx, 0n, Bk.Term.Mat{j, h, mh}, [Hp.Rt{cy, 0n, a}], fs, [], hHr,
    Lg.Tot(Mc.M.redex(), sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
    +hcell => +eat => +_ => +_ =>
      +etg = Hp.view.tag(U32.to_nat(Lg.St.next(sr)), x, Lg.St.cells(sr), cx, 0n, Bk.Term.Mat{j, h, mh}, eat)
      +he_tg = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.x())), sr), Some{Hp.Tg(Lg.St.cells(sr), cx)}, Some{Mc.T.mat()},
        cl.eval_tag(Mc.M.g(Mc.R.x()), sr, cx, hrx, hcell), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(sr), cx), Mc.T.mat(), etg))
      +he_eq = cl.eval_op(Wa.Wasm.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.mat()), sr, Mc.T.mat(), Mc.T.mat(), he_tg, {==})
      cl.redex_skip_prj(sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), cx, Mc.T.mat(), hrx, hcell, etg, {==}, {==},
        cl.tot_if_t(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.mat())),
          Mc.M.need(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.y())), Mc.M.c(Mc.T.lab()))),
            Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.y())), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.do([
              Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x()),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
            Mc.M.do([
              Mc.M.set(Mc.R.n(), Mc.M.f(4n, Mc.M.g(Mc.R.x()))), Mc.M.inc(Mc.R.n()),
              Mc.M.push(Mc.M.header(Mc.K.app_val(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.known())), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
              Mc.M.dec(Mc.R.x()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))),
          Mc.M.do([
            Mc.M.inc(Mc.R.y()),
            Mc.M.make(Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.g(Mc.R.q()), Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0))))),
              Mc.M.g(Mc.R.y()), Mc.M.c(0), Mc.M.c(0)),
            Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.c(0)), Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wh(), Mc.M.g(Mc.R.x())),
            Mc.M.while(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.app())), Mc.M.do([
              Mc.M.set(Mc.R.t1(), Mc.M.f(3n, Mc.M.g(Mc.R.wh()))), Mc.M.inc(Mc.R.t1()),
              Mc.M.make(Mc.R.wa(), Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(Mc.R.wh())),
                Mc.M.and(Mc.M.c(Mc.F.known()), Mc.M.sub(Mc.M.c(0), Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wh())), Mc.M.c(0))))), Mc.M.g(Mc.R.t1()), Mc.M.c(0), Mc.M.c(0)),
              Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wargs())), Mc.M.set(Mc.R.wargs(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wh(), Mc.M.f(2n, Mc.M.g(Mc.R.wh())))])),
            Mc.M.need(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wh())), Mc.M.c(Mc.T.ref())), Mc.M.do([
              Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wh()))),
              Mc.M.need(Mc.M.ne(Mc.M.g(Mc.R.wt()), Mc.M.c(0)),
                Mc.M.call(
                  Mc.M.do([
                    Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.header(Mc.T.app(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())),
                      Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.y()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.y()), Mc.M.c(0)),
                    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(1))]),
                  Mc.M.do([Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.x())])))]))]),
          sr, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), 1, he_eq, {==},
          cl.redex_mat_match_a(a, x, st, s0, j, h, mh, q, fs, sr, Lr, cx, cy, iv, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr))))

def Mv.mv.ev.ref(x, st, k, fs, iv, ok, hv):
  ?TODO

def Mv.mv.ret.app.lam(x, st, p, f, kind, q, k, a, b, fs, iv, hk, hs):
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +s0 = {A.AS{True{}, Bk.Term.Lam{p, f}, Con{fr, fs}} : A.AS}
  +o = A.AM.need(El.Quan.binds(p, q, a), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, a}]), fs})
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, Bk.Term.Lam{p, f}}], Con{fr, fs}, []), iv)
  +ef1 = cl.fix_fi(x, st, cl.h_fix(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, Bk.Term.Lam{p, f}}], Con{fr, fs}, [], hh))
  +eterm = Equal.cong(Bk.Term, Bk.Term, z => A.AF.plugs(fs, z), A.AF.plug(fr, Bk.Term.Lam{p, f}), Bk.Term.App{q, Bk.Term.Lam{p, f}, a},
    cl.kind_app_plug(kind, q, k, Bk.Term.Lam{p, f}, a, b, hk))
  cl.ret_app_to_redex(x, st, Bk.Term.Lam{p, f}, kind, q, k, a, b, fs, o, iv, hk, hs,
    +sr => +Lr => +cx => +cy => +hHr => +hrx => +hry => +hrq => +_ => +hlr => +enxr => +efr => +hstatr =>
      cl.redex_lam(x, st, s0, p, f, q, a, fs, sr, Lr, cx, cy, iv, eterm, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr))

def Mv.mv.ret.app.prj(x, st, h, kind, q, k, a, b, fs, iv, hk, hs):
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +s0 = {A.AS{True{}, Bk.Term.Prj{h}, Con{fr, fs}} : A.AS}
  +o = A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h}, a, fs)
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, Bk.Term.Prj{h}}], Con{fr, fs}, []), iv)
  +ef1 = cl.fix_fi(x, st, cl.h_fix(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, Bk.Term.Prj{h}}], Con{fr, fs}, [], hh))
  cl.ret_app_to_redex(x, st, Bk.Term.Prj{h}, kind, q, k, a, b, fs, o, iv, hk, hs,
    +sr => +Lr => +cx => +cy => +hHr => +hrx => +hry => +hrq => +_ => +hlr => +enxr => +efr => +hstatr =>
      cl.redex_prj(x, st, s0, h, q, a, fs, sr, Lr, cx, cy, iv, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr))

def Mv.mv.ret.app.mat(x, st, j, h, m, kind, q, k, a, b, fs, iv, hk, hs):
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +s0 = {A.AS{True{}, Bk.Term.Mat{j, h, m}, Con{fr, fs}} : A.AS}
  +o = A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j, h, m}, a, fs)
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, Bk.Term.Mat{j, h, m}}], Con{fr, fs}, []), iv)
  +ef1 = cl.fix_fi(x, st, cl.h_fix(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, Bk.Term.Mat{j, h, m}}], Con{fr, fs}, [], hh))
  cl.ret_app_to_redex(x, st, Bk.Term.Mat{j, h, m}, kind, q, k, a, b, fs, o, iv, hk, hs,
    +sr => +Lr => +cx => +cy => +hHr => +hrx => +hry => +hrq => +_ => +hlr => +enxr => +efr => +hstatr =>
      cl.redex_mat(x, st, s0, j, h, m, q, a, fs, sr, Lr, cx, cy, iv, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr))

def Mv.mv.ret.app.call(x, st, v, kind, q, k, a, b, fs, iv, ok, hk, hs, hc):
  ?TODO

def Mv.mv.ret.fun.lam(x, st, v, q, k, p, f, b, fs, iv):
  +fr = {A.AF{A.FK.fun{}, q, k, Bk.Term.Lam{p, f}, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +o = A.AM.need(El.Quan.binds(p, q, v), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs})
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), iv)
  +ef1 = cl.fix_fi(x, st, cl.h_fix(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], hh))
  cl.ret_fun_to_redex(x, st, v, q, k, Bk.Term.Lam{p, f}, b, fs, o, iv,
    +sr => +Lr => +cx => +cy => +hHr => +hrx => +hry => +hrq => +_ => +hlr => +enxr => +efr => +hstatr =>
      cl.redex_lam(x, st, s0, p, f, q, v, fs, sr, Lr, cx, cy, iv, {==}, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr))

def Mv.mv.ret.fun.prj(x, st, v, q, k, h, b, fs, iv):
  +fr = {A.AF{A.FK.fun{}, q, k, Bk.Term.Prj{h}, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +o = A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Prj{h}, v, fs)
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), iv)
  +ef1 = cl.fix_fi(x, st, cl.h_fix(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], hh))
  cl.ret_fun_to_redex(x, st, v, q, k, Bk.Term.Prj{h}, b, fs, o, iv,
    +sr => +Lr => +cx => +cy => +hHr => +hrx => +hry => +hrq => +_ => +hlr => +enxr => +efr => +hstatr =>
      cl.redex_prj(x, st, s0, h, q, v, fs, sr, Lr, cx, cy, iv, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr))

def Mv.mv.ret.fun.mat(x, st, v, q, k, j, h, m, b, fs, iv):
  +fr = {A.AF{A.FK.fun{}, q, k, Bk.Term.Mat{j, h, m}, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +o = A.AM.redex(Hp.Cx.ds(x), q, Bk.Term.Mat{j, h, m}, v, fs)
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), iv)
  +ef1 = cl.fix_fi(x, st, cl.h_fix(x, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], hh))
  cl.ret_fun_to_redex(x, st, v, q, k, Bk.Term.Mat{j, h, m}, b, fs, o, iv,
    +sr => +Lr => +cx => +cy => +hHr => +hrx => +hry => +hrq => +_ => +hlr => +enxr => +efr => +hstatr =>
      cl.redex_mat(x, st, s0, j, h, m, q, v, fs, sr, Lr, cx, cy, iv, ef1, efr, enxr, hlr, hstatr, hrx, hry, hrq, hHr))

def Mv.mv.ret.fun.call(x, st, v, q, k, g, b, fs, iv, ok, hc):
  ?TODO
