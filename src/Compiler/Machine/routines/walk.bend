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
# import ../heap/count.bend as HpC
# import ../image/impl.bend as IP
# import ./prims.bend as RP
# import ./nth.bend as RN
# import ./dec.bend as RD

# TEMP_STUBS_START
def Hp.h.set(x, st, L, rs, fs, chs, r, v, h, hr): ?TODO
def Hp.h.rts_swap(x, st, L, pre, a, b, rs, fs, chs, h): ?TODO
def Hp.h.chs_swap(x, st, L, rs, fs, pre, a, b, chs, h): ?TODO
def Hp.h.static_root(x, st, L, rs, fs, chs, c, d, t, h, hc): ?TODO
def Hp.h.count(x, st, L, rs, fs, chs, c, h, hb, hc): ?TODO
def I.img.frame(x, m, m2, h, a): ?TODO
def I.img.store(x, m, o, k, v, n): ?TODO
def I.img.put(x, m, o, v, n): ?TODO
def R.make.spec(x, st, L, r, h, a, b, c, hv, av, bv, cv, hs, hr, he): ?TODO
def R.make.regs(st, r, v, q, hr): ?TODO
def R.alloc.cell(x, st, L, r, hs, hr): ?TODO
def R.inc.spec(x, st, L, rs, fs, chs, r, c, d, t, hs, hr, hn, hb): ?TODO
def R.dec.spec(x, st, L, rs, fs, chs, r, c, d, t, hs, hr, hw): ?TODO
def R.release_arg.spec(x, st, L, rs, fs, chs, a, c, ag, as, hs, hr, hw): ?TODO
def R.nth.spec(x, st, ce, as, j, hc, he, hj, hl): ?TODO
def R.h.node(x, st, L, rs, fs, chs, r, v, ps, t, hs, hr, hn, hc): ?TODO
def R.h.arg(x, st, L, rs, fs, chs, r, ag, c, ln, as, hs, hr, hn): ?TODO
# TEMP_STUBS_END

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

def wk.le_of_eq(+a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> N.Le(a, b):
  %Equal.sym(Bool, Nat.is_le(a, b), True{}, h) : N.T(_)
  Unit{}

def wk.nat_mul_le_r.go(+k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> N.Le(Nat.mul(k, a), Nat.mul(k, b)):
  match k:
    case 0n:
      Unit{}
    case 1n+p:
      wk.nat_le_add(a, b, Nat.mul(p, a), Nat.mul(p, b), wk.le_of_eq(a, b, h), wk.nat_mul_le_r.go(p, a, b, h))

def wk.nat_mul_le_r(+k: Nat, +a: Nat, +b: Nat, h: N.Le(a, b)) -> N.Le(Nat.mul(k, a), Nat.mul(k, b)):
  wk.nat_mul_le_r.go(k, a, b, wk.fromT(Nat.is_le(a, b), h))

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
      Unit{}
    case 1n+p 1n+q:
      wk.nat_max_r(p, q)

def wk.nat_max_lub.go(+a: Nat, +b: Nat, +c: Nat, +ha: {Nat.is_le(a, c) == True{} : Bool},
  +hb: {Nat.is_le(b, c) == True{} : Bool}) -> N.Le(Nat.max(a, b), c):
  match a b:
    case 0n _:
      wk.le_of_eq(b, c, hb)
    case 1n+p 0n:
      wk.le_of_eq(1n+p, c, ha)
    case 1n+p 1n+q:
      match c:
        case 0n:
          K.bool.ff(N.Le(1n+Nat.max(p, q), 0n), ha)
        case 1n+r:
          wk.nat_max_lub.go(p, q, r, ha, hb)

def wk.nat_max_lub(+a: Nat, +b: Nat, +c: Nat, ha: N.Le(a, c), hb: N.Le(b, c)) -> N.Le(Nat.max(a, b), c):
  wk.nat_max_lub.go(a, b, c, wk.fromT(Nat.is_le(a, c), ha), wk.fromT(Nat.is_le(b, c), hb))

def wk.nat_sub_add(+a: Nat, +b: Nat, h: N.Le(a, b)) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({1n+Nat.add(p, 0n) == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, Nat.sub(q, p)), q, wk.nat_sub_add(p, q, h))

def wk.nat_sub_succ_l(+a: Nat, +b: Nat, h: N.Le(a, b)) -> {Nat.sub(1n+b, a) == 1n+Nat.sub(b, a) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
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

def wk.word_has_zero(+n: Nat, w: Word(n)) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      match w:
        case WCon{False{}, _}:
          True{}
        case WCon{True{}, wt}:
          wk.word_has_zero(p, wt)

def wk.word_inc_nat_hz(+n: Nat, w: Word(n), +hz: {wk.word_has_zero(n, w) == True{} : Bool}) ->
  {Word.to_nat(n, Word.inc(n, w)) == 1n+Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      K.bool.ff({Word.to_nat(0n, Word.inc(0n, w)) == 1n+Word.to_nat(0n, w) : Nat}, hz)
    case 1n+p:
      match w:
        case WCon{False{}, +wt}:
          {==}
        case WCon{True{}, +wt}:
          %Equal.sym(Nat, Word.to_nat(p, Word.inc(p, wt)), 1n+Word.to_nat(p, wt), wk.word_inc_nat_hz(p, wt, hz)) :
            {Nat.double(_) == 2n+Nat.double(Word.to_nat(p, wt)) : Nat}
          {==}

def wk.cmp_fin_lt_true(ub: Bool, c: Cmp, +h: {Cmp.is_lt(Word.cmp.fin(True{}, ub, c)) == True{} : Bool}) ->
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

def wk.word_lt_hz(+n: Nat, w: Word(n), u: Word(n), +h: {Cmp.is_lt(Word.cmp(n, w, u)) == True{} : Bool}) ->
  {wk.word_has_zero(n, w) == True{} : Bool}:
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
          wk.word_lt_hz(p, wt, ut, wk.cmp_fin_lt_true(ub, Word.cmp(p, wt, ut), h))

def wk.cmp_fin_le_true(ub: Bool, c: Cmp, -G: Type, +h: {Cmp.is_le(Word.cmp.fin(True{}, ub, c)) == True{} : Bool},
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

def wk.word_le_hz(+n: Nat, w: Word(n), u: Word(n), +hle: {Cmp.is_le(Word.cmp(n, w, u)) == True{} : Bool},
  +hu: {wk.word_has_zero(n, u) == True{} : Bool}) -> {wk.word_has_zero(n, w) == True{} : Bool}:
  match n:
    case 0n:
      K.bool.ff({wk.word_has_zero(0n, w) == True{} : Bool}, hu)
    case 1n+p:
      match w u:
        case WCon{False{}, _} _:
          {==}
        case WCon{True{}, +wt} WCon{ub, +ut}:
          wk.cmp_fin_le_true(ub, Word.cmp(p, wt, ut), {wk.word_has_zero(p, wt) == True{} : Bool}, hle,
            hlt => wk.word_lt_hz(p, wt, ut, hlt),
            heq => hub => (
              +eq = wk.word_eq_ok(p, wt, ut, heq)
              +hut = Equal.trans(Bool, wk.word_has_zero(p, ut), wk.word_has_zero(1n+p, WCon{ub, ut}), True{},
                Equal.cong(Bool, Bool, z => wk.word_has_zero(1n+p, WCon{z, ut}), True{}, ub, Equal.sym(Bool, ub, True{}, hub)), hu)
              Equal.trans(Bool, wk.word_has_zero(p, wt), wk.word_has_zero(p, ut), True{},
                Equal.cong(Word(p), Bool, z => wk.word_has_zero(p, z), wt, ut, eq), hut)))

def wk.u32_bits(x: U32) -> Word(32n):
  match x:
    case U32{w}:
      w

def wk.u32_inc_nat_cap(a: U32, +hcap: {U32.is_le(a, 214748364) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a:
    case U32{+w}:
      wk.word_inc_nat_hz(32n, w, wk.word_le_hz(32n, w, wk.u32_bits(214748364), hcap, {==}))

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

def wk.word_add_one(+p: Nat, a: Word(1n+p)) -> {Word.add(1n+p, a, WCon{True{}, K.word.zero(p)}) == Word.inc(1n+p, a) : Word(1n+p)}:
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
      Equal.cong(Word(32n), U32, z => U32{z}, Word.add(32n, w, WCon{True{}, K.word.zero(31n)}), Word.inc(32n, w), wk.word_add_one(31n, w))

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
          %ex : {K.Mem(ys, _) == False{} : Bool}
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
    case Con{+x, +rest}:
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
      %ec : {Hp.Fd(j, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, c), v)), _) == Hp.Fd(j, m, _) : U32}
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
            %exz : {K.Has(ws, i) || U32.is_eq(x, _) == True{} : Bool}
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
    case Con{+b, +rest}:
      K.bool.and_i(Cmp.is_eq(Word.cmp(8n, b, b)), Sd.Name.is_eq(rest, rest),
        Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(8n, b, b), EQ{}, wk.word_cmp_refl(8n, b)),
        wk.name_eq_refl(rest))

def wk.name_eq_ok(+xs: List<&2, Word(8n)>, +ys: List<&2, Word(8n)>, +h: {Sd.Name.is_eq(xs, ys) == True{} : Bool}) ->
  {xs == ys : List<&2, Word(8n)>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Con{+x, +xr} Con{+y, +yr}:
      +eb = wk.word_eq_ok(8n, x, y, K.bool.and_l(Cmp.is_eq(Word.cmp(8n, x, y)), Sd.Name.is_eq(xr, yr), h))
      +er = wk.name_eq_ok(xr, yr, K.bool.and_r(Cmp.is_eq(Word.cmp(8n, x, y)), Sd.Name.is_eq(xr, yr), h))
      %eb : {Con{x, xr} == Con{_, yr} : List<&2, Word(8n)>}
      %er : {Con{x, xr} == Con{x, _} : List<&2, Word(8n)>}
      {==}
    case Nil{} Con{y, yr}:
      K.bool.ff({Nil{} == Con{y, yr} : List<&2, Word(8n)>}, h)
    case Con{x, xr} Nil{}:
      K.bool.ff({Con{x, xr} == Nil{} : List<&2, Word(8n)>}, h)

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

def wk.same_alloc_st_of(z: Bool, +st: Cr.Cir.State, +r: Nat, +ws: List<&2, Nat>,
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

def wk.reg_list_get(st: Cr.Cir.State, +q: Nat) -> {Lg.Reg(st, q) == List.get(&2, U32, Lg.St.regs(st), q) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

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
  Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, q), List.get(&2, U32, Lg.St.regs(s2), q), Lg.Reg(s1, q),
    wk.reg_list_get(s2, q),
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(s2), q), List.get(&2, U32, Lg.St.regs(s1), q), Lg.Reg(s1, q),
      wk.same_reg_kept(Lg.St.regs(s1), Lg.St.regs(s2), ws, 0n, q, hr, hnot),
      Equal.sym(Maybe<&2, U32>, Lg.Reg(s1, q), List.get(&2, U32, Lg.St.regs(s1), q), wk.reg_list_get(s1, q))))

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

def wk.stat_go_store_non0(n: Nat, +m: Cr.Cir.Cells, +k: Nat, +o: U32, +v: U32, +c: U32,
  +hk: {Nat.is_le(k, 4n) == True{} : Bool}, +hn0: {Nat.is_eq(k, 0n) == False{} : Bool}) ->
  {R.Stat.go(n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v)), c) == R.Stat.go(n, m, c) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
      +ef = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0),
        Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), wk.fd_store_other_field(m, k, o, v, 0n, c, hk, {==}, hn0))
      +eh = Equal.cong(Bool, Nat, z => Bool.pick(Nat, z, 1n, 0n), Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), ef)
      +et = wk.stat_go_store_non0(p, m, k, o, v, U32.inc(c), hk, hn0)
      %Equal.sym(Nat, Bool.pick(Nat, Hp.Fl(m2, c, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), eh) :
        {Nat.add(_, R.Stat.go(p, m2, U32.inc(c))) == Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), R.Stat.go(p, m, U32.inc(c))) : Nat}
      %Equal.sym(Nat, R.Stat.go(p, m2, U32.inc(c)), R.Stat.go(p, m, U32.inc(c)), et) :
        {Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), _) == Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), R.Stat.go(p, m, U32.inc(c))) : Nat}
      {==}

def wk.stat_go_set_nonstatic(+n: Nat, +m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, +c: U32,
  +hn: {Hp.Fl(Cr.Cir.Cells.set(m, o, v), o, Mc.F.static()) == False{} : Bool}) ->
  N.Le(R.Stat.go(n, Cr.Cir.Cells.set(m, o, v), c), R.Stat.go(n, m, c)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      ih = wk.stat_go_set_nonstatic(p, m, o, v, U32.inc(c), hn)
      h1 = K.bool.case(U32.is_eq(o, c),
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

def wk.stat_go_succ_r.go(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +b: U32,
  +hbe: {Nat.is_le(Nat.add(U32.to_nat(c), n), U32.to_nat(b)) == True{} : Bool}) ->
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
      h1 = N.le_trans(1n+U32.to_nat(c), Nat.add(U32.to_nat(c), 1n+p), U32.to_nat(b),
        N.le_rw_l(Nat.add(U32.to_nat(c), 1n), 1n+U32.to_nat(c), Nat.add(U32.to_nat(c), 1n+p),
          Equal.trans(Nat, Nat.add(U32.to_nat(c), 1n), 1n+Nat.add(U32.to_nat(c), 0n), 1n+U32.to_nat(c),
            N.add_succ_r(U32.to_nat(c), 0n), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), N.add_zero(U32.to_nat(c)))),
          wk.nat_add_le_r(U32.to_nat(c), 1n, 1n+p, N.le_zero(p))), wk.le_of_eq(Nat.add(U32.to_nat(c), 1n+p), U32.to_nat(b), hbe))
      +einc = wk.u32_inc_nat(c, b, h1)
      +esum = Equal.trans(Nat, Nat.add(U32.to_nat(U32.inc(c)), p), Nat.add(1n+U32.to_nat(c), p), Nat.add(U32.to_nat(c), 1n+p),
        Equal.cong(Nat, Nat, z => Nat.add(z, p), U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc),
        Equal.sym(Nat, Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p), N.add_succ_r(U32.to_nat(c), p)))
      hb2 = N.le_rw_l(Nat.add(U32.to_nat(c), 1n+p), Nat.add(U32.to_nat(U32.inc(c)), p), U32.to_nat(b),
        Equal.sym(Nat, Nat.add(U32.to_nat(U32.inc(c)), p), Nat.add(U32.to_nat(c), 1n+p), esum),
        wk.le_of_eq(Nat.add(U32.to_nat(c), 1n+p), U32.to_nat(b), hbe))
      +ih = wk.stat_go_succ_r.go(p, m, U32.inc(c), b, wk.fromT(Nat.is_le(Nat.add(U32.to_nat(U32.inc(c)), p), U32.to_nat(b)), hb2))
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

def wk.stat_go_succ_r(+n: Nat, +m: Cr.Cir.Cells, +c: U32, +b: U32, hbound: N.Le(Nat.add(U32.to_nat(c), n), U32.to_nat(b))) ->
  {R.Stat.go(1n+n, m, c) == Nat.add(R.Stat.go(n, m, c), Bool.pick(Nat, Hp.Fl(m, U32.from_nat(Nat.add(U32.to_nat(c), n)), Mc.F.static()), 1n, 0n)) : Nat}:
  wk.stat_go_succ_r.go(n, m, c, b, wk.fromT(Nat.is_le(Nat.add(U32.to_nat(c), n), U32.to_nat(b)), hbound))

def wk.stat_set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {R.Stat(Lg.St.set(st, r, v)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def wk.stat_store_non0(st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32,
  +hk: {Nat.is_le(k, 4n) == True{} : Bool}, +hn0: {Nat.is_eq(k, 0n) == False{} : Bool}) ->
  {R.Stat(Lg.St.store(st, k, c, v)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, +cells, +next, +first, _, _, _, _, _, _}:
      wk.stat_go_store_non0(Nat.sub(U32.to_nat(next), U32.to_nat(first)), cells, k, c, v, first, hk, hn0)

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
          +einc = wk.u32_inc_nat_cap(next, hcap)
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
    case A.Ag{+q, +k, +t}:
      K.bool.and_i(C.Quan.is_eq(q, q) && Hp.V.beq(k, k), C.Term.is_eq(t, t),
        K.bool.and_i(C.Quan.is_eq(q, q), Hp.V.beq(k, k), wk.quan_eq_refl(q), wk.beq_refl(k)),
        C.term.is_eq_refl(t))

def wk.ags_eq_refl(as: List<&2, A.Ag>) -> {R.Ags.is_eq(as, as) == True{} : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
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
    case Con{+y, +rest}:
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
    case (+F, p1):
      match p1:
        case (_, p2):
          match p2:
            case (_, p3):
              match p3:
                case (_, heq):
                  h1 = N.le_add_r(List.length(&2, U32, L), List.length(&2, U32, F))
                  h2 = N.le_rw_r(List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)),
                    List.length(&2, U32, List.append(&2, U32, L, F)),
                    Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, L, F)), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)),
                      wk.len_append(U32, L, F)), h1)
                  h3 = N.le_rw_r(List.length(&2, U32, L), List.length(&2, U32, List.append(&2, U32, L, F)),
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
    case (+F, (+efr, (_, (_, heq)))):
      +hfi_nx = wk.u32_le_nat(Hp.Cx.fi(x), Lg.St.next(st), wk.fix_fi_le_nx(x, st, hf))
      +hcap = wk.fix_nx_cap(x, st, hf)
      +einc = wk.u32_inc_nat_cap(Lg.St.next(st), hcap)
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
        {Cr.Cir.eval.field.if(_, k, cells, c) == Some{Cr.Cir.Cell.get(k, Cr.Cir.Cells.get(cells, c))} : Maybe<&2, U32>}
      {==}

def wk.eval_tag(+a: Cr.Cir.Expr, +st: Cr.Cir.State, +c: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{c} : Maybe<&2, U32>}, +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.tag(a), st) == Some{Hp.Tg(Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  wk.eval_op(Wa.Wasm.Op.and{}, Mc.M.f(0n, a), Mc.M.c(63), st, Hp.Fd(0n, Lg.St.cells(st), c), 63,
    wk.eval_field(0n, a, st, c, ha, hc), {==})

def wk.eval_q(+a: Cr.Cir.Expr, +st: Cr.Cir.State, +c: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{c} : Maybe<&2, U32>}, +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.q(a), st) == Some{Hp.Qn(Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  wk.eval_op(Wa.Wasm.Op.and{}, Mc.M.shr(Mc.M.f(0n, a), Mc.M.c(6)), Mc.M.c(3), st,
    U32.shrn(Hp.Fd(0n, Lg.St.cells(st), c), 6n), 3,
    wk.eval_op(Wa.Wasm.Op.shr_u{}, Mc.M.f(0n, a), Mc.M.c(6), st, Hp.Fd(0n, Lg.St.cells(st), c), 6,
      wk.eval_field(0n, a, st, c, ha, hc), {==}), {==})

def wk.eval_flag(+a: Cr.Cir.Expr, +fl: U32, +st: Cr.Cir.State, +c: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{c} : Maybe<&2, U32>}, +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.flag(a, fl), st) == Some{Bool.to_u32(Hp.Fl(Lg.St.cells(st), c, fl))} : Maybe<&2, U32>}:
  wk.eval_op(Wa.Wasm.Op.ne{}, Mc.M.and(Mc.M.f(0n, a), Mc.M.c(fl)), Mc.M.c(0), st,
    U32.and(Hp.Fd(0n, Lg.St.cells(st), c), fl), 0,
    wk.eval_op(Wa.Wasm.Op.and{}, Mc.M.f(0n, a), Mc.M.c(fl), st, Hp.Fd(0n, Lg.St.cells(st), c), fl,
      wk.eval_field(0n, a, st, c, ha, hc), {==}), {==})

def wk.word_ones(+n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, wk.word_ones(p)}

def wk.word_and_ones(+n: Nat, a: Word(n)) -> {Word.and(n, a, wk.word_ones(n)) == a : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, at, wk.word_ones(p)), at, wk.word_and_ones(p, at))
        case WCon{True{}, +at}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.and(p, at, wk.word_ones(p)), at, wk.word_and_ones(p, at))

def wk.u32_and_allones(a: U32) -> {U32.and(a, 4294967295) == a : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, wk.word_ones(32n)), w, wk.word_and_ones(32n, w))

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
        case WCon{False{}, +wt}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, K.word.zero(p)), K.word.zero(p), wk.word_and_zero(p, wt))
        case WCon{True{}, +wt}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, K.word.zero(p)), K.word.zero(p), wk.word_and_zero(p, wt))

def wk.word_bit(+n: Nat, +k: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match k:
        case 0n:
          WCon{True{}, K.word.zero(p)}
        case 1n+j:
          WCon{False{}, wk.word_bit(p, j)}

def wk.word_and_bit_step(+p: Nat, +j: Nat, +wt: Word(p),
  r: Or({Word.and(p, wt, wk.word_bit(p, j)) == wk.word_bit(p, j) : Word(p)}, {Word.and(p, wt, wk.word_bit(p, j)) == K.word.zero(p) : Word(p)})) ->
  Or({Word.and(1n+p, WCon{False{}, wt}, wk.word_bit(1n+p, 1n+j)) == wk.word_bit(1n+p, 1n+j) : Word(1n+p)},
     {Word.and(1n+p, WCon{False{}, wt}, wk.word_bit(1n+p, 1n+j)) == K.word.zero(1n+p) : Word(1n+p)}):
  match r:
    case Inl{e}:
      Inl{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, wk.word_bit(p, j)), wk.word_bit(p, j), e)}
    case Inr{e}:
      Inr{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, wk.word_bit(p, j)), K.word.zero(p), e)}

def wk.word_and_bit_step_t(+p: Nat, +j: Nat, +wt: Word(p),
  r: Or({Word.and(p, wt, wk.word_bit(p, j)) == wk.word_bit(p, j) : Word(p)}, {Word.and(p, wt, wk.word_bit(p, j)) == K.word.zero(p) : Word(p)})) ->
  Or({Word.and(1n+p, WCon{True{}, wt}, wk.word_bit(1n+p, 1n+j)) == wk.word_bit(1n+p, 1n+j) : Word(1n+p)},
     {Word.and(1n+p, WCon{True{}, wt}, wk.word_bit(1n+p, 1n+j)) == K.word.zero(1n+p) : Word(1n+p)}):
  match r:
    case Inl{e}:
      Inl{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, wk.word_bit(p, j)), wk.word_bit(p, j), e)}
    case Inr{e}:
      Inr{Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, wt, wk.word_bit(p, j)), K.word.zero(p), e)}

def wk.word_and_bit(+n: Nat, +k: Nat, w: Word(n)) ->
  Or({Word.and(n, w, wk.word_bit(n, k)) == wk.word_bit(n, k) : Word(n)}, {Word.and(n, w, wk.word_bit(n, k)) == K.word.zero(n) : Word(n)}):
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
  r: Or({Word.and(32n, w, wk.word_bit(32n, 11n)) == wk.word_bit(32n, 11n) : Word(32n)},
        {Word.and(32n, w, wk.word_bit(32n, 11n)) == K.word.zero(32n) : Word(32n)})) ->
  {U32.and(U32{w}, Mc.F.known()) == Bool.pick(U32, U32.is_ne(U32.and(U32{w}, Mc.F.known()), 0), Mc.F.known(), 0) : U32}:
  match r:
    case Inl{+e}:
      +eu = Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, wk.word_bit(32n, 11n)), wk.word_bit(32n, 11n), e)
      %Equal.sym(U32, U32.and(U32{w}, Mc.F.known()), Mc.F.known(), eu) :
        {_ == Bool.pick(U32, U32.is_ne(_, 0), Mc.F.known(), 0) : U32}
      {==}
    case Inr{+e}:
      +eu = Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, wk.word_bit(32n, 11n)), K.word.zero(32n), e)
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

def wk.v_tm_nz(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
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

def wk.v_kid_zero_abs(+m: U32, -G: Type, +hk: {U32.is_zero(U32.and(m, 0)) == False{} : Bool}) -> G:
  K.bool.tf(G, Equal.trans(Bool, True{}, U32.is_zero(U32.and(m, 0)), False{},
    Equal.cong(U32, Bool, z => U32.is_zero(z), 0, U32.and(m, 0), Equal.sym(U32, U32.and(m, 0), 0, Hs.mask.and_zero(m))), hk))

def wk.v_kid_some.go(+k: Nat, +t: Bk.Term, +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))) == False{} : Bool}) ->
  {Hp.V.kid(t, k) == Some{wk.v_kid_term(t, k)} : Maybe<&2, Bk.Term>}:
  match k:
    case 0n:
      wk.v_kid_zero_abs(Hs.Tbl.mask(Hp.V.tag(t)), {Hp.V.kid(t, 0n) == Some{wk.v_kid_term(t, 0n)} : Maybe<&2, Bk.Term>}, hk)
    case 1n:
      wk.v_kid_zero_abs(Hs.Tbl.mask(Hp.V.tag(t)), {Hp.V.kid(t, 1n) == Some{wk.v_kid_term(t, 1n)} : Maybe<&2, Bk.Term>}, hk)
    case 2n:
      match t:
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
        case Bk.Term.Eql{_, _, _}:
          {==}
        case Bk.Term.Rwt{_, _, _}:
          {==}
        case Bk.Term.Var{n}:
          K.bool.tf({Hp.V.kid(Bk.Term.Var{n}, 2n) == Some{wk.v_kid_term(Bk.Term.Var{n}, 2n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Ref{n}:
          K.bool.tf({Hp.V.kid(Bk.Term.Ref{n}, 2n) == Some{wk.v_kid_term(Bk.Term.Ref{n}, 2n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Enu{n}:
          K.bool.tf({Hp.V.kid(Bk.Term.Enu{n}, 2n) == Some{wk.v_kid_term(Bk.Term.Enu{n}, 2n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Lab{n}:
          K.bool.tf({Hp.V.kid(Bk.Term.Lab{n}, 2n) == Some{wk.v_kid_term(Bk.Term.Lab{n}, 2n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Mat{a, b, c}:
          K.bool.tf({Hp.V.kid(Bk.Term.Mat{a, b, c}, 2n) == Some{wk.v_kid_term(Bk.Term.Mat{a, b, c}, 2n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Efq{}:
          K.bool.tf({Hp.V.kid(Bk.Term.Efq{}, 2n) == Some{wk.v_kid_term(Bk.Term.Efq{}, 2n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Rfl{}:
          K.bool.tf({Hp.V.kid(Bk.Term.Rfl{}, 2n) == Some{wk.v_kid_term(Bk.Term.Rfl{}, 2n)} : Maybe<&2, Bk.Term>}, hk)
    case 3n:
      match t:
        case Bk.Term.Ann{_, _}:
          {==}
        case Bk.Term.Let{_, _, _}:
          {==}
        case Bk.Term.Min{_, _}:
          {==}
        case Bk.Term.All{_, _, _}:
          {==}
        case Bk.Term.App{_, _, _}:
          {==}
        case Bk.Term.Sig{_, _, _}:
          {==}
        case Bk.Term.Tup{_, _, _}:
          {==}
        case Bk.Term.Mat{_, _, _}:
          {==}
        case Bk.Term.Eql{_, _, _}:
          {==}
        case Bk.Term.Rwt{_, _, _}:
          {==}
        case Bk.Term.Var{n}:
          K.bool.tf({Hp.V.kid(Bk.Term.Var{n}, 3n) == Some{wk.v_kid_term(Bk.Term.Var{n}, 3n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Ref{n}:
          K.bool.tf({Hp.V.kid(Bk.Term.Ref{n}, 3n) == Some{wk.v_kid_term(Bk.Term.Ref{n}, 3n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Typ{n}:
          K.bool.tf({Hp.V.kid(Bk.Term.Typ{n}, 3n) == Some{wk.v_kid_term(Bk.Term.Typ{n}, 3n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Lam{a, b}:
          K.bool.tf({Hp.V.kid(Bk.Term.Lam{a, b}, 3n) == Some{wk.v_kid_term(Bk.Term.Lam{a, b}, 3n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Prj{a}:
          K.bool.tf({Hp.V.kid(Bk.Term.Prj{a}, 3n) == Some{wk.v_kid_term(Bk.Term.Prj{a}, 3n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Enu{n}:
          K.bool.tf({Hp.V.kid(Bk.Term.Enu{n}, 3n) == Some{wk.v_kid_term(Bk.Term.Enu{n}, 3n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Lab{n}:
          K.bool.tf({Hp.V.kid(Bk.Term.Lab{n}, 3n) == Some{wk.v_kid_term(Bk.Term.Lab{n}, 3n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Efq{}:
          K.bool.tf({Hp.V.kid(Bk.Term.Efq{}, 3n) == Some{wk.v_kid_term(Bk.Term.Efq{}, 3n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Rfl{}:
          K.bool.tf({Hp.V.kid(Bk.Term.Rfl{}, 3n) == Some{wk.v_kid_term(Bk.Term.Rfl{}, 3n)} : Maybe<&2, Bk.Term>}, hk)
    case 4n:
      match t:
        case Bk.Term.Mat{_, _, _}:
          {==}
        case Bk.Term.Eql{_, _, _}:
          {==}
        case Bk.Term.Rwt{_, _, _}:
          {==}
        case Bk.Term.Var{n}:
          K.bool.tf({Hp.V.kid(Bk.Term.Var{n}, 4n) == Some{wk.v_kid_term(Bk.Term.Var{n}, 4n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Ref{n}:
          K.bool.tf({Hp.V.kid(Bk.Term.Ref{n}, 4n) == Some{wk.v_kid_term(Bk.Term.Ref{n}, 4n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Ann{a, b}:
          K.bool.tf({Hp.V.kid(Bk.Term.Ann{a, b}, 4n) == Some{wk.v_kid_term(Bk.Term.Ann{a, b}, 4n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Let{a, b, c}:
          K.bool.tf({Hp.V.kid(Bk.Term.Let{a, b, c}, 4n) == Some{wk.v_kid_term(Bk.Term.Let{a, b, c}, 4n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Typ{n}:
          K.bool.tf({Hp.V.kid(Bk.Term.Typ{n}, 4n) == Some{wk.v_kid_term(Bk.Term.Typ{n}, 4n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Min{a, b}:
          K.bool.tf({Hp.V.kid(Bk.Term.Min{a, b}, 4n) == Some{wk.v_kid_term(Bk.Term.Min{a, b}, 4n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.All{a, b, c}:
          K.bool.tf({Hp.V.kid(Bk.Term.All{a, b, c}, 4n) == Some{wk.v_kid_term(Bk.Term.All{a, b, c}, 4n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Lam{a, b}:
          K.bool.tf({Hp.V.kid(Bk.Term.Lam{a, b}, 4n) == Some{wk.v_kid_term(Bk.Term.Lam{a, b}, 4n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.App{a, b, c}:
          K.bool.tf({Hp.V.kid(Bk.Term.App{a, b, c}, 4n) == Some{wk.v_kid_term(Bk.Term.App{a, b, c}, 4n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Sig{a, b, c}:
          K.bool.tf({Hp.V.kid(Bk.Term.Sig{a, b, c}, 4n) == Some{wk.v_kid_term(Bk.Term.Sig{a, b, c}, 4n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Tup{a, b, c}:
          K.bool.tf({Hp.V.kid(Bk.Term.Tup{a, b, c}, 4n) == Some{wk.v_kid_term(Bk.Term.Tup{a, b, c}, 4n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Prj{a}:
          K.bool.tf({Hp.V.kid(Bk.Term.Prj{a}, 4n) == Some{wk.v_kid_term(Bk.Term.Prj{a}, 4n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Enu{n}:
          K.bool.tf({Hp.V.kid(Bk.Term.Enu{n}, 4n) == Some{wk.v_kid_term(Bk.Term.Enu{n}, 4n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Lab{n}:
          K.bool.tf({Hp.V.kid(Bk.Term.Lab{n}, 4n) == Some{wk.v_kid_term(Bk.Term.Lab{n}, 4n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Efq{}:
          K.bool.tf({Hp.V.kid(Bk.Term.Efq{}, 4n) == Some{wk.v_kid_term(Bk.Term.Efq{}, 4n)} : Maybe<&2, Bk.Term>}, hk)
        case Bk.Term.Rfl{}:
          K.bool.tf({Hp.V.kid(Bk.Term.Rfl{}, 4n) == Some{wk.v_kid_term(Bk.Term.Rfl{}, 4n)} : Maybe<&2, Bk.Term>}, hk)
    case 5n+p:
      wk.v_kid_zero_abs(Hs.Tbl.mask(Hp.V.tag(t)), {Hp.V.kid(t, 5n+p) == Some{wk.v_kid_term(t, 5n+p)} : Maybe<&2, Bk.Term>}, hk)

def wk.v_kid_some(+t: Bk.Term, +k: Nat, +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))) == False{} : Bool}) ->
  {Hp.V.kid(t, k) == Some{wk.v_kid_term(t, k)} : Maybe<&2, Bk.Term>}:
  wk.v_kid_some.go(k, t, hk)

def wk.v_cells_more(+g: Nat, +h: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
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
          %Equal.sym(List<&2, U32>, Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), ih3) :
            {Hp.V.app(U32.and(mk, 2), _, r4_a) == Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), r4_b) : List<&2, U32>}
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
          %Equal.sym(List<&2, U32>, Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), ih2) :
            {Hp.V.app(U32.and(mk, 1), _, r3_a) == Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_b) : List<&2, U32>}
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

def wk.v_cells_agree(+g: Nat, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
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
          %Equal.sym(List<&2, U32>, Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), ih3) :
            {Hp.V.app(U32.and(mk, 2), _, r4_m2) == r3_m : List<&2, U32>}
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
          %Equal.sym(List<&2, U32>, Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), ih2) :
            {Hp.V.app(U32.and(mk, 1), _, r3_m2) == Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), r3_m) : List<&2, U32>}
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

def wk.nat_le_antisym(+a: Nat, +b: Nat, h1: N.Le(a, b), h2: N.Le(b, a)) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({0n == 1n+q : Nat}, h2)
    case 1n+p 0n:
      Empty.absurd({1n+p == 0n : Nat}, h1)
    case 1n++p 1n++q:
      Equal.cong(Nat, Nat, z => 1n+z, p, q, wk.nat_le_antisym(p, q, h1, h2))

def wk.img_agree_go_at.go(+n: Nat, +c: U32, +o: U32, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hg: {I.ImgOK.agree.go(n, c, m, m2) == True{} : Bool},
  +hlo_e: {Nat.is_le(U32.to_nat(c), U32.to_nat(o)) == True{} : Bool},
  +hhi_e: {Nat.is_le(1n+U32.to_nat(o), Nat.add(U32.to_nat(c), n)) == True{} : Bool}) ->
  {Hp.V.same(m, m2, o) == True{} : Bool}:
  match n:
    case 0n:
      h1 = N.le_rw_r(1n+U32.to_nat(o), Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), N.add_zero(U32.to_nat(c)),
        wk.le_of_eq(1n+U32.to_nat(o), Nat.add(U32.to_nat(c), 0n), hhi_e))
      Empty.absurd({Hp.V.same(m, m2, o) == True{} : Bool},
        N.not_succ_le(U32.to_nat(o), N.le_trans(1n+U32.to_nat(o), U32.to_nat(c), U32.to_nat(o), h1,
          wk.le_of_eq(U32.to_nat(c), U32.to_nat(o), hlo_e))))
    case 1n+p:
      +hs = K.bool.and_l(Hp.V.same(m, m2, c), I.ImgOK.agree.go(p, U32.inc(c), m, m2), hg)
      +hr = K.bool.and_r(Hp.V.same(m, m2, c), I.ImgOK.agree.go(p, U32.inc(c), m, m2), hg)
      K.bool.case(U32.is_eq(c, o), {Hp.V.same(m, m2, o) == True{} : Bool},
        ht => (
          +ec = wk.u32_eq_ok(c, o, ht)
          %ec : {Hp.V.same(m, m2, _) == True{} : Bool}
          hs),
        hf => (
          +hco_e = wk.fromT(Nat.is_le(1n+U32.to_nat(c), U32.to_nat(o)),
            K.bool.case(U32.is_lt(c, o), N.Le(1n+U32.to_nat(c), U32.to_nat(o)),
              hlt => wk.u32_lt_nat(c, o, hlt),
              hnl => (
                hoc = wk.u32_lt_f_nat(c, o, hnl)
                +eco = wk.u32_eq_of_nat_eq(c, o, wk.nat_le_antisym(U32.to_nat(c), U32.to_nat(o),
                  wk.le_of_eq(U32.to_nat(c), U32.to_nat(o), hlo_e), hoc))
                K.bool.tf2(N.Le(1n+U32.to_nat(c), U32.to_nat(o)), U32.is_eq(c, o),
                  Equal.trans(Bool, U32.is_eq(c, o), U32.is_eq(o, o), True{},
                    Equal.cong(U32, Bool, z => U32.is_eq(z, o), c, o, eco), wk.u32_eq_refl(o)), hf))))
          +einc = wk.u32_inc_nat(c, o, wk.le_of_eq(1n+U32.to_nat(c), U32.to_nat(o), hco_e))
          +esum = Equal.trans(Nat, Nat.add(U32.to_nat(U32.inc(c)), p), Nat.add(1n+U32.to_nat(c), p), Nat.add(U32.to_nat(c), 1n+p),
            Equal.cong(Nat, Nat, z => Nat.add(z, p), U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc),
            Equal.sym(Nat, Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p), N.add_succ_r(U32.to_nat(c), p)))
          hhi2 = N.le_rw_r(1n+U32.to_nat(o), Nat.add(U32.to_nat(c), 1n+p), Nat.add(U32.to_nat(U32.inc(c)), p),
            Equal.sym(Nat, Nat.add(U32.to_nat(U32.inc(c)), p), Nat.add(U32.to_nat(c), 1n+p), esum),
            wk.le_of_eq(1n+U32.to_nat(o), Nat.add(U32.to_nat(c), 1n+p), hhi_e))
          hlo2 = N.le_rw_l(1n+U32.to_nat(c), U32.to_nat(U32.inc(c)), U32.to_nat(o),
            Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc),
            wk.le_of_eq(1n+U32.to_nat(c), U32.to_nat(o), hco_e))
          wk.img_agree_go_at.go(p, U32.inc(c), o, m, m2, hr,
            wk.fromT(Nat.is_le(U32.to_nat(U32.inc(c)), U32.to_nat(o)), hlo2),
            wk.fromT(Nat.is_le(1n+U32.to_nat(o), Nat.add(U32.to_nat(U32.inc(c)), p)), hhi2))))

def wk.img_agree_at(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +hge: {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool},
  +hcap: {U32.is_le(Hp.Cx.im(x), 214748364) == True{} : Bool},
  +ha: {I.ImgOK.agree(x, m, m2) == True{} : Bool},
  +hin: {Hp.ImgOK.in(x, c) == True{} : Bool}) -> {Hp.V.same(m, m2, c) == True{} : Bool}:
  +hn15 = K.bool.case(U32.is_lt(Hp.Cx.im(x), 15), {U32.is_lt(Hp.Cx.im(x), 15) == False{} : Bool},
    ht => Empty.absurd({U32.is_lt(Hp.Cx.im(x), 15) == False{} : Bool},
      N.not_succ_le(U32.to_nat(15), N.le_trans(1n+U32.to_nat(15), U32.to_nat(290), U32.to_nat(15),
        wk.u32_lt_nat(15, 290, {==}),
        N.le_trans(U32.to_nat(290), U32.to_nat(Hp.Cx.im(x)), U32.to_nat(15), wk.u32_le_nat(290, Hp.Cx.im(x), hge),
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
      hc1 = wk.u32_le_nat(1, c, K.bool.and_l(U32.is_le(1, c), U32.is_le(c, 15), h1))
      hc15 = wk.u32_le_nat(c, 15, K.bool.and_r(U32.is_le(1, c), U32.is_le(c, 15), h1))
      wk.img_agree_go_at.go(15n, 1, c, m, m2, hlo15,
        wk.fromT(Nat.is_le(U32.to_nat(1), U32.to_nat(c)), hc1),
        wk.fromT(Nat.is_le(1n+U32.to_nat(c), Nat.add(U32.to_nat(1), 15n)), hc15))),
    h2 => (
      hcb = wk.u32_le_nat(Mc.I.book(), c, K.bool.and_l(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), h2))
      hcim = wk.u32_le_nat(c, Hp.Cx.im(x), K.bool.and_r(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), h2))
      h272_c = N.le_trans(U32.to_nat(Mc.I.table()), U32.to_nat(Mc.I.book()), U32.to_nat(c),
        wk.u32_le_nat(Mc.I.table(), Mc.I.book(), {==}), hcb)
      h271_im = N.le_trans(271n, U32.to_nat(290), U32.to_nat(Hp.Cx.im(x)), wk.u32_le_nat(271, 290, {==}),
        wk.u32_le_nat(290, Hp.Cx.im(x), hge))
      +esum = Equal.trans(Nat, Nat.add(272n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n)),
        1n+Nat.add(271n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n)), 1n+U32.to_nat(Hp.Cx.im(x)),
        {==}, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(271n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n)), U32.to_nat(Hp.Cx.im(x)),
          wk.nat_sub_add(271n, U32.to_nat(Hp.Cx.im(x)), h271_im)))
      hhi_c = N.le_rw_r(1n+U32.to_nat(c), 1n+U32.to_nat(Hp.Cx.im(x)),
        Nat.add(U32.to_nat(Mc.I.table()), Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n)),
        Equal.sym(Nat, Nat.add(U32.to_nat(Mc.I.table()), Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n)),
          1n+U32.to_nat(Hp.Cx.im(x)), esum), hcim)
      wk.img_agree_go_at.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), c, m, m2, hhi_im,
        wk.fromT(Nat.is_le(U32.to_nat(Mc.I.table()), U32.to_nat(c)), h272_c),
        wk.fromT(Nat.is_le(1n+U32.to_nat(c), Nat.add(U32.to_nat(Mc.I.table()), Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n))), hhi_c))))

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
      Equal.cong(U32, Bool, z => U32.is_zero(z), Hp.Tg(m, c), 0, htg),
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

def wk.img_child_2(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +tc: U32, +tt: Bk.Term, +child: Bk.Term,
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

def wk.img_child_3(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +tc: U32, +tt: Bk.Term, +child: Bk.Term,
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

def wk.img_child_4(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +tc: U32, +tt: Bk.Term, +child: Bk.Term,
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

def wk.img_agree_tc_in(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +tc: U32, +tt: Bk.Term,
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

def wk.nonterm_not_in_cells(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +o: U32,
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

def wk.lab_name_or(z: Bk.Term, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match z:
    case Bk.Term.Lab{n}:
      n
    case _:
      d

def wk.mat_name_or(z: Bk.Term, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match z:
    case Bk.Term.Mat{nm, _, _}:
      nm
    case _:
      d

def wk.v_lab_inv(r: Maybe<&2, List<&2, Word(8n)>>, +j: List<&2, Word(8n)>,
  +e: {Hp.V.lab(r) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>}) -> {r == Some{j} : Maybe<&2, List<&2, Word(8n)>>}:
  match r:
    case Some{+k}:
      +et = wk.some_eq(Bk.Term, Bk.Term.Lab{k}, Bk.Term.Lab{j}, e)
      +ek = Equal.cong(Bk.Term, List<&2, Word(8n)>, z => wk.lab_name_or(z, j), Bk.Term.Lab{k}, Bk.Term.Lab{j}, et)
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
      +ek = Equal.cong(Bk.Term, List<&2, Word(8n)>, z => wk.mat_name_or(z, k),
        Bk.Term.Mat{n, Maybe.default(&2, Bk.Term, a, h), Maybe.default(&2, Bk.Term, b, m0)}, Bk.Term.Mat{k, h, m0}, et)
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, z => Some{z}, n, k, ek)
    case None{} _ _:
      wk.none_ne_some(Bk.Term, {None{} == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, Bk.Term.Mat{k, h, m0}, e)
    case Some{_} None{} _:
      wk.none_ne_some(Bk.Term, {r == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, Bk.Term.Mat{k, h, m0}, e)
    case Some{_} Some{_} None{}:
      wk.none_ne_some(Bk.Term, {r == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, Bk.Term.Mat{k, h, m0}, e)

def wk.v_lab_name(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +j: List<&2, Word(8n)>,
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

def wk.v_mat_name(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +m0: Bk.Term,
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

def wk.name_eq_iff(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c1: U32, +c2: U32, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>,
  +h: Bk.Term, +m0: Bk.Term,
  +e1: {Hp.V.tm(g, x, m, c1, 0n) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>},
  +e2: {Hp.V.tm(g, x, m, c2, 0n) == Some{Bk.Term.Mat{k, h, m0}} : Maybe<&2, Bk.Term>}) ->
  {U32.is_eq(Hp.Fd(2n, m, c1), Hp.Fd(2n, m, c2)) == Sd.Name.is_eq(j, k) : Bool}:
  +n1 = wk.v_lab_name(g, x, m, c1, j, e1)
  +n2 = wk.v_mat_name(g, x, m, c2, k, h, m0, e2)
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

# =============================================================================
# Section 3: Tot stepping, Budget, Walk.post, and Loop helpers
# =============================================================================

def wk.tot_nop(+st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, q: Q(st)) ->
  Lg.Tot(Cr.Cir.Stmt.nop{}, st, b, Q, H):
  Lg.tot.of_wp(Cr.Cir.Stmt.nop{}, st, b, _ => s => Q(s), H, q)

def wk.tot_set(+r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>}, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  q: Q(Lg.St.set(st, r, v))) -> Lg.Tot(Cr.Cir.Stmt.set{r, e}, st, b, Q, H):
  Lg.tot.of_wp(Cr.Cir.Stmt.set{r, e}, st, b, _ => s => Q(s), H,
    Lg.wp.set(r, e, st, b, _ => s => Q(s), H, v, he, hr, q))

def wk.tot_store(+k: Nat, +c: Cr.Cir.Expr, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +i: U32, +v: U32, +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>}, +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}, q: Q(Lg.St.store(st, k, i, v))) ->
  Lg.Tot(Cr.Cir.Stmt.store{k, c, e}, st, b, Q, H):
  Lg.tot.of_wp(Cr.Cir.Stmt.store{k, c, e}, st, b, _ => s => Q(s), H,
    Lg.wp.store(k, c, e, st, b, _ => s => Q(s), H, i, v, hc, he, hi, q))

def wk.tot_set_seq(+r: Nat, +e: Cr.Cir.Expr, +rest: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +v: U32, +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}, q: Lg.Tot(rest, Lg.St.set(st, r, v), b, Q, H)) ->
  Lg.Tot(Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{r, e}, rest}, st, b, Q, H):
  Lg.tot.seq(Cr.Cir.Stmt.set{r, e}, rest, st, b, Q, H,
    wk.tot_set(r, e, st, b, s => Lg.Tot(rest, s, b, Q, H), H, v, he, hr, q))

def wk.tot_store_seq(+k: Nat, +c: Cr.Cir.Expr, +e: Cr.Cir.Expr, +rest: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +i: U32, +v: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>}, +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}, q: Lg.Tot(rest, Lg.St.store(st, k, i, v), b, Q, H)) ->
  Lg.Tot(Cr.Cir.Stmt.seq{Cr.Cir.Stmt.store{k, c, e}, rest}, st, b, Q, H):
  Lg.tot.seq(Cr.Cir.Stmt.store{k, c, e}, rest, st, b, Q, H,
    wk.tot_store(k, c, e, st, b, s => Lg.Tot(rest, s, b, Q, H), H, i, v, hc, he, hi, q))

def wk.tot_if_b(+c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, cond: Bool,
  +he: {Cr.Cir.eval(c, st) == Some{Bool.to_u32(cond)} : Maybe<&2, U32>},
  t: Lg.Tot(Bool.pick(Cr.Cir.Stmt, cond, y, n), st, b, Q, H)) ->
  Lg.Tot(Cr.Cir.Stmt.if{c, y, n}, st, b, Q, H):
  match cond:
    case True{}:
      Lg.tot.if(c, y, n, st, b, Q, H, 1, he, t)
    case False{}:
      Lg.tot.if(c, y, n, st, b, Q, H, 0, he, t)

def wk.tot_if_t(+c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(c, st) == Some{v} : Maybe<&2, U32>}, +hz: {U32.is_zero(v) == False{} : Bool},
  t: Lg.Tot(y, st, b, Q, H)) -> Lg.Tot(Cr.Cir.Stmt.if{c, y, n}, st, b, Q, H):
  Lg.tot.if(c, y, n, st, b, Q, H, v, he,
    (%Equal.sym(Bool, U32.is_zero(v), False{}, hz) : Lg.Tot(Bool.pick(Cr.Cir.Stmt, _, n, y), st, b, Q, H); t))

def wk.tot_if_f(+c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(c, st) == Some{v} : Maybe<&2, U32>}, +hz: {U32.is_zero(v) == True{} : Bool},
  t: Lg.Tot(n, st, b, Q, H)) -> Lg.Tot(Cr.Cir.Stmt.if{c, y, n}, st, b, Q, H):
  Lg.tot.if(c, y, n, st, b, Q, H, v, he,
    (%Equal.sym(Bool, U32.is_zero(v), True{}, hz) : Lg.Tot(Bool.pick(Cr.Cir.Stmt, _, n, y), st, b, Q, H); t))

def wk.cells_bytes_le(+fi: U32, +n1: Nat, +n2: Nat, h: N.Le(n1, n2)) ->
  {Nat.is_le(I.Cells.bytes(fi, n1), I.Cells.bytes(fi, n2)) == True{} : Bool}:
  wk.fromT(Nat.is_le(I.Cells.bytes(fi, n1), I.Cells.bytes(fi, n2)),
    wk.nat_mul_le_r(20n, Nat.add(U32.to_nat(fi), n1), Nat.add(U32.to_nat(fi), n2),
      wk.nat_add_le_r(U32.to_nat(fi), n1, n2, h)))

def wk.size_pos(t: Bk.Term) -> N.Le(1n, Pg.Term.size(t)):
  match t:
    case Bk.Term.Var{_}:
      Unit{}
    case Bk.Term.Ref{_}:
      Unit{}
    case Bk.Term.Ann{a, b}:
      N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Let{_, a, b}:
      N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Typ{a}:
      N.le_zero(Pg.Term.size(a))
    case Bk.Term.Min{a, b}:
      N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.All{_, a, b}:
      N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Lam{_, a}:
      N.le_zero(Pg.Term.size(a))
    case Bk.Term.App{_, a, b}:
      N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Sig{_, a, b}:
      N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Tup{_, a, b}:
      N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Prj{a}:
      N.le_zero(Pg.Term.size(a))
    case Bk.Term.Enu{_}:
      Unit{}
    case Bk.Term.Lab{_}:
      Unit{}
    case Bk.Term.Mat{_, a, b}:
      N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Efq{}:
      Unit{}
    case Bk.Term.Eql{a, b, c}:
      N.le_zero(Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c))))
    case Bk.Term.Rfl{}:
      Unit{}
    case Bk.Term.Rwt{a, b, c}:
      N.le_zero(Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c))))

def wk.walk_body() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.lam())), Mc.M.walk.lam(),
    Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.prj())), Mc.M.walk.prj(),
      Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.mat())), Mc.M.walk.mat(),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1)))))))

def wk.walk_loop() -> Cr.Cir.Stmt:
  Mc.M.while(Mc.M.eq(Mc.M.g(Mc.R.wres()), Mc.M.c(0)), wk.walk_body())

def wk.walk_Q(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tt: Bk.Term, +w: A.AW, +st2: Cr.Cir.State) -> Type:
  &L2:List<&2, U32> -> &e2:List<&2, A.Ag> -> &ys2:List<&2, A.Ag> ->
    {R.Walk.post(x, st, st2, L, L2, rs, fs, chs, tt, e2, ys2, w) == True{} : Bool}

def wk.loop_done(+st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, +r: U32,
  +hr: {Lg.Reg(st, Mc.R.wres()) == Some{r} : Maybe<&2, U32>},
  +hnz: {U32.is_zero(r) == False{} : Bool}, q: Q(st)) -> Lg.Tot(wk.walk_loop(), st, b, Q, Lg.No):
  +he = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.wres()), Mc.M.c(0)), st),
    Some{Bool.to_u32(U32.is_eq(r, 0))}, Some{0},
    wk.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.wres()), Mc.M.c(0), st, r, 0, hr, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(r, 0), False{}, hnz))
  Lg.tot.while.done(Mc.M.eq(Mc.M.g(Mc.R.wres()), Mc.M.c(0)), wk.walk_body(), st, b, Q, Lg.No, 0, he, {==}, q)

def wk.loop_step(+st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  +hr: {Lg.Reg(st, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  t: Lg.Tot(wk.walk_body(), st, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, Q, Lg.No), Lg.No)) ->
  Lg.Tot(wk.walk_loop(), st, b, Q, Lg.No):
  +he = wk.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.wres()), Mc.M.c(0), st, 0, 0, hr, {==})
  Lg.tot.while.step(Mc.M.eq(Mc.M.g(Mc.R.wres()), Mc.M.c(0)), wk.walk_body(), st, b, Q, Lg.No, 1, he, {==}, t)

def wk.walk_post_mk(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +tt: Bk.Term, +e2: List<&2, A.Ag>,
  +ys2: List<&2, A.Ag>, +w: A.AW,
  +hh: {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}) == True{} : Bool},
  +hsame: {R.Same(st, st2, Mc.M.walk.scr()) == True{} : Bool},
  +hlen: {Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) == True{} : Bool},
  +hhw: {R.Hw(st, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) == True{} : Bool},
  +hstat: {Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool},
  +hwn: {I.Mb.is(Lg.Reg(st2, Mc.R.wn()), U32.from_nat(List.length(&2, A.Ag, e2))) == True{} : Bool},
  +hres: {R.Walk.res(x, st2, e2, ys2, w) == True{} : Bool}) ->
  {R.Walk.post(x, st, st2, L, L2, rs, fs, chs, tt, e2, ys2, w) == True{} : Bool}:
  +p1 = K.bool.and_i(Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}),
    R.Same(st, st2, Mc.M.walk.scr()), hh, hsame)
  +p2 = K.bool.and_i(Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}) &&
    R.Same(st, st2, Mc.M.walk.scr()),
    Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))), p1, hlen)
  +p3 = K.bool.and_i(Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}) &&
    R.Same(st, st2, Mc.M.walk.scr()) && Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))),
    R.Hw(st, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))), p2, hhw)
  +p4 = K.bool.and_i(Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}) &&
    R.Same(st, st2, Mc.M.walk.scr()) && Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) &&
    R.Hw(st, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))),
    Nat.is_le(R.Stat(st2), R.Stat(st)), p3, hstat)
  +p5 = K.bool.and_i(Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}) &&
    R.Same(st, st2, Mc.M.walk.scr()) && Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) &&
    R.Hw(st, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) && Nat.is_le(R.Stat(st2), R.Stat(st)),
    I.Mb.is(Lg.Reg(st2, Mc.R.wn()), U32.from_nat(List.length(&2, A.Ag, e2))), p4, hwn)
  K.bool.and_i(Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}) &&
    R.Same(st, st2, Mc.M.walk.scr()) && Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) &&
    R.Hw(st, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
    I.Mb.is(Lg.Reg(st2, Mc.R.wn()), U32.from_nat(List.length(&2, A.Ag, e2))),
    R.Walk.res(x, st2, e2, ys2, w), p5, hres)

def wk.walk_post_unpack(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +tt: Bk.Term, +e2: List<&2, A.Ag>,
  +ys2: List<&2, A.Ag>, +w: A.AW,
  +hp: {R.Walk.post(x, st, st2, L, L2, rs, fs, chs, tt, e2, ys2, w) == True{} : Bool}) ->
  {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}) == True{} : Bool} &
  {R.Same(st, st2, Mc.M.walk.scr()) == True{} : Bool} &
  {Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) == True{} : Bool} &
  {R.Hw(st, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) == True{} : Bool} &
  {Nat.is_le(R.Stat(st2), R.Stat(st)) == True{} : Bool} &
  {I.Mb.is(Lg.Reg(st2, Mc.R.wn()), U32.from_nat(List.length(&2, A.Ag, e2))) == True{} : Bool} &
  {R.Walk.res(x, st2, e2, ys2, w) == True{} : Bool}:
  +a1 = K.bool.and_l(Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}) &&
    R.Same(st, st2, Mc.M.walk.scr()) && Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) &&
    R.Hw(st, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
    I.Mb.is(Lg.Reg(st2, Mc.R.wn()), U32.from_nat(List.length(&2, A.Ag, e2))), R.Walk.res(x, st2, e2, ys2, w), hp)
  +hres = K.bool.and_r(Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}) &&
    R.Same(st, st2, Mc.M.walk.scr()) && Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) &&
    R.Hw(st, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
    I.Mb.is(Lg.Reg(st2, Mc.R.wn()), U32.from_nat(List.length(&2, A.Ag, e2))), R.Walk.res(x, st2, e2, ys2, w), hp)
  +a2 = K.bool.and_l(Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}) &&
    R.Same(st, st2, Mc.M.walk.scr()) && Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) &&
    R.Hw(st, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) && Nat.is_le(R.Stat(st2), R.Stat(st)),
    I.Mb.is(Lg.Reg(st2, Mc.R.wn()), U32.from_nat(List.length(&2, A.Ag, e2))), a1)
  +hwn = K.bool.and_r(Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}) &&
    R.Same(st, st2, Mc.M.walk.scr()) && Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) &&
    R.Hw(st, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) && Nat.is_le(R.Stat(st2), R.Stat(st)),
    I.Mb.is(Lg.Reg(st2, Mc.R.wn()), U32.from_nat(List.length(&2, A.Ag, e2))), a1)
  +a3 = K.bool.and_l(Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}) &&
    R.Same(st, st2, Mc.M.walk.scr()) && Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) &&
    R.Hw(st, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))),
    Nat.is_le(R.Stat(st2), R.Stat(st)), a2)
  +hstat = K.bool.and_r(Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}) &&
    R.Same(st, st2, Mc.M.walk.scr()) && Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))) &&
    R.Hw(st, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))),
    Nat.is_le(R.Stat(st2), R.Stat(st)), a2)
  +a4 = K.bool.and_l(Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}) &&
    R.Same(st, st2, Mc.M.walk.scr()) && Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))),
    R.Hw(st, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))), a3)
  +hhw = K.bool.and_r(Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}) &&
    R.Same(st, st2, Mc.M.walk.scr()) && Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))),
    R.Hw(st, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))), a3)
  +a5 = K.bool.and_l(Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}) &&
    R.Same(st, st2, Mc.M.walk.scr()), Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))), a4)
  +hlen = K.bool.and_r(Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}) &&
    R.Same(st, st2, Mc.M.walk.scr()), Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))), a4)
  +hh = K.bool.and_l(Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}),
    R.Same(st, st2, Mc.M.walk.scr()), a5)
  +hsame = K.bool.and_r(Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}),
    R.Same(st, st2, Mc.M.walk.scr()), a5)
  (hh, (hsame, (hlen, (hhw, (hstat, (hwn, hres))))))

def wk.walk_post_step.go(+x: Hp.Cx, +st0: Cr.Cir.State, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +L0: List<&2, U32>, +L1: List<&2, U32>, +L2: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tt: Bk.Term, +sub: Bk.Term, +k: Nat, +e2: List<&2, A.Ag>, +ys2: List<&2, A.Ag>, +w: A.AW,
  +hsame01: {R.Same(st0, st1, Mc.M.walk.scr()) == True{} : Bool},
  +hlen01: {Nat.is_le(List.length(&2, U32, L1), Nat.add(List.length(&2, U32, L0), k)) == True{} : Bool},
  +hhw01: {R.Hw(st0, st1, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L0), k)) == True{} : Bool},
  +hstat01: {Nat.is_le(R.Stat(st1), R.Stat(st0)) == True{} : Bool},
  +hsz: {Nat.is_le(Nat.add(k, Nat.mul(2n, Pg.Term.size(sub))), Nat.mul(2n, Pg.Term.size(tt))) == True{} : Bool},
  u: {Hp.H(x, st2, L2, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e2}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), ys2}, chs}}) == True{} : Bool} &
    {R.Same(st1, st2, Mc.M.walk.scr()) == True{} : Bool} &
    {Nat.is_le(List.length(&2, U32, L2), Nat.add(List.length(&2, U32, L1), Nat.mul(2n, Pg.Term.size(sub)))) == True{} : Bool} &
    {R.Hw(st1, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L1), Nat.mul(2n, Pg.Term.size(sub)))) == True{} : Bool} &
    {Nat.is_le(R.Stat(st2), R.Stat(st1)) == True{} : Bool} &
    {I.Mb.is(Lg.Reg(st2, Mc.R.wn()), U32.from_nat(List.length(&2, A.Ag, e2))) == True{} : Bool} &
    {R.Walk.res(x, st2, e2, ys2, w) == True{} : Bool}) ->
  {R.Walk.post(x, st0, st2, L0, L2, rs, fs, chs, tt, e2, ys2, w) == True{} : Bool}:
  match u:
    case (+hh, (+hsame12, (+hlen12, (+hhw12, (+hstat12, (+hwn, hres)))))):
      +n0 = Nat.add(List.length(&2, U32, L0), Nat.mul(2n, Pg.Term.size(tt)))
      +n1 = Nat.add(List.length(&2, U32, L0), k)
      +n2 = Nat.add(List.length(&2, U32, L1), Nat.mul(2n, Pg.Term.size(sub)))
      hsz_le = wk.le_of_eq(Nat.add(k, Nat.mul(2n, Pg.Term.size(sub))), Nat.mul(2n, Pg.Term.size(tt)), hsz)
      h01_le = wk.le_of_eq(List.length(&2, U32, L1), n1, hlen01)
      h12_le = wk.le_of_eq(List.length(&2, U32, L2), n2, hlen12)
      hn2_n0 = N.le_trans(n2, Nat.add(n1, Nat.mul(2n, Pg.Term.size(sub))), n0,
        wk.nat_add_le_l(List.length(&2, U32, L1), n1, Nat.mul(2n, Pg.Term.size(sub)), h01_le),
        N.le_rw_l(Nat.add(List.length(&2, U32, L0), Nat.add(k, Nat.mul(2n, Pg.Term.size(sub)))),
          Nat.add(n1, Nat.mul(2n, Pg.Term.size(sub))), n0,
          Equal.sym(Nat, Nat.add(n1, Nat.mul(2n, Pg.Term.size(sub))),
            Nat.add(List.length(&2, U32, L0), Nat.add(k, Nat.mul(2n, Pg.Term.size(sub)))),
            wk.nat_add_assoc(List.length(&2, U32, L0), k, Nat.mul(2n, Pg.Term.size(sub)))),
          wk.nat_add_le_r(List.length(&2, U32, L0), Nat.add(k, Nat.mul(2n, Pg.Term.size(sub))), Nat.mul(2n, Pg.Term.size(tt)), hsz_le)))
      +hn2_n0_e = wk.fromT(Nat.is_le(n2, n0), hn2_n0)
      hn1_n0 = N.le_trans(n1, Nat.add(List.length(&2, U32, L0), Nat.add(k, Nat.mul(2n, Pg.Term.size(sub)))), n0,
        wk.nat_add_le_r(List.length(&2, U32, L0), k, Nat.add(k, Nat.mul(2n, Pg.Term.size(sub))),
          N.le_add_r(k, Nat.mul(2n, Pg.Term.size(sub)))),
        wk.nat_add_le_r(List.length(&2, U32, L0), Nat.add(k, Nat.mul(2n, Pg.Term.size(sub))), Nat.mul(2n, Pg.Term.size(tt)),
          wk.le_of_eq(Nat.add(k, Nat.mul(2n, Pg.Term.size(sub))), Nat.mul(2n, Pg.Term.size(tt)), hsz)))
      +hlen = wk.fromT(Nat.is_le(List.length(&2, U32, L2), n0),
        N.le_trans(List.length(&2, U32, L2), n2, n0, h12_le, wk.le_of_eq(n2, n0, hn2_n0_e)))
      +hhw = wk.hw_trans(st0, st1, st2, Hp.Cx.fi(x), n1, n2, n0, hhw01, hhw12, hn1_n0, wk.le_of_eq(n2, n0, hn2_n0_e))
      +hstat = wk.fromT(Nat.is_le(R.Stat(st2), R.Stat(st0)),
        N.le_trans(R.Stat(st2), R.Stat(st1), R.Stat(st0),
          wk.le_of_eq(R.Stat(st2), R.Stat(st1), hstat12), wk.le_of_eq(R.Stat(st1), R.Stat(st0), hstat01)))
      wk.walk_post_mk(x, st0, st2, L0, L2, rs, fs, chs, tt, e2, ys2, w,
        hh, wk.same_trans(st0, st1, st2, Mc.M.walk.scr(), hsame01, hsame12), hlen, hhw, hstat, hwn, hres)

def wk.walk_post_step(+x: Hp.Cx, +st0: Cr.Cir.State, +st1: Cr.Cir.State, +st2: Cr.Cir.State,
  +L0: List<&2, U32>, +L1: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +tt: Bk.Term, +sub: Bk.Term, +k: Nat, +w: A.AW,
  +hsame01: {R.Same(st0, st1, Mc.M.walk.scr()) == True{} : Bool},
  +hlen01: {Nat.is_le(List.length(&2, U32, L1), Nat.add(List.length(&2, U32, L0), k)) == True{} : Bool},
  +hhw01: {R.Hw(st0, st1, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L0), k)) == True{} : Bool},
  +hstat01: {Nat.is_le(R.Stat(st1), R.Stat(st0)) == True{} : Bool},
  +hsz: {Nat.is_le(Nat.add(k, Nat.mul(2n, Pg.Term.size(sub))), Nat.mul(2n, Pg.Term.size(tt))) == True{} : Bool},
  q1: wk.walk_Q(x, st1, L1, rs, fs, chs, sub, w, st2)) ->
  wk.walk_Q(x, st0, L0, rs, fs, chs, tt, w, st2):
  match q1:
    case (+L2, (+e2, (+ys2, hp))):
      (L2, (e2, (ys2, wk.walk_post_step.go(x, st0, st1, st2, L0, L1, L2, rs, fs, chs, tt, sub, k, e2, ys2, w,
        hsame01, hlen01, hhw01, hstat01, hsz, wk.walk_post_unpack(x, st1, st2, L1, L2, rs, fs, chs, sub, e2, ys2, w, hp)))))

def wk.walk_tot_step(+x: Hp.Cx, +st0: Cr.Cir.State, +st1: Cr.Cir.State, +L0: List<&2, U32>, +L1: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +tt: Bk.Term, +sub: Bk.Term, +k: Nat, +w: A.AW,
  +hsame01: {R.Same(st0, st1, Mc.M.walk.scr()) == True{} : Bool},
  +hlen01: {Nat.is_le(List.length(&2, U32, L1), Nat.add(List.length(&2, U32, L0), k)) == True{} : Bool},
  +hhw01: {R.Hw(st0, st1, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L0), k)) == True{} : Bool},
  +hstat01: {Nat.is_le(R.Stat(st1), R.Stat(st0)) == True{} : Bool},
  +hsz: {Nat.is_le(Nat.add(k, Nat.mul(2n, Pg.Term.size(sub))), Nat.mul(2n, Pg.Term.size(tt))) == True{} : Bool},
  t1: Lg.Tot(wk.walk_loop(), st1, R.Walk.budget(x, L1, sub), st2 => wk.walk_Q(x, st1, L1, rs, fs, chs, sub, w, st2), Lg.No)) ->
  Lg.Tot(wk.walk_loop(), st1, R.Walk.budget(x, L0, tt), st2 => wk.walk_Q(x, st0, L0, rs, fs, chs, tt, w, st2), Lg.No):
  +n0 = Nat.add(List.length(&2, U32, L0), Nat.mul(2n, Pg.Term.size(tt)))
  +n1 = Nat.add(List.length(&2, U32, L0), k)
  +n2 = Nat.add(List.length(&2, U32, L1), Nat.mul(2n, Pg.Term.size(sub)))
  hn2_n0 = N.le_trans(n2, Nat.add(n1, Nat.mul(2n, Pg.Term.size(sub))), n0,
    wk.nat_add_le_l(List.length(&2, U32, L1), n1, Nat.mul(2n, Pg.Term.size(sub)), wk.le_of_eq(List.length(&2, U32, L1), n1, hlen01)),
    N.le_rw_l(Nat.add(List.length(&2, U32, L0), Nat.add(k, Nat.mul(2n, Pg.Term.size(sub)))),
      Nat.add(n1, Nat.mul(2n, Pg.Term.size(sub))), n0,
      Equal.sym(Nat, Nat.add(n1, Nat.mul(2n, Pg.Term.size(sub))),
        Nat.add(List.length(&2, U32, L0), Nat.add(k, Nat.mul(2n, Pg.Term.size(sub)))),
        wk.nat_add_assoc(List.length(&2, U32, L0), k, Nat.mul(2n, Pg.Term.size(sub)))),
      wk.nat_add_le_r(List.length(&2, U32, L0), Nat.add(k, Nat.mul(2n, Pg.Term.size(sub))), Nat.mul(2n, Pg.Term.size(tt)),
        wk.le_of_eq(Nat.add(k, Nat.mul(2n, Pg.Term.size(sub))), Nat.mul(2n, Pg.Term.size(tt)), hsz))))
  Lg.tot.wk(wk.walk_loop(), st1, R.Walk.budget(x, L1, sub), R.Walk.budget(x, L0, tt),
    st2 => wk.walk_Q(x, st1, L1, rs, fs, chs, sub, w, st2),
    st2 => wk.walk_Q(x, st0, L0, rs, fs, chs, tt, w, st2), Lg.No, Lg.No,
    wk.cells_bytes_le(Hp.Cx.fi(x), n2, n0, hn2_n0),
    st2 => q => wk.walk_post_step(x, st0, st1, st2, L0, L1, rs, fs, chs, tt, sub, k, w, hsame01, hlen01, hhw01, hstat01, hsz, q),
    _ => _ => e => e, t1)

def wk.st_reg_of_some(st: Cr.Cir.State, +r: Nat, +v: U32, +h: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {Lg.St.reg(st, r) == v : U32}:
  Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Lg.Reg(st, r), Some{v}, h)

def wk.reg_set_same(+st: Cr.Cir.State, +r: Nat, +v: U32, +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), r) == Some{v} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, v), r),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, r), Some{v}, Lg.Reg(st, r)), Some{v},
    Lg.reg.set(st, r, v, r, hr),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{v}, Lg.Reg(st, r)),
      Nat.is_eq(r, r), True{}, K.nat.is_eq_refl(r)))

def wk.reg_set_ne(+st: Cr.Cir.State, +r: Nat, +v: U32, +q: Nat,
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}, +hne: {Nat.is_eq(r, q) == False{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), q) == Lg.Reg(st, q) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, v), q),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{v}, Lg.Reg(st, q)), Lg.Reg(st, q),
    Lg.reg.set(st, r, v, q, hr),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{v}, Lg.Reg(st, q)),
      Nat.is_eq(r, q), False{}, hne))

def wk.set_wres_done(+x: Hp.Cx, +st0: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +tt: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +xs: List<&2, A.Ag>,
  +w: A.AW, +rv: U32, +b: Nat,
  +hs1: {Hp.H(x, st1, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, xs}, chs}}) == True{} : Bool},
  +hsame01: {R.Same(st0, st1, Mc.M.walk.scr()) == True{} : Bool},
  +henx: {Lg.St.next(st1) == Lg.St.next(st0) : U32},
  +hstat01: {Nat.is_le(R.Stat(st1), R.Stat(st0)) == True{} : Bool},
  +hwe: {Lg.Reg(st1, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwa: {Lg.Reg(st1, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwn: {Lg.Reg(st1, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hnz: {U32.is_zero(rv) == False{} : Bool},
  +hres: {R.Walk.res(x, Lg.St.set(st1, Mc.R.wres(), rv), e, xs, w) == True{} : Bool}) ->
  Lg.Tot(Cr.Cir.Stmt.set{Mc.R.wres(), Mc.M.c(rv)}, st1, b,
    st2 => Lg.Tot(wk.walk_loop(), st2, b, st3 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, w, st3), Lg.No), Lg.No):
  +st2 = Lg.St.set(st1, Mc.R.wres(), rv)
  +hnr = wk.fix_nregs(x, st1, wk.h_fix(x, st1, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, xs}, chs}}, hs1))
  +hlt_wr = Equal.trans(Bool, Nat.is_lt(Mc.R.wres(), Lg.St.nregs(st1)), Nat.is_lt(Mc.R.wres(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wres(), z), Lg.St.nregs(st1), Mc.Mach.regs(), hnr), {==})
  +hh2 = Hp.h.set(x, st1, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, xs}, chs}}, Mc.R.wres(), rv, hs1, {==})
  +ewe = wk.st_reg_of_some(st2, Mc.R.wenv(), ce, Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.wenv()), Lg.Reg(st1, Mc.R.wenv()), Some{ce},
    wk.reg_set_ne(st1, Mc.R.wres(), rv, Mc.R.wenv(), hlt_wr, {==}), hwe))
  +ewa = wk.st_reg_of_some(st2, Mc.R.wargs(), ca, Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.wargs()), Lg.Reg(st1, Mc.R.wargs()), Some{ca},
    wk.reg_set_ne(st1, Mc.R.wres(), rv, Mc.R.wargs(), hlt_wr, {==}), hwa))
  +hh2b = Equal.trans(Bool,
    Hp.H(x, st2, L, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), xs}, chs}}),
    Hp.H(x, st2, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, xs}, chs}}), True{},
    Equal.trans(Bool,
      Hp.H(x, st2, L, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), xs}, chs}}),
      Hp.H(x, st2, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), xs}, chs}}),
      Hp.H(x, st2, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, xs}, chs}}),
      Equal.cong(U32, Bool, z => Hp.H(x, st2, L, rs, fs, Con{Hp.Ch{z, e}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), xs}, chs}}),
        Lg.St.reg(st2, Mc.R.wenv()), ce, ewe),
      Equal.cong(U32, Bool, z => Hp.H(x, st2, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{z, xs}, chs}}),
        Lg.St.reg(st2, Mc.R.wargs()), ca, ewa)), hh2)
  +hsame02 = wk.same_trans(st0, st1, st2, Mc.M.walk.scr(), hsame01, wk.same_set(st1, Mc.R.wres(), rv, Mc.M.walk.scr(), {==}))
  +hlen = wk.fromT(Nat.is_le(List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))),
    N.le_add_r(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt))))
  +henx2 = Equal.trans(U32, Lg.St.next(st2), Lg.St.next(st1), Lg.St.next(st0), Lg.next.set(st1, Mc.R.wres(), rv), henx)
  +hhw = wk.hw_same_next(st0, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt))), henx2)
  +hstat = Equal.trans(Bool, Nat.is_le(R.Stat(st2), R.Stat(st0)), Nat.is_le(R.Stat(st1), R.Stat(st0)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, R.Stat(st0)), R.Stat(st2), R.Stat(st1), wk.stat_set(st1, Mc.R.wres(), rv)), hstat01)
  +hwn2 = wk.mb_is_of(Lg.Reg(st2, Mc.R.wn()), U32.from_nat(List.length(&2, A.Ag, e)),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.wn()), Lg.Reg(st1, Mc.R.wn()), Some{U32.from_nat(List.length(&2, A.Ag, e))},
      wk.reg_set_ne(st1, Mc.R.wres(), rv, Mc.R.wn(), hlt_wr, {==}), hwn))
  +hwr2 = wk.reg_set_same(st1, Mc.R.wres(), rv, hlt_wr)
  wk.tot_set(Mc.R.wres(), Mc.M.c(rv), st1, b,
    s => Lg.Tot(wk.walk_loop(), s, b, st3 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, w, st3), Lg.No), Lg.No,
    rv, {==}, hlt_wr,
    wk.loop_done(st2, b, st3 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, w, st3), rv, hwr2, hnz,
      (L, (e, (xs, wk.walk_post_mk(x, st0, st2, L, L, rs, fs, chs, tt, e, xs, w, hh2b, hsame02, hlen, hhw, hstat, hwn2, hres))))))

# =============================================================================
# Section 4: Heap, Chain, Inc, and In-Place Store Lemmas
# =============================================================================

# Part 4A: Chain unpacking, Cov/all.in, chain length bound, Nth, AM.local
# -----------------------------------------------------------------------

def wk.all_in_append(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>) ->
  {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == Bool.and(Hp.V.all.in(xs, x, st, L), Hp.V.all.in(ys, x, st, L)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +ih = wk.all_in_append(rest, ys, x, st, L)
      K.bool.case(Hp.V.in(x, st, L, c),
        {Bool.and(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L)) ==
          Bool.and(Bool.and(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L)), Hp.V.all.in(ys, x, st, L)) : Bool},
        ht => (
          %Equal.sym(Bool, Hp.V.in(x, st, L, c), True{}, ht) :
            {Bool.and(_, Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L)) ==
              Bool.and(Bool.and(_, Hp.V.all.in(rest, x, st, L)), Hp.V.all.in(ys, x, st, L)) : Bool}
          ih),
        hf => (
          %Equal.sym(Bool, Hp.V.in(x, st, L, c), False{}, hf) :
            {Bool.and(_, Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L)) ==
              Bool.and(Bool.and(_, Hp.V.all.in(rest, x, st, L)), Hp.V.all.in(ys, x, st, L)) : Bool}
          {==}))

def wk.all_in_mem(xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +ha: {Hp.V.all.in(xs, x, st, L) == True{} : Bool}, +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {Hp.V.in(x, st, L, c) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({Hp.V.in(x, st, L, c) == True{} : Bool}, hm)
    case Con{+y, +rest}:
      +hy = K.bool.and_l(Hp.V.in(x, st, L, y), Hp.V.all.in(rest, x, st, L), ha)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, y), Hp.V.all.in(rest, x, st, L), ha)
      wk.or_elim(U32.is_eq(y, c), K.Mem(rest, c), {Hp.V.in(x, st, L, c) == True{} : Bool}, hm,
        heq => (
          +ey = wk.u32_eq_ok(y, c, heq)
          %ey : {Hp.V.in(x, st, L, _) == True{} : Bool}
          hy),
        hmr => wk.all_in_mem(rest, x, st, L, c, hr, hmr))

def wk.cov_go_at(cs: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>, +c: U32,
  +hc: {Hp.Cov.go(cs, m, hs) == True{} : Bool}, +hm: {K.Mem(cs, c) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m, c) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m, c) == True{} : Bool}, hm)
    case Con{+y, +rest}:
      +a1 = K.bool.and_l(Bool.not(Hp.Fl(m, y, Mc.F.build())) && (Hp.Fl(m, y, Mc.F.static()) || K.Mem(hs, y)) && Hp.V.st.ok(m, y),
        Hp.Cov.go(rest, m, hs), hc)
      +hr = K.bool.and_r(Bool.not(Hp.Fl(m, y, Mc.F.build())) && (Hp.Fl(m, y, Mc.F.static()) || K.Mem(hs, y)) && Hp.V.st.ok(m, y),
        Hp.Cov.go(rest, m, hs), hc)
      wk.or_elim(U32.is_eq(y, c), K.Mem(rest, c),
        {Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m, c) == True{} : Bool}, hm,
        heq => (
          +ey = wk.u32_eq_ok(y, c, heq)
          %ey : {Bool.not(Hp.Fl(m, _, Mc.F.build())) && (Hp.Fl(m, _, Mc.F.static()) || K.Mem(hs, _)) && Hp.V.st.ok(m, _) == True{} : Bool}
          a1),
        hmr => wk.cov_go_at(rest, m, hs, c, hr, hmr))

def wk.cov_not_build(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +c: U32, +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}, +hm: {K.Mem(L, c) == True{} : Bool}) ->
  {Hp.Fl(Lg.St.cells(st), c, Mc.F.build()) == False{} : Bool}:
  +hcov = wk.h_cov(x, st, L, rs, fs, chs, hh)
  +h1 = K.bool.and_l(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)) && Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L),
    Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov)
  +hcg = K.bool.and_l(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)), Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L), h1)
  +hat = wk.cov_go_at(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs), c, hcg, hm)
  +hb1 = K.bool.and_l(Bool.not(Hp.Fl(Lg.St.cells(st), c, Mc.F.build())) &&
    (Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) || K.Mem(Hp.V.held(st, rs, fs, chs), c)), Hp.V.st.ok(Lg.St.cells(st), c), hat)
  K.bool.not_t(Hp.Fl(Lg.St.cells(st), c, Mc.F.build()),
    K.bool.and_l(Bool.not(Hp.Fl(Lg.St.cells(st), c, Mc.F.build())),
      Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) || K.Mem(Hp.V.held(st, rs, fs, chs), c), hb1))

def wk.cov_held_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L) == True{} : Bool}:
  +hcov = wk.h_cov(x, st, L, rs, fs, chs, hh)
  +h1 = K.bool.and_l(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)) && Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L),
    Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov)
  K.bool.and_r(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)), Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L), h1)

def wk.chs_cells_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool}:
  +ha = wk.cov_held_in(x, st, L, rs, fs, chs, hh)
  +ha1 = Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L),
      Hp.V.all.in(List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L)),
    Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L), True{},
    Equal.sym(Bool, Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L),
      Bool.and(Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L),
        Hp.V.all.in(List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L)),
      wk.all_in_append(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L)), ha)
  +hf = K.bool.and_r(Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L),
    Hp.V.all.in(List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L), ha1)
  +ha2 = Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L),
      Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L)),
    Hp.V.all.in(List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L), True{},
    Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L),
      Bool.and(Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L)),
      wk.all_in_append(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st), x, st, L)), hf)
  K.bool.and_r(Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L), ha2)

def wk.chs_con_p7(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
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

def wk.chs_con_rest(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.Chs.go(rest, x, st, Hp.Fd(1n, Lg.St.cells(st), c)) == True{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.and_r(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
    Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), Hp.Chs.go(rest, x, st, Hp.Fd(1n, m, c)), h)

def wk.chs_con_p6(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(Lg.St.cells(st), c, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(Lg.St.cells(st), c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
    Hp.V.beq(Hp.Fl(Lg.St.cells(st), c, Mc.F.known()), Hp.V.ag.k(ag)) == True{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)),
    Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), wk.chs_con_p7(x, st, ag, rest, c, h))

def wk.chs_con_held(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), 0n, Hp.V.ag.t(ag)) == True{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.and_r(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)),
    Hp.V.held.at(x, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag)), wk.chs_con_p7(x, st, ag, rest, c, h))

def wk.chs_con_p5(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(Lg.St.cells(st), c, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(Lg.St.cells(st), c), Mc.Img.quan(Hp.V.ag.q(ag))) == True{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))),
    Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), wk.chs_con_p6(x, st, ag, rest, c, h))

def wk.chs_con_kn(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.Fl(Lg.St.cells(st), c, Mc.F.known()) == Hp.V.ag.k(ag) : Bool}:
  +m = Lg.St.cells(st)
  wk.beq_ok(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag),
    K.bool.and_r(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
      Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()) &&
      U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))),
      Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag)), wk.chs_con_p6(x, st, ag, rest, c, h)))

def wk.chs_con_p4(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(Lg.St.cells(st), c, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.K.arg()) == True{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
    U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), wk.chs_con_p5(x, st, ag, rest, c, h))

def wk.chs_con_qn(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.Qn(Lg.St.cells(st), c) == Mc.Img.quan(Hp.V.ag.q(ag)) : U32}:
  +m = Lg.St.cells(st)
  wk.u32_eq_ok(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag)),
    K.bool.and_r(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
      Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), Mc.K.arg()),
      U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag))), wk.chs_con_p5(x, st, ag, rest, c, h)))

def wk.chs_con_p3(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(Lg.St.cells(st), c, Mc.F.static())) == True{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
    Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), wk.chs_con_p4(x, st, ag, rest, c, h))

def wk.chs_con_tg(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32}:
  +m = Lg.St.cells(st)
  wk.u32_eq_ok(Hp.Tg(m, c), Mc.K.arg(),
    K.bool.and_r(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) &&
      Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), Mc.K.arg()), wk.chs_con_p4(x, st, ag, rest, c, h)))

def wk.chs_con_p2(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.and_l(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
    Bool.not(Hp.Fl(m, c, Mc.F.static())), wk.chs_con_p3(x, st, ag, rest, c, h))

def wk.chs_con_nst(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == False{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.not_t(Hp.Fl(m, c, Mc.F.static()),
    K.bool.and_r(Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
      Bool.not(Hp.Fl(m, c, Mc.F.static())), wk.chs_con_p3(x, st, ag, rest, c, h)))

def wk.chs_con_own(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) -> {Hp.V.own(x, st, c) == True{} : Bool}:
  K.bool.and_l(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
    wk.chs_con_p2(x, st, ag, rest, c, h))

def wk.chs_con_cell(+x: Hp.Cx, +st: Cr.Cir.State, +ag: A.Ag, +rest: List<&2, A.Ag>, +c: U32,
  +h: {Hp.Chs.go(Con{ag, rest}, x, st, c) == True{} : Bool}) ->
  {Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}:
  K.bool.and_r(Hp.V.own(x, st, c), Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)),
    wk.chs_con_p2(x, st, ag, rest, c, h))

def wk.arg_ptrs(+m: Cr.Cir.Cells, +c: U32, +htg: {Hp.Tg(m, c) == Mc.K.arg() : U32},
  +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}) -> {Hp.Ptrs(m, c) == [Hp.Fd(2n, m, c)] : List<&2, U32>}:
  +emk = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), 1,
    wk.v_mask_eq(m, c, hnb), Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), Mc.K.arg(), htg))
  Equal.cong(U32, List<&2, U32>, z => Hp.V.opt(U32.and(z, 1), Hp.Fd(2n, m, c),
    Hp.V.opt(U32.and(z, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(z, 4), Hp.Fd(4n, m, c), []))),
    Hp.V.mask(m, c), 1, emk)

def wk.chs_con_c_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +ag: A.Ag, +rest: List<&2, A.Ag>,
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(Con{ag, rest}, st, c), x, st, L) == True{} : Bool}) ->
  {Hp.V.in(x, st, L, c) == True{} : Bool}:
  +m = Lg.St.cells(st)
  K.bool.and_l(Hp.V.in(x, st, L, c),
    Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)

def wk.chs_con_rest_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +ag: A.Ag, +rest: List<&2, A.Ag>,
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(Con{ag, rest}, st, c), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +hr = K.bool.and_r(Hp.V.in(x, st, L, c),
    Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
  +hb = Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L),
      Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L)),
    Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), True{},
    Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L),
      Bool.and(Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L),
        Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L)),
      wk.all_in_append(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L)), hr)
  K.bool.and_r(Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L),
    Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L), hb)

def wk.chs_con_val_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +ag: A.Ag, +rest: List<&2, A.Ag>,
  +htg: {Hp.Tg(Lg.St.cells(st), c) == Mc.K.arg() : U32},
  +hnb: {Hp.Fl(Lg.St.cells(st), c, Mc.F.build()) == False{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(Con{ag, rest}, st, c), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +hr = K.bool.and_r(Hp.V.in(x, st, L, c),
    Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), hin)
  +hb = Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L),
      Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L)),
    Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L), True{},
    Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c))), x, st, L),
      Bool.and(Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L),
        Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L)),
      wk.all_in_append(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L)), hr)
  +hp = K.bool.and_l(Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L),
    Hp.V.all.in(Hp.Chs.cells.go(rest, st, Hp.Fd(1n, m, c)), x, st, L), hb)
  +ep = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st),
    List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)), []),
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, st), Hp.Ptrs(m, c), [Hp.Fd(2n, m, c)], wk.arg_ptrs(m, c, htg, hnb)),
    wk.append_nil(U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c))))
  Equal.trans(Bool, Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)), x, st, L),
    Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), x, st, L), True{},
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L),
      Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)), Hp.V.cells.ptrs(Hp.Ptrs(m, c), st),
      Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m, c), st), Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, Hp.Fd(2n, m, c)), ep)), hp)

def wk.v_cells_head_in(+g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +d: Nat, +t: Bk.Term,
  +et: {Hp.V.tm(g, x, Lg.St.cells(st), c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +ha: {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.in(x, st, L, c) == True{} : Bool}:
  match g:
    case 0n:
      wk.none_ne_some(Bk.Term, {Hp.V.in(x, st, L, c) == True{} : Bool}, t, et)
    case 1n+f:
      +m = Lg.St.cells(st)
      +mk = Hp.V.mask(m, c)
      K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), x, st, L), ha)

def wk.chs_nodes_len(as: List<&2, A.Ag>, +m: Cr.Cir.Cells, +c: U32) ->
  {List.length(&2, U32, Hp.Chs.nodes.go(as, m, c)) == List.length(&2, A.Ag, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c))),
        List.length(&2, A.Ag, rest), wk.chs_nodes_len(rest, m, Hp.Fd(1n, m, c)))

def wk.chs_nodes_sub_L.go(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hgo: {Hp.Chs.go(as, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L) == True{} : Bool}) ->
  {R.Live.sub(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), L) == True{} : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      K.bool.and_i(K.Mem(L, c), R.Live.sub(Hp.Chs.nodes.go(rest, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), c)), L),
        wk.own_in_L(x, st, L, c, hf, wk.chs_con_own(x, st, ag, rest, c, hgo), wk.chs_con_c_in(x, st, L, c, ag, rest, hin)),
        wk.chs_nodes_sub_L.go(rest, x, st, L, Hp.Fd(1n, Lg.St.cells(st), c), hf,
          wk.chs_con_rest(x, st, ag, rest, c, hgo), wk.chs_con_rest_in(x, st, L, c, ag, rest, hin)))

def wk.nodup_append_l(xs: List<&2, U32>, +ys: List<&2, U32>,
  +hn: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}) -> {Hp.V.nodup(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +h1 = K.bool.not_t(K.Mem(List.append(&2, U32, rest, ys), x),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), hn))
      +h2 = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), hn)
      +h1b = Equal.trans(Bool, Bool.or(K.Mem(rest, x), K.Mem(ys, x)), K.Mem(List.append(&2, U32, rest, ys), x), False{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, rest, ys), x), Bool.or(K.Mem(rest, x), K.Mem(ys, x)), wk.mem_append(rest, ys, x)), h1)
      K.bool.and_i(Bool.not(K.Mem(rest, x)), Hp.V.nodup(rest),
        Equal.cong(Bool, Bool, z => Bool.not(z), K.Mem(rest, x), False{}, wk.or_fl(K.Mem(rest, x), K.Mem(ys, x), h1b)),
        wk.nodup_append_l(rest, ys, h2))

def wk.chs_len_le_nx(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +ce: U32, +e: List<&2, A.Ag>, +chs: List<&2, Hp.Ch>,
  +hh: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, chs}) == True{} : Bool}) ->
  N.Le(List.length(&2, A.Ag, e), U32.to_nat(Lg.St.next(st))):
  +m = Lg.St.cells(st)
  +hchs = wk.h_chs(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, chs}, hh)
  +hall = K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{ce, e}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ce, e}, chs}, m)), hchs)
  +hnd = K.bool.and_r(Hp.Chs.all(Con{Hp.Ch{ce, e}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ce, e}, chs}, m)), hchs)
  +hgo = K.bool.and_l(Hp.Chs.go(e, x, st, ce), Hp.Chs.all(chs, x, st), hall)
  +hnde = wk.nodup_append_l(Hp.Chs.nodes.go(e, m, ce), Hp.Chs.nodes(chs, m), hnd)
  +hci = wk.chs_cells_in(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, chs}, hh)
  +hcin = K.bool.and_l(Hp.V.all.in(Hp.Chs.cells.go(e, st, ce), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L),
    Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Chs.cells.go(e, st, ce), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L)),
      Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ce, e}, chs}, st), x, st, L), True{},
      Equal.sym(Bool, Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ce, e}, chs}, st), x, st, L),
        Bool.and(Hp.V.all.in(Hp.Chs.cells.go(e, st, ce), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L)),
        wk.all_in_append(Hp.Chs.cells.go(e, st, ce), Hp.Chs.cells(chs, st), x, st, L)), hci))
  +hf = wk.h_fix(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, chs}, hh)
  +hsub = wk.chs_nodes_sub_L.go(e, x, st, L, ce, hf, hgo, hcin)
  hle_L = N.le_rw_l(List.length(&2, U32, Hp.Chs.nodes.go(e, m, ce)), List.length(&2, A.Ag, e), List.length(&2, U32, L),
    wk.chs_nodes_len(e, m, ce), wk.nodup_sub_len(Hp.Chs.nodes.go(e, m, ce), L, hnde, hsub))
  N.le_trans(List.length(&2, A.Ag, e), List.length(&2, U32, L), U32.to_nat(Lg.St.next(st)),
    hle_L, wk.part_len_L(x, st, L, wk.h_part(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, chs}, hh)))

def wk.chs_nth(as: List<&2, A.Ag>, +j: Nat, +q_in: Bk.Quan, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs_all: List<&2, Hp.Ch>, +c: U32,
  +hh: {Hp.H(x, st, L, rs, fs, chs_all) == True{} : Bool},
  +hgo: {Hp.Chs.go(as, x, st, c) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L) == True{} : Bool},
  +hlt: {Nat.is_lt(j, List.length(&2, A.Ag, as)) == True{} : Bool}) ->
  &kj:Bool -> &tj:Bk.Term ->
    {A.AM.local(as, q_in, j) == A.Ag{q_in, kj, tj} : A.Ag} &
    {Hp.V.own(x, st, R.Nth(j, Lg.St.cells(st), c)) == True{} : Bool} &
    {Lg.St.is_cell(st, R.Nth(j, Lg.St.cells(st), c)) == True{} : Bool} &
    {Hp.Fl(Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), c), Mc.F.known()) == kj : Bool} &
    {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), c)), 0n, tj) == True{} : Bool} &
    {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), R.Nth(j, Lg.St.cells(st), c))), x, st, L) == True{} : Bool}:
  match as j:
    case Nil{} 0n:
      K.bool.ff(&kj:Bool -> &tj:Bk.Term ->
        {A.AM.local([], q_in, 0n) == A.Ag{q_in, kj, tj} : A.Ag} &
        {Hp.V.own(x, st, R.Nth(0n, Lg.St.cells(st), c)) == True{} : Bool} &
        {Lg.St.is_cell(st, R.Nth(0n, Lg.St.cells(st), c)) == True{} : Bool} &
        {Hp.Fl(Lg.St.cells(st), R.Nth(0n, Lg.St.cells(st), c), Mc.F.known()) == kj : Bool} &
        {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), R.Nth(0n, Lg.St.cells(st), c)), 0n, tj) == True{} : Bool} &
        {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), R.Nth(0n, Lg.St.cells(st), c))), x, st, L) == True{} : Bool},
        hlt)
    case Nil{} 1n+j2:
      K.bool.ff(&kj:Bool -> &tj:Bk.Term ->
        {A.AM.local([], q_in, 1n+j2) == A.Ag{q_in, kj, tj} : A.Ag} &
        {Hp.V.own(x, st, R.Nth(1n+j2, Lg.St.cells(st), c)) == True{} : Bool} &
        {Lg.St.is_cell(st, R.Nth(1n+j2, Lg.St.cells(st), c)) == True{} : Bool} &
        {Hp.Fl(Lg.St.cells(st), R.Nth(1n+j2, Lg.St.cells(st), c), Mc.F.known()) == kj : Bool} &
        {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), R.Nth(1n+j2, Lg.St.cells(st), c)), 0n, tj) == True{} : Bool} &
        {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), R.Nth(1n+j2, Lg.St.cells(st), c))), x, st, L) == True{} : Bool},
        hlt)
    case Con{A.Ag{+q0, +k0, +t0}, +rest} 0n:
      +ag = {A.Ag{q0, k0, t0} : A.Ag}
      +hown = wk.chs_con_own(x, st, ag, rest, c, hgo)
      +hcell = wk.chs_con_cell(x, st, ag, rest, c, hgo)
      +htg = wk.chs_con_tg(x, st, ag, rest, c, hgo)
      +hkn = wk.chs_con_kn(x, st, ag, rest, c, hgo)
      +hheld = wk.chs_con_held(x, st, ag, rest, c, hgo)
      +hmem = wk.own_in_L(x, st, L, c, wk.h_fix(x, st, L, rs, fs, chs_all, hh), hown, wk.chs_con_c_in(x, st, L, c, ag, rest, hin))
      +hnb = wk.cov_not_build(x, st, L, rs, fs, chs_all, c, hh, hmem)
      +hval_in = wk.chs_con_val_in(x, st, L, c, ag, rest, htg, hnb, hin)
      (k0, (t0, ({==}, (hown, (hcell, (hkn, (hheld, hval_in)))))))
    case Con{+ag, +rest} 1n+j2:
      wk.chs_nth(rest, j2, q_in, x, st, L, rs, fs, chs_all, Hp.Fd(1n, Lg.St.cells(st), c), hh,
        wk.chs_con_rest(x, st, ag, rest, c, hgo), wk.chs_con_rest_in(x, st, L, c, ag, rest, hin), hlt)

def wk.local_oob(as: List<&2, A.Ag>, +q: Bk.Quan, +j: Nat, +hn: {Nat.is_lt(j, List.length(&2, A.Ag, as)) == False{} : Bool}) ->
  {A.AM.local(as, q, j) == A.Ag{q, False{}, Bk.Term.Var{0n}} : A.Ag}:
  match as j:
    case Nil{} _:
      {==}
    case Con{a, r} 0n:
      K.bool.tf({A.AM.local(Con{a, r}, q, 0n) == A.Ag{q, False{}, Bk.Term.Var{0n}} : A.Ag}, hn)
    case Con{A.Ag{_, _, _}, rest} 1n+j2:
      wk.local_oob(rest, q, j2, hn)

# Part 4B: Heap preservation lemmas (empty chain, single-field stores, inc, poison)
# ---------------------------------------------------------------------------------

def wk.h_add_empty_ch(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{0, []}, chs}) == True{} : Bool}:
  +hchs = wk.h_chs(x, st, L, rs, fs, chs, hh)
  +hall = K.bool.and_l(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st))), hchs)
  +hnd = K.bool.and_r(Hp.Chs.all(chs, x, st), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st))), hchs)
  +hchs2 = K.bool.and_i(Hp.Chs.all(Con{Hp.Ch{0, []}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{0, []}, chs}, Lg.St.cells(st))),
    hall, hnd)
  wk.h_mk(x, st, L, rs, fs, Con{Hp.Ch{0, []}, chs},
    wk.h_room(x, st, L, rs, fs, chs, hh), wk.h_cnt(x, st, L, rs, fs, chs, hh), wk.h_clo(x, st, L, rs, fs, chs, hh),
    wk.h_rts(x, st, L, rs, fs, chs, hh), wk.h_frs(x, st, L, rs, fs, chs, hh), hchs2, wk.h_cov(x, st, L, rs, fs, chs, hh))

# Shared single-field store helpers (field k != 0 of an own cell o in L)
# ----------------------------------------------------------------------

def wk.free_step_tail(r: Maybe<&2, List<&2, U32>>) -> List<&2, U32>:
  Maybe.default(&2, List<&2, U32>, r, [])

def wk.free_step_some(r: Maybe<&2, List<&2, U32>>, +c: U32, +F: List<&2, U32>,
  +h: {Hp.V.free.step(False{}, True{}, c, r) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  {r == Some{wk.free_step_tail(r)} : Maybe<&2, List<&2, U32>>}:
  match r:
    case Some{_}:
      {==}
    case None{}:
      wk.none_ne_some(List<&2, U32>, {None{} == Some{[]} : Maybe<&2, List<&2, U32>>}, F, h)

def wk.free_step_eq(r: Maybe<&2, List<&2, U32>>, +c: U32, +F: List<&2, U32>,
  +h: {Hp.V.free.step(False{}, True{}, c, r) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  {F == Con{c, wk.free_step_tail(r)} : List<&2, U32>}:
  match r:
    case Some{+tl}:
      Equal.sym(List<&2, U32>, Con{c, tl}, F, wk.some_eq(List<&2, U32>, Con{c, tl}, F, h))
    case None{}:
      wk.none_ne_some(List<&2, U32>, {F == Con{c, []} : List<&2, U32>}, F, h)

def wk.free_list_store(+n: Nat, +m: Cr.Cir.Cells, +k: Nat, +o: U32, +v: U32, +c: U32, +F: List<&2, U32>,
  +hfl: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
  +hnm: {K.Mem(F, o) == False{} : Bool}) ->
  {Hp.Free.list(n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v)), c) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      hfl
    case 1n+p:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
      K.bool.case(U32.is_zero(c), {Hp.Free.list(1n+p, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          %Equal.sym(Bool, U32.is_zero(c), True{}, hz) :
            {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m2, c), Mc.K.free()), c, Hp.Free.list(p, m2, Hp.Fd(1n, m2, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
          Equal.trans(Maybe<&2, List<&2, U32>>, Some{[]}, Hp.Free.list(1n+p, m, c), Some{F},
            Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(z, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(p, m, Hp.Fd(1n, m, c))),
              True{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), True{}, hz)), hfl)),
        hnz => K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()), {Hp.Free.list(1n+p, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>},
          hfr => (
            +r = Hp.Free.list(p, m, Hp.Fd(1n, m, c))
            +hstep = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free.step(False{}, True{}, c, r), Hp.Free.list(1n+p, m, c), Some{F},
              Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free.step(False{}, True{}, c, r),
                Hp.V.free.step(U32.is_zero(c), True{}, c, r), Hp.Free.list(1n+p, m, c),
                Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(z, True{}, c, r), False{}, U32.is_zero(c),
                  Equal.sym(Bool, U32.is_zero(c), False{}, hnz)),
                Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(U32.is_zero(c), z, c, r), True{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()),
                  Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), True{}, hfr))), hfl)
            +tl = wk.free_step_tail(r)
            +er = wk.free_step_some(r, c, F, hstep)
            +eF = wk.free_step_eq(r, c, F, hstep)
            +hnm2 = Equal.trans(Bool, K.Mem(Con{c, tl}, o), K.Mem(F, o), False{},
              Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, o), Con{c, tl}, F, Equal.sym(List<&2, U32>, F, Con{c, tl}, eF)), hnm)
            +hne_co = wk.or_fl(U32.is_eq(c, o), K.Mem(tl, o), hnm2)
            +hne_oc = K.bool.case(U32.is_eq(o, c), {U32.is_eq(o, c) == False{} : Bool},
              ht => K.bool.tf2({U32.is_eq(o, c) == False{} : Bool}, U32.is_eq(c, o),
                Equal.trans(Bool, U32.is_eq(c, o), U32.is_eq(o, o), True{},
                  Equal.cong(U32, Bool, z => U32.is_eq(z, o), c, o, Equal.sym(U32, o, c, wk.u32_eq_ok(o, c, ht))), wk.u32_eq_refl(o)), hne_co),
              hf => hf)
            +hnm_tl = wk.or_fr(U32.is_eq(c, o), K.Mem(tl, o), hnm2)
            +ef0 = wk.fd_store_ne(m, k, o, v, 0n, c, hne_oc)
            +ef1 = wk.fd_store_ne(m, k, o, v, 1n, c, hne_oc)
            +hfr2 = Equal.trans(Bool, U32.is_eq(Hp.Tg(m2, c), Mc.K.free()), U32.is_eq(Hp.Tg(m, c), Mc.K.free()), True{},
              Equal.cong(U32, Bool, z => U32.is_eq(U32.and(z, 63), Mc.K.free()), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0), hfr)
            +ih = wk.free_list_store(p, m, k, o, v, Hp.Fd(1n, m, c), tl, er, hnm_tl)
            +ih2 = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.Free.list(p, m2, Hp.Fd(1n, m2, c)), Hp.Free.list(p, m2, Hp.Fd(1n, m, c)), Some{tl},
              Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(p, m2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1), ih)
            %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
              {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m2, c), Mc.K.free()), c, Hp.Free.list(p, m2, Hp.Fd(1n, m2, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
            %Equal.sym(Bool, U32.is_eq(Hp.Tg(m2, c), Mc.K.free()), True{}, hfr2) :
              {Hp.V.free.step(False{}, _, c, Hp.Free.list(p, m2, Hp.Fd(1n, m2, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
            %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(p, m2, Hp.Fd(1n, m2, c)), Some{tl}, ih2) :
              {Hp.V.free.step(False{}, True{}, c, _) == Some{F} : Maybe<&2, List<&2, U32>>}
            Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, Con{c, tl}, F, Equal.sym(List<&2, U32>, F, Con{c, tl}, eF))),
          hnfr => (
            +en = Equal.trans(Maybe<&2, List<&2, U32>>, None{}, Hp.Free.list(1n+p, m, c), Some{F},
              Equal.trans(Maybe<&2, List<&2, U32>>, None{},
                Hp.V.free.step(U32.is_zero(c), False{}, c, Hp.Free.list(p, m, Hp.Fd(1n, m, c))), Hp.Free.list(1n+p, m, c),
                Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(z, False{}, c, Hp.Free.list(p, m, Hp.Fd(1n, m, c))),
                  False{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), False{}, hnz)),
                Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(U32.is_zero(c), z, c, Hp.Free.list(p, m, Hp.Fd(1n, m, c))),
                  False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), False{}, hnfr))), hfl)
            wk.none_ne_some(List<&2, U32>, {Hp.Free.list(1n+p, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F, en))))

def wk.all_own_store(cs: List<&2, U32>, +x: Hp.Cx, st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32) ->
  {Hp.V.all.own(cs, x, Lg.St.store(st, k, o, v)) == Hp.V.all.own(cs, x, st) : Bool}:
  match cs st:
    case Nil{} _:
      {==}
    case Con{+c, rest} Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.V.own(x, s0, c), z),
        Hp.V.all.own(rest, x, Lg.St.store(s0, k, o, v)), Hp.V.all.own(rest, x, s0),
        wk.all_own_store(rest, x, s0, k, o, v))

def wk.part_store_live.of(+x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +k: Nat, +o: U32, +v: U32,
  +hmem: {K.Mem(L, o) == True{} : Bool},
  p: &F:List<&2, U32> -> {Hp.V.free(st) == Some{F} : Maybe<&2, List<&2, U32>>} &
    {Hp.V.nodup(List.append(&2, U32, L, F)) == True{} : Bool} &
    {Hp.V.all.own(List.append(&2, U32, L, F), x, st) == True{} : Bool} &
    {List.length(&2, U32, List.append(&2, U32, L, F)) == Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))) : Nat}) ->
  {Hp.Part(x, Lg.St.store(st, k, o, v), L) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      match p:
        case (+F, (+efr, (+hnd, (+hao, heq)))):
          +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
          +s2 = Lg.St.store(s0, k, o, v)
          +hnm = wk.nodup_not_mem_r(L, F, o, hnd, hmem)
          +efr2 = wk.free_list_store(U32.to_nat(next), cells, k, o, v, Lg.St.reg(s0, Mc.R.free()), F, efr, hnm)
          %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(s2), Some{F}, efr2) : {Hp.Part.of(_, x, s2, L) == True{} : Bool}
          +hao2 = Equal.trans(Bool, Hp.V.all.own(List.append(&2, U32, L, F), x, s2),
            Hp.V.all.own(List.append(&2, U32, L, F), x, s0), True{},
            wk.all_own_store(List.append(&2, U32, L, F), x, s0, k, o, v), hao)
          +heq_b = Equal.trans(Bool, Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))),
            Nat.is_eq(Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))), True{},
            Equal.cong(Nat, Bool, z => Nat.is_eq(z, Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))),
              List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x))), heq),
            K.nat.is_eq_refl(Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))))
          K.bool.and_i(Hp.V.nodup(List.append(&2, U32, L, F)) && Hp.V.all.own(List.append(&2, U32, L, F), x, s2),
            Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(next), U32.to_nat(Hp.Cx.fi(x)))),
            K.bool.and_i(Hp.V.nodup(List.append(&2, U32, L, F)), Hp.V.all.own(List.append(&2, U32, L, F), x, s2), hnd, hao2), heq_b)

def wk.fix_store_ok(+x: Hp.Cx, st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32,
  +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hout: {I.ImgOK.out(x, o, k) == True{} : Bool}) -> {Hp.Fix(x, Lg.St.store(st, k, o, v)) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +m2 = Cr.Cir.Cells.set(cells, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, o), v))
      +hi0 = wk.fix_imgok(x, s0, hf)
      +hi2 = I.img.frame(x, cells, m2, hi0, I.img.store(x, cells, o, k, v, hout))
      +es = Equal.trans(Bool, Hp.ImgOK(x, m2), True{}, Hp.ImgOK(x, cells), hi2, Equal.sym(Bool, Hp.ImgOK(x, cells), True{}, hi0))
      Equal.trans(Bool, Hp.Fix(x, Lg.St.store(s0, k, o, v)), Hp.Fix(x, s0), True{},
        Equal.cong(Bool, Bool, z => z && U32.is_eq(Hp.Cx.im(x), image) && U32.is_eq(Hp.Cx.fi(x), first) &&
          U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), next) && U32.is_le(next, 214748364) &&
          Nat.is_eq(List.length(&2, U32, regs), Mc.Mach.regs()) && U32.is_zero(outn) && Hp.V.no_out(out) &&
          (U32.is_zero(Lg.St.reg(s0, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(s0, Mc.R.free()), image, first, next)),
          Hp.ImgOK(x, m2), Hp.ImgOK(x, cells), es), hf)

def wk.room_store_live(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +k: Nat, +o: U32, +v: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +hmem: {K.Mem(L, o) == True{} : Bool},
  +hout: {I.ImgOK.out(x, o, k) == True{} : Bool}) -> {Hp.Room(x, Lg.St.store(st, k, o, v), L) == True{} : Bool}:
  +hp = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hf = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  K.bool.and_i(Hp.Part(x, Lg.St.store(st, k, o, v), L), Hp.Fix(x, Lg.St.store(st, k, o, v)),
    wk.part_store_live.of(x, st, L, k, o, v, hmem, wk.part_of_some(Hp.V.free(st), x, st, L, hp)),
    wk.fix_store_ok(x, st, k, o, v, hf, hout))

def wk.agree_term_cells(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +k: Nat, +o: U32, +v: U32, +c: U32, +d: Nat, +t: Bk.Term,
  +et: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hkind: {Nat.is_eq(k, 1n) || Bool.not(U32.is_lt(Hp.Tg(m, o), 19)) == True{} : Bool}) ->
  {Hp.Agree(Hp.V.cells(g, m, c), m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))) == True{} : Bool}:
  +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
  wk.or_elim(Nat.is_eq(k, 1n), Bool.not(U32.is_lt(Hp.Tg(m, o), 19)), {Hp.Agree(Hp.V.cells(g, m, c), m, m2) == True{} : Bool}, hkind,
    hk1 => (
      +ek = K.nat.is_eq_ok(k, 1n, hk1)
      %Equal.sym(Nat, k, 1n, ek) :
        {Hp.Agree(Hp.V.cells(g, m, c), m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(_, Cr.Cir.Cells.get(m, o), v))) == True{} : Bool}
      Hp.agree.store1(Hp.V.cells(g, m, c), m, o, v)),
    hnt => Hp.agree.store(Hp.V.cells(g, m, c), m, o, k, v,
      wk.nonterm_not_in_cells(g, x, m, c, d, t, o, et, K.bool.not_t(U32.is_lt(Hp.Tg(m, o), 19), hnt))))

def wk.held_at_store(+x: Hp.Cx, st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32, +c: U32, +d: Nat, +t: Bk.Term,
  +hheld: {Hp.V.held.at(x, st, c, d, t) == True{} : Bool},
  +hkind: {Nat.is_eq(k, 1n) || Bool.not(U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19)) == True{} : Bool}) ->
  {Hp.V.held.at(x, Lg.St.store(st, k, o, v), c, d, t) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +m2 = Cr.Cir.Cells.set(cells, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, o), v))
      +his = K.bool.and_l(Hp.V.is(Hp.V.at(x, s0, c, d), t), Hp.V.rc(U32.to_nat(next), cells, c, d), hheld)
      +hrc = K.bool.and_r(Hp.V.is(Hp.V.at(x, s0, c, d), t), Hp.V.rc(U32.to_nat(next), cells, c, d), hheld)
      +et = wk.v_is_some(Hp.V.at(x, s0, c, d), t, his)
      +ha = wk.agree_term_cells(U32.to_nat(next), x, cells, k, o, v, c, d, t, et, hkind)
      +et2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(next), x, m2, c, d), Hp.V.tm(U32.to_nat(next), x, cells, c, d), Some{t},
        Hp.view.frame(U32.to_nat(next), x, cells, m2, c, d, ha), et)
      +hrc2 = Equal.trans(Bool, Hp.V.rc(U32.to_nat(next), m2, c, d), Hp.V.rc(U32.to_nat(next), cells, c, d), True{},
        Hp.view.rc_frame(U32.to_nat(next), cells, m2, c, d, ha), hrc)
      K.bool.and_i(Hp.V.is(Hp.V.tm(U32.to_nat(next), x, m2, c, d), t), Hp.V.rc(U32.to_nat(next), m2, c, d),
        wk.v_is_of(Hp.V.tm(U32.to_nat(next), x, m2, c, d), t, et2), hrc2)

def wk.v_cells_store_eq(+x: Hp.Cx, st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32, +c: U32, +d: Nat, +t: Bk.Term,
  +et: {Hp.V.at(x, st, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hkind: {Nat.is_eq(k, 1n) || Bool.not(U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19)) == True{} : Bool}) ->
  {Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(Lg.St.store(st, k, o, v)), c) ==
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, +cells, +next, _, _, _, _, _, _, _}:
      wk.v_cells_agree(U32.to_nat(next), cells, Cr.Cir.Cells.set(cells, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, o), v)), c,
        wk.agree_term_cells(U32.to_nat(next), x, cells, k, o, v, c, d, t, et, hkind))

def wk.v_in_store_non0(+x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +k: Nat, +o: U32, +v: U32, +c: U32,
  +hk: {Nat.is_le(k, 4n) == True{} : Bool}, +hn0: {Nat.is_eq(k, 0n) == False{} : Bool}) ->
  {Hp.V.in(x, Lg.St.store(st, k, o, v), L, c) == Hp.V.in(x, st, L, c) : Bool}:
  match st:
    case Cr.Cir.State{_, +cells, _, _, _, _, _, _, _, _}:
      +ef0 = wk.fd_store_other_field(cells, k, o, v, 0n, c, hk, {==}, hn0)
      Equal.cong(U32, Bool, z => K.Mem(L, c) || (U32.is_ne(c, 0) && U32.is_le(c, Hp.Cx.im(x)) && U32.is_ne(U32.and(z, Mc.F.static()), 0)),
        Hp.Fd(0n, Cr.Cir.Cells.set(cells, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, o), v)), c), Hp.Fd(0n, cells, c), ef0)

def wk.all_in_store_non0(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +k: Nat, +o: U32, +v: U32,
  +hk: {Nat.is_le(k, 4n) == True{} : Bool}, +hn0: {Nat.is_eq(k, 0n) == False{} : Bool}) ->
  {Hp.V.all.in(cs, x, Lg.St.store(st, k, o, v), L) == Hp.V.all.in(cs, x, st, L) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +e1 = wk.v_in_store_non0(x, st, L, k, o, v, c, hk, hn0)
      +e2 = wk.all_in_store_non0(rest, x, st, L, k, o, v, hk, hn0)
      Equal.trans(Bool, Bool.and(Hp.V.in(x, Lg.St.store(st, k, o, v), L, c), Hp.V.all.in(rest, x, Lg.St.store(st, k, o, v), L)),
        Bool.and(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, Lg.St.store(st, k, o, v), L)),
        Bool.and(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L)),
        Equal.cong(Bool, Bool, z => Bool.and(z, Hp.V.all.in(rest, x, Lg.St.store(st, k, o, v), L)),
          Hp.V.in(x, Lg.St.store(st, k, o, v), L, c), Hp.V.in(x, st, L, c), e1),
        Equal.cong(Bool, Bool, z => Bool.and(Hp.V.in(x, st, L, c), z),
          Hp.V.all.in(rest, x, Lg.St.store(st, k, o, v), L), Hp.V.all.in(rest, x, st, L), e2))

def wk.rts_store_ok(rs: List<&2, Hp.Rt>, +x: Hp.Cx, st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32,
  +hk: {Nat.is_le(k, 4n) == True{} : Bool}, +hn0: {Nat.is_eq(k, 0n) == False{} : Bool},
  +hkind: {Nat.is_eq(k, 1n) || Bool.not(U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19)) == True{} : Bool},
  +hrts: {Hp.Rts(rs, x, st) == True{} : Bool}) -> {Hp.Rts(rs, x, Lg.St.store(st, k, o, v)) == True{} : Bool}:
  match rs st:
    case Nil{} _:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, +rest} Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +s2 = Lg.St.store(s0, k, o, v)
      +m2 = Cr.Cir.Cells.set(cells, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, o), v))
      +p1 = Hp.V.own(x, s0, c) || Hp.V.img(x, cells, c)
      +p2 = p1 && Cr.Cir.is_cell(c, image, first, next)
      +p3 = p2 && Hp.V.held.at(x, s0, c, d, t)
      +h3 = K.bool.and_l(p3, Hp.Rts(rest, x, s0), hrts)
      +hrest = K.bool.and_r(p3, Hp.Rts(rest, x, s0), hrts)
      +h2 = K.bool.and_l(p2, Hp.V.held.at(x, s0, c, d, t), h3)
      +hheld = K.bool.and_r(p2, Hp.V.held.at(x, s0, c, d, t), h3)
      +h1 = K.bool.and_l(p1, Cr.Cir.is_cell(c, image, first, next), h2)
      +hcell = K.bool.and_r(p1, Cr.Cir.is_cell(c, image, first, next), h2)
      +ef0 = wk.fd_store_other_field(cells, k, o, v, 0n, c, hk, {==}, hn0)
      +h1_2 = Equal.trans(Bool, Hp.V.own(x, s2, c) || Hp.V.img(x, m2, c), p1, True{},
        Equal.cong(U32, Bool, z => Hp.V.own(x, s0, c) || (U32.is_ne(c, 0) && U32.is_le(c, Hp.Cx.im(x)) && U32.is_ne(U32.and(z, Mc.F.static()), 0)),
          Hp.Fd(0n, m2, c), Hp.Fd(0n, cells, c), ef0), h1)
      +hheld2 = wk.held_at_store(x, s0, k, o, v, c, d, t, hheld, hkind)
      +hrest2 = wk.rts_store_ok(rest, x, s0, k, o, v, hk, hn0, hkind, hrest)
      K.bool.and_i((Hp.V.own(x, s2, c) || Hp.V.img(x, m2, c)) && Cr.Cir.is_cell(c, image, first, next) && Hp.V.held.at(x, s2, c, d, t),
        Hp.Rts(rest, x, s2),
        K.bool.and_i((Hp.V.own(x, s2, c) || Hp.V.img(x, m2, c)) && Cr.Cir.is_cell(c, image, first, next),
          Hp.V.held.at(x, s2, c, d, t),
          K.bool.and_i(Hp.V.own(x, s2, c) || Hp.V.img(x, m2, c), Cr.Cir.is_cell(c, image, first, next), h1_2, hcell), hheld2), hrest2)

def wk.rts_cells_store_eq(rs: List<&2, Hp.Rt>, +x: Hp.Cx, st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32,
  +hkind: {Nat.is_eq(k, 1n) || Bool.not(U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19)) == True{} : Bool},
  +hrts: {Hp.Rts(rs, x, st) == True{} : Bool}) ->
  {Hp.Rts.cells(rs, Lg.St.store(st, k, o, v)) == Hp.Rts.cells(rs, st) : List<&2, U32>}:
  match rs st:
    case Nil{} _:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, +rest} Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +s2 = Lg.St.store(s0, k, o, v)
      +m2 = Cr.Cir.Cells.set(cells, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, o), v))
      +p2 = (Hp.V.own(x, s0, c) || Hp.V.img(x, cells, c)) && Cr.Cir.is_cell(c, image, first, next)
      +h3 = K.bool.and_l(p2 && Hp.V.held.at(x, s0, c, d, t), Hp.Rts(rest, x, s0), hrts)
      +hrest = K.bool.and_r(p2 && Hp.V.held.at(x, s0, c, d, t), Hp.Rts(rest, x, s0), hrts)
      +hheld = K.bool.and_r(p2, Hp.V.held.at(x, s0, c, d, t), h3)
      +et = wk.v_is_some(Hp.V.at(x, s0, c, d), t, K.bool.and_l(Hp.V.is(Hp.V.at(x, s0, c, d), t), Hp.V.rc(U32.to_nat(next), cells, c, d), hheld))
      +ec = wk.v_cells_store_eq(x, s0, k, o, v, c, d, t, et, hkind)
      +er = wk.rts_cells_store_eq(rest, x, s0, k, o, v, hkind, hrest)
      Equal.trans(List<&2, U32>, List.append(&2, U32, Hp.V.cells(U32.to_nat(next), m2, c), Hp.Rts.cells(rest, s2)),
        List.append(&2, U32, Hp.V.cells(U32.to_nat(next), cells, c), Hp.Rts.cells(rest, s2)),
        List.append(&2, U32, Hp.V.cells(U32.to_nat(next), cells, c), Hp.Rts.cells(rest, s0)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Rts.cells(rest, s2)),
          Hp.V.cells(U32.to_nat(next), m2, c), Hp.V.cells(U32.to_nat(next), cells, c), ec),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(next), cells, c), z),
          Hp.Rts.cells(rest, s2), Hp.Rts.cells(rest, s0), er))

def wk.fk_tag_not_term(kind: A.FK) -> {U32.is_lt(A.FK.tag(kind), 19) == False{} : Bool}:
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

def wk.fk_tag_ne_arg(kind: A.FK) -> {U32.is_eq(A.FK.tag(kind), Mc.K.arg()) == False{} : Bool}:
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

def wk.nonframe_ne(+m: Cr.Cir.Cells, +o: U32, +c: U32, +kind: A.FK,
  +ho: {U32.is_lt(Hp.Tg(m, o), 19) || U32.is_eq(Hp.Tg(m, o), Mc.K.arg()) == True{} : Bool},
  +hc: {Hp.Tg(m, c) == A.FK.tag(kind) : U32}) -> {U32.is_eq(o, c) == False{} : Bool}:
  K.bool.case(U32.is_eq(o, c), {U32.is_eq(o, c) == False{} : Bool},
    ht => (
      +eoc = wk.u32_eq_ok(o, c, ht)
      +etg = Equal.trans(U32, Hp.Tg(m, o), Hp.Tg(m, c), A.FK.tag(kind),
        Equal.cong(U32, U32, z => Hp.Tg(m, z), o, c, eoc), hc)
      wk.or_elim(U32.is_lt(Hp.Tg(m, o), 19), U32.is_eq(Hp.Tg(m, o), Mc.K.arg()), {U32.is_eq(o, c) == False{} : Bool}, ho,
        hlt => K.bool.tf2({U32.is_eq(o, c) == False{} : Bool}, U32.is_lt(A.FK.tag(kind), 19),
          Equal.trans(Bool, U32.is_lt(A.FK.tag(kind), 19), U32.is_lt(Hp.Tg(m, o), 19), True{},
            Equal.cong(U32, Bool, z => U32.is_lt(z, 19), A.FK.tag(kind), Hp.Tg(m, o), Equal.sym(U32, Hp.Tg(m, o), A.FK.tag(kind), etg)), hlt),
          wk.fk_tag_not_term(kind)),
        ha => K.bool.tf2({U32.is_eq(o, c) == False{} : Bool}, U32.is_eq(A.FK.tag(kind), Mc.K.arg()),
          Equal.trans(Bool, U32.is_eq(A.FK.tag(kind), Mc.K.arg()), U32.is_eq(Hp.Tg(m, o), Mc.K.arg()), True{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.K.arg()), A.FK.tag(kind), Hp.Tg(m, o), Equal.sym(U32, Hp.Tg(m, o), A.FK.tag(kind), etg)), ha),
          wk.fk_tag_ne_arg(kind)))),
    hf => hf)

def wk.v_frame_b_store(kind: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +k: Nat, +o: U32, +v: U32, +c: U32, +b: Bk.Term,
  +hb: {Hp.V.frame.b(kind, x, st, c, b) == True{} : Bool},
  +hkind: {Nat.is_eq(k, 1n) || Bool.not(U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19)) == True{} : Bool}) ->
  {Hp.V.frame.b(kind, x, Lg.St.store(st, k, o, v), c, b) == True{} : Bool}:
  match kind:
    case A.FK.rwt{}:
      wk.held_at_store(x, st, k, o, v, c, 0n, b, hb, hkind)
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

def wk.v_in_nonstatic_mem(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool},
  +hnst: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == False{} : Bool}) -> {K.Mem(L, c) == True{} : Bool}:
  wk.or_elim(K.Mem(L, c), U32.is_ne(c, 0) && U32.is_le(c, Hp.Cx.im(x)) && Hp.Fl(Lg.St.cells(st), c, Mc.F.static()),
    {K.Mem(L, c) == True{} : Bool}, hin,
    hm => hm,
    hi => K.bool.tf2({K.Mem(L, c) == True{} : Bool}, Hp.Fl(Lg.St.cells(st), c, Mc.F.static()),
      K.bool.and_r(U32.is_ne(c, 0) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), hi), hnst))

def wk.cov_go_not_build(+L: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>, +c: U32,
  +hcg: {Hp.Cov.go(L, m, hs) == True{} : Bool}, +hm: {K.Mem(L, c) == True{} : Bool}) ->
  {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  +hat = wk.cov_go_at(L, m, hs, c, hcg, hm)
  +hb1 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)), Hp.V.st.ok(m, c), hat)
  K.bool.not_t(Hp.Fl(m, c, Mc.F.build()),
    K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c), hb1))

def wk.cov_go_of_h(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)) == True{} : Bool}:
  +hcov = wk.h_cov(x, st, L, rs, fs, chs, hh)
  +h1 = K.bool.and_l(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)) && Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L),
    Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov)
  K.bool.and_l(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)), Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L), h1)

def wk.frs_cells_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L) == True{} : Bool}:
  +ha = wk.cov_held_in(x, st, L, rs, fs, chs, hh)
  +ha1 = Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L),
      Hp.V.all.in(List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L)),
    Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L), True{},
    Equal.sym(Bool, Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L),
      Bool.and(Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L),
        Hp.V.all.in(List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L)),
      wk.all_in_append(Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L)), ha)
  +hf = K.bool.and_r(Hp.V.all.in(Hp.Rts.cells(rs, st), x, st, L),
    Hp.V.all.in(List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L), ha1)
  +ha2 = Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L),
      Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L)),
    Hp.V.all.in(List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L), True{},
    Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L),
      Bool.and(Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L)),
      wk.all_in_append(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st), x, st, L)), hf)
  K.bool.and_l(Hp.V.all.in(Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L), ha2)

def wk.ptrs_of_mask(+m: Cr.Cir.Cells, +c: U32, +mk: U32,
  +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +emk: {Hs.Tbl.mask(Hp.Tg(m, c)) == mk : U32}) ->
  {Hp.Ptrs(m, c) == Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c),
    Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m, c), []))) : List<&2, U32>}:
  +em = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), mk, wk.v_mask_eq(m, c, hnb), emk)
  Equal.cong(U32, List<&2, U32>, z => Hp.V.opt(U32.and(z, 1), Hp.Fd(2n, m, c),
    Hp.V.opt(U32.and(z, 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(z, 4), Hp.Fd(4n, m, c), []))), Hp.V.mask(m, c), mk, em)

def wk.frame_cells_ptrs_1(st: Cr.Cir.State, +x: Hp.Cx, +c: U32, +k: Nat, +o: U32, +v: U32, +d: Nat, +a: Bk.Term,
  +hnb: {Hp.Fl(Lg.St.cells(st), c, Mc.F.build()) == False{} : Bool},
  +emk: {Hs.Tbl.mask(Hp.Tg(Lg.St.cells(st), c)) == 1 : U32},
  +hfa: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), d, a) == True{} : Bool},
  +hkind: {Nat.is_eq(k, 1n) || Bool.not(U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19)) == True{} : Bool},
  +eptrs: {Hp.Ptrs(Lg.St.cells(Lg.St.store(st, k, o, v)), c) == Hp.Ptrs(Lg.St.cells(st), c) : List<&2, U32>}) ->
  {Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(Lg.St.store(st, k, o, v)), c), Lg.St.store(st, k, o, v)) ==
    Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +s2 = Lg.St.store(s0, k, o, v)
      +m2 = Cr.Cir.Cells.set(cells, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, o), v))
      +ep0 = wk.ptrs_of_mask(cells, c, 1, hnb, emk)
      +ep2 = Equal.trans(List<&2, U32>, Hp.Ptrs(m2, c), Hp.Ptrs(cells, c), [Hp.Fd(2n, cells, c)], eptrs, ep0)
      +ea = wk.v_is_some(Hp.V.at(x, s0, Hp.Fd(2n, cells, c), d), a,
        K.bool.and_l(Hp.V.is(Hp.V.at(x, s0, Hp.Fd(2n, cells, c), d), a), Hp.V.rc(U32.to_nat(next), cells, Hp.Fd(2n, cells, c), d), hfa))
      +ec = wk.v_cells_store_eq(x, s0, k, o, v, Hp.Fd(2n, cells, c), d, a, ea, hkind)
      Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, c), s2),
        Hp.V.cells.ptrs([Hp.Fd(2n, cells, c)], s2), Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, s2), Hp.Ptrs(m2, c), [Hp.Fd(2n, cells, c)], ep2),
        Equal.trans(List<&2, U32>, List.append(&2, U32, Hp.V.cells(U32.to_nat(next), m2, Hp.Fd(2n, cells, c)), []),
          List.append(&2, U32, Hp.V.cells(U32.to_nat(next), cells, Hp.Fd(2n, cells, c)), []),
          Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, []),
            Hp.V.cells(U32.to_nat(next), m2, Hp.Fd(2n, cells, c)), Hp.V.cells(U32.to_nat(next), cells, Hp.Fd(2n, cells, c)), ec),
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, s0), [Hp.Fd(2n, cells, c)], Hp.Ptrs(cells, c),
            Equal.sym(List<&2, U32>, Hp.Ptrs(cells, c), [Hp.Fd(2n, cells, c)], ep0))))

def wk.frame_cells_ptrs_rwt(st: Cr.Cir.State, +x: Hp.Cx, +c: U32, +k: Nat, +o: U32, +v: U32, +a: Bk.Term, +b: Bk.Term,
  +hnb: {Hp.Fl(Lg.St.cells(st), c, Mc.F.build()) == False{} : Bool},
  +emk: {Hs.Tbl.mask(Hp.Tg(Lg.St.cells(st), c)) == 3 : U32},
  +hfa: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), 2n, a) == True{} : Bool},
  +hfb: {Hp.V.held.at(x, st, Hp.Fd(3n, Lg.St.cells(st), c), 0n, b) == True{} : Bool},
  +hkind: {Nat.is_eq(k, 1n) || Bool.not(U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19)) == True{} : Bool},
  +eptrs: {Hp.Ptrs(Lg.St.cells(Lg.St.store(st, k, o, v)), c) == Hp.Ptrs(Lg.St.cells(st), c) : List<&2, U32>}) ->
  {Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(Lg.St.store(st, k, o, v)), c), Lg.St.store(st, k, o, v)) ==
    Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +s2 = Lg.St.store(s0, k, o, v)
      +m2 = Cr.Cir.Cells.set(cells, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, o), v))
      +ep0 = wk.ptrs_of_mask(cells, c, 3, hnb, emk)
      +ep2 = Equal.trans(List<&2, U32>, Hp.Ptrs(m2, c), Hp.Ptrs(cells, c), [Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)], eptrs, ep0)
      +ea = wk.v_is_some(Hp.V.at(x, s0, Hp.Fd(2n, cells, c), 2n), a,
        K.bool.and_l(Hp.V.is(Hp.V.at(x, s0, Hp.Fd(2n, cells, c), 2n), a), Hp.V.rc(U32.to_nat(next), cells, Hp.Fd(2n, cells, c), 2n), hfa))
      +eb = wk.v_is_some(Hp.V.at(x, s0, Hp.Fd(3n, cells, c), 0n), b,
        K.bool.and_l(Hp.V.is(Hp.V.at(x, s0, Hp.Fd(3n, cells, c), 0n), b), Hp.V.rc(U32.to_nat(next), cells, Hp.Fd(3n, cells, c), 0n), hfb))
      +eca = wk.v_cells_store_eq(x, s0, k, o, v, Hp.Fd(2n, cells, c), 2n, a, ea, hkind)
      +ecb = wk.v_cells_store_eq(x, s0, k, o, v, Hp.Fd(3n, cells, c), 0n, b, eb, hkind)
      +emid = Equal.trans(List<&2, U32>,
        List.append(&2, U32, Hp.V.cells(U32.to_nat(next), m2, Hp.Fd(2n, cells, c)), List.append(&2, U32, Hp.V.cells(U32.to_nat(next), m2, Hp.Fd(3n, cells, c)), [])),
        List.append(&2, U32, Hp.V.cells(U32.to_nat(next), cells, Hp.Fd(2n, cells, c)), List.append(&2, U32, Hp.V.cells(U32.to_nat(next), m2, Hp.Fd(3n, cells, c)), [])),
        List.append(&2, U32, Hp.V.cells(U32.to_nat(next), cells, Hp.Fd(2n, cells, c)), List.append(&2, U32, Hp.V.cells(U32.to_nat(next), cells, Hp.Fd(3n, cells, c)), [])),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, List.append(&2, U32, Hp.V.cells(U32.to_nat(next), m2, Hp.Fd(3n, cells, c)), [])),
          Hp.V.cells(U32.to_nat(next), m2, Hp.Fd(2n, cells, c)), Hp.V.cells(U32.to_nat(next), cells, Hp.Fd(2n, cells, c)), eca),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(next), cells, Hp.Fd(2n, cells, c)), List.append(&2, U32, z, [])),
          Hp.V.cells(U32.to_nat(next), m2, Hp.Fd(3n, cells, c)), Hp.V.cells(U32.to_nat(next), cells, Hp.Fd(3n, cells, c)), ecb))
      Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, c), s2),
        Hp.V.cells.ptrs([Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)], s2), Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, s2), Hp.Ptrs(m2, c), [Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)], ep2),
        Equal.trans(List<&2, U32>, Hp.V.cells.ptrs([Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)], s2),
          Hp.V.cells.ptrs([Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)], s0), Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), emid,
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, s0), [Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)], Hp.Ptrs(cells, c),
            Equal.sym(List<&2, U32>, Hp.Ptrs(cells, c), [Hp.Fd(2n, cells, c), Hp.Fd(3n, cells, c)], ep0))))

def wk.frame_cells_ptrs_eq(kind: A.FK, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +k: Nat, +o: U32, +v: U32, +a: Bk.Term, +b: Bk.Term,
  +htg: {Hp.Tg(Lg.St.cells(st), c) == A.FK.tag(kind) : U32},
  +hnb: {Hp.Fl(Lg.St.cells(st), c, Mc.F.build()) == False{} : Bool},
  +hfa: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), c), Hp.V.FK.depth(kind), a) == True{} : Bool},
  +hfb: {Hp.V.frame.b(kind, x, st, Hp.Fd(3n, Lg.St.cells(st), c), b) == True{} : Bool},
  +hkind: {Nat.is_eq(k, 1n) || Bool.not(U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19)) == True{} : Bool},
  +eptrs: {Hp.Ptrs(Lg.St.cells(Lg.St.store(st, k, o, v)), c) == Hp.Ptrs(Lg.St.cells(st), c) : List<&2, U32>}) ->
  {Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(Lg.St.store(st, k, o, v)), c), Lg.St.store(st, k, o, v)) ==
    Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st) : List<&2, U32>}:
  match kind:
    case A.FK.rwt{}:
      wk.frame_cells_ptrs_rwt(st, x, c, k, o, v, a, b, hnb,
        Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(Lg.St.cells(st), c), A.FK.tag(A.FK.rwt{}), htg),
        hfa, hfb, hkind, eptrs)
    case A.FK.arg{}:
      wk.frame_cells_ptrs_1(st, x, c, k, o, v, 0n, a, hnb,
        Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(Lg.St.cells(st), c), A.FK.tag(A.FK.arg{}), htg), hfa, hkind, eptrs)
    case A.FK.val{}:
      wk.frame_cells_ptrs_1(st, x, c, k, o, v, 0n, a, hnb,
        Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(Lg.St.cells(st), c), A.FK.tag(A.FK.val{}), htg), hfa, hkind, eptrs)
    case A.FK.fun{}:
      wk.frame_cells_ptrs_1(st, x, c, k, o, v, 0n, a, hnb,
        Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(Lg.St.cells(st), c), A.FK.tag(A.FK.fun{}), htg), hfa, hkind, eptrs)
    case A.FK.let{}:
      wk.frame_cells_ptrs_1(st, x, c, k, o, v, 1n, a, hnb,
        Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(Lg.St.cells(st), c), A.FK.tag(A.FK.let{}), htg), hfa, hkind, eptrs)
    case A.FK.tupb{}:
      wk.frame_cells_ptrs_1(st, x, c, k, o, v, 0n, a, hnb,
        Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(Lg.St.cells(st), c), A.FK.tag(A.FK.tupb{}), htg), hfa, hkind, eptrs)
    case A.FK.tupa{}:
      wk.frame_cells_ptrs_1(st, x, c, k, o, v, 0n, a, hnb,
        Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(Lg.St.cells(st), c), A.FK.tag(A.FK.tupa{}), htg), hfa, hkind, eptrs)
    case A.FK.minb{}:
      wk.frame_cells_ptrs_1(st, x, c, k, o, v, 0n, a, hnb,
        Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(Lg.St.cells(st), c), A.FK.tag(A.FK.minb{}), htg), hfa, hkind, eptrs)
    case A.FK.mina{}:
      wk.frame_cells_ptrs_1(st, x, c, k, o, v, 0n, a, hnb,
        Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(Lg.St.cells(st), c), A.FK.tag(A.FK.mina{}), htg), hfa, hkind, eptrs)

def wk.frs_go_store_ok.fin(+x: Hp.Cx, st: Cr.Cir.State, +c: U32, +fr: A.AF, +rest: List<&2, A.AF>,
  +k: Nat, +o: U32, +v: U32,
  +h2: {Hp.V.own(x, st, c) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool},
  +hfr2: {Hp.V.frame(x, Lg.St.store(st, k, o, v), c, fr) == True{} : Bool},
  +ef1: {Hp.Fd(1n, Lg.St.cells(Lg.St.store(st, k, o, v)), c) == Hp.Fd(1n, Lg.St.cells(st), c) : U32},
  +ecp: {Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(Lg.St.store(st, k, o, v)), c), Lg.St.store(st, k, o, v)) ==
    Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st) : List<&2, U32>},
  ih: {Hp.Frs.go(rest, x, Lg.St.store(st, k, o, v), Hp.Fd(1n, Lg.St.cells(st), c)) == True{} : Bool} &
    {Hp.Frs.nodes(rest, Lg.St.cells(Lg.St.store(st, k, o, v)), Hp.Fd(1n, Lg.St.cells(st), c)) ==
      Hp.Frs.nodes(rest, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), c)) : List<&2, U32>} &
    {Hp.Frs.cells(rest, Lg.St.store(st, k, o, v), Hp.Fd(1n, Lg.St.cells(st), c)) ==
      Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)) : List<&2, U32>}) ->
  {Hp.Frs.go(Con{fr, rest}, x, Lg.St.store(st, k, o, v), c) == True{} : Bool} &
  {Hp.Frs.nodes(Con{fr, rest}, Lg.St.cells(Lg.St.store(st, k, o, v)), c) == Hp.Frs.nodes(Con{fr, rest}, Lg.St.cells(st), c) : List<&2, U32>} &
  {Hp.Frs.cells(Con{fr, rest}, Lg.St.store(st, k, o, v), c) == Hp.Frs.cells(Con{fr, rest}, st, c) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      match ih:
        case (+ihg, (+ihn, ihc)):
          +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
          +s2 = Lg.St.store(s0, k, o, v)
          +m2 = Cr.Cir.Cells.set(cells, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, o), v))
          +ihg2 = Equal.trans(Bool, Hp.Frs.go(rest, x, s2, Hp.Fd(1n, m2, c)), Hp.Frs.go(rest, x, s2, Hp.Fd(1n, cells, c)), True{},
            Equal.cong(U32, Bool, z => Hp.Frs.go(rest, x, s2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, cells, c), ef1), ihg)
          +hgo2 = K.bool.and_i(Hp.V.own(x, s2, c) && Cr.Cir.is_cell(c, image, first, next) && Hp.V.frame(x, s2, c, fr),
            Hp.Frs.go(rest, x, s2, Hp.Fd(1n, m2, c)),
            K.bool.and_i(Hp.V.own(x, s2, c) && Cr.Cir.is_cell(c, image, first, next), Hp.V.frame(x, s2, c, fr), h2, hfr2), ihg2)
          +en2 = Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
            Hp.Frs.nodes(rest, m2, Hp.Fd(1n, m2, c)), Hp.Frs.nodes(rest, cells, Hp.Fd(1n, cells, c)),
            Equal.trans(List<&2, U32>, Hp.Frs.nodes(rest, m2, Hp.Fd(1n, m2, c)), Hp.Frs.nodes(rest, m2, Hp.Fd(1n, cells, c)),
              Hp.Frs.nodes(rest, cells, Hp.Fd(1n, cells, c)),
              Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(rest, m2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, cells, c), ef1), ihn))
          +ihc2 = Equal.trans(List<&2, U32>, Hp.Frs.cells(rest, s2, Hp.Fd(1n, m2, c)), Hp.Frs.cells(rest, s2, Hp.Fd(1n, cells, c)),
            Hp.Frs.cells(rest, s0, Hp.Fd(1n, cells, c)),
            Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(rest, s2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, cells, c), ef1), ihc)
          +ec2 = Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
            List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, c), s2), Hp.Frs.cells(rest, s2, Hp.Fd(1n, m2, c))),
            List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), Hp.Frs.cells(rest, s0, Hp.Fd(1n, cells, c))),
            Equal.trans(List<&2, U32>,
              List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, c), s2), Hp.Frs.cells(rest, s2, Hp.Fd(1n, m2, c))),
              List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), Hp.Frs.cells(rest, s2, Hp.Fd(1n, m2, c))),
              List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), Hp.Frs.cells(rest, s0, Hp.Fd(1n, cells, c))),
              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Frs.cells(rest, s2, Hp.Fd(1n, m2, c))),
                Hp.V.cells.ptrs(Hp.Ptrs(m2, c), s2), Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), ecp),
              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), z),
                Hp.Frs.cells(rest, s2, Hp.Fd(1n, m2, c)), Hp.Frs.cells(rest, s0, Hp.Fd(1n, cells, c)), ihc2)))
          (hgo2, (en2, ec2))

def wk.frs_go_store_ok(st: Cr.Cir.State, fs: List<&2, A.AF>, +x: Hp.Cx, +L: List<&2, U32>, +hs: List<&2, U32>,
  +c: U32, +k: Nat, +o: U32, +v: U32,
  +ho: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19) || U32.is_eq(Hp.Tg(Lg.St.cells(st), o), Mc.K.arg()) == True{} : Bool},
  +hkind: {Nat.is_eq(k, 1n) || Bool.not(U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19)) == True{} : Bool},
  +hcg: {Hp.Cov.go(L, Lg.St.cells(st), hs) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Frs.cells(fs, st, c), x, st, L) == True{} : Bool},
  +hgo: {Hp.Frs.go(fs, x, st, c) == True{} : Bool}) ->
  {Hp.Frs.go(fs, x, Lg.St.store(st, k, o, v), c) == True{} : Bool} &
  {Hp.Frs.nodes(fs, Lg.St.cells(Lg.St.store(st, k, o, v)), c) == Hp.Frs.nodes(fs, Lg.St.cells(st), c) : List<&2, U32>} &
  {Hp.Frs.cells(fs, Lg.St.store(st, k, o, v), c) == Hp.Frs.cells(fs, st, c) : List<&2, U32>}:
  match st fs:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _} Nil{}:
      (hgo, ({==}, {==}))
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn} Con{A.AF{+kind, +q, +kn, +a, +b}, +rest}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +s2 = Lg.St.store(s0, k, o, v)
      +m2 = Cr.Cir.Cells.set(cells, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, o), v))
      +fr = {A.AF{kind, q, kn, a, b} : A.AF}
      +p2 = Hp.V.own(x, s0, c) && Cr.Cir.is_cell(c, image, first, next)
      +h3 = K.bool.and_l(p2 && Hp.V.frame(x, s0, c, fr), Hp.Frs.go(rest, x, s0, Hp.Fd(1n, cells, c)), hgo)
      +hrest = K.bool.and_r(p2 && Hp.V.frame(x, s0, c, fr), Hp.Frs.go(rest, x, s0, Hp.Fd(1n, cells, c)), hgo)
      +h2 = K.bool.and_l(p2, Hp.V.frame(x, s0, c, fr), h3)
      +hfr = K.bool.and_r(p2, Hp.V.frame(x, s0, c, fr), h3)
      +f1 = Bool.not(Hp.Fl(cells, c, Mc.F.static()))
      +f2 = f1 && U32.is_eq(Hp.Tg(cells, c), A.FK.tag(kind))
      +f3 = f2 && U32.is_eq(Hp.Qn(cells, c), Mc.Img.quan(q))
      +f4 = f3 && Hp.V.beq(Hp.Fl(cells, c, Mc.F.known()), kn)
      +f5 = f4 && Hp.V.held.at(x, s0, Hp.Fd(2n, cells, c), Hp.V.FK.depth(kind), a)
      +hf5 = K.bool.and_l(f5, Hp.V.frame.b(kind, x, s0, Hp.Fd(3n, cells, c), b), hfr)
      +hfb = K.bool.and_r(f5, Hp.V.frame.b(kind, x, s0, Hp.Fd(3n, cells, c), b), hfr)
      +hf4 = K.bool.and_l(f4, Hp.V.held.at(x, s0, Hp.Fd(2n, cells, c), Hp.V.FK.depth(kind), a), hf5)
      +hfa = K.bool.and_r(f4, Hp.V.held.at(x, s0, Hp.Fd(2n, cells, c), Hp.V.FK.depth(kind), a), hf5)
      +hf3 = K.bool.and_l(f3, Hp.V.beq(Hp.Fl(cells, c, Mc.F.known()), kn), hf4)
      +hf2 = K.bool.and_l(f2, U32.is_eq(Hp.Qn(cells, c), Mc.Img.quan(q)), hf3)
      +hnst = K.bool.not_t(Hp.Fl(cells, c, Mc.F.static()), K.bool.and_l(f1, U32.is_eq(Hp.Tg(cells, c), A.FK.tag(kind)), hf2))
      +htg = wk.u32_eq_ok(Hp.Tg(cells, c), A.FK.tag(kind), K.bool.and_r(f1, U32.is_eq(Hp.Tg(cells, c), A.FK.tag(kind)), hf2))
      +hc_in = K.bool.and_l(Hp.V.in(x, s0, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), Hp.Frs.cells(rest, s0, Hp.Fd(1n, cells, c))), x, s0, L), hin)
      +hrest_in_a = K.bool.and_r(Hp.V.in(x, s0, L, c),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), Hp.Frs.cells(rest, s0, Hp.Fd(1n, cells, c))), x, s0, L), hin)
      +hrest_in_b = Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), x, s0, L),
          Hp.V.all.in(Hp.Frs.cells(rest, s0, Hp.Fd(1n, cells, c)), x, s0, L)),
        Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), Hp.Frs.cells(rest, s0, Hp.Fd(1n, cells, c))), x, s0, L), True{},
        Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), Hp.Frs.cells(rest, s0, Hp.Fd(1n, cells, c))), x, s0, L),
          Bool.and(Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), x, s0, L), Hp.V.all.in(Hp.Frs.cells(rest, s0, Hp.Fd(1n, cells, c)), x, s0, L)),
          wk.all_in_append(Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), Hp.Frs.cells(rest, s0, Hp.Fd(1n, cells, c)), x, s0, L)), hrest_in_a)
      +hrest_in = K.bool.and_r(Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), x, s0, L),
        Hp.V.all.in(Hp.Frs.cells(rest, s0, Hp.Fd(1n, cells, c)), x, s0, L), hrest_in_b)
      +hnb = wk.cov_go_not_build(L, cells, hs, c, hcg, wk.v_in_nonstatic_mem(x, s0, L, c, hc_in, hnst))
      +hne = wk.nonframe_ne(cells, o, c, kind, ho, htg)
      +ecell = wk.cells_get_set_ne(cells, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, o), v), c, hne)
      +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(cells, c), ecell)
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(cells, c), ecell)
      +ef2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(cells, c), ecell)
      +ef3 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(cells, c), ecell)
      +hf4_2 = Equal.trans(Bool, Bool.not(Hp.Fl(m2, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, c), A.FK.tag(kind)) &&
          U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), kn), f4, True{},
        Equal.cong(U32, Bool, z => Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) && U32.is_eq(U32.and(z, 63), A.FK.tag(kind)) &&
          U32.is_eq(U32.and(U32.shrn(z, 6n), 3), Mc.Img.quan(q)) && Hp.V.beq(U32.is_ne(U32.and(z, Mc.F.known()), 0), kn),
          Hp.Fd(0n, m2, c), Hp.Fd(0n, cells, c), ef0), hf4)
      +hfa2 = Equal.trans(Bool, Hp.V.held.at(x, s2, Hp.Fd(2n, m2, c), Hp.V.FK.depth(kind), a),
        Hp.V.held.at(x, s2, Hp.Fd(2n, cells, c), Hp.V.FK.depth(kind), a), True{},
        Equal.cong(U32, Bool, z => Hp.V.held.at(x, s2, z, Hp.V.FK.depth(kind), a), Hp.Fd(2n, m2, c), Hp.Fd(2n, cells, c), ef2),
        wk.held_at_store(x, s0, k, o, v, Hp.Fd(2n, cells, c), Hp.V.FK.depth(kind), a, hfa, hkind))
      +hfb2 = Equal.trans(Bool, Hp.V.frame.b(kind, x, s2, Hp.Fd(3n, m2, c), b),
        Hp.V.frame.b(kind, x, s2, Hp.Fd(3n, cells, c), b), True{},
        Equal.cong(U32, Bool, z => Hp.V.frame.b(kind, x, s2, z, b), Hp.Fd(3n, m2, c), Hp.Fd(3n, cells, c), ef3),
        wk.v_frame_b_store(kind, x, s0, k, o, v, Hp.Fd(3n, cells, c), b, hfb, hkind))
      +hfr2 = K.bool.and_i(Bool.not(Hp.Fl(m2, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, c), A.FK.tag(kind)) &&
          U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), kn) &&
          Hp.V.held.at(x, s2, Hp.Fd(2n, m2, c), Hp.V.FK.depth(kind), a),
        Hp.V.frame.b(kind, x, s2, Hp.Fd(3n, m2, c), b),
        K.bool.and_i(Bool.not(Hp.Fl(m2, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, c), A.FK.tag(kind)) &&
          U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), kn),
          Hp.V.held.at(x, s2, Hp.Fd(2n, m2, c), Hp.V.FK.depth(kind), a), hf4_2, hfa2), hfb2)
      +eptrs = Equal.cong(Cr.Cir.Cell, List<&2, U32>,
        z => (
          +tg = U32.and(Cr.Cir.Cell.get(0n, z), 63)
          +mk = Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.build()), 0),
            U32.and(Hs.Tbl.mask(tg), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, z), 57344), 13n))), Hs.Tbl.mask(tg))
          Hp.V.opt(U32.and(mk, 1), Cr.Cir.Cell.get(2n, z), Hp.V.opt(U32.and(mk, 2), Cr.Cir.Cell.get(3n, z),
            Hp.V.opt(U32.and(mk, 4), Cr.Cir.Cell.get(4n, z), [])))),
        Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(cells, c), ecell)
      +ecp = wk.frame_cells_ptrs_eq(kind, x, s0, c, k, o, v, a, b, htg, hnb, hfa, hfb, hkind, eptrs)
      wk.frs_go_store_ok.fin(x, s0, c, fr, rest, k, o, v, h2, hfr2, ef1, ecp,
        wk.frs_go_store_ok(s0, rest, x, L, hs, Hp.Fd(1n, cells, c), k, o, v, ho, hkind, hcg, hrest_in, hrest))

def wk.frs_store_ok.fin(+x: Hp.Cx, st: Cr.Cir.State, +fs: List<&2, A.AF>, +k: Nat, +o: U32, +v: U32,
  +hnd: {Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp()))) == True{} : Bool},
  res: {Hp.Frs.go(fs, x, Lg.St.store(st, k, o, v), Lg.St.reg(st, Mc.R.sp())) == True{} : Bool} &
    {Hp.Frs.nodes(fs, Lg.St.cells(Lg.St.store(st, k, o, v)), Lg.St.reg(st, Mc.R.sp())) ==
      Hp.Frs.nodes(fs, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp())) : List<&2, U32>} &
    {Hp.Frs.cells(fs, Lg.St.store(st, k, o, v), Lg.St.reg(st, Mc.R.sp())) ==
      Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())) : List<&2, U32>}) ->
  {Hp.Frs(fs, x, Lg.St.store(st, k, o, v)) == True{} : Bool} &
  {Hp.Frs.cells(fs, Lg.St.store(st, k, o, v), Lg.St.reg(Lg.St.store(st, k, o, v), Mc.R.sp())) ==
    Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      match res:
        case (+hgo2, (+en2, ec2)):
          +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
          +s2 = Lg.St.store(s0, k, o, v)
          +m2 = Cr.Cir.Cells.set(cells, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, o), v))
          +sp = Lg.St.reg(s0, Mc.R.sp())
          +hnd2 = Equal.trans(Bool, Hp.V.nodup(Hp.Frs.nodes(fs, m2, sp)), Hp.V.nodup(Hp.Frs.nodes(fs, cells, sp)), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), Hp.Frs.nodes(fs, m2, sp), Hp.Frs.nodes(fs, cells, sp), en2), hnd)
          (K.bool.and_i(Hp.Frs.go(fs, x, s2, sp), Hp.V.nodup(Hp.Frs.nodes(fs, m2, sp)), hgo2, hnd2), ec2)

def wk.frs_store_ok(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +k: Nat, +o: U32, +v: U32,
  +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  +ho: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19) || U32.is_eq(Hp.Tg(Lg.St.cells(st), o), Mc.K.arg()) == True{} : Bool},
  +hkind: {Nat.is_eq(k, 1n) || Bool.not(U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19)) == True{} : Bool}) ->
  {Hp.Frs(fs, x, Lg.St.store(st, k, o, v)) == True{} : Bool} &
  {Hp.Frs.cells(fs, Lg.St.store(st, k, o, v), Lg.St.reg(Lg.St.store(st, k, o, v), Mc.R.sp())) ==
    Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())) : List<&2, U32>}:
  +hfrs = wk.h_frs(x, st, L, rs, fs, chs, hh)
  +hgo = K.bool.and_l(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())),
    Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp()))), hfrs)
  +hnd = K.bool.and_r(Hp.Frs.go(fs, x, st, Lg.St.reg(st, Mc.R.sp())),
    Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st), Lg.St.reg(st, Mc.R.sp()))), hfrs)
  wk.frs_store_ok.fin(x, st, fs, k, o, v, hnd,
    wk.frs_go_store_ok(st, fs, x, L, Hp.V.held(st, rs, fs, chs), Lg.St.reg(st, Mc.R.sp()), k, o, v, ho, hkind,
      wk.cov_go_of_h(x, st, L, rs, fs, chs, hh), wk.frs_cells_in(x, st, L, rs, fs, chs, hh), hgo))

def wk.u32_eq_sym_f(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  K.bool.case(U32.is_eq(b, a), {U32.is_eq(b, a) == False{} : Bool},
    ht => K.bool.tf2({U32.is_eq(b, a) == False{} : Bool}, U32.is_eq(a, b),
      Equal.trans(Bool, U32.is_eq(a, b), U32.is_eq(b, b), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, b), a, b, Equal.sym(U32, b, a, wk.u32_eq_ok(b, a, ht))), wk.u32_eq_refl(b)), h),
    hf => hf)

def wk.chs_go_store_disj.fin(+x: Hp.Cx, st: Cr.Cir.State, +c: U32, +ag: A.Ag, +rest: List<&2, A.Ag>,
  +k: Nat, +o: U32, +v: U32,
  +hp6_2: {Hp.V.own(x, Lg.St.store(st, k, o, v), c) &&
    Cr.Cir.is_cell(c, Lg.St.image(Lg.St.store(st, k, o, v)), Lg.St.first(Lg.St.store(st, k, o, v)), Lg.St.next(Lg.St.store(st, k, o, v))) &&
    Bool.not(Hp.Fl(Lg.St.cells(Lg.St.store(st, k, o, v)), c, Mc.F.static())) &&
    U32.is_eq(Hp.Tg(Lg.St.cells(Lg.St.store(st, k, o, v)), c), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(Lg.St.cells(Lg.St.store(st, k, o, v)), c), Mc.Img.quan(Hp.V.ag.q(ag))) &&
    Hp.V.beq(Hp.Fl(Lg.St.cells(Lg.St.store(st, k, o, v)), c, Mc.F.known()), Hp.V.ag.k(ag)) == True{} : Bool},
  +hh2: {Hp.V.held.at(x, Lg.St.store(st, k, o, v), Hp.Fd(2n, Lg.St.cells(Lg.St.store(st, k, o, v)), c), 0n, Hp.V.ag.t(ag)) == True{} : Bool},
  +ef1: {Hp.Fd(1n, Lg.St.cells(Lg.St.store(st, k, o, v)), c) == Hp.Fd(1n, Lg.St.cells(st), c) : U32},
  +ecp: {Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(Lg.St.store(st, k, o, v)), c), Lg.St.store(st, k, o, v)) ==
    Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st) : List<&2, U32>},
  ih: {Hp.Chs.go(rest, x, Lg.St.store(st, k, o, v), Hp.Fd(1n, Lg.St.cells(st), c)) == True{} : Bool} &
    {Hp.Chs.nodes.go(rest, Lg.St.cells(Lg.St.store(st, k, o, v)), Hp.Fd(1n, Lg.St.cells(st), c)) ==
      Hp.Chs.nodes.go(rest, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), c)) : List<&2, U32>} &
    {Hp.Chs.cells.go(rest, Lg.St.store(st, k, o, v), Hp.Fd(1n, Lg.St.cells(st), c)) ==
      Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)) : List<&2, U32>}) ->
  {Hp.Chs.go(Con{ag, rest}, x, Lg.St.store(st, k, o, v), c) == True{} : Bool} &
  {Hp.Chs.nodes.go(Con{ag, rest}, Lg.St.cells(Lg.St.store(st, k, o, v)), c) == Hp.Chs.nodes.go(Con{ag, rest}, Lg.St.cells(st), c) : List<&2, U32>} &
  {Hp.Chs.cells.go(Con{ag, rest}, Lg.St.store(st, k, o, v), c) == Hp.Chs.cells.go(Con{ag, rest}, st, c) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      match ih:
        case (+ihg, (+ihn, ihc)):
          +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
          +s2 = Lg.St.store(s0, k, o, v)
          +m2 = Cr.Cir.Cells.set(cells, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, o), v))
          +ihg2 = Equal.trans(Bool, Hp.Chs.go(rest, x, s2, Hp.Fd(1n, m2, c)), Hp.Chs.go(rest, x, s2, Hp.Fd(1n, cells, c)), True{},
            Equal.cong(U32, Bool, z => Hp.Chs.go(rest, x, s2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, cells, c), ef1), ihg)
          +hp7_2 = K.bool.and_i(Hp.V.own(x, s2, c) && Cr.Cir.is_cell(c, image, first, next) &&
              Bool.not(Hp.Fl(m2, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, c), Mc.K.arg()) &&
              U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), Hp.V.ag.k(ag)),
            Hp.V.held.at(x, s2, Hp.Fd(2n, m2, c), 0n, Hp.V.ag.t(ag)), hp6_2, hh2)
          +hgo2 = K.bool.and_i(Hp.V.own(x, s2, c) && Cr.Cir.is_cell(c, image, first, next) &&
              Bool.not(Hp.Fl(m2, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, c), Mc.K.arg()) &&
              U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
              Hp.V.held.at(x, s2, Hp.Fd(2n, m2, c), 0n, Hp.V.ag.t(ag)),
            Hp.Chs.go(rest, x, s2, Hp.Fd(1n, m2, c)), hp7_2, ihg2)
          +en2 = Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
            Hp.Chs.nodes.go(rest, m2, Hp.Fd(1n, m2, c)), Hp.Chs.nodes.go(rest, cells, Hp.Fd(1n, cells, c)),
            Equal.trans(List<&2, U32>, Hp.Chs.nodes.go(rest, m2, Hp.Fd(1n, m2, c)), Hp.Chs.nodes.go(rest, m2, Hp.Fd(1n, cells, c)),
              Hp.Chs.nodes.go(rest, cells, Hp.Fd(1n, cells, c)),
              Equal.cong(U32, List<&2, U32>, z => Hp.Chs.nodes.go(rest, m2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, cells, c), ef1), ihn))
          +ihc2 = Equal.trans(List<&2, U32>, Hp.Chs.cells.go(rest, s2, Hp.Fd(1n, m2, c)), Hp.Chs.cells.go(rest, s2, Hp.Fd(1n, cells, c)),
            Hp.Chs.cells.go(rest, s0, Hp.Fd(1n, cells, c)),
            Equal.cong(U32, List<&2, U32>, z => Hp.Chs.cells.go(rest, s2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, cells, c), ef1), ihc)
          +ec2 = Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
            List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, c), s2), Hp.Chs.cells.go(rest, s2, Hp.Fd(1n, m2, c))),
            List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), Hp.Chs.cells.go(rest, s0, Hp.Fd(1n, cells, c))),
            Equal.trans(List<&2, U32>,
              List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, c), s2), Hp.Chs.cells.go(rest, s2, Hp.Fd(1n, m2, c))),
              List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), Hp.Chs.cells.go(rest, s2, Hp.Fd(1n, m2, c))),
              List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), Hp.Chs.cells.go(rest, s0, Hp.Fd(1n, cells, c))),
              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.cells.go(rest, s2, Hp.Fd(1n, m2, c))),
                Hp.V.cells.ptrs(Hp.Ptrs(m2, c), s2), Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), ecp),
              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, c), s0), z),
                Hp.Chs.cells.go(rest, s2, Hp.Fd(1n, m2, c)), Hp.Chs.cells.go(rest, s0, Hp.Fd(1n, cells, c)), ihc2)))
          (hgo2, (en2, ec2))

def wk.chs_go_store_disj(st: Cr.Cir.State, as: List<&2, A.Ag>, +x: Hp.Cx, +L: List<&2, U32>, +hs: List<&2, U32>,
  +c: U32, +k: Nat, +o: U32, +v: U32,
  +hkind: {Nat.is_eq(k, 1n) || Bool.not(U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19)) == True{} : Bool},
  +hcg: {Hp.Cov.go(L, Lg.St.cells(st), hs) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells.go(as, st, c), x, st, L) == True{} : Bool},
  +hnm: {K.Mem(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), o) == False{} : Bool},
  +hgo: {Hp.Chs.go(as, x, st, c) == True{} : Bool}) ->
  {Hp.Chs.go(as, x, Lg.St.store(st, k, o, v), c) == True{} : Bool} &
  {Hp.Chs.nodes.go(as, Lg.St.cells(Lg.St.store(st, k, o, v)), c) == Hp.Chs.nodes.go(as, Lg.St.cells(st), c) : List<&2, U32>} &
  {Hp.Chs.cells.go(as, Lg.St.store(st, k, o, v), c) == Hp.Chs.cells.go(as, st, c) : List<&2, U32>}:
  match st as:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _} Nil{}:
      (hgo, ({==}, {==}))
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn} Con{+ag, +rest}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +s2 = Lg.St.store(s0, k, o, v)
      +m2 = Cr.Cir.Cells.set(cells, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, o), v))
      +hp6 = wk.chs_con_p6(x, s0, ag, rest, c, hgo)
      +hheld = wk.chs_con_held(x, s0, ag, rest, c, hgo)
      +hrest = wk.chs_con_rest(x, s0, ag, rest, c, hgo)
      +hnst = wk.chs_con_nst(x, s0, ag, rest, c, hgo)
      +htg = wk.chs_con_tg(x, s0, ag, rest, c, hgo)
      +hne_co = wk.or_fl(U32.is_eq(c, o), K.Mem(Hp.Chs.nodes.go(rest, cells, Hp.Fd(1n, cells, c)), o), hnm)
      +hnm_r = wk.or_fr(U32.is_eq(c, o), K.Mem(Hp.Chs.nodes.go(rest, cells, Hp.Fd(1n, cells, c)), o), hnm)
      +hne = wk.u32_eq_sym_f(c, o, hne_co)
      +ecell = wk.cells_get_set_ne(cells, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, o), v), c, hne)
      +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(cells, c), ecell)
      +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(cells, c), ecell)
      +ef2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(cells, c), ecell)
      +hp6_2 = Equal.trans(Bool, Hp.V.own(x, s2, c) && Cr.Cir.is_cell(c, image, first, next) &&
          Bool.not(Hp.Fl(m2, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, c), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m2, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m2, c, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.own(x, s0, c) && Cr.Cir.is_cell(c, image, first, next) &&
          Bool.not(Hp.Fl(cells, c, Mc.F.static())) && U32.is_eq(Hp.Tg(cells, c), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(cells, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(cells, c, Mc.F.known()), Hp.V.ag.k(ag)), True{},
        Equal.cong(U32, Bool, z => Hp.V.own(x, s0, c) && Cr.Cir.is_cell(c, image, first, next) &&
          Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) && U32.is_eq(U32.and(z, 63), Mc.K.arg()) &&
          U32.is_eq(U32.and(U32.shrn(z, 6n), 3), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(U32.is_ne(U32.and(z, Mc.F.known()), 0), Hp.V.ag.k(ag)),
          Hp.Fd(0n, m2, c), Hp.Fd(0n, cells, c), ef0), hp6)
      +hh2 = Equal.trans(Bool, Hp.V.held.at(x, s2, Hp.Fd(2n, m2, c), 0n, Hp.V.ag.t(ag)),
        Hp.V.held.at(x, s2, Hp.Fd(2n, cells, c), 0n, Hp.V.ag.t(ag)), True{},
        Equal.cong(U32, Bool, z => Hp.V.held.at(x, s2, z, 0n, Hp.V.ag.t(ag)), Hp.Fd(2n, m2, c), Hp.Fd(2n, cells, c), ef2),
        wk.held_at_store(x, s0, k, o, v, Hp.Fd(2n, cells, c), 0n, Hp.V.ag.t(ag), hheld, hkind))
      +hc_in = wk.chs_con_c_in(x, s0, L, c, ag, rest, hin)
      +hrest_in = wk.chs_con_rest_in(x, s0, L, c, ag, rest, hin)
      +hnb = wk.cov_go_not_build(L, cells, hs, c, hcg, wk.v_in_nonstatic_mem(x, s0, L, c, hc_in, hnst))
      +eptrs = Equal.cong(Cr.Cir.Cell, List<&2, U32>,
        z => (
          +tg = U32.and(Cr.Cir.Cell.get(0n, z), 63)
          +mk = Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.build()), 0),
            U32.and(Hs.Tbl.mask(tg), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, z), 57344), 13n))), Hs.Tbl.mask(tg))
          Hp.V.opt(U32.and(mk, 1), Cr.Cir.Cell.get(2n, z), Hp.V.opt(U32.and(mk, 2), Cr.Cir.Cell.get(3n, z),
            Hp.V.opt(U32.and(mk, 4), Cr.Cir.Cell.get(4n, z), [])))),
        Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(cells, c), ecell)
      +emk = Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(cells, c), Mc.K.arg(), htg)
      +ecp = wk.frame_cells_ptrs_1(s0, x, c, k, o, v, 0n, Hp.V.ag.t(ag), hnb, emk, hheld, hkind, eptrs)
      wk.chs_go_store_disj.fin(x, s0, c, ag, rest, k, o, v, hp6_2, hh2, ef1, ecp,
        wk.chs_go_store_disj(s0, rest, x, L, hs, Hp.Fd(1n, cells, c), k, o, v, hkind, hcg, hrest_in, hnm_r, hrest))

def wk.chs_all_store_disj.fin(+x: Hp.Cx, st: Cr.Cir.State, +c: U32, +as: List<&2, A.Ag>, +rest: List<&2, Hp.Ch>,
  +k: Nat, +o: U32, +v: U32,
  r1: {Hp.Chs.go(as, x, Lg.St.store(st, k, o, v), c) == True{} : Bool} &
    {Hp.Chs.nodes.go(as, Lg.St.cells(Lg.St.store(st, k, o, v)), c) == Hp.Chs.nodes.go(as, Lg.St.cells(st), c) : List<&2, U32>} &
    {Hp.Chs.cells.go(as, Lg.St.store(st, k, o, v), c) == Hp.Chs.cells.go(as, st, c) : List<&2, U32>},
  r2: {Hp.Chs.all(rest, x, Lg.St.store(st, k, o, v)) == True{} : Bool} &
    {Hp.Chs.nodes(rest, Lg.St.cells(Lg.St.store(st, k, o, v))) == Hp.Chs.nodes(rest, Lg.St.cells(st)) : List<&2, U32>} &
    {Hp.Chs.cells(rest, Lg.St.store(st, k, o, v)) == Hp.Chs.cells(rest, st) : List<&2, U32>}) ->
  {Hp.Chs.all(Con{Hp.Ch{c, as}, rest}, x, Lg.St.store(st, k, o, v)) == True{} : Bool} &
  {Hp.Chs.nodes(Con{Hp.Ch{c, as}, rest}, Lg.St.cells(Lg.St.store(st, k, o, v))) ==
    Hp.Chs.nodes(Con{Hp.Ch{c, as}, rest}, Lg.St.cells(st)) : List<&2, U32>} &
  {Hp.Chs.cells(Con{Hp.Ch{c, as}, rest}, Lg.St.store(st, k, o, v)) ==
    Hp.Chs.cells(Con{Hp.Ch{c, as}, rest}, st) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      match r1:
        case (+h1, (+n1, c1)):
          match r2:
            case (+h2, (+n2, c2)):
              +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
              +s2 = Lg.St.store(s0, k, o, v)
              +m2 = Cr.Cir.Cells.set(cells, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cells, o), v))
              +en = Equal.trans(List<&2, U32>, List.append(&2, U32, Hp.Chs.nodes.go(as, m2, c), Hp.Chs.nodes(rest, m2)),
                List.append(&2, U32, Hp.Chs.nodes.go(as, cells, c), Hp.Chs.nodes(rest, m2)),
                List.append(&2, U32, Hp.Chs.nodes.go(as, cells, c), Hp.Chs.nodes(rest, cells)),
                Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.nodes(rest, m2)),
                  Hp.Chs.nodes.go(as, m2, c), Hp.Chs.nodes.go(as, cells, c), n1),
                Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.nodes.go(as, cells, c), z),
                  Hp.Chs.nodes(rest, m2), Hp.Chs.nodes(rest, cells), n2))
              +ec = Equal.trans(List<&2, U32>, List.append(&2, U32, Hp.Chs.cells.go(as, s2, c), Hp.Chs.cells(rest, s2)),
                List.append(&2, U32, Hp.Chs.cells.go(as, s0, c), Hp.Chs.cells(rest, s2)),
                List.append(&2, U32, Hp.Chs.cells.go(as, s0, c), Hp.Chs.cells(rest, s0)),
                Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.cells(rest, s2)),
                  Hp.Chs.cells.go(as, s2, c), Hp.Chs.cells.go(as, s0, c), c1),
                Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.cells.go(as, s0, c), z),
                  Hp.Chs.cells(rest, s2), Hp.Chs.cells(rest, s0), c2))
              (K.bool.and_i(Hp.Chs.go(as, x, s2, c), Hp.Chs.all(rest, x, s2), h1, h2), (en, ec))

def wk.chs_all_store_disj(st: Cr.Cir.State, chs: List<&2, Hp.Ch>, +x: Hp.Cx, +L: List<&2, U32>, +hs: List<&2, U32>,
  +k: Nat, +o: U32, +v: U32,
  +hkind: {Nat.is_eq(k, 1n) || Bool.not(U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19)) == True{} : Bool},
  +hcg: {Hp.Cov.go(L, Lg.St.cells(st), hs) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L) == True{} : Bool},
  +hnm: {K.Mem(Hp.Chs.nodes(chs, Lg.St.cells(st)), o) == False{} : Bool},
  +hall: {Hp.Chs.all(chs, x, st) == True{} : Bool}) ->
  {Hp.Chs.all(chs, x, Lg.St.store(st, k, o, v)) == True{} : Bool} &
  {Hp.Chs.nodes(chs, Lg.St.cells(Lg.St.store(st, k, o, v))) == Hp.Chs.nodes(chs, Lg.St.cells(st)) : List<&2, U32>} &
  {Hp.Chs.cells(chs, Lg.St.store(st, k, o, v)) == Hp.Chs.cells(chs, st) : List<&2, U32>}:
  match st chs:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _} Nil{}:
      ({==}, ({==}, {==}))
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn} Con{Hp.Ch{+c, +as}, +rest}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +h1 = K.bool.and_l(Hp.Chs.go(as, x, s0, c), Hp.Chs.all(rest, x, s0), hall)
      +h2 = K.bool.and_r(Hp.Chs.go(as, x, s0, c), Hp.Chs.all(rest, x, s0), hall)
      +hnm_a = Equal.trans(Bool, Bool.or(K.Mem(Hp.Chs.nodes.go(as, cells, c), o), K.Mem(Hp.Chs.nodes(rest, cells), o)),
        K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(as, cells, c), Hp.Chs.nodes(rest, cells)), o), False{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(as, cells, c), Hp.Chs.nodes(rest, cells)), o),
          Bool.or(K.Mem(Hp.Chs.nodes.go(as, cells, c), o), K.Mem(Hp.Chs.nodes(rest, cells), o)),
          wk.mem_append(Hp.Chs.nodes.go(as, cells, c), Hp.Chs.nodes(rest, cells), o)), hnm)
      +hnm1 = wk.or_fl(K.Mem(Hp.Chs.nodes.go(as, cells, c), o), K.Mem(Hp.Chs.nodes(rest, cells), o), hnm_a)
      +hnm2 = wk.or_fr(K.Mem(Hp.Chs.nodes.go(as, cells, c), o), K.Mem(Hp.Chs.nodes(rest, cells), o), hnm_a)
      +hin_a = Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Chs.cells.go(as, s0, c), x, s0, L), Hp.V.all.in(Hp.Chs.cells(rest, s0), x, s0, L)),
        Hp.V.all.in(List.append(&2, U32, Hp.Chs.cells.go(as, s0, c), Hp.Chs.cells(rest, s0)), x, s0, L), True{},
        Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, Hp.Chs.cells.go(as, s0, c), Hp.Chs.cells(rest, s0)), x, s0, L),
          Bool.and(Hp.V.all.in(Hp.Chs.cells.go(as, s0, c), x, s0, L), Hp.V.all.in(Hp.Chs.cells(rest, s0), x, s0, L)),
          wk.all_in_append(Hp.Chs.cells.go(as, s0, c), Hp.Chs.cells(rest, s0), x, s0, L)), hin)
      +hin1 = K.bool.and_l(Hp.V.all.in(Hp.Chs.cells.go(as, s0, c), x, s0, L), Hp.V.all.in(Hp.Chs.cells(rest, s0), x, s0, L), hin_a)
      +hin2 = K.bool.and_r(Hp.V.all.in(Hp.Chs.cells.go(as, s0, c), x, s0, L), Hp.V.all.in(Hp.Chs.cells(rest, s0), x, s0, L), hin_a)
      wk.chs_all_store_disj.fin(x, s0, c, as, rest, k, o, v,
        wk.chs_go_store_disj(s0, as, x, L, hs, c, k, o, v, hkind, hcg, hin1, hnm1, h1),
        wk.chs_all_store_disj(s0, rest, x, L, hs, k, o, v, hkind, hcg, hin2, hnm2, h2))

def wk.ptrs_store1(+m: Cr.Cir.Cells, +o: U32, +v: U32, +c: U32) ->
  {Hp.Ptrs(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c) == Hp.Ptrs(m, c) : List<&2, U32>}:
  +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
  +e0 = wk.fd_store_other_field(m, 1n, o, v, 0n, c, {==}, {==}, {==})
  +e2 = wk.fd_store_other_field(m, 1n, o, v, 2n, c, {==}, {==}, {==})
  +e3 = wk.fd_store_other_field(m, 1n, o, v, 3n, c, {==}, {==}, {==})
  +e4 = wk.fd_store_other_field(m, 1n, o, v, 4n, c, {==}, {==}, {==})
  +emk = Equal.cong(U32, U32,
    z => (
      +tg = U32.and(z, 63)
      Bool.pick(U32, U32.is_ne(U32.and(z, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(tg), U32.not(U32.shrn(U32.and(z, 57344), 13n))), Hs.Tbl.mask(tg))),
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
  Equal.cong(U32, List<&2, U32>,
    z => Hp.V.opt(U32.and(Hp.V.mask(m, c), 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(Hp.V.mask(m, c), 2), Hp.Fd(3n, m, c), Hp.V.opt(U32.and(Hp.V.mask(m, c), 4), z, []))),
    Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), e4)

def wk.v_refs_store1(cs: List<&2, U32>, +m: Cr.Cir.Cells, +o: U32, +v: U32, +c: U32) ->
  {Hp.V.refs(cs, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), c) == Hp.V.refs(cs, m, c) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+l, rest}:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +ep = Equal.cong(List<&2, U32>, Nat, z => Hp.V.occ(z, c), Hp.Ptrs(m2, l), Hp.Ptrs(m, l), wk.ptrs_store1(m, o, v, l))
      +er = wk.v_refs_store1(rest, m, o, v, c)
      Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(m2, l), c), Hp.V.refs(rest, m2, c)),
        Nat.add(Hp.V.occ(Hp.Ptrs(m, l), c), Hp.V.refs(rest, m2, c)),
        Nat.add(Hp.V.occ(Hp.Ptrs(m, l), c), Hp.V.refs(rest, m, c)),
        Equal.cong(Nat, Nat, z => Nat.add(z, Hp.V.refs(rest, m2, c)), Hp.V.occ(Hp.Ptrs(m2, l), c), Hp.V.occ(Hp.Ptrs(m, l), c), ep),
        Equal.cong(Nat, Nat, z => Nat.add(Hp.V.occ(Hp.Ptrs(m, l), c), z), Hp.V.refs(rest, m2, c), Hp.V.refs(rest, m, c), er))

def wk.clo_store1(cs: List<&2, U32>, +x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +o: U32, +v: U32,
  +hclo: {Hp.Clo.go(cs, x, st, L) == True{} : Bool}) ->
  {Hp.Clo.go(cs, x, Lg.St.store(st, 1n, o, v), L) == True{} : Bool}:
  match cs st:
    case Nil{} _:
      {==}
    case Con{+c, rest} Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +s2 = Lg.St.store(s0, 1n, o, v)
      +m2 = Cr.Cir.Cells.set(cells, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(cells, o), v))
      +h1 = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(cells, c), x, s0, L), Hp.Clo.go(rest, x, s0, L), hclo)
      +h2 = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(cells, c), x, s0, L), Hp.Clo.go(rest, x, s0, L), hclo)
      +h1_2 = Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m2, c), x, s2, L), Hp.V.all.in(Hp.Ptrs(cells, c), x, s0, L), True{},
        Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m2, c), x, s2, L), Hp.V.all.in(Hp.Ptrs(cells, c), x, s2, L), Hp.V.all.in(Hp.Ptrs(cells, c), x, s0, L),
          Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s2, L), Hp.Ptrs(m2, c), Hp.Ptrs(cells, c), wk.ptrs_store1(cells, o, v, c)),
          wk.all_in_store_non0(Hp.Ptrs(cells, c), x, s0, L, 1n, o, v, {==}, {==})), h1)
      K.bool.and_i(Hp.V.all.in(Hp.Ptrs(m2, c), x, s2, L), Hp.Clo.go(rest, x, s2, L), h1_2, wk.clo_store1(rest, x, s0, L, o, v, h2))

def wk.v_counted_store_non0(+m: Cr.Cir.Cells, +k: Nat, +o: U32, +v: U32, +c: U32,
  +hk: {Nat.is_le(k, 4n) == True{} : Bool}, +hn0: {Nat.is_eq(k, 0n) == False{} : Bool}) ->
  {Hp.V.counted(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v)), c) == Hp.V.counted(m, c) : Bool}:
  +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
  +ef0 = wk.fd_store_other_field(m, k, o, v, 0n, c, hk, {==}, hn0)
  Equal.cong(U32, Bool,
    z => U32.is_lt(U32.and(z, 63), 19) && Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) && Bool.not(U32.is_ne(U32.and(z, Mc.F.build()), 0)),
    Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0)

def wk.cnt_store1_noncounted(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +o: U32, +v: U32, +hnc: {Hp.V.counted(m, o) == False{} : Bool},
  +hcnt: {Hp.Cnt.go(cs, m, L, rs) == True{} : Bool}) ->
  {Hp.Cnt.go(cs, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v)), L, rs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +h1 = K.bool.and_l(Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +h2 = K.bool.and_r(Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +ecnt = wk.v_counted_store_non0(m, 1n, o, v, c, {==}, {==})
      +hc1 = K.bool.case(U32.is_eq(o, c),
        {Bool.not(Hp.V.counted(m2, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(L, m2, c), Hp.Rt.count(rs, c))) == True{} : Bool},
        heq => (
          +eoc = wk.u32_eq_ok(o, c, heq)
          +hnc2 = Equal.trans(Bool, Hp.V.counted(m2, c), Hp.V.counted(m, c), False{}, ecnt,
            Equal.trans(Bool, Hp.V.counted(m, c), Hp.V.counted(m, o), False{},
              Equal.cong(U32, Bool, z => Hp.V.counted(m, z), c, o, Equal.sym(U32, o, c, eoc)), hnc))
          %Equal.sym(Bool, Hp.V.counted(m2, c), False{}, hnc2) :
            {Bool.not(_) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(L, m2, c), Hp.Rt.count(rs, c))) == True{} : Bool}
          {==}),
        hne => (
          +ef1 = wk.fd_store_ne(m, 1n, o, v, 1n, c, hne)
          +erf = wk.v_refs_store1(L, m, o, v, c)
          %Equal.sym(Bool, Hp.V.counted(m2, c), Hp.V.counted(m, c), ecnt) :
            {Bool.not(_) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(L, m2, c), Hp.Rt.count(rs, c))) == True{} : Bool}
          %Equal.sym(U32, Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1) :
            {Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(_), Nat.add(Hp.V.refs(L, m2, c), Hp.Rt.count(rs, c))) == True{} : Bool}
          %Equal.sym(Nat, Hp.V.refs(L, m2, c), Hp.V.refs(L, m, c), erf) :
            {Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(_, Hp.Rt.count(rs, c))) == True{} : Bool}
          h1))
      K.bool.and_i(Bool.not(Hp.V.counted(m2, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, c)), Nat.add(Hp.V.refs(L, m2, c), Hp.Rt.count(rs, c))),
        Hp.Cnt.go(rest, m2, L, rs), hc1, wk.cnt_store1_noncounted(rest, m, L, rs, o, v, hnc, h2))

def wk.all_static_store_non0(ps: List<&2, U32>, +m: Cr.Cir.Cells, +k: Nat, +o: U32, +v: U32,
  +hk: {Nat.is_le(k, 4n) == True{} : Bool}, +hn0: {Nat.is_eq(k, 0n) == False{} : Bool}) ->
  {Hp.V.all.static(ps, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))) == Hp.V.all.static(ps, m) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
      +ef0 = wk.fd_store_other_field(m, k, o, v, 0n, c, hk, {==}, hn0)
      +efl = Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0)
      +er = wk.all_static_store_non0(rest, m, k, o, v, hk, hn0)
      Equal.trans(Bool, Bool.and(Hp.Fl(m2, c, Mc.F.static()), Hp.V.all.static(rest, m2)),
        Bool.and(Hp.Fl(m, c, Mc.F.static()), Hp.V.all.static(rest, m2)),
        Bool.and(Hp.Fl(m, c, Mc.F.static()), Hp.V.all.static(rest, m)),
        Equal.cong(Bool, Bool, z => Bool.and(z, Hp.V.all.static(rest, m2)), Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), efl),
        Equal.cong(Bool, Bool, z => Bool.and(Hp.Fl(m, c, Mc.F.static()), z), Hp.V.all.static(rest, m2), Hp.V.all.static(rest, m), er))

def wk.v_st_ok_store(+m: Cr.Cir.Cells, +k: Nat, +o: U32, +v: U32, +c: U32,
  +hk: {Nat.is_le(k, 4n) == True{} : Bool}, +hn0: {Nat.is_eq(k, 0n) == False{} : Bool},
  +hst_o: {Nat.is_eq(k, 1n) || Bool.not(Hp.Fl(m, o, Mc.F.static())) == True{} : Bool},
  +hok: {Hp.V.st.ok(m, c) == True{} : Bool}) ->
  {Hp.V.st.ok(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v)), c) == True{} : Bool}:
  +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
  +ef0 = wk.fd_store_other_field(m, k, o, v, 0n, c, hk, {==}, hn0)
  K.bool.case(U32.is_eq(o, c), {Hp.V.st.ok(m2, c) == True{} : Bool},
    heq => (
      +eoc = wk.u32_eq_ok(o, c, heq)
      wk.or_elim(Nat.is_eq(k, 1n), Bool.not(Hp.Fl(m, o, Mc.F.static())), {Hp.V.st.ok(m2, c) == True{} : Bool}, hst_o,
        hk1 => (
          +ek = K.nat.is_eq_ok(k, 1n, hk1)
          %Equal.sym(Nat, k, 1n, ek) :
            {Hp.V.st.ok(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(_, Cr.Cir.Cells.get(m, o), v)), c) == True{} : Bool}
          +m1 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
          +ep = wk.ptrs_store1(m, o, v, c)
          +eas = Equal.trans(Bool, Hp.V.all.static(Hp.Ptrs(m1, c), m1), Hp.V.all.static(Hp.Ptrs(m, c), m1), Hp.V.all.static(Hp.Ptrs(m, c), m),
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.static(z, m1), Hp.Ptrs(m1, c), Hp.Ptrs(m, c), ep),
            wk.all_static_store_non0(Hp.Ptrs(m, c), m, 1n, o, v, {==}, {==}))
          +ef0_1 = wk.fd_store_other_field(m, 1n, o, v, 0n, c, {==}, {==}, {==})
          Equal.trans(Bool, Hp.V.st.ok(m1, c), Hp.V.st.ok(m, c), True{},
            Equal.trans(Bool, Hp.V.st.ok(m1, c),
              Bool.not(Hp.Fl(m, c, Mc.F.static())) || (Hp.V.all.static(Hp.Ptrs(m1, c), m1) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))))),
              Hp.V.st.ok(m, c),
              Equal.cong(U32, Bool, z => Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) ||
                (Hp.V.all.static(Hp.Ptrs(m1, c), m1) && (Bool.not(U32.is_zero(U32.and(z, 63))) || Bool.not(U32.is_zero(U32.shrn(z, 13n))))),
                Hp.Fd(0n, m1, c), Hp.Fd(0n, m, c), ef0_1),
              Equal.cong(Bool, Bool, z => Bool.not(Hp.Fl(m, c, Mc.F.static())) ||
                (z && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))))),
                Hp.V.all.static(Hp.Ptrs(m1, c), m1), Hp.V.all.static(Hp.Ptrs(m, c), m), eas)), hok)),
        hnst => (
          +hnst_c = Equal.trans(Bool, Hp.Fl(m2, c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), False{},
            Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.static()), 0), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0),
            Equal.trans(Bool, Hp.Fl(m, c, Mc.F.static()), Hp.Fl(m, o, Mc.F.static()), False{},
              Equal.cong(U32, Bool, z => Hp.Fl(m, z, Mc.F.static()), c, o, Equal.sym(U32, o, c, eoc)),
              K.bool.not_t(Hp.Fl(m, o, Mc.F.static()), hnst)))
          %Equal.sym(Bool, Hp.Fl(m2, c, Mc.F.static()), False{}, hnst_c) :
            {Bool.not(_) || (Hp.V.all.static(Hp.Ptrs(m2, c), m2) && (Bool.not(U32.is_zero(Hp.Tg(m2, c))) || Bool.not(U32.is_zero(Hp.Fv(m2, c))))) == True{} : Bool}
          {==}))),
    hne => (
      +ecell = wk.cells_get_set_ne(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v), c, hne)
      +ep = Equal.cong(Cr.Cir.Cell, List<&2, U32>,
        z => (
          +tg = U32.and(Cr.Cir.Cell.get(0n, z), 63)
          +mk = Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.build()), 0),
            U32.and(Hs.Tbl.mask(tg), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, z), 57344), 13n))), Hs.Tbl.mask(tg))
          Hp.V.opt(U32.and(mk, 1), Cr.Cir.Cell.get(2n, z), Hp.V.opt(U32.and(mk, 2), Cr.Cir.Cell.get(3n, z),
            Hp.V.opt(U32.and(mk, 4), Cr.Cir.Cell.get(4n, z), [])))),
        Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), ecell)
      +eas = Equal.trans(Bool, Hp.V.all.static(Hp.Ptrs(m2, c), m2), Hp.V.all.static(Hp.Ptrs(m, c), m2), Hp.V.all.static(Hp.Ptrs(m, c), m),
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.static(z, m2), Hp.Ptrs(m2, c), Hp.Ptrs(m, c), ep),
        wk.all_static_store_non0(Hp.Ptrs(m, c), m, k, o, v, hk, hn0))
      Equal.trans(Bool, Hp.V.st.ok(m2, c), Hp.V.st.ok(m, c), True{},
        Equal.trans(Bool, Hp.V.st.ok(m2, c),
          Bool.not(Hp.Fl(m, c, Mc.F.static())) || (Hp.V.all.static(Hp.Ptrs(m2, c), m2) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))))),
          Hp.V.st.ok(m, c),
          Equal.cong(U32, Bool, z => Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) ||
            (Hp.V.all.static(Hp.Ptrs(m2, c), m2) && (Bool.not(U32.is_zero(U32.and(z, 63))) || Bool.not(U32.is_zero(U32.shrn(z, 13n))))),
            Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0),
          Equal.cong(Bool, Bool, z => Bool.not(Hp.Fl(m, c, Mc.F.static())) ||
            (z && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))))),
            Hp.V.all.static(Hp.Ptrs(m2, c), m2), Hp.V.all.static(Hp.Ptrs(m, c), m), eas)), hok)))

def wk.cov_go_store_same_hs(cs: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>, +k: Nat, +o: U32, +v: U32,
  +hk: {Nat.is_le(k, 4n) == True{} : Bool}, +hn0: {Nat.is_eq(k, 0n) == False{} : Bool},
  +hst_o: {Nat.is_eq(k, 1n) || Bool.not(Hp.Fl(m, o, Mc.F.static())) == True{} : Bool},
  +hcg: {Hp.Cov.go(cs, m, hs) == True{} : Bool}) ->
  {Hp.Cov.go(cs, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v)), hs) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
      +a1 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, hs), hcg)
      +hr = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, hs), hcg)
      +ab = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)), Hp.V.st.ok(m, c), a1)
      +hst = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)), Hp.V.st.ok(m, c), a1)
      +ef0 = wk.fd_store_other_field(m, k, o, v, 0n, c, hk, {==}, hn0)
      +ab2 = Equal.trans(Bool, Bool.not(Hp.Fl(m2, c, Mc.F.build())) && (Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs, c)),
        Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)), True{},
        Equal.cong(U32, Bool, z => Bool.not(U32.is_ne(U32.and(z, Mc.F.build()), 0)) && (U32.is_ne(U32.and(z, Mc.F.static()), 0) || K.Mem(hs, c)),
          Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0), ab)
      +hst2 = wk.v_st_ok_store(m, k, o, v, c, hk, hn0, hst_o, hst)
      K.bool.and_i(Bool.not(Hp.Fl(m2, c, Mc.F.build())) && (Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m2, c),
        Hp.Cov.go(rest, m2, hs),
        K.bool.and_i(Bool.not(Hp.Fl(m2, c, Mc.F.build())) && (Hp.Fl(m2, c, Mc.F.static()) || K.Mem(hs, c)), Hp.V.st.ok(m2, c), ab2, hst2),
        wk.cov_go_store_same_hs(rest, m, hs, k, o, v, hk, hn0, hst_o, hr))

def wk.v_stat_store_non0(cs: List<&2, U32>, +m: Cr.Cir.Cells, +k: Nat, +o: U32, +v: U32,
  +hk: {Nat.is_le(k, 4n) == True{} : Bool}, +hn0: {Nat.is_eq(k, 0n) == False{} : Bool}) ->
  {Hp.V.stat(cs, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))) == Hp.V.stat(cs, m) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
      +ef0 = wk.fd_store_other_field(m, k, o, v, 0n, c, hk, {==}, hn0)
      +eh = Equal.cong(U32, Nat, z => Bool.pick(Nat, U32.is_ne(U32.and(z, Mc.F.static()), 0), 1n, 0n), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), ef0)
      +er = wk.v_stat_store_non0(rest, m, k, o, v, hk, hn0)
      Equal.trans(Nat, Nat.add(Bool.pick(Nat, Hp.Fl(m2, c, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m2)),
        Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m2)),
        Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)),
        Equal.cong(Nat, Nat, z => Nat.add(z, Hp.V.stat(rest, m2)),
          Bool.pick(Nat, Hp.Fl(m2, c, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), eh),
        Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z), Hp.V.stat(rest, m2), Hp.V.stat(rest, m), er))

def wk.mem_swap4(+p: List<&2, U32>, +a: List<&2, U32>, +q: List<&2, U32>, +b: List<&2, U32>, +r: List<&2, U32>, +c: U32,
  +hm: {K.Mem(List.append(&2, U32, p, List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r)))), c) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, p, List.append(&2, U32, b, List.append(&2, U32, q, List.append(&2, U32, a, r)))), c) == True{} : Bool}:
  +s1 = Equal.trans(Bool, Bool.or(K.Mem(p, c), K.Mem(List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r))), c)),
    K.Mem(List.append(&2, U32, p, List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r)))), c), True{},
    Equal.sym(Bool, K.Mem(List.append(&2, U32, p, List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r)))), c),
      Bool.or(K.Mem(p, c), K.Mem(List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r))), c)),
      wk.mem_append(p, List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r))), c)), hm)
  wk.or_elim(K.Mem(p, c), K.Mem(List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r))), c),
    {K.Mem(List.append(&2, U32, p, List.append(&2, U32, b, List.append(&2, U32, q, List.append(&2, U32, a, r)))), c) == True{} : Bool}, s1,
    hp => wk.mem_append_l(p, List.append(&2, U32, b, List.append(&2, U32, q, List.append(&2, U32, a, r))), c, hp),
    h2 => (
      +s2 = Equal.trans(Bool, Bool.or(K.Mem(a, c), K.Mem(List.append(&2, U32, q, List.append(&2, U32, b, r)), c)),
        K.Mem(List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r))), c), True{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r))), c),
          Bool.or(K.Mem(a, c), K.Mem(List.append(&2, U32, q, List.append(&2, U32, b, r)), c)),
          wk.mem_append(a, List.append(&2, U32, q, List.append(&2, U32, b, r)), c)), h2)
      wk.or_elim(K.Mem(a, c), K.Mem(List.append(&2, U32, q, List.append(&2, U32, b, r)), c),
        {K.Mem(List.append(&2, U32, p, List.append(&2, U32, b, List.append(&2, U32, q, List.append(&2, U32, a, r)))), c) == True{} : Bool}, s2,
        ha => wk.mem_append_r(p, List.append(&2, U32, b, List.append(&2, U32, q, List.append(&2, U32, a, r))), c,
          wk.mem_append_r(b, List.append(&2, U32, q, List.append(&2, U32, a, r)), c,
            wk.mem_append_r(q, List.append(&2, U32, a, r), c, wk.mem_append_l(a, r, c, ha)))),
        h3 => (
          +s3 = Equal.trans(Bool, Bool.or(K.Mem(q, c), K.Mem(List.append(&2, U32, b, r), c)),
            K.Mem(List.append(&2, U32, q, List.append(&2, U32, b, r)), c), True{},
            Equal.sym(Bool, K.Mem(List.append(&2, U32, q, List.append(&2, U32, b, r)), c),
              Bool.or(K.Mem(q, c), K.Mem(List.append(&2, U32, b, r), c)),
              wk.mem_append(q, List.append(&2, U32, b, r), c)), h3)
          wk.or_elim(K.Mem(q, c), K.Mem(List.append(&2, U32, b, r), c),
            {K.Mem(List.append(&2, U32, p, List.append(&2, U32, b, List.append(&2, U32, q, List.append(&2, U32, a, r)))), c) == True{} : Bool}, s3,
            hq => wk.mem_append_r(p, List.append(&2, U32, b, List.append(&2, U32, q, List.append(&2, U32, a, r))), c,
              wk.mem_append_r(b, List.append(&2, U32, q, List.append(&2, U32, a, r)), c,
                wk.mem_append_l(q, List.append(&2, U32, a, r), c, hq))),
            h4 => (
              +s4 = Equal.trans(Bool, Bool.or(K.Mem(b, c), K.Mem(r, c)), K.Mem(List.append(&2, U32, b, r), c), True{},
                Equal.sym(Bool, K.Mem(List.append(&2, U32, b, r), c), Bool.or(K.Mem(b, c), K.Mem(r, c)), wk.mem_append(b, r, c)), h4)
              wk.or_elim(K.Mem(b, c), K.Mem(r, c),
                {K.Mem(List.append(&2, U32, p, List.append(&2, U32, b, List.append(&2, U32, q, List.append(&2, U32, a, r)))), c) == True{} : Bool}, s4,
                hb => wk.mem_append_r(p, List.append(&2, U32, b, List.append(&2, U32, q, List.append(&2, U32, a, r))), c,
                  wk.mem_append_l(b, List.append(&2, U32, q, List.append(&2, U32, a, r)), c, hb)),
                hr => wk.mem_append_r(p, List.append(&2, U32, b, List.append(&2, U32, q, List.append(&2, U32, a, r))), c,
                  wk.mem_append_r(b, List.append(&2, U32, q, List.append(&2, U32, a, r)), c,
                    wk.mem_append_r(q, List.append(&2, U32, a, r), c, wk.mem_append_r(a, r, c, hr)))))))))))

def wk.cov_go_swap4(cs: List<&2, U32>, +m: Cr.Cir.Cells,
  +p: List<&2, U32>, +a: List<&2, U32>, +q: List<&2, U32>, +b: List<&2, U32>, +r: List<&2, U32>,
  +hcg: {Hp.Cov.go(cs, m, List.append(&2, U32, p, List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r))))) == True{} : Bool}) ->
  {Hp.Cov.go(cs, m, List.append(&2, U32, p, List.append(&2, U32, b, List.append(&2, U32, q, List.append(&2, U32, a, r))))) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +hs1 = List.append(&2, U32, p, List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r))))
      +hs2 = List.append(&2, U32, p, List.append(&2, U32, b, List.append(&2, U32, q, List.append(&2, U32, a, r))))
      +a1 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs1, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, hs1), hcg)
      +hr = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs1, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, hs1), hcg)
      +ab = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs1, c)), Hp.V.st.ok(m, c), a1)
      +hst = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs1, c)), Hp.V.st.ok(m, c), a1)
      +hnb = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs1, c), ab)
      +hor = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs1, c), ab)
      +hor2 = wk.or_elim(Hp.Fl(m, c, Mc.F.static()), K.Mem(hs1, c), {Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs2, c) == True{} : Bool}, hor,
        hs => K.bool.or_l(Hp.Fl(m, c, Mc.F.static()), K.Mem(hs2, c), hs),
        hm => K.bool.or_r(Hp.Fl(m, c, Mc.F.static()), K.Mem(hs2, c), wk.mem_swap4(p, a, q, b, r, c, hm)))
      K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs2, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, hs2),
        K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs2, c)), Hp.V.st.ok(m, c),
          K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs2, c), hnb, hor2), hst),
        wk.cov_go_swap4(rest, m, p, a, q, b, r, hr))

def wk.all_in_swap4(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +p: List<&2, U32>, +a: List<&2, U32>, +q: List<&2, U32>, +b: List<&2, U32>, +r: List<&2, U32>,
  +hin: {Hp.V.all.in(List.append(&2, U32, p, List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r)))), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(List.append(&2, U32, p, List.append(&2, U32, b, List.append(&2, U32, q, List.append(&2, U32, a, r)))), x, st, L) == True{} : Bool}:
  +s1 = Equal.trans(Bool, Bool.and(Hp.V.all.in(p, x, st, L), Hp.V.all.in(List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r))), x, st, L)),
    Hp.V.all.in(List.append(&2, U32, p, List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r)))), x, st, L), True{},
    Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, p, List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r)))), x, st, L),
      Bool.and(Hp.V.all.in(p, x, st, L), Hp.V.all.in(List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r))), x, st, L)),
      wk.all_in_append(p, List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r))), x, st, L)), hin)
  +hp = K.bool.and_l(Hp.V.all.in(p, x, st, L), Hp.V.all.in(List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r))), x, st, L), s1)
  +h2 = K.bool.and_r(Hp.V.all.in(p, x, st, L), Hp.V.all.in(List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r))), x, st, L), s1)
  +s2 = Equal.trans(Bool, Bool.and(Hp.V.all.in(a, x, st, L), Hp.V.all.in(List.append(&2, U32, q, List.append(&2, U32, b, r)), x, st, L)),
    Hp.V.all.in(List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r))), x, st, L), True{},
    Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, a, List.append(&2, U32, q, List.append(&2, U32, b, r))), x, st, L),
      Bool.and(Hp.V.all.in(a, x, st, L), Hp.V.all.in(List.append(&2, U32, q, List.append(&2, U32, b, r)), x, st, L)),
      wk.all_in_append(a, List.append(&2, U32, q, List.append(&2, U32, b, r)), x, st, L)), h2)
  +ha = K.bool.and_l(Hp.V.all.in(a, x, st, L), Hp.V.all.in(List.append(&2, U32, q, List.append(&2, U32, b, r)), x, st, L), s2)
  +h3 = K.bool.and_r(Hp.V.all.in(a, x, st, L), Hp.V.all.in(List.append(&2, U32, q, List.append(&2, U32, b, r)), x, st, L), s2)
  +s3 = Equal.trans(Bool, Bool.and(Hp.V.all.in(q, x, st, L), Hp.V.all.in(List.append(&2, U32, b, r), x, st, L)),
    Hp.V.all.in(List.append(&2, U32, q, List.append(&2, U32, b, r)), x, st, L), True{},
    Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, q, List.append(&2, U32, b, r)), x, st, L),
      Bool.and(Hp.V.all.in(q, x, st, L), Hp.V.all.in(List.append(&2, U32, b, r), x, st, L)),
      wk.all_in_append(q, List.append(&2, U32, b, r), x, st, L)), h3)
  +hq = K.bool.and_l(Hp.V.all.in(q, x, st, L), Hp.V.all.in(List.append(&2, U32, b, r), x, st, L), s3)
  +h4 = K.bool.and_r(Hp.V.all.in(q, x, st, L), Hp.V.all.in(List.append(&2, U32, b, r), x, st, L), s3)
  +s4 = Equal.trans(Bool, Bool.and(Hp.V.all.in(b, x, st, L), Hp.V.all.in(r, x, st, L)),
    Hp.V.all.in(List.append(&2, U32, b, r), x, st, L), True{},
    Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, b, r), x, st, L),
      Bool.and(Hp.V.all.in(b, x, st, L), Hp.V.all.in(r, x, st, L)), wk.all_in_append(b, r, x, st, L)), h4)
  +hb = K.bool.and_l(Hp.V.all.in(b, x, st, L), Hp.V.all.in(r, x, st, L), s4)
  +hr = K.bool.and_r(Hp.V.all.in(b, x, st, L), Hp.V.all.in(r, x, st, L), s4)
  +har = Equal.trans(Bool, Hp.V.all.in(List.append(&2, U32, a, r), x, st, L),
    Bool.and(Hp.V.all.in(a, x, st, L), Hp.V.all.in(r, x, st, L)), True{},
    wk.all_in_append(a, r, x, st, L), K.bool.and_i(Hp.V.all.in(a, x, st, L), Hp.V.all.in(r, x, st, L), ha, hr))
  +hqar = Equal.trans(Bool, Hp.V.all.in(List.append(&2, U32, q, List.append(&2, U32, a, r)), x, st, L),
    Bool.and(Hp.V.all.in(q, x, st, L), Hp.V.all.in(List.append(&2, U32, a, r), x, st, L)), True{},
    wk.all_in_append(q, List.append(&2, U32, a, r), x, st, L), K.bool.and_i(Hp.V.all.in(q, x, st, L), Hp.V.all.in(List.append(&2, U32, a, r), x, st, L), hq, har))
  +hbqar = Equal.trans(Bool, Hp.V.all.in(List.append(&2, U32, b, List.append(&2, U32, q, List.append(&2, U32, a, r))), x, st, L),
    Bool.and(Hp.V.all.in(b, x, st, L), Hp.V.all.in(List.append(&2, U32, q, List.append(&2, U32, a, r)), x, st, L)), True{},
    wk.all_in_append(b, List.append(&2, U32, q, List.append(&2, U32, a, r)), x, st, L),
    K.bool.and_i(Hp.V.all.in(b, x, st, L), Hp.V.all.in(List.append(&2, U32, q, List.append(&2, U32, a, r)), x, st, L), hb, hqar))
  Equal.trans(Bool, Hp.V.all.in(List.append(&2, U32, p, List.append(&2, U32, b, List.append(&2, U32, q, List.append(&2, U32, a, r)))), x, st, L),
    Bool.and(Hp.V.all.in(p, x, st, L), Hp.V.all.in(List.append(&2, U32, b, List.append(&2, U32, q, List.append(&2, U32, a, r))), x, st, L)), True{},
    wk.all_in_append(p, List.append(&2, U32, b, List.append(&2, U32, q, List.append(&2, U32, a, r))), x, st, L),
    K.bool.and_i(Hp.V.all.in(p, x, st, L), Hp.V.all.in(List.append(&2, U32, b, List.append(&2, U32, q, List.append(&2, U32, a, r))), x, st, L), hp, hbqar))

def wk.cov_go_prepend(cs: List<&2, U32>, +m: Cr.Cir.Cells, +xs: List<&2, U32>, +hs: List<&2, U32>,
  +hcg: {Hp.Cov.go(cs, m, hs) == True{} : Bool}) -> {Hp.Cov.go(cs, m, List.append(&2, U32, xs, hs)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, rest}:
      +hs2 = List.append(&2, U32, xs, hs)
      +a1 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, hs), hcg)
      +hr = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, hs), hcg)
      +ab = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)), Hp.V.st.ok(m, c), a1)
      +hst = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)), Hp.V.st.ok(m, c), a1)
      +hnb = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c), ab)
      +hor = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c), ab)
      +hor2 = wk.or_elim(Hp.Fl(m, c, Mc.F.static()), K.Mem(hs, c), {Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs2, c) == True{} : Bool}, hor,
        hs1 => K.bool.or_l(Hp.Fl(m, c, Mc.F.static()), K.Mem(hs2, c), hs1),
        hm => K.bool.or_r(Hp.Fl(m, c, Mc.F.static()), K.Mem(hs2, c), wk.mem_append_r(xs, hs, c, hm)))
      K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs2, c)) && Hp.V.st.ok(m, c),
        Hp.Cov.go(rest, m, hs2),
        K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs2, c)), Hp.V.st.ok(m, c),
          K.bool.and_i(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs2, c), hnb, hor2), hst),
        wk.cov_go_prepend(rest, m, xs, hs, hr))

# In-place link move: M.st(1, ca, ce) moves the head argument cell ca from wargs to wenv
# --------------------------------------------------------------------------------------

def wk.h_move_arg.fin(+x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +ag: A.Ag, +xs: List<&2, A.Ag>,
  +hh: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, xs}}, chs}}) == True{} : Bool},
  +hroom2: {Hp.Room(x, Lg.St.store(st, 1n, ca, ce), L) == True{} : Bool},
  +hcnt2: {Hp.Cnt(Lg.St.cells(Lg.St.store(st, 1n, ca, ce)), L, rs) == True{} : Bool},
  +hclo2: {Hp.Clo(x, Lg.St.store(st, 1n, ca, ce), L) == True{} : Bool},
  +hrts2: {Hp.Rts(rs, x, Lg.St.store(st, 1n, ca, ce)) == True{} : Bool},
  +erts_c: {Hp.Rts.cells(rs, Lg.St.store(st, 1n, ca, ce)) == Hp.Rts.cells(rs, st) : List<&2, U32>},
  rfrs: {Hp.Frs(fs, x, Lg.St.store(st, 1n, ca, ce)) == True{} : Bool} &
    {Hp.Frs.cells(fs, Lg.St.store(st, 1n, ca, ce), Lg.St.reg(Lg.St.store(st, 1n, ca, ce), Mc.R.sp())) ==
      Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())) : List<&2, U32>},
  re: {Hp.Chs.go(e, x, Lg.St.store(st, 1n, ca, ce), ce) == True{} : Bool} &
    {Hp.Chs.nodes.go(e, Lg.St.cells(Lg.St.store(st, 1n, ca, ce)), ce) == Hp.Chs.nodes.go(e, Lg.St.cells(st), ce) : List<&2, U32>} &
    {Hp.Chs.cells.go(e, Lg.St.store(st, 1n, ca, ce), ce) == Hp.Chs.cells.go(e, st, ce) : List<&2, U32>},
  rxs: {Hp.Chs.go(xs, x, Lg.St.store(st, 1n, ca, ce), Hp.Fd(1n, Lg.St.cells(st), ca)) == True{} : Bool} &
    {Hp.Chs.nodes.go(xs, Lg.St.cells(Lg.St.store(st, 1n, ca, ce)), Hp.Fd(1n, Lg.St.cells(st), ca)) ==
      Hp.Chs.nodes.go(xs, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), ca)) : List<&2, U32>} &
    {Hp.Chs.cells.go(xs, Lg.St.store(st, 1n, ca, ce), Hp.Fd(1n, Lg.St.cells(st), ca)) ==
      Hp.Chs.cells.go(xs, st, Hp.Fd(1n, Lg.St.cells(st), ca)) : List<&2, U32>},
  rchs: {Hp.Chs.all(chs, x, Lg.St.store(st, 1n, ca, ce)) == True{} : Bool} &
    {Hp.Chs.nodes(chs, Lg.St.cells(Lg.St.store(st, 1n, ca, ce))) == Hp.Chs.nodes(chs, Lg.St.cells(st)) : List<&2, U32>} &
    {Hp.Chs.cells(chs, Lg.St.store(st, 1n, ca, ce)) == Hp.Chs.cells(chs, st) : List<&2, U32>},
  +hca_p6: {Hp.V.own(x, Lg.St.store(st, 1n, ca, ce), ca) &&
    Cr.Cir.is_cell(ca, Lg.St.image(Lg.St.store(st, 1n, ca, ce)), Lg.St.first(Lg.St.store(st, 1n, ca, ce)), Lg.St.next(Lg.St.store(st, 1n, ca, ce))) &&
    Bool.not(Hp.Fl(Lg.St.cells(Lg.St.store(st, 1n, ca, ce)), ca, Mc.F.static())) &&
    U32.is_eq(Hp.Tg(Lg.St.cells(Lg.St.store(st, 1n, ca, ce)), ca), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(Lg.St.cells(Lg.St.store(st, 1n, ca, ce)), ca), Mc.Img.quan(Hp.V.ag.q(ag))) &&
    Hp.V.beq(Hp.Fl(Lg.St.cells(Lg.St.store(st, 1n, ca, ce)), ca, Mc.F.known()), Hp.V.ag.k(ag)) == True{} : Bool},
  +hca_h2: {Hp.V.held.at(x, Lg.St.store(st, 1n, ca, ce), Hp.Fd(2n, Lg.St.cells(Lg.St.store(st, 1n, ca, ce)), ca), 0n, Hp.V.ag.t(ag)) == True{} : Bool},
  +eca_cp: {Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(Lg.St.store(st, 1n, ca, ce)), ca), Lg.St.store(st, 1n, ca, ce)) ==
    Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), ca), st) : List<&2, U32>}) ->
  {Hp.H(x, Lg.St.store(st, 1n, ca, ce), L, rs, fs,
    Con{Hp.Ch{ca, Con{ag, e}}, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st), ca), xs}, chs}}) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      match rfrs:
        case (+hfrs2, efrs_c):
          match re:
            case (+he_g, (+he_n, he_c)):
              match rxs:
                case (+hxs_g, (+hxs_n, hxs_c)):
                  match rchs:
                    case (+hchs_g, (+hchs_n, hchs_c)):
                      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
                      +s2 = Lg.St.store(s0, 1n, ca, ce)
                      +m2 = Cr.Cir.Cells.set(cells, ca, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(cells, ca), ce))
                      +ca_nxt = Hp.Fd(1n, cells, ca)
                      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, xs}}, chs}} : List<&2, Hp.Ch>}
                      +chs2 = {Con{Hp.Ch{ca, Con{ag, e}}, Con{Hp.Ch{ca_nxt, xs}, chs}} : List<&2, Hp.Ch>}
                      +ef1_ca = wk.fd_store_same(cells, 1n, ca, ce, 1n, {==}, {==})
                      +he_g2 = Equal.trans(Bool, Hp.Chs.go(e, x, s2, Hp.Fd(1n, m2, ca)), Hp.Chs.go(e, x, s2, ce), True{},
                        Equal.cong(U32, Bool, z => Hp.Chs.go(e, x, s2, z), Hp.Fd(1n, m2, ca), ce, ef1_ca), he_g)
                      +hca_p7 = K.bool.and_i(Hp.V.own(x, s2, ca) && Cr.Cir.is_cell(ca, image, first, next) &&
                          Bool.not(Hp.Fl(m2, ca, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, ca), Mc.K.arg()) &&
                          U32.is_eq(Hp.Qn(m2, ca), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m2, ca, Mc.F.known()), Hp.V.ag.k(ag)),
                        Hp.V.held.at(x, s2, Hp.Fd(2n, m2, ca), 0n, Hp.V.ag.t(ag)), hca_p6, hca_h2)
                      +hgo_e2 = K.bool.and_i(Hp.V.own(x, s2, ca) && Cr.Cir.is_cell(ca, image, first, next) &&
                          Bool.not(Hp.Fl(m2, ca, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, ca), Mc.K.arg()) &&
                          U32.is_eq(Hp.Qn(m2, ca), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m2, ca, Mc.F.known()), Hp.V.ag.k(ag)) &&
                          Hp.V.held.at(x, s2, Hp.Fd(2n, m2, ca), 0n, Hp.V.ag.t(ag)),
                        Hp.Chs.go(e, x, s2, Hp.Fd(1n, m2, ca)), hca_p7, he_g2)
                      +hall2 = K.bool.and_i(Hp.Chs.go(Con{ag, e}, x, s2, ca), Hp.Chs.all(Con{Hp.Ch{ca_nxt, xs}, chs}, x, s2), hgo_e2,
                        K.bool.and_i(Hp.Chs.go(xs, x, s2, ca_nxt), Hp.Chs.all(chs, x, s2), hxs_g, hchs_g))
                      +hnd1 = K.bool.and_r(Hp.Chs.all(chs1, x, s0), Hp.V.nodup(Hp.Chs.nodes(chs1, cells)), wk.h_chs(x, s0, L, rs, fs, chs1, hh))
                      +hnd1_m = wk.nodup_move_front(Hp.Chs.nodes.go(e, cells, ce), ca,
                        List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells)), hnd1)
                      +e_n2 = Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{ca, z},
                        List.append(&2, U32, Hp.Chs.nodes.go(e, m2, Hp.Fd(1n, m2, ca)),
                          List.append(&2, U32, Hp.Chs.nodes.go(xs, m2, ca_nxt), Hp.Chs.nodes(chs, m2))),
                        List.append(&2, U32, Hp.Chs.nodes.go(e, cells, ce),
                          List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells))),
                        Equal.trans(List<&2, U32>,
                          List.append(&2, U32, Hp.Chs.nodes.go(e, m2, Hp.Fd(1n, m2, ca)),
                            List.append(&2, U32, Hp.Chs.nodes.go(xs, m2, ca_nxt), Hp.Chs.nodes(chs, m2))),
                          List.append(&2, U32, Hp.Chs.nodes.go(e, cells, ce),
                            List.append(&2, U32, Hp.Chs.nodes.go(xs, m2, ca_nxt), Hp.Chs.nodes(chs, m2))),
                          List.append(&2, U32, Hp.Chs.nodes.go(e, cells, ce),
                            List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells))),
                          Equal.cong(List<&2, U32>, List<&2, U32>,
                            z => List.append(&2, U32, z, List.append(&2, U32, Hp.Chs.nodes.go(xs, m2, ca_nxt), Hp.Chs.nodes(chs, m2))),
                            Hp.Chs.nodes.go(e, m2, Hp.Fd(1n, m2, ca)), Hp.Chs.nodes.go(e, cells, ce),
                            Equal.trans(List<&2, U32>, Hp.Chs.nodes.go(e, m2, Hp.Fd(1n, m2, ca)), Hp.Chs.nodes.go(e, m2, ce), Hp.Chs.nodes.go(e, cells, ce),
                              Equal.cong(U32, List<&2, U32>, z => Hp.Chs.nodes.go(e, m2, z), Hp.Fd(1n, m2, ca), ce, ef1_ca), he_n)),
                          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.nodes.go(e, cells, ce), z),
                            List.append(&2, U32, Hp.Chs.nodes.go(xs, m2, ca_nxt), Hp.Chs.nodes(chs, m2)),
                            List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells)),
                            Equal.trans(List<&2, U32>,
                              List.append(&2, U32, Hp.Chs.nodes.go(xs, m2, ca_nxt), Hp.Chs.nodes(chs, m2)),
                              List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, m2)),
                              List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells)),
                              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.nodes(chs, m2)),
                                Hp.Chs.nodes.go(xs, m2, ca_nxt), Hp.Chs.nodes.go(xs, cells, ca_nxt), hxs_n),
                              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), z),
                                Hp.Chs.nodes(chs, m2), Hp.Chs.nodes(chs, cells), hchs_n)))))
                      +hnd2 = Equal.trans(Bool, Hp.V.nodup(Hp.Chs.nodes(chs2, m2)),
                        Hp.V.nodup(Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(e, cells, ce),
                          List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells)))}), True{},
                        Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), Hp.Chs.nodes(chs2, m2),
                          Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(e, cells, ce),
                            List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells)))}, e_n2), hnd1_m)
                      +hchs2 = K.bool.and_i(Hp.Chs.all(chs2, x, s2), Hp.V.nodup(Hp.Chs.nodes(chs2, m2)), hall2, hnd2)
                      +p_list = List.append(&2, U32, Hp.Rts.cells(rs, s0), Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())))
                      +a_list = Hp.Chs.cells.go(e, s0, ce)
                      +b_list = {Con{ca, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0)} : List<&2, U32>}
                      +r_list = List.append(&2, U32, Hp.Chs.cells.go(xs, s0, ca_nxt), Hp.Chs.cells(chs, s0))
                      +eh1 = Equal.trans(List<&2, U32>, Hp.V.held(s0, rs, fs, chs1),
                        List.append(&2, U32, p_list, Hp.Chs.cells(chs1, s0)),
                        List.append(&2, U32, p_list, List.append(&2, U32, a_list, List.append(&2, U32, [], List.append(&2, U32, b_list, r_list)))),
                        Equal.sym(List<&2, U32>, List.append(&2, U32, p_list, Hp.Chs.cells(chs1, s0)), Hp.V.held(s0, rs, fs, chs1),
                          wk.append_assoc(U32, Hp.Rts.cells(rs, s0), Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs1, s0))),
                        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, p_list, List.append(&2, U32, a_list, z)),
                          List.append(&2, U32, Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), Hp.Chs.cells.go(xs, s0, ca_nxt))},
                            Hp.Chs.cells(chs, s0)),
                          List.append(&2, U32, b_list, r_list),
                          Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{ca, z},
                            List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), Hp.Chs.cells.go(xs, s0, ca_nxt)),
                              Hp.Chs.cells(chs, s0)),
                            List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), r_list),
                            wk.append_assoc(U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), Hp.Chs.cells.go(xs, s0, ca_nxt), Hp.Chs.cells(chs, s0)))))
                      +echs2_c = Equal.trans(List<&2, U32>, Hp.Chs.cells(chs2, s2),
                        List.append(&2, U32, Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), a_list)}, r_list),
                        List.append(&2, U32, b_list, List.append(&2, U32, a_list, r_list)),
                        Equal.trans(List<&2, U32>, Hp.Chs.cells(chs2, s2),
                          List.append(&2, U32, Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), a_list)},
                            List.append(&2, U32, Hp.Chs.cells.go(xs, s2, ca_nxt), Hp.Chs.cells(chs, s2))),
                          List.append(&2, U32, Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), a_list)}, r_list),
                          Equal.cong(List<&2, U32>, List<&2, U32>,
                            z => List.append(&2, U32, Con{ca, z}, List.append(&2, U32, Hp.Chs.cells.go(xs, s2, ca_nxt), Hp.Chs.cells(chs, s2))),
                            List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, ca), s2), Hp.Chs.cells.go(e, s2, Hp.Fd(1n, m2, ca))),
                            List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), a_list),
                            Equal.trans(List<&2, U32>,
                              List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, ca), s2), Hp.Chs.cells.go(e, s2, Hp.Fd(1n, m2, ca))),
                              List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), Hp.Chs.cells.go(e, s2, Hp.Fd(1n, m2, ca))),
                              List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), a_list),
                              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.cells.go(e, s2, Hp.Fd(1n, m2, ca))),
                                Hp.V.cells.ptrs(Hp.Ptrs(m2, ca), s2), Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), eca_cp),
                              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), z),
                                Hp.Chs.cells.go(e, s2, Hp.Fd(1n, m2, ca)), a_list,
                                Equal.trans(List<&2, U32>, Hp.Chs.cells.go(e, s2, Hp.Fd(1n, m2, ca)), Hp.Chs.cells.go(e, s2, ce), a_list,
                                  Equal.cong(U32, List<&2, U32>, z => Hp.Chs.cells.go(e, s2, z), Hp.Fd(1n, m2, ca), ce, ef1_ca), he_c)))),
                          Equal.cong(List<&2, U32>, List<&2, U32>,
                            z => List.append(&2, U32, Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), a_list)}, z),
                            List.append(&2, U32, Hp.Chs.cells.go(xs, s2, ca_nxt), Hp.Chs.cells(chs, s2)), r_list,
                            Equal.trans(List<&2, U32>,
                              List.append(&2, U32, Hp.Chs.cells.go(xs, s2, ca_nxt), Hp.Chs.cells(chs, s2)),
                              List.append(&2, U32, Hp.Chs.cells.go(xs, s0, ca_nxt), Hp.Chs.cells(chs, s2)), r_list,
                              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.cells(chs, s2)),
                                Hp.Chs.cells.go(xs, s2, ca_nxt), Hp.Chs.cells.go(xs, s0, ca_nxt), hxs_c),
                              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.cells.go(xs, s0, ca_nxt), z),
                                Hp.Chs.cells(chs, s2), Hp.Chs.cells(chs, s0), hchs_c)))),
                        Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{ca, z},
                          List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), a_list), r_list),
                          List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), List.append(&2, U32, a_list, r_list)),
                          wk.append_assoc(U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), a_list, r_list)))
                      +eh2 = Equal.trans(List<&2, U32>, Hp.V.held(s2, rs, fs, chs2),
                        List.append(&2, U32, p_list, Hp.Chs.cells(chs2, s2)),
                        List.append(&2, U32, p_list, List.append(&2, U32, b_list, List.append(&2, U32, [], List.append(&2, U32, a_list, r_list)))),
                        Equal.trans(List<&2, U32>, Hp.V.held(s2, rs, fs, chs2),
                          List.append(&2, U32, Hp.Rts.cells(rs, s0), List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs2, s2))),
                          List.append(&2, U32, p_list, Hp.Chs.cells(chs2, s2)),
                          Equal.trans(List<&2, U32>, Hp.V.held(s2, rs, fs, chs2),
                            List.append(&2, U32, Hp.Rts.cells(rs, s0), List.append(&2, U32, Hp.Frs.cells(fs, s2, Lg.St.reg(s2, Mc.R.sp())), Hp.Chs.cells(chs2, s2))),
                            List.append(&2, U32, Hp.Rts.cells(rs, s0), List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs2, s2))),
                            Equal.cong(List<&2, U32>, List<&2, U32>,
                              z => List.append(&2, U32, z, List.append(&2, U32, Hp.Frs.cells(fs, s2, Lg.St.reg(s2, Mc.R.sp())), Hp.Chs.cells(chs2, s2))),
                              Hp.Rts.cells(rs, s2), Hp.Rts.cells(rs, s0), erts_c),
                            Equal.cong(List<&2, U32>, List<&2, U32>,
                              z => List.append(&2, U32, Hp.Rts.cells(rs, s0), List.append(&2, U32, z, Hp.Chs.cells(chs2, s2))),
                              Hp.Frs.cells(fs, s2, Lg.St.reg(s2, Mc.R.sp())), Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), efrs_c)),
                          Equal.sym(List<&2, U32>, List.append(&2, U32, p_list, Hp.Chs.cells(chs2, s2)),
                            List.append(&2, U32, Hp.Rts.cells(rs, s0), List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs2, s2))),
                            wk.append_assoc(U32, Hp.Rts.cells(rs, s0), Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs2, s2)))),
                        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, p_list, z),
                          Hp.Chs.cells(chs2, s2), List.append(&2, U32, b_list, List.append(&2, U32, a_list, r_list)), echs2_c))
                      +hcov1 = wk.h_cov(x, s0, L, rs, fs, chs1, hh)
                      +hcov1_l = K.bool.and_l(Hp.Cov.go(L, cells, Hp.V.held(s0, rs, fs, chs1)) && Hp.V.all.in(Hp.V.held(s0, rs, fs, chs1), x, s0, L),
                        Nat.is_le(Hp.V.stat(L, cells), 6144n), hcov1)
                      +hstat1 = K.bool.and_r(Hp.Cov.go(L, cells, Hp.V.held(s0, rs, fs, chs1)) && Hp.V.all.in(Hp.V.held(s0, rs, fs, chs1), x, s0, L),
                        Nat.is_le(Hp.V.stat(L, cells), 6144n), hcov1)
                      +hcg1 = K.bool.and_l(Hp.Cov.go(L, cells, Hp.V.held(s0, rs, fs, chs1)), Hp.V.all.in(Hp.V.held(s0, rs, fs, chs1), x, s0, L), hcov1_l)
                      +hain1 = K.bool.and_r(Hp.Cov.go(L, cells, Hp.V.held(s0, rs, fs, chs1)), Hp.V.all.in(Hp.V.held(s0, rs, fs, chs1), x, s0, L), hcov1_l)
                      +hcg1_p = Equal.trans(Bool,
                        Hp.Cov.go(L, cells, List.append(&2, U32, p_list, List.append(&2, U32, a_list, List.append(&2, U32, [], List.append(&2, U32, b_list, r_list))))),
                        Hp.Cov.go(L, cells, Hp.V.held(s0, rs, fs, chs1)), True{},
                        Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(L, cells, z),
                          List.append(&2, U32, p_list, List.append(&2, U32, a_list, List.append(&2, U32, [], List.append(&2, U32, b_list, r_list)))),
                          Hp.V.held(s0, rs, fs, chs1),
                          Equal.sym(List<&2, U32>, Hp.V.held(s0, rs, fs, chs1),
                            List.append(&2, U32, p_list, List.append(&2, U32, a_list, List.append(&2, U32, [], List.append(&2, U32, b_list, r_list)))), eh1)), hcg1)
                      +hcg2_a = wk.cov_go_store_same_hs(L, cells,
                        List.append(&2, U32, p_list, List.append(&2, U32, b_list, List.append(&2, U32, [], List.append(&2, U32, a_list, r_list)))),
                        1n, ca, ce, {==}, {==}, {==}, wk.cov_go_swap4(L, cells, p_list, a_list, [], b_list, r_list, hcg1_p))
                      +hcg2 = Equal.trans(Bool, Hp.Cov.go(L, m2, Hp.V.held(s2, rs, fs, chs2)),
                        Hp.Cov.go(L, m2, List.append(&2, U32, p_list, List.append(&2, U32, b_list, List.append(&2, U32, [], List.append(&2, U32, a_list, r_list))))), True{},
                        Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(L, m2, z), Hp.V.held(s2, rs, fs, chs2),
                          List.append(&2, U32, p_list, List.append(&2, U32, b_list, List.append(&2, U32, [], List.append(&2, U32, a_list, r_list)))), eh2), hcg2_a)
                      +hain1_p = Equal.trans(Bool,
                        Hp.V.all.in(List.append(&2, U32, p_list, List.append(&2, U32, a_list, List.append(&2, U32, [], List.append(&2, U32, b_list, r_list)))), x, s0, L),
                        Hp.V.all.in(Hp.V.held(s0, rs, fs, chs1), x, s0, L), True{},
                        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s0, L),
                          List.append(&2, U32, p_list, List.append(&2, U32, a_list, List.append(&2, U32, [], List.append(&2, U32, b_list, r_list)))),
                          Hp.V.held(s0, rs, fs, chs1),
                          Equal.sym(List<&2, U32>, Hp.V.held(s0, rs, fs, chs1),
                            List.append(&2, U32, p_list, List.append(&2, U32, a_list, List.append(&2, U32, [], List.append(&2, U32, b_list, r_list)))), eh1)), hain1)
                      +hain2_a = Equal.trans(Bool,
                        Hp.V.all.in(List.append(&2, U32, p_list, List.append(&2, U32, b_list, List.append(&2, U32, [], List.append(&2, U32, a_list, r_list)))), x, s2, L),
                        Hp.V.all.in(List.append(&2, U32, p_list, List.append(&2, U32, b_list, List.append(&2, U32, [], List.append(&2, U32, a_list, r_list)))), x, s0, L), True{},
                        wk.all_in_store_non0(List.append(&2, U32, p_list, List.append(&2, U32, b_list, List.append(&2, U32, [], List.append(&2, U32, a_list, r_list)))),
                          x, s0, L, 1n, ca, ce, {==}, {==}),
                        wk.all_in_swap4(x, s0, L, p_list, a_list, [], b_list, r_list, hain1_p))
                      +hain2 = Equal.trans(Bool, Hp.V.all.in(Hp.V.held(s2, rs, fs, chs2), x, s2, L),
                        Hp.V.all.in(List.append(&2, U32, p_list, List.append(&2, U32, b_list, List.append(&2, U32, [], List.append(&2, U32, a_list, r_list)))), x, s2, L), True{},
                        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s2, L), Hp.V.held(s2, rs, fs, chs2),
                          List.append(&2, U32, p_list, List.append(&2, U32, b_list, List.append(&2, U32, [], List.append(&2, U32, a_list, r_list)))), eh2), hain2_a)
                      +hstat2 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(L, m2), 6144n), Nat.is_le(Hp.V.stat(L, cells), 6144n), True{},
                        Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(L, m2), Hp.V.stat(L, cells),
                          wk.v_stat_store_non0(L, cells, 1n, ca, ce, {==}, {==})), hstat1)
                      +hcov2 = K.bool.and_i(Hp.Cov.go(L, m2, Hp.V.held(s2, rs, fs, chs2)) && Hp.V.all.in(Hp.V.held(s2, rs, fs, chs2), x, s2, L),
                        Nat.is_le(Hp.V.stat(L, m2), 6144n),
                        K.bool.and_i(Hp.Cov.go(L, m2, Hp.V.held(s2, rs, fs, chs2)), Hp.V.all.in(Hp.V.held(s2, rs, fs, chs2), x, s2, L), hcg2, hain2), hstat2)
                      wk.h_mk(x, s2, L, rs, fs, chs2, hroom2, hcnt2, hclo2, hrts2, hfrs2, hchs2, hcov2)

def wk.h_move_arg(+x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +ag: A.Ag, +xs: List<&2, A.Ag>,
  +hh: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, xs}}, chs}}) == True{} : Bool}) ->
  {Hp.H(x, Lg.St.store(st, 1n, ca, ce), L, rs, fs,
    Con{Hp.Ch{ca, Con{ag, e}}, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st), ca), xs}, chs}}) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +s2 = Lg.St.store(s0, 1n, ca, ce)
      +m2 = Cr.Cir.Cells.set(cells, ca, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(cells, ca), ce))
      +chs1 = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, xs}}, chs}} : List<&2, Hp.Ch>}
      +hchs = wk.h_chs(x, s0, L, rs, fs, chs1, hh)
      +hall = K.bool.and_l(Hp.Chs.all(chs1, x, s0), Hp.V.nodup(Hp.Chs.nodes(chs1, cells)), hchs)
      +hnd = K.bool.and_r(Hp.Chs.all(chs1, x, s0), Hp.V.nodup(Hp.Chs.nodes(chs1, cells)), hchs)
      +hgo_e = K.bool.and_l(Hp.Chs.go(e, x, s0, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, xs}}, chs}, x, s0), hall)
      +hall_a = K.bool.and_r(Hp.Chs.go(e, x, s0, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, xs}}, chs}, x, s0), hall)
      +hgo_ca = K.bool.and_l(Hp.Chs.go(Con{ag, xs}, x, s0, ca), Hp.Chs.all(chs, x, s0), hall_a)
      +hall_r = K.bool.and_r(Hp.Chs.go(Con{ag, xs}, x, s0, ca), Hp.Chs.all(chs, x, s0), hall_a)
      +hca_own = wk.chs_con_own(x, s0, ag, xs, ca, hgo_ca)
      +hca_nst = wk.chs_con_nst(x, s0, ag, xs, ca, hgo_ca)
      +hca_tg = wk.chs_con_tg(x, s0, ag, xs, ca, hgo_ca)
      +hca_p6 = wk.chs_con_p6(x, s0, ag, xs, ca, hgo_ca)
      +hca_held = wk.chs_con_held(x, s0, ag, xs, ca, hgo_ca)
      +hgo_xs = wk.chs_con_rest(x, s0, ag, xs, ca, hgo_ca)
      +hchs_in = wk.chs_cells_in(x, s0, L, rs, fs, chs1, hh)
      +hchs_in1 = Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Chs.cells.go(e, s0, ce), x, s0, L),
          Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ca, Con{ag, xs}}, chs}, s0), x, s0, L)),
        Hp.V.all.in(Hp.Chs.cells(chs1, s0), x, s0, L), True{},
        Equal.sym(Bool, Hp.V.all.in(Hp.Chs.cells(chs1, s0), x, s0, L),
          Bool.and(Hp.V.all.in(Hp.Chs.cells.go(e, s0, ce), x, s0, L),
            Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ca, Con{ag, xs}}, chs}, s0), x, s0, L)),
          wk.all_in_append(Hp.Chs.cells.go(e, s0, ce), Hp.Chs.cells(Con{Hp.Ch{ca, Con{ag, xs}}, chs}, s0), x, s0, L)), hchs_in)
      +he_in = K.bool.and_l(Hp.V.all.in(Hp.Chs.cells.go(e, s0, ce), x, s0, L),
        Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ca, Con{ag, xs}}, chs}, s0), x, s0, L), hchs_in1)
      +ha_in = K.bool.and_r(Hp.V.all.in(Hp.Chs.cells.go(e, s0, ce), x, s0, L),
        Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ca, Con{ag, xs}}, chs}, s0), x, s0, L), hchs_in1)
      +ha_in1 = Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Chs.cells.go(Con{ag, xs}, s0, ca), x, s0, L), Hp.V.all.in(Hp.Chs.cells(chs, s0), x, s0, L)),
        Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ca, Con{ag, xs}}, chs}, s0), x, s0, L), True{},
        Equal.sym(Bool, Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ca, Con{ag, xs}}, chs}, s0), x, s0, L),
          Bool.and(Hp.V.all.in(Hp.Chs.cells.go(Con{ag, xs}, s0, ca), x, s0, L), Hp.V.all.in(Hp.Chs.cells(chs, s0), x, s0, L)),
          wk.all_in_append(Hp.Chs.cells.go(Con{ag, xs}, s0, ca), Hp.Chs.cells(chs, s0), x, s0, L)), ha_in)
      +hca_in = K.bool.and_l(Hp.V.all.in(Hp.Chs.cells.go(Con{ag, xs}, s0, ca), x, s0, L), Hp.V.all.in(Hp.Chs.cells(chs, s0), x, s0, L), ha_in1)
      +hr_in = K.bool.and_r(Hp.V.all.in(Hp.Chs.cells.go(Con{ag, xs}, s0, ca), x, s0, L), Hp.V.all.in(Hp.Chs.cells(chs, s0), x, s0, L), ha_in1)
      +hxs_in = wk.chs_con_rest_in(x, s0, L, ca, ag, xs, hca_in)
      +hmem_ca = wk.v_in_nonstatic_mem(x, s0, L, ca, wk.chs_con_c_in(x, s0, L, ca, ag, xs, hca_in), hca_nst)
      +hcg = wk.cov_go_of_h(x, s0, L, rs, fs, chs1, hh)
      +hca_nb = wk.cov_go_not_build(L, cells, Hp.V.held(s0, rs, fs, chs1), ca, hcg, hmem_ca)
      +hroom = wk.h_room(x, s0, L, rs, fs, chs1, hh)
      +hroom2 = wk.room_store_live(x, s0, L, 1n, ca, ce, hroom, hmem_ca, {==})
      +hnc_ca = {(%Equal.sym(U32, Hp.Tg(cells, ca), Mc.K.arg(), hca_tg) :
        {U32.is_lt(_, 19) && Bool.not(Hp.Fl(cells, ca, Mc.F.static())) && Bool.not(Hp.Fl(cells, ca, Mc.F.build())) == False{} : Bool}
        {==}) : {Hp.V.counted(cells, ca) == False{} : Bool}}
      +hcnt2 = wk.cnt_store1_noncounted(L, cells, L, rs, ca, ce, hnc_ca, wk.h_cnt(x, s0, L, rs, fs, chs1, hh))
      +hclo2 = wk.clo_store1(L, x, s0, L, ca, ce, wk.h_clo(x, s0, L, rs, fs, chs1, hh))
      +hrts = wk.h_rts(x, s0, L, rs, fs, chs1, hh)
      +hrts2 = wk.rts_store_ok(rs, x, s0, 1n, ca, ce, {==}, {==}, {==}, hrts)
      +erts_c = wk.rts_cells_store_eq(rs, x, s0, 1n, ca, ce, {==}, hrts)
      +ho_arg = {(%Equal.sym(U32, Hp.Tg(cells, ca), Mc.K.arg(), hca_tg) :
        {U32.is_lt(_, 19) || U32.is_eq(_, Mc.K.arg()) == True{} : Bool}
        {==}) : {U32.is_lt(Hp.Tg(cells, ca), 19) || U32.is_eq(Hp.Tg(cells, ca), Mc.K.arg()) == True{} : Bool}}
      +hnd_e = wk.nodup_not_mem_l(Hp.Chs.nodes.go(e, cells, ce), Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, Hp.Fd(1n, cells, ca)), Hp.Chs.nodes(chs, cells))},
        ca, hnd, K.bool.or_l(U32.is_eq(ca, ca), K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, Hp.Fd(1n, cells, ca)), Hp.Chs.nodes(chs, cells)), ca), wk.u32_eq_refl(ca)))
      +hnd_tail = wk.nodup_append_r(Hp.Chs.nodes.go(e, cells, ce),
        Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, Hp.Fd(1n, cells, ca)), Hp.Chs.nodes(chs, cells))}, hnd)
      +hnm_tail = K.bool.not_t(K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, Hp.Fd(1n, cells, ca)), Hp.Chs.nodes(chs, cells)), ca),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, Hp.Fd(1n, cells, ca)), Hp.Chs.nodes(chs, cells)), ca)),
          Hp.V.nodup(List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, Hp.Fd(1n, cells, ca)), Hp.Chs.nodes(chs, cells))), hnd_tail))
      +hnm_tail2 = Equal.trans(Bool, Bool.or(K.Mem(Hp.Chs.nodes.go(xs, cells, Hp.Fd(1n, cells, ca)), ca), K.Mem(Hp.Chs.nodes(chs, cells), ca)),
        K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, Hp.Fd(1n, cells, ca)), Hp.Chs.nodes(chs, cells)), ca), False{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, Hp.Fd(1n, cells, ca)), Hp.Chs.nodes(chs, cells)), ca),
          Bool.or(K.Mem(Hp.Chs.nodes.go(xs, cells, Hp.Fd(1n, cells, ca)), ca), K.Mem(Hp.Chs.nodes(chs, cells), ca)),
          wk.mem_append(Hp.Chs.nodes.go(xs, cells, Hp.Fd(1n, cells, ca)), Hp.Chs.nodes(chs, cells), ca)), hnm_tail)
      +hnm_xs = wk.or_fl(K.Mem(Hp.Chs.nodes.go(xs, cells, Hp.Fd(1n, cells, ca)), ca), K.Mem(Hp.Chs.nodes(chs, cells), ca), hnm_tail2)
      +hnm_chs = wk.or_fr(K.Mem(Hp.Chs.nodes.go(xs, cells, Hp.Fd(1n, cells, ca)), ca), K.Mem(Hp.Chs.nodes(chs, cells), ca), hnm_tail2)
      +ef0_ca = wk.fd_store_other_field(cells, 1n, ca, ce, 0n, ca, {==}, {==}, {==})
      +ef2_ca = wk.fd_store_other_field(cells, 1n, ca, ce, 2n, ca, {==}, {==}, {==})
      +hca_p6_2 = Equal.trans(Bool, Hp.V.own(x, s2, ca) && Cr.Cir.is_cell(ca, image, first, next) &&
          Bool.not(Hp.Fl(m2, ca, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, ca), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m2, ca), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(m2, ca, Mc.F.known()), Hp.V.ag.k(ag)),
        Hp.V.own(x, s0, ca) && Cr.Cir.is_cell(ca, image, first, next) &&
          Bool.not(Hp.Fl(cells, ca, Mc.F.static())) && U32.is_eq(Hp.Tg(cells, ca), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(cells, ca), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(cells, ca, Mc.F.known()), Hp.V.ag.k(ag)), True{},
        Equal.cong(U32, Bool, z => Hp.V.own(x, s0, ca) && Cr.Cir.is_cell(ca, image, first, next) &&
          Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) && U32.is_eq(U32.and(z, 63), Mc.K.arg()) &&
          U32.is_eq(U32.and(U32.shrn(z, 6n), 3), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(U32.is_ne(U32.and(z, Mc.F.known()), 0), Hp.V.ag.k(ag)),
          Hp.Fd(0n, m2, ca), Hp.Fd(0n, cells, ca), ef0_ca), hca_p6)
      +hca_h2 = Equal.trans(Bool, Hp.V.held.at(x, s2, Hp.Fd(2n, m2, ca), 0n, Hp.V.ag.t(ag)),
        Hp.V.held.at(x, s2, Hp.Fd(2n, cells, ca), 0n, Hp.V.ag.t(ag)), True{},
        Equal.cong(U32, Bool, z => Hp.V.held.at(x, s2, z, 0n, Hp.V.ag.t(ag)), Hp.Fd(2n, m2, ca), Hp.Fd(2n, cells, ca), ef2_ca),
        wk.held_at_store(x, s0, 1n, ca, ce, Hp.Fd(2n, cells, ca), 0n, Hp.V.ag.t(ag), hca_held, {==}))
      +eca_cp = wk.frame_cells_ptrs_1(s0, x, ca, 1n, ca, ce, 0n, Hp.V.ag.t(ag), hca_nb,
        Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(cells, ca), Mc.K.arg(), hca_tg), hca_held, {==}, wk.ptrs_store1(cells, ca, ce, ca))
      wk.h_move_arg.fin(x, s0, L, rs, fs, chs, ce, e, ca, ag, xs, hh, hroom2, hcnt2, hclo2, hrts2, erts_c,
        wk.frs_store_ok(x, s0, L, rs, fs, chs1, 1n, ca, ce, hh, ho_arg, {==}),
        wk.chs_go_store_disj(s0, e, x, L, Hp.V.held(s0, rs, fs, chs1), ce, 1n, ca, ce, {==}, hcg, he_in, hnd_e, hgo_e),
        wk.chs_go_store_disj(s0, xs, x, L, Hp.V.held(s0, rs, fs, chs1), Hp.Fd(1n, cells, ca), 1n, ca, ce, {==}, hcg, hxs_in, hnm_xs, hgo_xs),
        wk.chs_all_store_disj(s0, chs, x, L, Hp.V.held(s0, rs, fs, chs1), 1n, ca, ce, {==}, hcg, hr_in, hnm_chs, hall_r),
        hca_p6_2, hca_h2, eca_cp)

# --- Section 4 Part 4B-2: wk.inc_step, wk.prj_c2_bound, wk.h_prj_replace, wk.poison_ok ---

def wk.v_build_lt19(n: Nat, z: Bool, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan,
  r2: Nat -> Maybe<&2, Bk.Term>, r3: Nat -> Maybe<&2, Bk.Term>, r4: Nat -> Maybe<&2, Bk.Term>, +t: Bk.Term,
  +h: {Hp.V.keep(z, Hp.V.build(n, x, m, c, d, q, r2, r3, r4), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Nat.is_le(1n+n, 19n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n:
      {==}
    case 13n:
      {==}
    case 14n:
      {==}
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      {==}
    case 18n:
      {==}
    case 19n+k:
      match z:
        case True{}:
          wk.none_ne_some(Bk.Term, {Nat.is_le(1n+(19n+k), 19n) == True{} : Bool}, t, h)
        case False{}:
          wk.none_ne_some(Bk.Term, {Nat.is_le(1n+(19n+k), 19n) == True{} : Bool}, t, h)

def wk.v_tm_tag_lt19(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +et: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {U32.is_lt(Hp.Tg(m, c), 19) == True{} : Bool}:
  match g:
    case 0n:
      wk.none_ne_some(Bk.Term, {U32.is_lt(Hp.Tg(m, c), 19) == True{} : Bool}, t, et)
    case 1n++f:
      +hlt = wk.v_build_lt19(U32.to_nat(Hp.Tg(m, c)), U32.is_zero(c), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e),
        e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e), t, et)
      wk.u32_lt_of_nat(Hp.Tg(m, c), 19, wk.le_of_eq(1n+U32.to_nat(Hp.Tg(m, c)), 19n, hlt))

def wk.v_same_refl(+m: Cr.Cir.Cells, +c: U32) -> {Hp.V.same(m, m, c) == True{} : Bool}:
  K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)) &&
      U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
    U32.is_eq(Hp.Fd(4n, m, c), Hp.Fd(4n, m, c)),
    K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
      U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
      K.bool.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
        wk.u32_eq_refl(Hp.Fd(0n, m, c)), wk.u32_eq_refl(Hp.Fd(2n, m, c))),
      wk.u32_eq_refl(Hp.Fd(3n, m, c))),
    wk.u32_eq_refl(Hp.Fd(4n, m, c)))

def wk.agree_refl(cs: List<&2, U32>, +m: Cr.Cir.Cells) -> {Hp.Agree(cs, m, m) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.same(m, m, c), Hp.Agree(rest, m, m), wk.v_same_refl(m, c), wk.agree_refl(rest, m))

def wk.imgok_agree_go_refl(n: Nat, +c: U32, +m: Cr.Cir.Cells) -> {I.ImgOK.agree.go(n, c, m, m) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      K.bool.and_i(Hp.V.same(m, m, c), I.ImgOK.agree.go(j, U32.inc(c), m, m),
        wk.v_same_refl(m, c), wk.imgok_agree_go_refl(j, U32.inc(c), m))

def wk.imgok_agree_refl(+x: Hp.Cx, +m: Cr.Cir.Cells) -> {I.ImgOK.agree(x, m, m) == True{} : Bool}:
  K.bool.or_r(U32.is_lt(Hp.Cx.im(x), 15),
    I.ImgOK.agree.go(15n, 1, m, m) && I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m, m),
    K.bool.and_i(I.ImgOK.agree.go(15n, 1, m, m), I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m, m),
      wk.imgok_agree_go_refl(15n, 1, m), wk.imgok_agree_go_refl(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n), Mc.I.table(), m)))

def wk.agree_store1(cs: List<&2, U32>, +m: Cr.Cir.Cells, +o: U32, +v: U32) ->
  {Hp.Agree(cs, m, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, o), v))
      +e0 = wk.fd_store_other_field(m, 1n, o, v, 0n, c, {==}, {==}, {==})
      +e2 = wk.fd_store_other_field(m, 1n, o, v, 2n, c, {==}, {==}, {==})
      +e3 = wk.fd_store_other_field(m, 1n, o, v, 3n, c, {==}, {==}, {==})
      +e4 = wk.fd_store_other_field(m, 1n, o, v, 4n, c, {==}, {==}, {==})
      +hs = K.bool.and_i(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) &&
          U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)),
        K.bool.and_i(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
          U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)),
          K.bool.and_i(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
            Equal.trans(Bool, U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)), True{},
              Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(0n, m, c)), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0), wk.u32_eq_refl(Hp.Fd(0n, m, c))),
            Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)), True{},
              Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(2n, m, c)), Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2), wk.u32_eq_refl(Hp.Fd(2n, m, c)))),
          Equal.trans(Bool, U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)), True{},
            Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(3n, m, c)), Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), e3), wk.u32_eq_refl(Hp.Fd(3n, m, c)))),
        Equal.trans(Bool, U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), U32.is_eq(Hp.Fd(4n, m, c), Hp.Fd(4n, m, c)), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(4n, m, c)), Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), e4), wk.u32_eq_refl(Hp.Fd(4n, m, c))))
      K.bool.and_i(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2), hs, wk.agree_store1(rest, m, o, v))

def wk.part_mem_own.of(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hm: {K.Mem(L, c) == True{} : Bool},
  p: &F:List<&2, U32> -> {Hp.V.free(st) == Some{F} : Maybe<&2, List<&2, U32>>} &
    {Hp.V.nodup(List.append(&2, U32, L, F)) == True{} : Bool} &
    {Hp.V.all.own(List.append(&2, U32, L, F), x, st) == True{} : Bool} &
    {List.length(&2, U32, List.append(&2, U32, L, F)) == Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))) : Nat}) ->
  {Hp.V.own(x, st, c) == True{} : Bool}:
  match p:
    case (+F, (_, (_, (+hao, _)))):
      wk.all_own_mem(List.append(&2, U32, L, F), x, st, c, hao, wk.mem_append_l(L, F, c, hm))

def wk.part_mem_own(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hp: {Hp.Part(x, st, L) == True{} : Bool}, +hm: {K.Mem(L, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) == True{} : Bool}:
  wk.part_mem_own.of(x, st, L, c, hm, wk.part_of_some(Hp.V.free(st), x, st, L, hp))

def wk.part_nodup_L.of(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  p: &F:List<&2, U32> -> {Hp.V.free(st) == Some{F} : Maybe<&2, List<&2, U32>>} &
    {Hp.V.nodup(List.append(&2, U32, L, F)) == True{} : Bool} &
    {Hp.V.all.own(List.append(&2, U32, L, F), x, st) == True{} : Bool} &
    {List.length(&2, U32, List.append(&2, U32, L, F)) == Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))) : Nat}) ->
  {Hp.V.nodup(L) == True{} : Bool}:
  match p:
    case (+F, (_, (+hnd, _))):
      wk.nodup_append_l(L, F, hnd)

def wk.part_nodup_L(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {Hp.Part(x, st, L) == True{} : Bool}) -> {Hp.V.nodup(L) == True{} : Bool}:
  wk.part_nodup_L.of(x, st, L, wk.part_of_some(Hp.V.free(st), x, st, L, hp))

def wk.cnt_add_noncounted_rt(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +c: U32, +d: Nat, +t: Bk.Term, +hnc: {Hp.V.counted(m, c) == False{} : Bool},
  +hcnt: {Hp.Cnt.go(cs, m, L, rs) == True{} : Bool}) ->
  {Hp.Cnt.go(cs, m, L, Con{Hp.Rt{c, d, t}, rs}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +hl = K.bool.and_l(Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +hl2 = K.bool.case(U32.is_eq(c, l),
        {Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l))) == True{} : Bool},
        heq => (
          +ec = wk.u32_eq_ok(c, l, heq)
          +hncl = Equal.trans(Bool, Hp.V.counted(m, l), Hp.V.counted(m, c), False{},
            Equal.cong(U32, Bool, z => Hp.V.counted(m, z), l, c, Equal.sym(U32, c, l, ec)), hnc)
          K.bool.or_l(Bool.not(Hp.V.counted(m, l)),
            Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l))),
            Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.counted(m, l), False{}, hncl))),
        hne => (
          %Equal.sym(Bool, U32.is_eq(c, l), False{}, hne) :
            {Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.Rt.count(rs, l)))) == True{} : Bool}
          hl))
      K.bool.and_i(Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l))),
        Hp.Cnt.go(rest, m, L, Con{Hp.Rt{c, d, t}, rs}), hl2, wk.cnt_add_noncounted_rt(rest, m, L, rs, c, d, t, hnc, hr))

def wk.add_succ_r(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 1n+b), 1n+Nat.add(p, b), wk.add_succ_r(p, b))

def wk.nat_is_eq_refl(a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      wk.nat_is_eq_refl(p)

def wk.nat_is_eq_of(+a: Nat, +b: Nat, +e: {a == b : Nat}) -> {Nat.is_eq(a, b) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(a, b), Nat.is_eq(b, b), True{},
    Equal.cong(Nat, Bool, z => Nat.is_eq(z, b), a, b, e), wk.nat_is_eq_refl(b))

def wk.nat_le_refl(+a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  wk.fromT(Nat.is_le(a, a), N.le_refl(a))

def wk.add_zero_r(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 0n), p, wk.add_zero_r(p))

def wk.add_assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  wk.nat_add_assoc(a, b, c)

def wk.cnt_store1_inc(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +c: U32, +d: Nat, +t: Bk.Term,
  +hinc_nat: {U32.to_nat(U32.add(Hp.Fd(1n, m, c), 1)) == 1n+U32.to_nat(Hp.Fd(1n, m, c)) : Nat},
  +hcnt: {Hp.Cnt.go(cs, m, L, rs) == True{} : Bool}) ->
  {Hp.Cnt.go(cs, Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), U32.add(Hp.Fd(1n, m, c), 1))),
    L, Con{Hp.Rt{c, d, t}, rs}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +v = U32.add(Hp.Fd(1n, m, c), 1)
      +m2 = Cr.Cir.Cells.set(m, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(m, c), v))
      +hl = K.bool.and_l(Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +ecnt = wk.v_counted_store_non0(m, 1n, c, v, l, {==}, {==})
      +erefs = wk.v_refs_store1(L, m, c, v, l)
      +hl2 = wk.or_elim(Bool.not(Hp.V.counted(m, l)),
        Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l))),
        {Bool.not(Hp.V.counted(m2, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, l)), Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l))) == True{} : Bool},
        hl,
        hnc => K.bool.or_l(Bool.not(Hp.V.counted(m2, l)),
          Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, l)), Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l))),
          Equal.trans(Bool, Bool.not(Hp.V.counted(m2, l)), Bool.not(Hp.V.counted(m, l)), True{},
            Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.counted(m2, l), Hp.V.counted(m, l), ecnt), hnc)),
        heq0 => K.bool.or_r(Bool.not(Hp.V.counted(m2, l)),
          Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, l)), Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l))),
          K.bool.case(U32.is_eq(c, l),
            {Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, l)), Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l))) == True{} : Bool},
            heq => (
              +ec = wk.u32_eq_ok(c, l, heq)
              +ef1 = Equal.trans(U32, Hp.Fd(1n, m2, l), Hp.Fd(1n, m2, c), v,
                Equal.cong(U32, U32, z => Hp.Fd(1n, m2, z), l, c, Equal.sym(U32, c, l, ec)),
                wk.fd_store_same(m, 1n, c, v, 1n, {==}, {==}))
              +en1 = Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m2, l)), 1n+U32.to_nat(Hp.Fd(1n, m, c)), 1n+U32.to_nat(Hp.Fd(1n, m, l)),
                Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m2, l)), U32.to_nat(v), 1n+U32.to_nat(Hp.Fd(1n, m, c)),
                  Equal.cong(U32, Nat, z => U32.to_nat(z), Hp.Fd(1n, m2, l), v, ef1), hinc_nat),
                Equal.cong(U32, Nat, z => 1n+U32.to_nat(Hp.Fd(1n, m, z)), c, l, ec))
              +en2 = Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m2, l)), 1n+U32.to_nat(Hp.Fd(1n, m, l)),
                1n+Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l)),
                en1, Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l)),
                  K.nat.is_eq_ok(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l)), heq0)))
              +en3 = Equal.trans(Nat, Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l)),
                Nat.add(Hp.V.refs(L, m, l), 1n+Hp.Rt.count(rs, l)), 1n+Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l)),
                Equal.trans(Nat, Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l)),
                  Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l)),
                  Nat.add(Hp.V.refs(L, m, l), 1n+Hp.Rt.count(rs, l)),
                  Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l)), Hp.V.refs(L, m2, l), Hp.V.refs(L, m, l), erefs),
                  Equal.cong(Bool, Nat, z => Nat.add(Hp.V.refs(L, m, l), Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.Rt.count(rs, l))),
                    U32.is_eq(c, l), True{}, heq)),
                wk.add_succ_r(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l)))
              wk.nat_is_eq_of(U32.to_nat(Hp.Fd(1n, m2, l)), Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l)),
                Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m2, l)), 1n+Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l)),
                  Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l)),
                  en2, Equal.sym(Nat, Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l)),
                    1n+Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l)), en3)))),
            hne => (
              +ef1 = wk.fd_store_ne(m, 1n, c, v, 1n, l, hne)
              +en1 = Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m2, l)), U32.to_nat(Hp.Fd(1n, m, l)),
                Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l)),
                Equal.cong(U32, Nat, z => U32.to_nat(z), Hp.Fd(1n, m2, l), Hp.Fd(1n, m, l), ef1),
                K.nat.is_eq_ok(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l)), heq0))
              +en2 = Equal.trans(Nat, Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l)),
                Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l)),
                Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l)),
                Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l)), Hp.V.refs(L, m2, l), Hp.V.refs(L, m, l), erefs),
                Equal.cong(Bool, Nat, z => Nat.add(Hp.V.refs(L, m, l), Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.Rt.count(rs, l))),
                  U32.is_eq(c, l), False{}, hne))
              wk.nat_is_eq_of(U32.to_nat(Hp.Fd(1n, m2, l)), Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l)),
                Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m2, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l)),
                  Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l)),
                  en1, Equal.sym(Nat, Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l)),
                    Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l)), en2)))))))
      K.bool.and_i(Bool.not(Hp.V.counted(m2, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, l)), Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(Con{Hp.Rt{c, d, t}, rs}, l))),
        Hp.Cnt.go(rest, m2, L, Con{Hp.Rt{c, d, t}, rs}), hl2, wk.cnt_store1_inc(rest, m, L, rs, c, d, t, hinc_nat, hr))

def wk.chs_go_not_mem_term(as: List<&2, A.Ag>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +o: U32,
  +hgo: {Hp.Chs.go(as, x, st, c) == True{} : Bool}, +hlt19: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19) == True{} : Bool}) ->
  {K.Mem(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), o) == False{} : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      +htg = wk.chs_con_tg(x, st, ag, rest, c, hgo)
      +hr = wk.chs_con_rest(x, st, ag, rest, c, hgo)
      +hne = K.bool.case(U32.is_eq(c, o), {U32.is_eq(c, o) == False{} : Bool},
        heq => (
          +ec = wk.u32_eq_ok(c, o, heq)
          +h41 = Equal.trans(U32, Hp.Tg(Lg.St.cells(st), o), Hp.Tg(Lg.St.cells(st), c), Mc.K.arg(),
            Equal.cong(U32, U32, z => Hp.Tg(Lg.St.cells(st), z), o, c, Equal.sym(U32, c, o, ec)), htg)
          +habs = Equal.trans(Bool, U32.is_lt(Mc.K.arg(), 19), U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19), True{},
            Equal.cong(U32, Bool, z => U32.is_lt(z, 19), Mc.K.arg(), Hp.Tg(Lg.St.cells(st), o), Equal.sym(U32, Hp.Tg(Lg.St.cells(st), o), Mc.K.arg(), h41)), hlt19)
          K.bool.ff({U32.is_eq(c, o) == False{} : Bool}, habs)),
        hf => hf)
      K.bool.or_f(U32.is_eq(c, o), K.Mem(Hp.Chs.nodes.go(rest, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), c)), o),
        hne, wk.chs_go_not_mem_term(rest, x, st, Hp.Fd(1n, Lg.St.cells(st), c), o, hr, hlt19))

def wk.chs_all_not_mem_term(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +o: U32,
  +hall: {Hp.Chs.all(chs, x, st) == True{} : Bool}, +hlt19: {U32.is_lt(Hp.Tg(Lg.St.cells(st), o), 19) == True{} : Bool}) ->
  {K.Mem(Hp.Chs.nodes(chs, Lg.St.cells(st)), o) == False{} : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +h1 = K.bool.and_l(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hall)
      +h2 = K.bool.and_r(Hp.Chs.go(as, x, st, c), Hp.Chs.all(rest, x, st), hall)
      Equal.trans(Bool, K.Mem(Hp.Chs.nodes(Con{Hp.Ch{c, as}, rest}, Lg.St.cells(st)), o),
        Bool.or(K.Mem(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), o), K.Mem(Hp.Chs.nodes(rest, Lg.St.cells(st)), o)), False{},
        wk.mem_append(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), Hp.Chs.nodes(rest, Lg.St.cells(st)), o),
        K.bool.or_f(K.Mem(Hp.Chs.nodes.go(as, Lg.St.cells(st), c), o), K.Mem(Hp.Chs.nodes(rest, Lg.St.cells(st)), o),
          wk.chs_go_not_mem_term(as, x, st, c, o, h1, hlt19), wk.chs_all_not_mem_term(rest, x, st, o, h2, hlt19)))

def wk.inc_step.live.fin(+x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +c: U32, +d: Nat, +t: Bk.Term,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  +hc_ain: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hroom2: {Hp.Room(x, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)), L) == True{} : Bool},
  +hcnt2: {Hp.Cnt(Lg.St.cells(Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))), L, Con{Hp.Rt{c, d, t}, rs}) == True{} : Bool},
  +hclo2: {Hp.Clo(x, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)), L) == True{} : Bool},
  +hrts2: {Hp.Rts(Con{Hp.Rt{c, d, t}, rs}, x, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))) == True{} : Bool},
  +erts_c: {Hp.Rts.cells(Con{Hp.Rt{c, d, t}, rs}, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))) ==
    List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rs, st)) : List<&2, U32>},
  rfrs: {Hp.Frs(fs, x, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))) == True{} : Bool} &
    {Hp.Frs.cells(fs, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)),
      Lg.St.reg(Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)), Mc.R.sp())) ==
      Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())) : List<&2, U32>},
  rchs: {Hp.Chs.all(chs, x, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))) == True{} : Bool} &
    {Hp.Chs.nodes(chs, Lg.St.cells(Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)))) ==
      Hp.Chs.nodes(chs, Lg.St.cells(st)) : List<&2, U32>} &
    {Hp.Chs.cells(chs, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))) ==
      Hp.Chs.cells(chs, st) : List<&2, U32>}) ->
  {Hp.H(x, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)), L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      match rfrs:
        case (+hfrs2, efrs_c):
          match rchs:
            case (+hchs_all2, (+echs_n, echs_c)):
              +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
              +v = U32.add(Hp.Fd(1n, cells, c), 1)
              +s2 = Lg.St.store(s0, 1n, c, v)
              +m2 = Cr.Cir.Cells.set(cells, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(cells, c), v))
              +hnd1 = K.bool.and_r(Hp.Chs.all(chs, x, s0), Hp.V.nodup(Hp.Chs.nodes(chs, cells)), wk.h_chs(x, s0, L, rs, fs, chs, hs))
              +hnd2 = Equal.trans(Bool, Hp.V.nodup(Hp.Chs.nodes(chs, m2)), Hp.V.nodup(Hp.Chs.nodes(chs, cells)), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), Hp.Chs.nodes(chs, m2), Hp.Chs.nodes(chs, cells), echs_n), hnd1)
              +hchs2 = K.bool.and_i(Hp.Chs.all(chs, x, s2), Hp.V.nodup(Hp.Chs.nodes(chs, m2)), hchs_all2, hnd2)
              +rs2 = {Con{Hp.Rt{c, d, t}, rs} : List<&2, Hp.Rt>}
              +vc = Hp.V.cells(U32.to_nat(next), cells, c)
              +eh2 = Equal.trans(List<&2, U32>, Hp.V.held(s2, rs2, fs, chs),
                List.append(&2, U32, List.append(&2, U32, vc, Hp.Rts.cells(rs, s0)), List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs, s0))),
                List.append(&2, U32, vc, Hp.V.held(s0, rs, fs, chs)),
                Equal.trans(List<&2, U32>, Hp.V.held(s2, rs2, fs, chs),
                  List.append(&2, U32, List.append(&2, U32, vc, Hp.Rts.cells(rs, s0)), List.append(&2, U32, Hp.Frs.cells(fs, s2, Lg.St.reg(s2, Mc.R.sp())), Hp.Chs.cells(chs, s2))),
                  List.append(&2, U32, List.append(&2, U32, vc, Hp.Rts.cells(rs, s0)), List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs, s0))),
                  Equal.cong(List<&2, U32>, List<&2, U32>,
                    z => List.append(&2, U32, z, List.append(&2, U32, Hp.Frs.cells(fs, s2, Lg.St.reg(s2, Mc.R.sp())), Hp.Chs.cells(chs, s2))),
                    Hp.Rts.cells(rs2, s2), List.append(&2, U32, vc, Hp.Rts.cells(rs, s0)), erts_c),
                  Equal.cong(List<&2, U32>, List<&2, U32>,
                    z => List.append(&2, U32, List.append(&2, U32, vc, Hp.Rts.cells(rs, s0)), z),
                    List.append(&2, U32, Hp.Frs.cells(fs, s2, Lg.St.reg(s2, Mc.R.sp())), Hp.Chs.cells(chs, s2)),
                    List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs, s0)),
                    Equal.trans(List<&2, U32>,
                      List.append(&2, U32, Hp.Frs.cells(fs, s2, Lg.St.reg(s2, Mc.R.sp())), Hp.Chs.cells(chs, s2)),
                      List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs, s2)),
                      List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs, s0)),
                      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.cells(chs, s2)),
                        Hp.Frs.cells(fs, s2, Lg.St.reg(s2, Mc.R.sp())), Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), efrs_c),
                      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), z),
                        Hp.Chs.cells(chs, s2), Hp.Chs.cells(chs, s0), echs_c)))),
                wk.append_assoc(U32, vc, Hp.Rts.cells(rs, s0), List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs, s0))))
              +hcov1 = wk.h_cov(x, s0, L, rs, fs, chs, hs)
              +hcov1_l = K.bool.and_l(Hp.Cov.go(L, cells, Hp.V.held(s0, rs, fs, chs)) && Hp.V.all.in(Hp.V.held(s0, rs, fs, chs), x, s0, L),
                Nat.is_le(Hp.V.stat(L, cells), 6144n), hcov1)
              +hstat1 = K.bool.and_r(Hp.Cov.go(L, cells, Hp.V.held(s0, rs, fs, chs)) && Hp.V.all.in(Hp.V.held(s0, rs, fs, chs), x, s0, L),
                Nat.is_le(Hp.V.stat(L, cells), 6144n), hcov1)
              +hcg1 = K.bool.and_l(Hp.Cov.go(L, cells, Hp.V.held(s0, rs, fs, chs)), Hp.V.all.in(Hp.V.held(s0, rs, fs, chs), x, s0, L), hcov1_l)
              +hain1 = K.bool.and_r(Hp.Cov.go(L, cells, Hp.V.held(s0, rs, fs, chs)), Hp.V.all.in(Hp.V.held(s0, rs, fs, chs), x, s0, L), hcov1_l)
              +hcg2 = Equal.trans(Bool, Hp.Cov.go(L, m2, Hp.V.held(s2, rs2, fs, chs)),
                Hp.Cov.go(L, m2, List.append(&2, U32, vc, Hp.V.held(s0, rs, fs, chs))), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(L, m2, z), Hp.V.held(s2, rs2, fs, chs),
                  List.append(&2, U32, vc, Hp.V.held(s0, rs, fs, chs)), eh2),
                wk.cov_go_store_same_hs(L, cells, List.append(&2, U32, vc, Hp.V.held(s0, rs, fs, chs)),
                  1n, c, v, {==}, {==}, {==}, wk.cov_go_prepend(L, cells, vc, Hp.V.held(s0, rs, fs, chs), hcg1)))
              +hain_app = Equal.trans(Bool, Hp.V.all.in(List.append(&2, U32, vc, Hp.V.held(s0, rs, fs, chs)), x, s0, L),
                Bool.and(Hp.V.all.in(vc, x, s0, L), Hp.V.all.in(Hp.V.held(s0, rs, fs, chs), x, s0, L)), True{},
                wk.all_in_append(vc, Hp.V.held(s0, rs, fs, chs), x, s0, L),
                K.bool.and_i(Hp.V.all.in(vc, x, s0, L), Hp.V.all.in(Hp.V.held(s0, rs, fs, chs), x, s0, L), hc_ain, hain1))
              +hain2 = Equal.trans(Bool, Hp.V.all.in(Hp.V.held(s2, rs2, fs, chs), x, s2, L),
                Hp.V.all.in(List.append(&2, U32, vc, Hp.V.held(s0, rs, fs, chs)), x, s2, L), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s2, L), Hp.V.held(s2, rs2, fs, chs),
                  List.append(&2, U32, vc, Hp.V.held(s0, rs, fs, chs)), eh2),
                Equal.trans(Bool, Hp.V.all.in(List.append(&2, U32, vc, Hp.V.held(s0, rs, fs, chs)), x, s2, L),
                  Hp.V.all.in(List.append(&2, U32, vc, Hp.V.held(s0, rs, fs, chs)), x, s0, L), True{},
                  wk.all_in_store_non0(List.append(&2, U32, vc, Hp.V.held(s0, rs, fs, chs)), x, s0, L, 1n, c, v, {==}, {==}), hain_app))
              +hstat2 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(L, m2), 6144n), Nat.is_le(Hp.V.stat(L, cells), 6144n), True{},
                Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(L, m2), Hp.V.stat(L, cells),
                  wk.v_stat_store_non0(L, cells, 1n, c, v, {==}, {==})), hstat1)
              +hcov2 = K.bool.and_i(Hp.Cov.go(L, m2, Hp.V.held(s2, rs2, fs, chs)) && Hp.V.all.in(Hp.V.held(s2, rs2, fs, chs), x, s2, L),
                Nat.is_le(Hp.V.stat(L, m2), 6144n),
                K.bool.and_i(Hp.Cov.go(L, m2, Hp.V.held(s2, rs2, fs, chs)), Hp.V.all.in(Hp.V.held(s2, rs2, fs, chs), x, s2, L), hcg2, hain2), hstat2)
              wk.h_mk(x, s2, L, rs2, fs, chs, hroom2, hcnt2, hclo2, hrts2, hfrs2, hchs2, hcov2)

def wk.u32_inc_nat_hz(a: U32, +hz: {wk.word_has_zero(32n, wk.u32_bits(a)) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a:
    case U32{+w}:
      wk.word_inc_nat_hz(32n, w, hz)

def wk.u32_lt_hz(a: U32, b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) ->
  {wk.word_has_zero(32n, wk.u32_bits(a)) == True{} : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      wk.word_lt_hz(32n, wa, wb, h)

def wk.u32_le_hz(a: U32, b: U32, +hle: {U32.is_le(a, b) == True{} : Bool},
  +hb: {wk.word_has_zero(32n, wk.u32_bits(b)) == True{} : Bool}) ->
  {wk.word_has_zero(32n, wk.u32_bits(a)) == True{} : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      wk.word_le_hz(32n, wa, wb, hle, hb)

def wk.inc_Q(+x: Hp.Cx, +s0: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +c: U32, +d: Nat, +t: Bk.Term, st2: Cr.Cir.State) -> Type:
  {Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, st2, L, []) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(s0)) && Nat.is_le(R.Stat(st2), R.Stat(s0)) &&
    I.ImgOK.agree(x, Lg.St.cells(s0), Lg.St.cells(st2)) == True{} : Bool}

def wk.inc_step(+x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +r: Nat, +c: U32, +d: Nat, +t: Bk.Term,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hn: {Hp.V.Held(x, st, L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hz: {Bool.not(Hp.V.counted(Lg.St.cells(st), c)) || wk.word_has_zero(32n, wk.u32_bits(Hp.Fd(1n, Lg.St.cells(st), c))) == True{} : Bool}) ->
  Lg.Tot(Mc.M.inc(r), st, 0n,
    st2 => {Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(st, st2, L, []) &&
      U32.is_eq(Lg.St.next(st2), Lg.St.next(st)) && Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
    Lg.No):
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +hn1 = K.bool.and_l(Hp.V.Held(x, s0, L, c, d, t) && Hp.V.rc(U32.to_nat(next), cells, c, d),
        Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, c), x, s0, L), hn)
      +hc_ain = K.bool.and_r(Hp.V.Held(x, s0, L, c, d, t) && Hp.V.rc(U32.to_nat(next), cells, c, d),
        Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, c), x, s0, L), hn)
      +hheld = K.bool.and_l(Hp.V.Held(x, s0, L, c, d, t), Hp.V.rc(U32.to_nat(next), cells, c, d), hn1)
      +hrc = K.bool.and_r(Hp.V.Held(x, s0, L, c, d, t), Hp.V.rc(U32.to_nat(next), cells, c, d), hn1)
      +hin = K.bool.and_l(Hp.V.in(x, s0, L, c), Hp.V.is(Hp.V.at(x, s0, c, d), t), hheld)
      +his = K.bool.and_r(Hp.V.in(x, s0, L, c), Hp.V.is(Hp.V.at(x, s0, c, d), t), hheld)
      +et = wk.v_is_some(Hp.V.at(x, s0, c, d), t, his)
      +hheld_at = K.bool.and_i(Hp.V.is(Hp.V.at(x, s0, c, d), t), Hp.V.rc(U32.to_nat(next), cells, c, d), his, hrc)
      +hnz = wk.v_tm_nz(U32.to_nat(next), x, cells, c, d, t, et)
      +hlt19 = wk.v_tm_tag_lt19(U32.to_nat(next), x, cells, c, d, t, et)
      +hroom = wk.h_room(x, s0, L, rs, fs, chs, hs)
      +hcell = wk.in_is_cell(x, s0, L, c, hroom, hin)
      +ene0 = wk.eval_op(Wa.Wasm.Op.ne{}, Mc.M.g(r), Mc.M.c(0), s0, c, 0, hr, {==})
      +hne0 = Equal.trans(Bool, U32.is_ne(c, 0), Bool.not(U32.is_zero(c)), True{},
        {==}, Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_zero(c), False{}, hnz))
      +ene1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.g(r), Mc.M.c(0)), s0), Some{Bool.to_u32(U32.is_ne(c, 0))}, Some{1},
        ene0, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_ne(c, 0), True{}, hne0))
      +eflag = wk.eval_flag(Mc.M.g(r), Mc.F.static(), s0, c, hr, hcell)
      +enot_fl = wk.eval_eqz(Mc.M.flag(Mc.M.g(r), Mc.F.static()), s0, Bool.to_u32(Hp.Fl(cells, c, Mc.F.static())), eflag)
      wk.tot_if_t(Mc.M.ne(Mc.M.g(r), Mc.M.c(0)),
        Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))),
        Cr.Cir.Stmt.nop{}, s0, 0n, wk.inc_Q(x, s0, L, rs, fs, chs, c, d, t), Lg.No, 1, ene1, {==},
        K.bool.case(Hp.Fl(cells, c, Mc.F.static()),
          Lg.Tot(Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))),
            s0, 0n, wk.inc_Q(x, s0, L, rs, fs, chs, c, d, t), Lg.No),
          hst => (
            +econd = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), s0),
              Some{Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(cells, c, Mc.F.static()))))}, Some{0},
              enot_fl, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(U32.is_zero(Bool.to_u32(z)))},
                Hp.Fl(cells, c, Mc.F.static()), True{}, hst))
            +hh2 = K.bool.case(Hp.V.img(x, cells, c),
              {Hp.H(x, s0, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool},
              himg => Hp.h.static_root(x, s0, L, rs, fs, chs, c, d, t, hs,
                K.bool.and_i(Hp.V.img(x, cells, c) && Hp.V.held.at(x, s0, c, d, t),
                  Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, c), x, s0, L),
                  K.bool.and_i(Hp.V.img(x, cells, c), Hp.V.held.at(x, s0, c, d, t), himg, hheld_at), hc_ain)),
              hnimg => (
                +hmem = wk.or_elim(K.Mem(L, c), Hp.V.img(x, cells, c), {K.Mem(L, c) == True{} : Bool}, hin,
                  hm => hm, hi => K.bool.tf2({K.Mem(L, c) == True{} : Bool}, Hp.V.img(x, cells, c), hi, hnimg))
                +hown = wk.part_mem_own(x, s0, L, c, wk.h_part(x, s0, L, rs, fs, chs, hs), hmem)
                +hnc = Equal.trans(Bool, Hp.V.counted(cells, c),
                  True{} && Bool.not(True{}) && Bool.not(Hp.Fl(cells, c, Mc.F.build())), False{},
                  Equal.trans(Bool, Hp.V.counted(cells, c),
                    True{} && Bool.not(Hp.Fl(cells, c, Mc.F.static())) && Bool.not(Hp.Fl(cells, c, Mc.F.build())),
                    True{} && Bool.not(True{}) && Bool.not(Hp.Fl(cells, c, Mc.F.build())),
                    Equal.cong(Bool, Bool, z => z && Bool.not(Hp.Fl(cells, c, Mc.F.static())) && Bool.not(Hp.Fl(cells, c, Mc.F.build())),
                      U32.is_lt(Hp.Tg(cells, c), 19), True{}, hlt19),
                    Equal.cong(Bool, Bool, z => True{} && Bool.not(z) && Bool.not(Hp.Fl(cells, c, Mc.F.build())),
                      Hp.Fl(cells, c, Mc.F.static()), True{}, hst)), {==})
                +hcnt2 = wk.cnt_add_noncounted_rt(L, cells, L, rs, c, d, t, hnc, wk.h_cnt(x, s0, L, rs, fs, chs, hs))
                +hrts2 = K.bool.and_i((Hp.V.own(x, s0, c) || Hp.V.img(x, cells, c)) && Cr.Cir.is_cell(c, image, first, next) && Hp.V.held.at(x, s0, c, d, t),
                  Hp.Rts(rs, x, s0),
                  K.bool.and_i((Hp.V.own(x, s0, c) || Hp.V.img(x, cells, c)) && Cr.Cir.is_cell(c, image, first, next),
                    Hp.V.held.at(x, s0, c, d, t),
                    K.bool.and_i(Hp.V.own(x, s0, c) || Hp.V.img(x, cells, c), Cr.Cir.is_cell(c, image, first, next),
                      K.bool.or_l(Hp.V.own(x, s0, c), Hp.V.img(x, cells, c), hown), hcell), hheld_at),
                  wk.h_rts(x, s0, L, rs, fs, chs, hs))
                +hcov1 = wk.h_cov(x, s0, L, rs, fs, chs, hs)
                +hcov1_l = K.bool.and_l(Hp.Cov.go(L, cells, Hp.V.held(s0, rs, fs, chs)) && Hp.V.all.in(Hp.V.held(s0, rs, fs, chs), x, s0, L),
                  Nat.is_le(Hp.V.stat(L, cells), 6144n), hcov1)
                +hstat1 = K.bool.and_r(Hp.Cov.go(L, cells, Hp.V.held(s0, rs, fs, chs)) && Hp.V.all.in(Hp.V.held(s0, rs, fs, chs), x, s0, L),
                  Nat.is_le(Hp.V.stat(L, cells), 6144n), hcov1)
                +hcg1 = K.bool.and_l(Hp.Cov.go(L, cells, Hp.V.held(s0, rs, fs, chs)), Hp.V.all.in(Hp.V.held(s0, rs, fs, chs), x, s0, L), hcov1_l)
                +hain1 = K.bool.and_r(Hp.Cov.go(L, cells, Hp.V.held(s0, rs, fs, chs)), Hp.V.all.in(Hp.V.held(s0, rs, fs, chs), x, s0, L), hcov1_l)
                +rs2 = {Con{Hp.Rt{c, d, t}, rs} : List<&2, Hp.Rt>}
                +vc = Hp.V.cells(U32.to_nat(next), cells, c)
                +eh2 = wk.append_assoc(U32, vc, Hp.Rts.cells(rs, s0), List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs, s0)))
                +hcg2 = Equal.trans(Bool, Hp.Cov.go(L, cells, Hp.V.held(s0, rs2, fs, chs)),
                  Hp.Cov.go(L, cells, List.append(&2, U32, vc, Hp.V.held(s0, rs, fs, chs))), True{},
                  Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(L, cells, z), Hp.V.held(s0, rs2, fs, chs),
                    List.append(&2, U32, vc, Hp.V.held(s0, rs, fs, chs)), eh2),
                  wk.cov_go_prepend(L, cells, vc, Hp.V.held(s0, rs, fs, chs), hcg1))
                +hain2 = Equal.trans(Bool, Hp.V.all.in(Hp.V.held(s0, rs2, fs, chs), x, s0, L),
                  Bool.and(Hp.V.all.in(vc, x, s0, L), Hp.V.all.in(Hp.V.held(s0, rs, fs, chs), x, s0, L)), True{},
                  Equal.trans(Bool, Hp.V.all.in(Hp.V.held(s0, rs2, fs, chs), x, s0, L),
                    Hp.V.all.in(List.append(&2, U32, vc, Hp.V.held(s0, rs, fs, chs)), x, s0, L),
                    Bool.and(Hp.V.all.in(vc, x, s0, L), Hp.V.all.in(Hp.V.held(s0, rs, fs, chs), x, s0, L)),
                    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s0, L), Hp.V.held(s0, rs2, fs, chs),
                      List.append(&2, U32, vc, Hp.V.held(s0, rs, fs, chs)), eh2),
                    wk.all_in_append(vc, Hp.V.held(s0, rs, fs, chs), x, s0, L)),
                  K.bool.and_i(Hp.V.all.in(vc, x, s0, L), Hp.V.all.in(Hp.V.held(s0, rs, fs, chs), x, s0, L), hc_ain, hain1))
                +hcov2 = K.bool.and_i(Hp.Cov.go(L, cells, Hp.V.held(s0, rs2, fs, chs)) && Hp.V.all.in(Hp.V.held(s0, rs2, fs, chs), x, s0, L),
                  Nat.is_le(Hp.V.stat(L, cells), 6144n),
                  K.bool.and_i(Hp.Cov.go(L, cells, Hp.V.held(s0, rs2, fs, chs)), Hp.V.all.in(Hp.V.held(s0, rs2, fs, chs), x, s0, L), hcg2, hain2), hstat1)
                wk.h_mk(x, s0, L, rs2, fs, chs, hroom, hcnt2, wk.h_clo(x, s0, L, rs, fs, chs, hs), hrts2,
                  wk.h_frs(x, s0, L, rs, fs, chs, hs), wk.h_chs(x, s0, L, rs, fs, chs, hs), hcov2)))
            +hkept = K.bool.and_i(Hp.Agree(L, cells, cells), R.Same(s0, s0, []), wk.agree_refl(L, cells), wk.same_refl(s0, []))
            +hpost = K.bool.and_i(Hp.H(x, s0, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, s0, L, []) &&
                U32.is_eq(next, next) && Nat.is_le(R.Stat(s0), R.Stat(s0)), I.ImgOK.agree(x, cells, cells),
              K.bool.and_i(Hp.H(x, s0, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, s0, L, []) && U32.is_eq(next, next),
                Nat.is_le(R.Stat(s0), R.Stat(s0)),
                K.bool.and_i(Hp.H(x, s0, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, s0, L, []), U32.is_eq(next, next),
                  K.bool.and_i(Hp.H(x, s0, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs), R.Kept(s0, s0, L, []), hh2, hkept),
                  wk.u32_eq_refl(next)),
                wk.nat_le_refl(R.Stat(s0))),
              wk.imgok_agree_refl(x, cells))
            wk.tot_if_f(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
              Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
              Cr.Cir.Stmt.nop{}, s0, 0n, wk.inc_Q(x, s0, L, rs, fs, chs, c, d, t), Lg.No, 0, econd, {==},
              wk.tot_nop(s0, 0n, wk.inc_Q(x, s0, L, rs, fs, chs, c, d, t), Lg.No, hpost))),
          hnst => (
            +econd = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), s0),
              Some{Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(cells, c, Mc.F.static()))))}, Some{1},
              enot_fl, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(U32.is_zero(Bool.to_u32(z)))},
                Hp.Fl(cells, c, Mc.F.static()), False{}, hnst))
            +v = U32.add(Hp.Fd(1n, cells, c), 1)
            +s2 = Lg.St.store(s0, 1n, c, v)
            +m2 = Cr.Cir.Cells.set(cells, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(cells, c), v))
            +hmem = wk.v_in_nonstatic_mem(x, s0, L, c, hin, hnst)
            +hown = wk.part_mem_own(x, s0, L, c, wk.h_part(x, s0, L, rs, fs, chs, hs), hmem)
            +hcg = wk.cov_go_of_h(x, s0, L, rs, fs, chs, hs)
            +hnb = wk.cov_go_not_build(L, cells, Hp.V.held(s0, rs, fs, chs), c, hcg, hmem)
            +hcnt_c = K.bool.and_i(U32.is_lt(Hp.Tg(cells, c), 19) && Bool.not(Hp.Fl(cells, c, Mc.F.static())),
              Bool.not(Hp.Fl(cells, c, Mc.F.build())),
              K.bool.and_i(U32.is_lt(Hp.Tg(cells, c), 19), Bool.not(Hp.Fl(cells, c, Mc.F.static())),
                hlt19, Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(cells, c, Mc.F.static()), False{}, hnst)),
              Equal.cong(Bool, Bool, z => Bool.not(z), Hp.Fl(cells, c, Mc.F.build()), False{}, hnb))
            +hhz = wk.or_elim(Bool.not(Hp.V.counted(cells, c)), wk.word_has_zero(32n, wk.u32_bits(Hp.Fd(1n, cells, c))),
              {wk.word_has_zero(32n, wk.u32_bits(Hp.Fd(1n, cells, c))) == True{} : Bool}, hz,
              hnc => K.bool.tf({wk.word_has_zero(32n, wk.u32_bits(Hp.Fd(1n, cells, c))) == True{} : Bool},
                Equal.trans(Bool, True{}, Bool.not(Hp.V.counted(cells, c)), False{},
                  Equal.sym(Bool, Bool.not(Hp.V.counted(cells, c)), True{}, hnc),
                  Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.counted(cells, c), True{}, hcnt_c))),
              h => h)
            +hinc_nat = Equal.trans(Nat, U32.to_nat(v), U32.to_nat(U32.inc(Hp.Fd(1n, cells, c))), 1n+U32.to_nat(Hp.Fd(1n, cells, c)),
              Equal.cong(U32, Nat, z => U32.to_nat(z), v, U32.inc(Hp.Fd(1n, cells, c)), wk.u32_add_one(Hp.Fd(1n, cells, c))),
              wk.u32_inc_nat_hz(Hp.Fd(1n, cells, c), hhz))
            +hroom2 = wk.room_store_live(x, s0, L, 1n, c, v, hroom, hmem, {==})
            +hcnt2 = wk.cnt_store1_inc(L, cells, L, rs, c, d, t, hinc_nat, wk.h_cnt(x, s0, L, rs, fs, chs, hs))
            +hclo2 = wk.clo_store1(L, x, s0, L, c, v, wk.h_clo(x, s0, L, rs, fs, chs, hs))
            +hrts0 = wk.h_rts(x, s0, L, rs, fs, chs, hs)
            +hrts2_t = wk.rts_store_ok(rs, x, s0, 1n, c, v, {==}, {==}, {==}, hrts0)
            +hheld_at2 = wk.held_at_store(x, s0, 1n, c, v, c, d, t, hheld_at, {==})
            +hrts2 = K.bool.and_i((Hp.V.own(x, s2, c) || Hp.V.img(x, m2, c)) && Cr.Cir.is_cell(c, image, first, next) && Hp.V.held.at(x, s2, c, d, t),
              Hp.Rts(rs, x, s2),
              K.bool.and_i((Hp.V.own(x, s2, c) || Hp.V.img(x, m2, c)) && Cr.Cir.is_cell(c, image, first, next),
                Hp.V.held.at(x, s2, c, d, t),
                K.bool.and_i(Hp.V.own(x, s2, c) || Hp.V.img(x, m2, c), Cr.Cir.is_cell(c, image, first, next),
                  K.bool.or_l(Hp.V.own(x, s2, c), Hp.V.img(x, m2, c), hown), hcell), hheld_at2), hrts2_t)
            +erts_c = Equal.trans(List<&2, U32>, Hp.Rts.cells(Con{Hp.Rt{c, d, t}, rs}, s2),
              List.append(&2, U32, Hp.V.cells(U32.to_nat(next), cells, c), Hp.Rts.cells(rs, s2)),
              List.append(&2, U32, Hp.V.cells(U32.to_nat(next), cells, c), Hp.Rts.cells(rs, s0)),
              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Rts.cells(rs, s2)),
                Hp.V.cells(U32.to_nat(next), m2, c), Hp.V.cells(U32.to_nat(next), cells, c),
                wk.v_cells_store_eq(x, s0, 1n, c, v, c, d, t, et, {==})),
              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(next), cells, c), z),
                Hp.Rts.cells(rs, s2), Hp.Rts.cells(rs, s0), wk.rts_cells_store_eq(rs, x, s0, 1n, c, v, {==}, hrts0)))
            +ho_term = K.bool.or_l(U32.is_lt(Hp.Tg(cells, c), 19), U32.is_eq(Hp.Tg(cells, c), Mc.K.arg()), hlt19)
            +hall = K.bool.and_l(Hp.Chs.all(chs, x, s0), Hp.V.nodup(Hp.Chs.nodes(chs, cells)), wk.h_chs(x, s0, L, rs, fs, chs, hs))
            +hchs_in = wk.chs_cells_in(x, s0, L, rs, fs, chs, hs)
            +hnm_chs = wk.chs_all_not_mem_term(chs, x, s0, c, hall, hlt19)
            +hh2 = wk.inc_step.live.fin(x, s0, L, rs, fs, chs, c, d, t, hs, hc_ain, hroom2, hcnt2, hclo2, hrts2, erts_c,
              wk.frs_store_ok(x, s0, L, rs, fs, chs, 1n, c, v, hs, ho_term, {==}),
              wk.chs_all_store_disj(s0, chs, x, L, Hp.V.held(s0, rs, fs, chs), 1n, c, v, {==}, hcg, hchs_in, hnm_chs, hall))
            +hkept = K.bool.and_i(Hp.Agree(L, cells, m2), R.Same(s0, s2, []), wk.agree_store1(L, cells, c, v), wk.same_store(s0, 1n, c, v, []))
            +hstat = Equal.trans(Bool, Nat.is_le(R.Stat(s2), R.Stat(s0)), Nat.is_le(R.Stat(s0), R.Stat(s0)), True{},
              Equal.cong(Nat, Bool, z => Nat.is_le(z, R.Stat(s0)), R.Stat(s2), R.Stat(s0), wk.stat_store_non0(s0, 1n, c, v, {==}, {==})),
              wk.nat_le_refl(R.Stat(s0)))
            +hpost = K.bool.and_i(Hp.H(x, s2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, s2, L, []) &&
                U32.is_eq(next, next) && Nat.is_le(R.Stat(s2), R.Stat(s0)), I.ImgOK.agree(x, cells, m2),
              K.bool.and_i(Hp.H(x, s2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, s2, L, []) && U32.is_eq(next, next),
                Nat.is_le(R.Stat(s2), R.Stat(s0)),
                K.bool.and_i(Hp.H(x, s2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(s0, s2, L, []), U32.is_eq(next, next),
                  K.bool.and_i(Hp.H(x, s2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs), R.Kept(s0, s2, L, []), hh2, hkept),
                  wk.u32_eq_refl(next)), hstat),
              I.img.store(x, cells, c, 1n, v, {==}))
            +ev_add = wk.eval_op(Wa.Wasm.Op.add{}, Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1), s0, Hp.Fd(1n, cells, c), 1,
              wk.eval_field(1n, Mc.M.g(r), s0, c, hr, hcell), {==})
            wk.tot_if_t(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
              Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
              Cr.Cir.Stmt.nop{}, s0, 0n, wk.inc_Q(x, s0, L, rs, fs, chs, c, d, t), Lg.No, 1, econd, {==},
              wk.tot_store(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)), s0, 0n, wk.inc_Q(x, s0, L, rs, fs, chs, c, d, t), Lg.No, c, v, hr, ev_add, hcell, hpost)))))

def wk.cmp_fin_f_le(ub: Bool, c: Cmp, +hle: {Cmp.is_le(c) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp.fin(False{}, ub, c)) == True{} : Bool}:
  match ub c:
    case _ LT{}:
      {==}
    case True{} EQ{}:
      {==}
    case False{} EQ{}:
      {==}
    case _ GT{}:
      K.bool.ff({Cmp.is_le(Word.cmp.fin(False{}, ub, GT{})) == True{} : Bool}, hle)

def wk.cmp_fin_f_lt_to_t_le(ub: Bool, c: Cmp, +hlt: {Cmp.is_lt(Word.cmp.fin(False{}, ub, c)) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp.fin(True{}, ub, c)) == True{} : Bool}:
  match ub c:
    case _ LT{}:
      {==}
    case True{} EQ{}:
      {==}
    case False{} EQ{}:
      K.bool.ff({False{} == True{} : Bool}, hlt)
    case _ GT{}:
      K.bool.ff({False{} == True{} : Bool}, hlt)

def wk.word_lt_inc_le(+n: Nat, w: Word(n), u: Word(n), +hlt: {Cmp.is_lt(Word.cmp(n, w, u)) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp(n, Word.inc(n, w), u)) == True{} : Bool}:
  match n:
    case 0n:
      match w u:
        case WNil{} WNil{}:
          K.bool.ff({Cmp.is_le(Word.cmp(0n, Word.inc(0n, WNil{}), WNil{})) == True{} : Bool}, hlt)
    case 1n+p:
      match w u:
        case WCon{False{}, +wt} WCon{ub, +ut}:
          wk.cmp_fin_f_lt_to_t_le(ub, Word.cmp(p, wt, ut), hlt)
        case WCon{True{}, +wt} WCon{+ub, +ut}:
          wk.cmp_fin_f_le(ub, Word.cmp(p, Word.inc(p, wt), ut),
            wk.word_lt_inc_le(p, wt, ut, wk.cmp_fin_lt_true(ub, Word.cmp(p, wt, ut), hlt)))

def wk.agree_mem_same(cs: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {Hp.Agree(cs, m, m2) == True{} : Bool}, +hm: {K.Mem(cs, c) == True{} : Bool}) ->
  {Hp.V.same(m, m2, c) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.V.same(m, m2, c) == True{} : Bool}, hm)
    case Con{+y, +rest}:
      +hy = K.bool.and_l(Hp.V.same(m, m2, y), Hp.Agree(rest, m, m2), ha)
      +hr = K.bool.and_r(Hp.V.same(m, m2, y), Hp.Agree(rest, m, m2), ha)
      wk.or_elim(U32.is_eq(y, c), K.Mem(rest, c), {Hp.V.same(m, m2, c) == True{} : Bool}, hm,
        heq => (
          +ey = wk.u32_eq_ok(y, c, heq)
          %ey : {Hp.V.same(m, m2, _) == True{} : Bool}
          hy),
        hmr => wk.agree_mem_same(rest, m, m2, c, hr, hmr))

def wk.agree_v_refs(cs: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {Hp.Agree(cs, m, m2) == True{} : Bool}) -> {Hp.V.refs(cs, m2, c) == Hp.V.refs(cs, m, c) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +hl = K.bool.and_l(Hp.V.same(m, m2, l), Hp.Agree(rest, m, m2), ha)
      +hr = K.bool.and_r(Hp.V.same(m, m2, l), Hp.Agree(rest, m, m2), ha)
      +ep = Equal.cong(List<&2, U32>, Nat, z => Hp.V.occ(z, c), Hp.Ptrs(m2, l), Hp.Ptrs(m, l), wk.v_same_ptrs(m, m2, l, hl))
      +er = wk.agree_v_refs(rest, m, m2, c, hr)
      Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(m2, l), c), Hp.V.refs(rest, m2, c)),
        Nat.add(Hp.V.occ(Hp.Ptrs(m, l), c), Hp.V.refs(rest, m2, c)),
        Nat.add(Hp.V.occ(Hp.Ptrs(m, l), c), Hp.V.refs(rest, m, c)),
        Equal.cong(Nat, Nat, z => Nat.add(z, Hp.V.refs(rest, m2, c)), Hp.V.occ(Hp.Ptrs(m2, l), c), Hp.V.occ(Hp.Ptrs(m, l), c), ep),
        Equal.cong(Nat, Nat, z => Nat.add(Hp.V.occ(Hp.Ptrs(m, l), c), z), Hp.V.refs(rest, m2, c), Hp.V.refs(rest, m, c), er))

def wk.cnt_go_mem(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +c: U32,
  +hcnt: {Hp.Cnt.go(cs, m, L, rs) == True{} : Bool}, +hmem: {K.Mem(cs, c) == True{} : Bool},
  +hc: {Hp.V.counted(m, c) == True{} : Bool}) ->
  {U32.to_nat(Hp.Fd(1n, m, c)) == Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)) : Nat}:
  match cs:
    case Nil{}:
      K.bool.ff({U32.to_nat(Hp.Fd(1n, m, c)) == Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)) : Nat}, hmem)
    case Con{+l, +rest}:
      +hl = K.bool.and_l(Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs, l))),
        Hp.Cnt.go(rest, m, L, rs), hcnt)
      wk.or_elim(U32.is_eq(l, c), K.Mem(rest, c), {U32.to_nat(Hp.Fd(1n, m, c)) == Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)) : Nat}, hmem,
        heq => (
          +el = wk.u32_eq_ok(l, c, heq)
          +hlc = {(%el : {Bool.not(Hp.V.counted(m, _)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, _)), Nat.add(Hp.V.refs(L, m, _), Hp.Rt.count(rs, _))) == True{} : Bool}; hl) :
            {Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))) == True{} : Bool}}
          wk.or_elim(Bool.not(Hp.V.counted(m, c)), Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c))),
            {U32.to_nat(Hp.Fd(1n, m, c)) == Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)) : Nat}, hlc,
            hnc => K.bool.tf({U32.to_nat(Hp.Fd(1n, m, c)) == Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)) : Nat},
              Equal.trans(Bool, True{}, Bool.not(Hp.V.counted(m, c)), False{},
                Equal.sym(Bool, Bool.not(Hp.V.counted(m, c)), True{}, hnc),
                Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.counted(m, c), True{}, hc))),
            heq_n => K.nat.is_eq_ok(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)), heq_n))),
        hmr => wk.cnt_go_mem(rest, m, L, rs, c, hr, hmr, hc))

def wk.u32_lt_inc_le(a: U32, b: U32, +hlt: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.is_le(U32.inc(a), b) == True{} : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      wk.word_lt_inc_le(32n, wa, wb, hlt)

def wk.prj_c2_bound(+x: Hp.Cx, +st0: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c1: U32, +a: Bk.Term, +c2: U32,
  +h0: {Hp.H(x, st0, L, rs, fs, chs) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  +h1: {Hp.H(x, st1, L, Con{Hp.Rt{c1, 0n, a}, rs}, fs, chs) == True{} : Bool},
  +ha: {Hp.Agree(L, Lg.St.cells(st0), Lg.St.cells(st1)) == True{} : Bool},
  +hin2: {Hp.V.in(x, st1, L, c2) == True{} : Bool}) ->
  {Bool.not(Hp.V.counted(Lg.St.cells(st1), c2)) || wk.word_has_zero(32n, wk.u32_bits(Hp.Fd(1n, Lg.St.cells(st1), c2))) == True{} : Bool}:
  +m0 = Lg.St.cells(st0)
  +m1 = Lg.St.cells(st1)
  K.bool.case(Hp.V.counted(m1, c2),
    {Bool.not(Hp.V.counted(m1, c2)) || wk.word_has_zero(32n, wk.u32_bits(Hp.Fd(1n, m1, c2))) == True{} : Bool},
    hcnt1 => (
      +hcnt1_l = K.bool.and_l(U32.is_lt(Hp.Tg(m1, c2), 19) && Bool.not(Hp.Fl(m1, c2, Mc.F.static())),
        Bool.not(Hp.Fl(m1, c2, Mc.F.build())), hcnt1)
      +hnst1 = K.bool.not_t(Hp.Fl(m1, c2, Mc.F.static()),
        K.bool.and_r(U32.is_lt(Hp.Tg(m1, c2), 19), Bool.not(Hp.Fl(m1, c2, Mc.F.static())), hcnt1_l))
      +hmem = wk.v_in_nonstatic_mem(x, st1, L, c2, hin2, hnst1)
      +hsame = wk.agree_mem_same(L, m0, m1, c2, ha, hmem)
      +ef0 = wk.v_same_f0(m0, m1, c2, hsame)
      +hcnt0 = Equal.trans(Bool, Hp.V.counted(m0, c2), Hp.V.counted(m1, c2), True{},
        Equal.cong(U32, Bool, z => U32.is_lt(U32.and(z, 63), 19) && Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) &&
          Bool.not(U32.is_ne(U32.and(z, Mc.F.build()), 0)), Hp.Fd(0n, m0, c2), Hp.Fd(0n, m1, c2),
          Equal.sym(U32, Hp.Fd(0n, m1, c2), Hp.Fd(0n, m0, c2), ef0)), hcnt1)
      +hlt0 = Hp.h.count(x, st0, L, rs, fs, chs, c2, h0, hb, K.bool.and_i(K.Mem(L, c2), Hp.V.counted(m0, c2), hmem, hcnt0))
      +ecnt0 = wk.cnt_go_mem(L, m0, L, rs, c2, wk.h_cnt(x, st0, L, rs, fs, chs, h0), hmem, hcnt0)
      +ecnt1 = wk.cnt_go_mem(L, m1, L, Con{Hp.Rt{c1, 0n, a}, rs}, c2, wk.h_cnt(x, st1, L, Con{Hp.Rt{c1, 0n, a}, rs}, fs, chs, h1), hmem, hcnt1)
      +erefs = wk.agree_v_refs(L, m0, m1, c2, ha)
      K.bool.or_r(Bool.not(Hp.V.counted(m1, c2)), wk.word_has_zero(32n, wk.u32_bits(Hp.Fd(1n, m1, c2))),
        K.bool.case(U32.is_eq(c1, c2), {wk.word_has_zero(32n, wk.u32_bits(Hp.Fd(1n, m1, c2))) == True{} : Bool},
          heq => (
            +en1 = Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m1, c2)),
              Nat.add(Hp.V.refs(L, m0, c2), 1n+Hp.Rt.count(rs, c2)), 1n+U32.to_nat(Hp.Fd(1n, m0, c2)),
              Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m1, c2)),
                Nat.add(Hp.V.refs(L, m1, c2), Hp.Rt.count(Con{Hp.Rt{c1, 0n, a}, rs}, c2)),
                Nat.add(Hp.V.refs(L, m0, c2), 1n+Hp.Rt.count(rs, c2)),
                ecnt1,
                Equal.trans(Nat, Nat.add(Hp.V.refs(L, m1, c2), Hp.Rt.count(Con{Hp.Rt{c1, 0n, a}, rs}, c2)),
                  Nat.add(Hp.V.refs(L, m0, c2), Hp.Rt.count(Con{Hp.Rt{c1, 0n, a}, rs}, c2)),
                  Nat.add(Hp.V.refs(L, m0, c2), 1n+Hp.Rt.count(rs, c2)),
                  Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(Con{Hp.Rt{c1, 0n, a}, rs}, c2)), Hp.V.refs(L, m1, c2), Hp.V.refs(L, m0, c2), erefs),
                  Equal.cong(Bool, Nat, z => Nat.add(Hp.V.refs(L, m0, c2), Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.Rt.count(rs, c2))),
                    U32.is_eq(c1, c2), True{}, heq))),
              Equal.trans(Nat, Nat.add(Hp.V.refs(L, m0, c2), 1n+Hp.Rt.count(rs, c2)),
                1n+Nat.add(Hp.V.refs(L, m0, c2), Hp.Rt.count(rs, c2)), 1n+U32.to_nat(Hp.Fd(1n, m0, c2)),
                wk.add_succ_r(Hp.V.refs(L, m0, c2), Hp.Rt.count(rs, c2)),
                Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Hp.V.refs(L, m0, c2), Hp.Rt.count(rs, c2)), U32.to_nat(Hp.Fd(1n, m0, c2)),
                  Equal.sym(Nat, U32.to_nat(Hp.Fd(1n, m0, c2)), Nat.add(Hp.V.refs(L, m0, c2), Hp.Rt.count(rs, c2)), ecnt0))))
            +hhz0 = wk.u32_lt_hz(Hp.Fd(1n, m0, c2), 2147483648, hlt0)
            +einc0 = wk.u32_inc_nat_hz(Hp.Fd(1n, m0, c2), hhz0)
            +eu = wk.u32_eq_of_nat_eq(Hp.Fd(1n, m1, c2), U32.inc(Hp.Fd(1n, m0, c2)),
              Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m1, c2)), 1n+U32.to_nat(Hp.Fd(1n, m0, c2)), U32.to_nat(U32.inc(Hp.Fd(1n, m0, c2))),
                en1, Equal.sym(Nat, U32.to_nat(U32.inc(Hp.Fd(1n, m0, c2))), 1n+U32.to_nat(Hp.Fd(1n, m0, c2)), einc0)))
            +hle = wk.u32_lt_inc_le(Hp.Fd(1n, m0, c2), 2147483648, hlt0)
            +hhz_inc = wk.u32_le_hz(U32.inc(Hp.Fd(1n, m0, c2)), 2147483648, hle, {==})
            Equal.trans(Bool, wk.word_has_zero(32n, wk.u32_bits(Hp.Fd(1n, m1, c2))),
              wk.word_has_zero(32n, wk.u32_bits(U32.inc(Hp.Fd(1n, m0, c2)))), True{},
              Equal.cong(U32, Bool, z => wk.word_has_zero(32n, wk.u32_bits(z)), Hp.Fd(1n, m1, c2), U32.inc(Hp.Fd(1n, m0, c2)), eu),
              hhz_inc)),
          hne => (
            +en1 = Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m1, c2)),
              Nat.add(Hp.V.refs(L, m0, c2), Hp.Rt.count(rs, c2)), U32.to_nat(Hp.Fd(1n, m0, c2)),
              Equal.trans(Nat, U32.to_nat(Hp.Fd(1n, m1, c2)),
                Nat.add(Hp.V.refs(L, m1, c2), Hp.Rt.count(Con{Hp.Rt{c1, 0n, a}, rs}, c2)),
                Nat.add(Hp.V.refs(L, m0, c2), Hp.Rt.count(rs, c2)),
                ecnt1,
                Equal.trans(Nat, Nat.add(Hp.V.refs(L, m1, c2), Hp.Rt.count(Con{Hp.Rt{c1, 0n, a}, rs}, c2)),
                  Nat.add(Hp.V.refs(L, m0, c2), Hp.Rt.count(Con{Hp.Rt{c1, 0n, a}, rs}, c2)),
                  Nat.add(Hp.V.refs(L, m0, c2), Hp.Rt.count(rs, c2)),
                  Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(Con{Hp.Rt{c1, 0n, a}, rs}, c2)), Hp.V.refs(L, m1, c2), Hp.V.refs(L, m0, c2), erefs),
                  Equal.cong(Bool, Nat, z => Nat.add(Hp.V.refs(L, m0, c2), Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.Rt.count(rs, c2))),
                    U32.is_eq(c1, c2), False{}, hne))),
              Equal.sym(Nat, U32.to_nat(Hp.Fd(1n, m0, c2)), Nat.add(Hp.V.refs(L, m0, c2), Hp.Rt.count(rs, c2)), ecnt0))
            +eu = wk.u32_eq_of_nat_eq(Hp.Fd(1n, m1, c2), Hp.Fd(1n, m0, c2), en1)
            Equal.trans(Bool, wk.word_has_zero(32n, wk.u32_bits(Hp.Fd(1n, m1, c2))),
              wk.word_has_zero(32n, wk.u32_bits(Hp.Fd(1n, m0, c2))), True{},
              Equal.cong(U32, Bool, z => wk.word_has_zero(32n, wk.u32_bits(z)), Hp.Fd(1n, m1, c2), Hp.Fd(1n, m0, c2), eu),
              wk.u32_lt_hz(Hp.Fd(1n, m0, c2), 2147483648, hlt0)))))),
    hnc1 => K.bool.or_l(Bool.not(Hp.V.counted(m1, c2)), wk.word_has_zero(32n, wk.u32_bits(Hp.Fd(1n, m1, c2))),
      Equal.cong(Bool, Bool, z => Bool.not(z), Hp.V.counted(m1, c2), False{}, hnc1)))

def wk.ptrs_store_other(+m: Cr.Cir.Cells, +k: Nat, +o: U32, +v: U32, +c: U32,
  +hne: {U32.is_eq(c, o) == False{} : Bool}) ->
  {Hp.Ptrs(Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v)), c) == Hp.Ptrs(m, c) : List<&2, U32>}:
  +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
  +ec = wk.cells_get_set_ne(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v), c, wk.u32_eq_sym_f(c, o, hne))
  Equal.cong(Cr.Cir.Cell, List<&2, U32>, z => (
    +mk = Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.build()), 0),
      U32.and(Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, z), 63)), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, z), 57344), 13n))),
      Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, z), 63)))
    Hp.V.opt(U32.and(mk, 1), Cr.Cir.Cell.get(2n, z), Hp.V.opt(U32.and(mk, 2), Cr.Cir.Cell.get(3n, z), Hp.V.opt(U32.and(mk, 4), Cr.Cir.Cell.get(4n, z), [])))),
    Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), ec)

def wk.clo_store_arg(cs: List<&2, U32>, +x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +ca: U32, +c2: U32,
  +htg: {Hp.Tg(Lg.St.cells(st), ca) == Mc.K.arg() : U32},
  +hnb: {Hp.Fl(Lg.St.cells(st), ca, Mc.F.build()) == False{} : Bool},
  +hin2: {Hp.V.in(x, st, L, c2) == True{} : Bool},
  +hclo: {Hp.Clo.go(cs, x, st, L) == True{} : Bool}) ->
  {Hp.Clo.go(cs, x, Lg.St.store(st, 2n, ca, c2), L) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      match st:
        case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
          +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
          +s2 = Lg.St.store(s0, 2n, ca, c2)
          +m2 = Cr.Cir.Cells.set(cells, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(cells, ca), c2))
          +hl = K.bool.and_l(Hp.V.all.in(Hp.Ptrs(cells, l), x, s0, L), Hp.Clo.go(rest, x, s0, L), hclo)
          +hr = K.bool.and_r(Hp.V.all.in(Hp.Ptrs(cells, l), x, s0, L), Hp.Clo.go(rest, x, s0, L), hclo)
          +hl2 = K.bool.case(U32.is_eq(l, ca), {Hp.V.all.in(Hp.Ptrs(m2, l), x, s2, L) == True{} : Bool},
            heq => (
              +el = wk.u32_eq_ok(l, ca, heq)
              +ef0 = wk.fd_store_other_field(cells, 2n, ca, c2, 0n, ca, {==}, {==}, {==})
              +ef2 = wk.fd_store_same(cells, 2n, ca, c2, 2n, {==}, {==})
              +htg2 = Equal.trans(U32, Hp.Tg(m2, ca), Hp.Tg(cells, ca), Mc.K.arg(),
                Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, ca), Hp.Fd(0n, cells, ca), ef0), htg)
              +hnb2 = Equal.trans(Bool, Hp.Fl(m2, ca, Mc.F.build()), Hp.Fl(cells, ca, Mc.F.build()), False{},
                Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m2, ca), Hp.Fd(0n, cells, ca), ef0), hnb)
              +ep = Equal.trans(List<&2, U32>, Hp.Ptrs(m2, l), Hp.Ptrs(m2, ca), [c2],
                Equal.cong(U32, List<&2, U32>, z => Hp.Ptrs(m2, z), l, ca, el),
                Equal.trans(List<&2, U32>, Hp.Ptrs(m2, ca), [Hp.Fd(2n, m2, ca)], [c2],
                  wk.arg_ptrs(m2, ca, htg2, hnb2), Equal.cong(U32, List<&2, U32>, z => [z], Hp.Fd(2n, m2, ca), c2, ef2)))
              +hin2_s2 = Equal.trans(Bool, Hp.V.in(x, s2, L, c2), Hp.V.in(x, s0, L, c2), True{},
                wk.v_in_store_non0(x, s0, L, 2n, ca, c2, c2, {==}, {==}), hin2)
              Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m2, l), x, s2, L), Hp.V.all.in([c2], x, s2, L), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s2, L), Hp.Ptrs(m2, l), [c2], ep),
                K.bool.and_i(Hp.V.in(x, s2, L, c2), True{}, hin2_s2, {==}))),
            hne => (
              +ep = wk.ptrs_store_other(cells, 2n, ca, c2, l, hne)
              Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(m2, l), x, s2, L), Hp.V.all.in(Hp.Ptrs(cells, l), x, s2, L), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s2, L), Hp.Ptrs(m2, l), Hp.Ptrs(cells, l), ep),
                Equal.trans(Bool, Hp.V.all.in(Hp.Ptrs(cells, l), x, s2, L), Hp.V.all.in(Hp.Ptrs(cells, l), x, s0, L), True{},
                  wk.all_in_store_non0(Hp.Ptrs(cells, l), x, s0, L, 2n, ca, c2, {==}, {==}), hl))))
          K.bool.and_i(Hp.V.all.in(Hp.Ptrs(m2, l), x, s2, L), Hp.Clo.go(rest, x, s2, L), hl2,
            wk.clo_store_arg(rest, x, s0, L, ca, c2, htg, hnb, hin2, hr))

def wk.v_refs_disj(cs: List<&2, U32>, +m: Cr.Cir.Cells, +k: Nat, +o: U32, +v: U32, +l: U32,
  +hnm: {K.Mem(cs, o) == False{} : Bool}) ->
  {Hp.V.refs(cs, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v)), l) == Hp.V.refs(cs, m, l) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
      +hne = wk.or_fl(U32.is_eq(c, o), K.Mem(rest, o), hnm)
      +hnmr = wk.or_fr(U32.is_eq(c, o), K.Mem(rest, o), hnm)
      +ep = Equal.cong(List<&2, U32>, Nat, z => Hp.V.occ(z, l), Hp.Ptrs(m2, c), Hp.Ptrs(m, c), wk.ptrs_store_other(m, k, o, v, c, hne))
      +er = wk.v_refs_disj(rest, m, k, o, v, l, hnmr)
      Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(m2, c), l), Hp.V.refs(rest, m2, l)),
        Nat.add(Hp.V.occ(Hp.Ptrs(m, c), l), Hp.V.refs(rest, m2, l)),
        Nat.add(Hp.V.occ(Hp.Ptrs(m, c), l), Hp.V.refs(rest, m, l)),
        Equal.cong(Nat, Nat, z => Nat.add(z, Hp.V.refs(rest, m2, l)), Hp.V.occ(Hp.Ptrs(m2, c), l), Hp.V.occ(Hp.Ptrs(m, c), l), ep),
        Equal.cong(Nat, Nat, z => Nat.add(Hp.V.occ(Hp.Ptrs(m, c), l), z), Hp.V.refs(rest, m2, l), Hp.V.refs(rest, m, l), er))

def wk.add_comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, wk.add_zero_r(b))
    case 1n++p:
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, b), Nat.add(b, p), wk.add_comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), wk.add_succ_r(b, p)))

def wk.add_swap_r(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(b, Nat.add(a, c)) : Nat}:
  Equal.trans(Nat, Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, b), c), Nat.add(b, Nat.add(a, c)),
    Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), wk.add_assoc(a, b, c)),
    Equal.trans(Nat, Nat.add(Nat.add(a, b), c), Nat.add(Nat.add(b, a), c), Nat.add(b, Nat.add(a, c)),
      Equal.cong(Nat, Nat, z => Nat.add(z, c), Nat.add(a, b), Nat.add(b, a), wk.add_comm(a, b)),
      wk.add_assoc(b, a, c)))

def wk.refs_swap_one(cs: List<&2, U32>, +m: Cr.Cir.Cells, +ca: U32, +wx: U32, +c2: U32, +l: U32,
  +hnd: {Hp.V.nodup(cs) == True{} : Bool}, +hmem: {K.Mem(cs, ca) == True{} : Bool},
  +ep1: {Hp.Ptrs(m, ca) == [wx] : List<&2, U32>},
  +ep2: {Hp.Ptrs(Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2)), ca) == [c2] : List<&2, U32>}) ->
  {Nat.add(Hp.V.refs(cs, Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2)), l),
    Bool.pick(Nat, U32.is_eq(wx, l), 1n, 0n)) ==
    Nat.add(Hp.V.refs(cs, m, l), Bool.pick(Nat, U32.is_eq(c2, l), 1n, 0n)) : Nat}:
  match cs:
    case Nil{}:
      K.bool.ff({Nat.add(Hp.V.refs([], Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2)), l),
          Bool.pick(Nat, U32.is_eq(wx, l), 1n, 0n)) ==
        Nat.add(Hp.V.refs([], m, l), Bool.pick(Nat, U32.is_eq(c2, l), 1n, 0n)) : Nat}, hmem)
    case Con{+c, +rest}:
      +m2 = Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2))
      +hnm_c = K.bool.not_t(K.Mem(rest, c), K.bool.and_l(Bool.not(K.Mem(rest, c)), Hp.V.nodup(rest), hnd))
      +hnd_r = K.bool.and_r(Bool.not(K.Mem(rest, c)), Hp.V.nodup(rest), hnd)
      +pw = Bool.pick(Nat, U32.is_eq(wx, l), 1n, 0n)
      +pc = Bool.pick(Nat, U32.is_eq(c2, l), 1n, 0n)
      K.bool.case(U32.is_eq(c, ca),
        {Nat.add(Hp.V.refs(Con{c, rest}, m2, l), pw) == Nat.add(Hp.V.refs(Con{c, rest}, m, l), pc) : Nat},
        heq => (
          +ec = wk.u32_eq_ok(c, ca, heq)
          +hnm_ca = {(%ec : {K.Mem(rest, _) == False{} : Bool}; hnm_c) : {K.Mem(rest, ca) == False{} : Bool}}
          +er = wk.v_refs_disj(rest, m, 2n, ca, c2, l, hnm_ca)
          +eo1 = Equal.trans(Nat, Hp.V.occ(Hp.Ptrs(m, c), l), Hp.V.occ([wx], l), pw,
            Equal.cong(List<&2, U32>, Nat, z => Hp.V.occ(z, l), Hp.Ptrs(m, c), [wx],
              Equal.trans(List<&2, U32>, Hp.Ptrs(m, c), Hp.Ptrs(m, ca), [wx],
                Equal.cong(U32, List<&2, U32>, z => Hp.Ptrs(m, z), c, ca, ec), ep1)),
            wk.add_zero_r(pw))
          +eo2 = Equal.trans(Nat, Hp.V.occ(Hp.Ptrs(m2, c), l), Hp.V.occ([c2], l), pc,
            Equal.cong(List<&2, U32>, Nat, z => Hp.V.occ(z, l), Hp.Ptrs(m2, c), [c2],
              Equal.trans(List<&2, U32>, Hp.Ptrs(m2, c), Hp.Ptrs(m2, ca), [c2],
                Equal.cong(U32, List<&2, U32>, z => Hp.Ptrs(m2, z), c, ca, ec), ep2)),
            wk.add_zero_r(pc))
          +lhs = Equal.trans(Nat, Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m2, c), l), Hp.V.refs(rest, m2, l)), pw),
            Nat.add(Nat.add(pc, Hp.V.refs(rest, m, l)), pw), Nat.add(pc, Nat.add(Hp.V.refs(rest, m, l), pw)),
            Equal.trans(Nat, Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m2, c), l), Hp.V.refs(rest, m2, l)), pw),
              Nat.add(Nat.add(pc, Hp.V.refs(rest, m2, l)), pw), Nat.add(Nat.add(pc, Hp.V.refs(rest, m, l)), pw),
              Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, Hp.V.refs(rest, m2, l)), pw), Hp.V.occ(Hp.Ptrs(m2, c), l), pc, eo2),
              Equal.cong(Nat, Nat, z => Nat.add(Nat.add(pc, z), pw), Hp.V.refs(rest, m2, l), Hp.V.refs(rest, m, l), er)),
            wk.add_assoc(pc, Hp.V.refs(rest, m, l), pw))
          +rhs = Equal.trans(Nat, Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m, c), l), Hp.V.refs(rest, m, l)), pc),
            Nat.add(Nat.add(pw, Hp.V.refs(rest, m, l)), pc), Nat.add(pw, Nat.add(Hp.V.refs(rest, m, l), pc)),
            Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, Hp.V.refs(rest, m, l)), pc), Hp.V.occ(Hp.Ptrs(m, c), l), pw, eo1),
            wk.add_assoc(pw, Hp.V.refs(rest, m, l), pc))
          +mid = Equal.trans(Nat, Nat.add(pc, Nat.add(Hp.V.refs(rest, m, l), pw)),
            Nat.add(pc, Nat.add(pw, Hp.V.refs(rest, m, l))), Nat.add(pw, Nat.add(Hp.V.refs(rest, m, l), pc)),
            Equal.cong(Nat, Nat, z => Nat.add(pc, z), Nat.add(Hp.V.refs(rest, m, l), pw), Nat.add(pw, Hp.V.refs(rest, m, l)),
              wk.add_comm(Hp.V.refs(rest, m, l), pw)),
            Equal.trans(Nat, Nat.add(pc, Nat.add(pw, Hp.V.refs(rest, m, l))),
              Nat.add(pw, Nat.add(pc, Hp.V.refs(rest, m, l))), Nat.add(pw, Nat.add(Hp.V.refs(rest, m, l), pc)),
              wk.add_swap_r(pc, pw, Hp.V.refs(rest, m, l)),
              Equal.cong(Nat, Nat, z => Nat.add(pw, z), Nat.add(pc, Hp.V.refs(rest, m, l)), Nat.add(Hp.V.refs(rest, m, l), pc),
                wk.add_comm(pc, Hp.V.refs(rest, m, l)))))
          Equal.trans(Nat, Nat.add(Hp.V.refs(Con{c, rest}, m2, l), pw), Nat.add(pc, Nat.add(Hp.V.refs(rest, m, l), pw)),
            Nat.add(Hp.V.refs(Con{c, rest}, m, l), pc), lhs,
            Equal.trans(Nat, Nat.add(pc, Nat.add(Hp.V.refs(rest, m, l), pw)), Nat.add(pw, Nat.add(Hp.V.refs(rest, m, l), pc)),
              Nat.add(Hp.V.refs(Con{c, rest}, m, l), pc), mid,
              Equal.sym(Nat, Nat.add(Hp.V.refs(Con{c, rest}, m, l), pc), Nat.add(pw, Nat.add(Hp.V.refs(rest, m, l), pc)), rhs)))),
        hne => (
          +hmem_r = wk.or_elim(U32.is_eq(c, ca), K.Mem(rest, ca), {K.Mem(rest, ca) == True{} : Bool}, hmem,
            ht => K.bool.tf2({K.Mem(rest, ca) == True{} : Bool}, U32.is_eq(c, ca), ht, hne), hr => hr)
          +eo = Equal.cong(List<&2, U32>, Nat, z => Hp.V.occ(z, l), Hp.Ptrs(m2, c), Hp.Ptrs(m, c), wk.ptrs_store_other(m, 2n, ca, c2, c, hne))
          +ih = wk.refs_swap_one(rest, m, ca, wx, c2, l, hnd_r, hmem_r, ep1, ep2)
          Equal.trans(Nat, Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m2, c), l), Hp.V.refs(rest, m2, l)), pw),
            Nat.add(Hp.V.occ(Hp.Ptrs(m, c), l), Nat.add(Hp.V.refs(rest, m2, l), pw)),
            Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m, c), l), Hp.V.refs(rest, m, l)), pc),
            Equal.trans(Nat, Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m2, c), l), Hp.V.refs(rest, m2, l)), pw),
              Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m, c), l), Hp.V.refs(rest, m2, l)), pw),
              Nat.add(Hp.V.occ(Hp.Ptrs(m, c), l), Nat.add(Hp.V.refs(rest, m2, l), pw)),
              Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, Hp.V.refs(rest, m2, l)), pw), Hp.V.occ(Hp.Ptrs(m2, c), l), Hp.V.occ(Hp.Ptrs(m, c), l), eo),
              wk.add_assoc(Hp.V.occ(Hp.Ptrs(m, c), l), Hp.V.refs(rest, m2, l), pw)),
            Equal.trans(Nat, Nat.add(Hp.V.occ(Hp.Ptrs(m, c), l), Nat.add(Hp.V.refs(rest, m2, l), pw)),
              Nat.add(Hp.V.occ(Hp.Ptrs(m, c), l), Nat.add(Hp.V.refs(rest, m, l), pc)),
              Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m, c), l), Hp.V.refs(rest, m, l)), pc),
              Equal.cong(Nat, Nat, z => Nat.add(Hp.V.occ(Hp.Ptrs(m, c), l), z),
                Nat.add(Hp.V.refs(rest, m2, l), pw), Nat.add(Hp.V.refs(rest, m, l), pc), ih),
              Equal.sym(Nat, Nat.add(Nat.add(Hp.V.occ(Hp.Ptrs(m, c), l), Hp.V.refs(rest, m, l)), pc),
                Nat.add(Hp.V.occ(Hp.Ptrs(m, c), l), Nat.add(Hp.V.refs(rest, m, l), pc)),
                wk.add_assoc(Hp.V.occ(Hp.Ptrs(m, c), l), Hp.V.refs(rest, m, l), pc))))))

def wk.cnt_store_arg_replace(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +ca: U32, +wx: U32, +tw: Bk.Term, +c2: U32, +b: Bk.Term,
  +hnd: {Hp.V.nodup(L) == True{} : Bool}, +hmem: {K.Mem(L, ca) == True{} : Bool},
  +ep1: {Hp.Ptrs(m, ca) == [wx] : List<&2, U32>},
  +ep2: {Hp.Ptrs(Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2)), ca) == [c2] : List<&2, U32>},
  +hcnt: {Hp.Cnt.go(cs, m, L, Con{Hp.Rt{c2, 0n, b}, rs}) == True{} : Bool}) ->
  {Hp.Cnt.go(cs, Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2)), L, Con{Hp.Rt{wx, 0n, tw}, rs}) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +m2 = Cr.Cir.Cells.set(m, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(m, ca), c2))
      +rs1 = {Con{Hp.Rt{c2, 0n, b}, rs} : List<&2, Hp.Rt>}
      +rs2 = {Con{Hp.Rt{wx, 0n, tw}, rs} : List<&2, Hp.Rt>}
      +hl = K.bool.and_l(Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs1, l))),
        Hp.Cnt.go(rest, m, L, rs1), hcnt)
      +hr = K.bool.and_r(Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs1, l))),
        Hp.Cnt.go(rest, m, L, rs1), hcnt)
      +ecnt = wk.v_counted_store_non0(m, 2n, ca, c2, l, {==}, {==})
      +ef1 = wk.fd_store_other_field(m, 2n, ca, c2, 1n, l, {==}, {==}, {==})
      +esw = wk.refs_swap_one(L, m, ca, wx, c2, l, hnd, hmem, ep1, ep2)
      +esum = Equal.trans(Nat, Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(rs2, l)),
        Nat.add(Nat.add(Hp.V.refs(L, m2, l), Bool.pick(Nat, U32.is_eq(wx, l), 1n, 0n)), Hp.Rt.count(rs, l)),
        Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs1, l)),
        Equal.sym(Nat, Nat.add(Nat.add(Hp.V.refs(L, m2, l), Bool.pick(Nat, U32.is_eq(wx, l), 1n, 0n)), Hp.Rt.count(rs, l)),
          Nat.add(Hp.V.refs(L, m2, l), Nat.add(Bool.pick(Nat, U32.is_eq(wx, l), 1n, 0n), Hp.Rt.count(rs, l))),
          wk.add_assoc(Hp.V.refs(L, m2, l), Bool.pick(Nat, U32.is_eq(wx, l), 1n, 0n), Hp.Rt.count(rs, l))),
        Equal.trans(Nat, Nat.add(Nat.add(Hp.V.refs(L, m2, l), Bool.pick(Nat, U32.is_eq(wx, l), 1n, 0n)), Hp.Rt.count(rs, l)),
          Nat.add(Nat.add(Hp.V.refs(L, m, l), Bool.pick(Nat, U32.is_eq(c2, l), 1n, 0n)), Hp.Rt.count(rs, l)),
          Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs1, l)),
          Equal.cong(Nat, Nat, z => Nat.add(z, Hp.Rt.count(rs, l)),
            Nat.add(Hp.V.refs(L, m2, l), Bool.pick(Nat, U32.is_eq(wx, l), 1n, 0n)),
            Nat.add(Hp.V.refs(L, m, l), Bool.pick(Nat, U32.is_eq(c2, l), 1n, 0n)), esw),
          wk.add_assoc(Hp.V.refs(L, m, l), Bool.pick(Nat, U32.is_eq(c2, l), 1n, 0n), Hp.Rt.count(rs, l))))
      +hl2 = Equal.trans(Bool, Bool.not(Hp.V.counted(m2, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, l)), Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(rs2, l))),
        Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs1, l))), True{},
        Equal.trans(Bool, Bool.not(Hp.V.counted(m2, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, l)), Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(rs2, l))),
          Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, l)), Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(rs2, l))),
          Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs1, l))),
          Equal.cong(Bool, Bool, z => Bool.not(z) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, l)), Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(rs2, l))),
            Hp.V.counted(m2, l), Hp.V.counted(m, l), ecnt),
          Equal.trans(Bool, Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, l)), Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(rs2, l))),
            Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(rs2, l))),
            Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs1, l))),
            Equal.cong(U32, Bool, z => Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(z), Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(rs2, l))),
              Hp.Fd(1n, m2, l), Hp.Fd(1n, m, l), ef1),
            Equal.cong(Nat, Bool, z => Bool.not(Hp.V.counted(m, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, l)), z),
              Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(rs2, l)), Nat.add(Hp.V.refs(L, m, l), Hp.Rt.count(rs1, l)), esum))), hl)
      K.bool.and_i(Bool.not(Hp.V.counted(m2, l)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m2, l)), Nat.add(Hp.V.refs(L, m2, l), Hp.Rt.count(rs2, l))),
        Hp.Cnt.go(rest, m2, L, rs2), hl2, wk.cnt_store_arg_replace(rest, m, L, rs, ca, wx, tw, c2, b, hnd, hmem, ep1, ep2, hr))

def wk.h_prj_replace.fin(+x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +ch: U32, +ag1: A.Ag, +q: Bk.Quan, +k: Bool, +tw: Bk.Term, +xs: List<&2, A.Ag>,
  +c2: U32, +b: Bk.Term,
  +hh: {Hp.H(x, st, L, Con{Hp.Rt{c2, 0n, b}, rs}, fs, Con{Hp.Ch{ch, Con{ag1, Con{A.Ag{q, k, tw}, xs}}}, chs}) == True{} : Bool},
  +hroom2: {Hp.Room(x, Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2), L) == True{} : Bool},
  +hcnt2: {Hp.Cnt(Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)), L,
    Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), ch)), 0n, tw}, rs}) == True{} : Bool},
  +hclo2: {Hp.Clo(x, Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2), L) == True{} : Bool},
  +hrts2: {Hp.Rts(Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), ch)), 0n, tw}, rs},
    x, Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)) == True{} : Bool},
  +erts_c: {Hp.Rts.cells(rs, Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)) == Hp.Rts.cells(rs, st) : List<&2, U32>},
  +ewx_c: {Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)),
    Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), ch))) ==
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), ch))) : List<&2, U32>},
  +ec2_c: {Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)), c2) ==
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c2) : List<&2, U32>},
  +ep1_ca: {Hp.Ptrs(Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), ch)) ==
    [Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), ch))] : List<&2, U32>},
  +ep2_ca: {Hp.Ptrs(Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)), Hp.Fd(1n, Lg.St.cells(st), ch)) ==
    [c2] : List<&2, U32>},
  +ech_cp: {Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)), ch),
    Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)) ==
    Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), ch), st) : List<&2, U32>},
  +ef1_ch: {Hp.Fd(1n, Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)), ch) ==
    Hp.Fd(1n, Lg.St.cells(st), ch) : U32},
  +ef1_ca: {Hp.Fd(1n, Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)), Hp.Fd(1n, Lg.St.cells(st), ch)) ==
    Hp.Fd(1n, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), ch)) : U32},
  +hch_p7: {Hp.V.own(x, Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2), ch) &&
    Cr.Cir.is_cell(ch, Lg.St.image(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)),
      Lg.St.first(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)),
      Lg.St.next(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2))) &&
    Bool.not(Hp.Fl(Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)), ch, Mc.F.static())) &&
    U32.is_eq(Hp.Tg(Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)), ch), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)), ch), Mc.Img.quan(Hp.V.ag.q(ag1))) &&
    Hp.V.beq(Hp.Fl(Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)), ch, Mc.F.known()), Hp.V.ag.k(ag1)) &&
    Hp.V.held.at(x, Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2),
      Hp.Fd(2n, Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)), ch), 0n, Hp.V.ag.t(ag1)) == True{} : Bool},
  +hca_p7: {Hp.V.own(x, Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2), Hp.Fd(1n, Lg.St.cells(st), ch)) &&
    Cr.Cir.is_cell(Hp.Fd(1n, Lg.St.cells(st), ch), Lg.St.image(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)),
      Lg.St.first(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)),
      Lg.St.next(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2))) &&
    Bool.not(Hp.Fl(Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)), Hp.Fd(1n, Lg.St.cells(st), ch), Mc.F.static())) &&
    U32.is_eq(Hp.Tg(Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)), Hp.Fd(1n, Lg.St.cells(st), ch)), Mc.K.arg()) &&
    U32.is_eq(Hp.Qn(Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)), Hp.Fd(1n, Lg.St.cells(st), ch)), Mc.Img.quan(q)) &&
    Hp.V.beq(Hp.Fl(Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)), Hp.Fd(1n, Lg.St.cells(st), ch), Mc.F.known()), k) &&
    Hp.V.held.at(x, Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2),
      Hp.Fd(2n, Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)), Hp.Fd(1n, Lg.St.cells(st), ch)), 0n, b) == True{} : Bool},
  rfrs: {Hp.Frs(fs, x, Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)) == True{} : Bool} &
    {Hp.Frs.cells(fs, Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2),
      Lg.St.reg(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2), Mc.R.sp())) ==
      Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())) : List<&2, U32>},
  rxs: {Hp.Chs.go(xs, x, Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2),
      Hp.Fd(1n, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), ch))) == True{} : Bool} &
    {Hp.Chs.nodes.go(xs, Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)),
      Hp.Fd(1n, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), ch))) ==
      Hp.Chs.nodes.go(xs, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), ch))) : List<&2, U32>} &
    {Hp.Chs.cells.go(xs, Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2),
      Hp.Fd(1n, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), ch))) ==
      Hp.Chs.cells.go(xs, st, Hp.Fd(1n, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), ch))) : List<&2, U32>},
  rchs: {Hp.Chs.all(chs, x, Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)) == True{} : Bool} &
    {Hp.Chs.nodes(chs, Lg.St.cells(Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2))) ==
      Hp.Chs.nodes(chs, Lg.St.cells(st)) : List<&2, U32>} &
    {Hp.Chs.cells(chs, Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2)) == Hp.Chs.cells(chs, st) : List<&2, U32>}) ->
  {Hp.H(x, Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2), L,
    Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), ch)), 0n, tw}, rs}, fs,
    Con{Hp.Ch{ch, Con{ag1, Con{A.Ag{q, k, b}, xs}}}, chs}) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      match rfrs:
        case (+hfrs2, efrs_c):
          match rxs:
            case (+hxs_g, (+hxs_n, hxs_c)):
              match rchs:
                case (+hchs_g, (+hchs_n, hchs_c)):
                  +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
                  +ca = Hp.Fd(1n, cells, ch)
                  +wx = Hp.Fd(2n, cells, ca)
                  +ca_nxt = Hp.Fd(1n, cells, ca)
                  +s2 = Lg.St.store(s0, 2n, ca, c2)
                  +m2 = Cr.Cir.Cells.set(cells, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(cells, ca), c2))
                  +rs1 = {Con{Hp.Rt{c2, 0n, b}, rs} : List<&2, Hp.Rt>}
                  +rs2 = {Con{Hp.Rt{wx, 0n, tw}, rs} : List<&2, Hp.Rt>}
                  +chs1 = {Con{Hp.Ch{ch, Con{ag1, Con{A.Ag{q, k, tw}, xs}}}, chs} : List<&2, Hp.Ch>}
                  +chs2 = {Con{Hp.Ch{ch, Con{ag1, Con{A.Ag{q, k, b}, xs}}}, chs} : List<&2, Hp.Ch>}
                  +hxs_g2 = Equal.trans(Bool, Hp.Chs.go(xs, x, s2, Hp.Fd(1n, m2, ca)), Hp.Chs.go(xs, x, s2, ca_nxt), True{},
                    Equal.cong(U32, Bool, z => Hp.Chs.go(xs, x, s2, z), Hp.Fd(1n, m2, ca), ca_nxt, ef1_ca), hxs_g)
                  +hgo_ca2 = K.bool.and_i(Hp.V.own(x, s2, ca) && Cr.Cir.is_cell(ca, image, first, next) &&
                      Bool.not(Hp.Fl(m2, ca, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, ca), Mc.K.arg()) &&
                      U32.is_eq(Hp.Qn(m2, ca), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m2, ca, Mc.F.known()), k) &&
                      Hp.V.held.at(x, s2, Hp.Fd(2n, m2, ca), 0n, b),
                    Hp.Chs.go(xs, x, s2, Hp.Fd(1n, m2, ca)), hca_p7, hxs_g2)
                  +hgo_ch2 = K.bool.and_i(Hp.V.own(x, s2, ch) && Cr.Cir.is_cell(ch, image, first, next) &&
                      Bool.not(Hp.Fl(m2, ch, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, ch), Mc.K.arg()) &&
                      U32.is_eq(Hp.Qn(m2, ch), Mc.Img.quan(Hp.V.ag.q(ag1))) && Hp.V.beq(Hp.Fl(m2, ch, Mc.F.known()), Hp.V.ag.k(ag1)) &&
                      Hp.V.held.at(x, s2, Hp.Fd(2n, m2, ch), 0n, Hp.V.ag.t(ag1)),
                    Hp.Chs.go(Con{A.Ag{q, k, b}, xs}, x, s2, Hp.Fd(1n, m2, ch)),
                    hch_p7,
                    Equal.trans(Bool, Hp.Chs.go(Con{A.Ag{q, k, b}, xs}, x, s2, Hp.Fd(1n, m2, ch)),
                      Hp.Chs.go(Con{A.Ag{q, k, b}, xs}, x, s2, ca), True{},
                      Equal.cong(U32, Bool, z => Hp.Chs.go(Con{A.Ag{q, k, b}, xs}, x, s2, z), Hp.Fd(1n, m2, ch), ca, ef1_ch), hgo_ca2))
                  +hall2 = K.bool.and_i(Hp.Chs.go(Con{ag1, Con{A.Ag{q, k, b}, xs}}, x, s2, ch), Hp.Chs.all(chs, x, s2), hgo_ch2, hchs_g)
                  +en_ca = Equal.trans(List<&2, U32>, Hp.Chs.nodes.go(Con{A.Ag{q, k, b}, xs}, m2, Hp.Fd(1n, m2, ch)),
                    Con{ca, Hp.Chs.nodes.go(xs, m2, Hp.Fd(1n, m2, ca))}, Con{ca, Hp.Chs.nodes.go(xs, cells, ca_nxt)},
                    Equal.cong(U32, List<&2, U32>, z => Hp.Chs.nodes.go(Con{A.Ag{q, k, b}, xs}, m2, z), Hp.Fd(1n, m2, ch), ca, ef1_ch),
                    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{ca, z},
                      Hp.Chs.nodes.go(xs, m2, Hp.Fd(1n, m2, ca)), Hp.Chs.nodes.go(xs, cells, ca_nxt),
                      Equal.trans(List<&2, U32>, Hp.Chs.nodes.go(xs, m2, Hp.Fd(1n, m2, ca)), Hp.Chs.nodes.go(xs, m2, ca_nxt),
                        Hp.Chs.nodes.go(xs, cells, ca_nxt),
                        Equal.cong(U32, List<&2, U32>, z => Hp.Chs.nodes.go(xs, m2, z), Hp.Fd(1n, m2, ca), ca_nxt, ef1_ca), hxs_n)))
                  +en2 = Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{ch, z},
                    List.append(&2, U32, Hp.Chs.nodes.go(Con{A.Ag{q, k, b}, xs}, m2, Hp.Fd(1n, m2, ch)), Hp.Chs.nodes(chs, m2)),
                    List.append(&2, U32, Con{ca, Hp.Chs.nodes.go(xs, cells, ca_nxt)}, Hp.Chs.nodes(chs, cells)),
                    Equal.trans(List<&2, U32>,
                      List.append(&2, U32, Hp.Chs.nodes.go(Con{A.Ag{q, k, b}, xs}, m2, Hp.Fd(1n, m2, ch)), Hp.Chs.nodes(chs, m2)),
                      List.append(&2, U32, Con{ca, Hp.Chs.nodes.go(xs, cells, ca_nxt)}, Hp.Chs.nodes(chs, m2)),
                      List.append(&2, U32, Con{ca, Hp.Chs.nodes.go(xs, cells, ca_nxt)}, Hp.Chs.nodes(chs, cells)),
                      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.nodes(chs, m2)),
                        Hp.Chs.nodes.go(Con{A.Ag{q, k, b}, xs}, m2, Hp.Fd(1n, m2, ch)), Con{ca, Hp.Chs.nodes.go(xs, cells, ca_nxt)}, en_ca),
                      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Con{ca, Hp.Chs.nodes.go(xs, cells, ca_nxt)}, z),
                        Hp.Chs.nodes(chs, m2), Hp.Chs.nodes(chs, cells), hchs_n)))
                  +hnd1 = K.bool.and_r(Hp.Chs.all(chs1, x, s0), Hp.V.nodup(Hp.Chs.nodes(chs1, cells)), wk.h_chs(x, s0, L, rs1, fs, chs1, hh))
                  +hnd2 = Equal.trans(Bool, Hp.V.nodup(Hp.Chs.nodes(chs2, m2)), Hp.V.nodup(Hp.Chs.nodes(chs1, cells)), True{},
                    Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), Hp.Chs.nodes(chs2, m2), Hp.Chs.nodes(chs1, cells), en2), hnd1)
                  +hchs2 = K.bool.and_i(Hp.Chs.all(chs2, x, s2), Hp.V.nodup(Hp.Chs.nodes(chs2, m2)), hall2, hnd2)
                  +vc2 = Hp.V.cells(U32.to_nat(next), cells, c2)
                  +vwx = Hp.V.cells(U32.to_nat(next), cells, wx)
                  +cp_ch = Hp.V.cells.ptrs(Hp.Ptrs(cells, ch), s0)
                  +m_list = List.append(&2, U32, Hp.Rts.cells(rs, s0),
                    List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())),
                      Con{ch, List.append(&2, U32, cp_ch, [ca])}))
                  +r_list = List.append(&2, U32, Hp.Chs.cells.go(xs, s0, ca_nxt), Hp.Chs.cells(chs, s0))
                  +ecp_ca1 = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0),
                    List.append(&2, U32, vwx, []), vwx,
                    Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, s0), Hp.Ptrs(cells, ca), [wx], ep1_ca),
                    wk.append_nil(U32, vwx))
                  +ecp_ca2 = Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(m2, ca), s2),
                    List.append(&2, U32, Hp.V.cells(U32.to_nat(next), m2, c2), []), vc2,
                    Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, s2), Hp.Ptrs(m2, ca), [c2], ep2_ca),
                    Equal.trans(List<&2, U32>, List.append(&2, U32, Hp.V.cells(U32.to_nat(next), m2, c2), []),
                      Hp.V.cells(U32.to_nat(next), m2, c2), vc2,
                      wk.append_nil(U32, Hp.V.cells(U32.to_nat(next), m2, c2)), ec2_c))
                  +echs1_c = Equal.trans(List<&2, U32>, Hp.Chs.cells(chs1, s0),
                    Con{ch, List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, vwx, r_list)})},
                    List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vwx, r_list)),
                    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{ch, z},
                      List.append(&2, U32, List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), Hp.Chs.cells.go(xs, s0, ca_nxt))}), Hp.Chs.cells(chs, s0)),
                      List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, vwx, r_list)}),
                      Equal.trans(List<&2, U32>,
                        List.append(&2, U32, List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), Hp.Chs.cells.go(xs, s0, ca_nxt))}), Hp.Chs.cells(chs, s0)),
                        List.append(&2, U32, cp_ch, List.append(&2, U32, Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), Hp.Chs.cells.go(xs, s0, ca_nxt))}, Hp.Chs.cells(chs, s0))),
                        List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, vwx, r_list)}),
                        wk.append_assoc(U32, cp_ch, Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), Hp.Chs.cells.go(xs, s0, ca_nxt))}, Hp.Chs.cells(chs, s0)),
                        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, cp_ch, Con{ca, z}),
                          List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), Hp.Chs.cells.go(xs, s0, ca_nxt)), Hp.Chs.cells(chs, s0)),
                          List.append(&2, U32, vwx, r_list),
                          Equal.trans(List<&2, U32>,
                            List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), Hp.Chs.cells.go(xs, s0, ca_nxt)), Hp.Chs.cells(chs, s0)),
                            List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), r_list),
                            List.append(&2, U32, vwx, r_list),
                            wk.append_assoc(U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), Hp.Chs.cells.go(xs, s0, ca_nxt), Hp.Chs.cells(chs, s0)),
                            Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, r_list),
                              Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), vwx, ecp_ca1))))),
                    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{ch, z},
                      List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, vwx, r_list)}),
                      List.append(&2, U32, List.append(&2, U32, cp_ch, [ca]), List.append(&2, U32, vwx, r_list)),
                      Equal.sym(List<&2, U32>,
                        List.append(&2, U32, List.append(&2, U32, cp_ch, [ca]), List.append(&2, U32, vwx, r_list)),
                        List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, vwx, r_list)}),
                        wk.append_assoc(U32, cp_ch, [ca], List.append(&2, U32, vwx, r_list)))))
                  +echs2_ca = Equal.trans(List<&2, U32>, Hp.Chs.cells.go(Con{A.Ag{q, k, b}, xs}, s2, Hp.Fd(1n, m2, ch)),
                    Con{ca, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, ca), s2), Hp.Chs.cells.go(xs, s2, Hp.Fd(1n, m2, ca)))},
                    Con{ca, List.append(&2, U32, vc2, Hp.Chs.cells.go(xs, s0, ca_nxt))},
                    Equal.cong(U32, List<&2, U32>, z => Hp.Chs.cells.go(Con{A.Ag{q, k, b}, xs}, s2, z), Hp.Fd(1n, m2, ch), ca, ef1_ch),
                    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{ca, z},
                      List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, ca), s2), Hp.Chs.cells.go(xs, s2, Hp.Fd(1n, m2, ca))),
                      List.append(&2, U32, vc2, Hp.Chs.cells.go(xs, s0, ca_nxt)),
                      Equal.trans(List<&2, U32>,
                        List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, ca), s2), Hp.Chs.cells.go(xs, s2, Hp.Fd(1n, m2, ca))),
                        List.append(&2, U32, vc2, Hp.Chs.cells.go(xs, s2, Hp.Fd(1n, m2, ca))),
                        List.append(&2, U32, vc2, Hp.Chs.cells.go(xs, s0, ca_nxt)),
                        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.cells.go(xs, s2, Hp.Fd(1n, m2, ca))),
                          Hp.V.cells.ptrs(Hp.Ptrs(m2, ca), s2), vc2, ecp_ca2),
                        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, vc2, z),
                          Hp.Chs.cells.go(xs, s2, Hp.Fd(1n, m2, ca)), Hp.Chs.cells.go(xs, s0, ca_nxt),
                          Equal.trans(List<&2, U32>, Hp.Chs.cells.go(xs, s2, Hp.Fd(1n, m2, ca)), Hp.Chs.cells.go(xs, s2, ca_nxt),
                            Hp.Chs.cells.go(xs, s0, ca_nxt),
                            Equal.cong(U32, List<&2, U32>, z => Hp.Chs.cells.go(xs, s2, z), Hp.Fd(1n, m2, ca), ca_nxt, ef1_ca), hxs_c)))))
                  +echs2_c = Equal.trans(List<&2, U32>, Hp.Chs.cells(chs2, s2),
                    Con{ch, List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, vc2, r_list)})},
                    List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vc2, r_list)),
                    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{ch, z},
                      List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, ch), s2), Hp.Chs.cells.go(Con{A.Ag{q, k, b}, xs}, s2, Hp.Fd(1n, m2, ch))), Hp.Chs.cells(chs, s2)),
                      List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, vc2, r_list)}),
                      Equal.trans(List<&2, U32>,
                        List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, ch), s2), Hp.Chs.cells.go(Con{A.Ag{q, k, b}, xs}, s2, Hp.Fd(1n, m2, ch))), Hp.Chs.cells(chs, s2)),
                        List.append(&2, U32, List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, vc2, Hp.Chs.cells.go(xs, s0, ca_nxt))}), Hp.Chs.cells(chs, s0)),
                        List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, vc2, r_list)}),
                        Equal.trans(List<&2, U32>,
                          List.append(&2, U32, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, ch), s2), Hp.Chs.cells.go(Con{A.Ag{q, k, b}, xs}, s2, Hp.Fd(1n, m2, ch))), Hp.Chs.cells(chs, s2)),
                          List.append(&2, U32, List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, vc2, Hp.Chs.cells.go(xs, s0, ca_nxt))}), Hp.Chs.cells(chs, s2)),
                          List.append(&2, U32, List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, vc2, Hp.Chs.cells.go(xs, s0, ca_nxt))}), Hp.Chs.cells(chs, s0)),
                          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.cells(chs, s2)),
                            List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, ch), s2), Hp.Chs.cells.go(Con{A.Ag{q, k, b}, xs}, s2, Hp.Fd(1n, m2, ch))),
                            List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, vc2, Hp.Chs.cells.go(xs, s0, ca_nxt))}),
                            Equal.trans(List<&2, U32>,
                              List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(m2, ch), s2), Hp.Chs.cells.go(Con{A.Ag{q, k, b}, xs}, s2, Hp.Fd(1n, m2, ch))),
                              List.append(&2, U32, cp_ch, Hp.Chs.cells.go(Con{A.Ag{q, k, b}, xs}, s2, Hp.Fd(1n, m2, ch))),
                              List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, vc2, Hp.Chs.cells.go(xs, s0, ca_nxt))}),
                              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.cells.go(Con{A.Ag{q, k, b}, xs}, s2, Hp.Fd(1n, m2, ch))),
                                Hp.V.cells.ptrs(Hp.Ptrs(m2, ch), s2), cp_ch, ech_cp),
                              Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, cp_ch, z),
                                Hp.Chs.cells.go(Con{A.Ag{q, k, b}, xs}, s2, Hp.Fd(1n, m2, ch)),
                                Con{ca, List.append(&2, U32, vc2, Hp.Chs.cells.go(xs, s0, ca_nxt))}, echs2_ca))),
                          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, vc2, Hp.Chs.cells.go(xs, s0, ca_nxt))}), z),
                            Hp.Chs.cells(chs, s2), Hp.Chs.cells(chs, s0), hchs_c)),
                        Equal.trans(List<&2, U32>,
                          List.append(&2, U32, List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, vc2, Hp.Chs.cells.go(xs, s0, ca_nxt))}), Hp.Chs.cells(chs, s0)),
                          List.append(&2, U32, cp_ch, List.append(&2, U32, Con{ca, List.append(&2, U32, vc2, Hp.Chs.cells.go(xs, s0, ca_nxt))}, Hp.Chs.cells(chs, s0))),
                          List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, vc2, r_list)}),
                          wk.append_assoc(U32, cp_ch, Con{ca, List.append(&2, U32, vc2, Hp.Chs.cells.go(xs, s0, ca_nxt))}, Hp.Chs.cells(chs, s0)),
                          Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, cp_ch, Con{ca, z}),
                            List.append(&2, U32, List.append(&2, U32, vc2, Hp.Chs.cells.go(xs, s0, ca_nxt)), Hp.Chs.cells(chs, s0)),
                            List.append(&2, U32, vc2, r_list),
                            wk.append_assoc(U32, vc2, Hp.Chs.cells.go(xs, s0, ca_nxt), Hp.Chs.cells(chs, s0)))))),
                    Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{ch, z},
                      List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, vc2, r_list)}),
                      List.append(&2, U32, List.append(&2, U32, cp_ch, [ca]), List.append(&2, U32, vc2, r_list)),
                      Equal.sym(List<&2, U32>,
                        List.append(&2, U32, List.append(&2, U32, cp_ch, [ca]), List.append(&2, U32, vc2, r_list)),
                        List.append(&2, U32, cp_ch, Con{ca, List.append(&2, U32, vc2, r_list)}),
                        wk.append_assoc(U32, cp_ch, [ca], List.append(&2, U32, vc2, r_list)))))
                  +eh1 = Equal.trans(List<&2, U32>, Hp.V.held(s0, rs1, fs, chs1),
                    List.append(&2, U32, vc2, List.append(&2, U32, Hp.Rts.cells(rs, s0),
                      List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())),
                        List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vwx, r_list))))),
                    List.append(&2, U32, [], List.append(&2, U32, vc2, List.append(&2, U32, m_list, List.append(&2, U32, vwx, r_list)))),
                    Equal.trans(List<&2, U32>, Hp.V.held(s0, rs1, fs, chs1),
                      List.append(&2, U32, vc2, List.append(&2, U32, Hp.Rts.cells(rs, s0),
                        List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs1, s0)))),
                      List.append(&2, U32, vc2, List.append(&2, U32, Hp.Rts.cells(rs, s0),
                        List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())),
                          List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vwx, r_list))))),
                      wk.append_assoc(U32, vc2, Hp.Rts.cells(rs, s0), List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs1, s0))),
                      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, vc2, List.append(&2, U32, Hp.Rts.cells(rs, s0),
                        List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), z))),
                        Hp.Chs.cells(chs1, s0), List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vwx, r_list)), echs1_c)),
                    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, vc2, z),
                      List.append(&2, U32, Hp.Rts.cells(rs, s0), List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())),
                        List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vwx, r_list)))),
                      List.append(&2, U32, m_list, List.append(&2, U32, vwx, r_list)),
                      Equal.trans(List<&2, U32>,
                        List.append(&2, U32, Hp.Rts.cells(rs, s0), List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())),
                          List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vwx, r_list)))),
                        List.append(&2, U32, Hp.Rts.cells(rs, s0),
                          List.append(&2, U32, List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Con{ch, List.append(&2, U32, cp_ch, [ca])}),
                            List.append(&2, U32, vwx, r_list))),
                        List.append(&2, U32, m_list, List.append(&2, U32, vwx, r_list)),
                        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Rts.cells(rs, s0), z),
                          List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())),
                            List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vwx, r_list))),
                          List.append(&2, U32, List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Con{ch, List.append(&2, U32, cp_ch, [ca])}),
                            List.append(&2, U32, vwx, r_list)),
                          Equal.sym(List<&2, U32>,
                            List.append(&2, U32, List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Con{ch, List.append(&2, U32, cp_ch, [ca])}),
                              List.append(&2, U32, vwx, r_list)),
                            List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())),
                              List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vwx, r_list))),
                            wk.append_assoc(U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Con{ch, List.append(&2, U32, cp_ch, [ca])},
                              List.append(&2, U32, vwx, r_list)))),
                        Equal.sym(List<&2, U32>, List.append(&2, U32, m_list, List.append(&2, U32, vwx, r_list)),
                          List.append(&2, U32, Hp.Rts.cells(rs, s0),
                            List.append(&2, U32, List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Con{ch, List.append(&2, U32, cp_ch, [ca])}),
                              List.append(&2, U32, vwx, r_list))),
                          wk.append_assoc(U32, Hp.Rts.cells(rs, s0),
                            List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Con{ch, List.append(&2, U32, cp_ch, [ca])}),
                            List.append(&2, U32, vwx, r_list))))))
                  +eh2 = Equal.trans(List<&2, U32>, Hp.V.held(s2, rs2, fs, chs2),
                    List.append(&2, U32, vwx, List.append(&2, U32, Hp.Rts.cells(rs, s0),
                      List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())),
                        List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vc2, r_list))))),
                    List.append(&2, U32, [], List.append(&2, U32, vwx, List.append(&2, U32, m_list, List.append(&2, U32, vc2, r_list)))),
                    Equal.trans(List<&2, U32>, Hp.V.held(s2, rs2, fs, chs2),
                      List.append(&2, U32, List.append(&2, U32, vwx, Hp.Rts.cells(rs, s0)),
                        List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())),
                          List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vc2, r_list)))),
                      List.append(&2, U32, vwx, List.append(&2, U32, Hp.Rts.cells(rs, s0),
                        List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())),
                          List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vc2, r_list))))),
                      Equal.trans(List<&2, U32>, Hp.V.held(s2, rs2, fs, chs2),
                        List.append(&2, U32, List.append(&2, U32, vwx, Hp.Rts.cells(rs, s0)),
                          List.append(&2, U32, Hp.Frs.cells(fs, s2, Lg.St.reg(s2, Mc.R.sp())), Hp.Chs.cells(chs2, s2))),
                        List.append(&2, U32, List.append(&2, U32, vwx, Hp.Rts.cells(rs, s0)),
                          List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())),
                            List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vc2, r_list)))),
                        Equal.cong(List<&2, U32>, List<&2, U32>,
                          z => List.append(&2, U32, z, List.append(&2, U32, Hp.Frs.cells(fs, s2, Lg.St.reg(s2, Mc.R.sp())), Hp.Chs.cells(chs2, s2))),
                          Hp.Rts.cells(rs2, s2), List.append(&2, U32, vwx, Hp.Rts.cells(rs, s0)),
                          Equal.trans(List<&2, U32>, Hp.Rts.cells(rs2, s2),
                            List.append(&2, U32, vwx, Hp.Rts.cells(rs, s2)), List.append(&2, U32, vwx, Hp.Rts.cells(rs, s0)),
                            Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Rts.cells(rs, s2)),
                              Hp.V.cells(U32.to_nat(next), m2, wx), vwx, ewx_c),
                            Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, vwx, z),
                              Hp.Rts.cells(rs, s2), Hp.Rts.cells(rs, s0), erts_c))),
                        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, List.append(&2, U32, vwx, Hp.Rts.cells(rs, s0)), z),
                          List.append(&2, U32, Hp.Frs.cells(fs, s2, Lg.St.reg(s2, Mc.R.sp())), Hp.Chs.cells(chs2, s2)),
                          List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())),
                            List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vc2, r_list))),
                          Equal.trans(List<&2, U32>,
                            List.append(&2, U32, Hp.Frs.cells(fs, s2, Lg.St.reg(s2, Mc.R.sp())), Hp.Chs.cells(chs2, s2)),
                            List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs2, s2)),
                            List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())),
                              List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vc2, r_list))),
                            Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, Hp.Chs.cells(chs2, s2)),
                              Hp.Frs.cells(fs, s2, Lg.St.reg(s2, Mc.R.sp())), Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), efrs_c),
                            Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), z),
                              Hp.Chs.cells(chs2, s2), List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vc2, r_list)), echs2_c)))),
                      wk.append_assoc(U32, vwx, Hp.Rts.cells(rs, s0),
                        List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())),
                          List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vc2, r_list))))),
                    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, vwx, z),
                      List.append(&2, U32, Hp.Rts.cells(rs, s0), List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())),
                        List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vc2, r_list)))),
                      List.append(&2, U32, m_list, List.append(&2, U32, vc2, r_list)),
                      Equal.trans(List<&2, U32>,
                        List.append(&2, U32, Hp.Rts.cells(rs, s0), List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())),
                          List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vc2, r_list)))),
                        List.append(&2, U32, Hp.Rts.cells(rs, s0),
                          List.append(&2, U32, List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Con{ch, List.append(&2, U32, cp_ch, [ca])}),
                            List.append(&2, U32, vc2, r_list))),
                        List.append(&2, U32, m_list, List.append(&2, U32, vc2, r_list)),
                        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Rts.cells(rs, s0), z),
                          List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())),
                            List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vc2, r_list))),
                          List.append(&2, U32, List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Con{ch, List.append(&2, U32, cp_ch, [ca])}),
                            List.append(&2, U32, vc2, r_list)),
                          Equal.sym(List<&2, U32>,
                            List.append(&2, U32, List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Con{ch, List.append(&2, U32, cp_ch, [ca])}),
                              List.append(&2, U32, vc2, r_list)),
                            List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())),
                              List.append(&2, U32, Con{ch, List.append(&2, U32, cp_ch, [ca])}, List.append(&2, U32, vc2, r_list))),
                            wk.append_assoc(U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Con{ch, List.append(&2, U32, cp_ch, [ca])},
                              List.append(&2, U32, vc2, r_list)))),
                        Equal.sym(List<&2, U32>, List.append(&2, U32, m_list, List.append(&2, U32, vc2, r_list)),
                          List.append(&2, U32, Hp.Rts.cells(rs, s0),
                            List.append(&2, U32, List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Con{ch, List.append(&2, U32, cp_ch, [ca])}),
                              List.append(&2, U32, vc2, r_list))),
                          wk.append_assoc(U32, Hp.Rts.cells(rs, s0),
                            List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Con{ch, List.append(&2, U32, cp_ch, [ca])}),
                            List.append(&2, U32, vc2, r_list))))))
                  +hcov1 = wk.h_cov(x, s0, L, rs1, fs, chs1, hh)
                  +hcov1_l = K.bool.and_l(Hp.Cov.go(L, cells, Hp.V.held(s0, rs1, fs, chs1)) && Hp.V.all.in(Hp.V.held(s0, rs1, fs, chs1), x, s0, L),
                    Nat.is_le(Hp.V.stat(L, cells), 6144n), hcov1)
                  +hstat1 = K.bool.and_r(Hp.Cov.go(L, cells, Hp.V.held(s0, rs1, fs, chs1)) && Hp.V.all.in(Hp.V.held(s0, rs1, fs, chs1), x, s0, L),
                    Nat.is_le(Hp.V.stat(L, cells), 6144n), hcov1)
                  +hcg1 = K.bool.and_l(Hp.Cov.go(L, cells, Hp.V.held(s0, rs1, fs, chs1)), Hp.V.all.in(Hp.V.held(s0, rs1, fs, chs1), x, s0, L), hcov1_l)
                  +hain1 = K.bool.and_r(Hp.Cov.go(L, cells, Hp.V.held(s0, rs1, fs, chs1)), Hp.V.all.in(Hp.V.held(s0, rs1, fs, chs1), x, s0, L), hcov1_l)
                  +hcg1_p = Equal.trans(Bool, Hp.Cov.go(L, cells, List.append(&2, U32, [], List.append(&2, U32, vc2, List.append(&2, U32, m_list, List.append(&2, U32, vwx, r_list))))),
                    Hp.Cov.go(L, cells, Hp.V.held(s0, rs1, fs, chs1)), True{},
                    Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(L, cells, z),
                      List.append(&2, U32, [], List.append(&2, U32, vc2, List.append(&2, U32, m_list, List.append(&2, U32, vwx, r_list)))),
                      Hp.V.held(s0, rs1, fs, chs1),
                      Equal.sym(List<&2, U32>, Hp.V.held(s0, rs1, fs, chs1),
                        List.append(&2, U32, [], List.append(&2, U32, vc2, List.append(&2, U32, m_list, List.append(&2, U32, vwx, r_list)))), eh1)), hcg1)
                  +hch_all1 = K.bool.and_l(Hp.Chs.all(chs1, x, s0), Hp.V.nodup(Hp.Chs.nodes(chs1, cells)), wk.h_chs(x, s0, L, rs1, fs, chs1, hh))
                  +hgo_ch1 = K.bool.and_l(Hp.Chs.go(Con{ag1, Con{A.Ag{q, k, tw}, xs}}, x, s0, ch), Hp.Chs.all(chs, x, s0), hch_all1)
                  +hgo_ca1 = K.bool.and_r(Hp.V.own(x, s0, ch) && Cr.Cir.is_cell(ch, image, first, next) &&
                    Bool.not(Hp.Fl(cells, ch, Mc.F.static())) && U32.is_eq(Hp.Tg(cells, ch), Mc.K.arg()) &&
                    U32.is_eq(Hp.Qn(cells, ch), Mc.Img.quan(Hp.V.ag.q(ag1))) && Hp.V.beq(Hp.Fl(cells, ch, Mc.F.known()), Hp.V.ag.k(ag1)) &&
                    Hp.V.held.at(x, s0, Hp.Fd(2n, cells, ch), 0n, Hp.V.ag.t(ag1)),
                    Hp.Chs.go(Con{A.Ag{q, k, tw}, xs}, x, s0, ca), hgo_ch1)
                  +hca_7 = K.bool.and_l(Hp.V.own(x, s0, ca) && Cr.Cir.is_cell(ca, image, first, next) &&
                    Bool.not(Hp.Fl(cells, ca, Mc.F.static())) && U32.is_eq(Hp.Tg(cells, ca), Mc.K.arg()) &&
                    U32.is_eq(Hp.Qn(cells, ca), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(cells, ca, Mc.F.known()), k) &&
                    Hp.V.held.at(x, s0, wx, 0n, tw), Hp.Chs.go(xs, x, s0, ca_nxt), hgo_ca1)
                  +hca_6 = K.bool.and_l(Hp.V.own(x, s0, ca) && Cr.Cir.is_cell(ca, image, first, next) &&
                    Bool.not(Hp.Fl(cells, ca, Mc.F.static())) && U32.is_eq(Hp.Tg(cells, ca), Mc.K.arg()) &&
                    U32.is_eq(Hp.Qn(cells, ca), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(cells, ca, Mc.F.known()), k),
                    Hp.V.held.at(x, s0, wx, 0n, tw), hca_7)
                  +hca_5 = K.bool.and_l(Hp.V.own(x, s0, ca) && Cr.Cir.is_cell(ca, image, first, next) &&
                    Bool.not(Hp.Fl(cells, ca, Mc.F.static())) && U32.is_eq(Hp.Tg(cells, ca), Mc.K.arg()) &&
                    U32.is_eq(Hp.Qn(cells, ca), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(cells, ca, Mc.F.known()), k), hca_6)
                  +hca_4 = K.bool.and_l(Hp.V.own(x, s0, ca) && Cr.Cir.is_cell(ca, image, first, next) &&
                    Bool.not(Hp.Fl(cells, ca, Mc.F.static())) && U32.is_eq(Hp.Tg(cells, ca), Mc.K.arg()),
                    U32.is_eq(Hp.Qn(cells, ca), Mc.Img.quan(q)), hca_5)
                  +hca_3 = K.bool.and_l(Hp.V.own(x, s0, ca) && Cr.Cir.is_cell(ca, image, first, next) &&
                    Bool.not(Hp.Fl(cells, ca, Mc.F.static())), U32.is_eq(Hp.Tg(cells, ca), Mc.K.arg()), hca_4)
                  +hns_ca = K.bool.and_r(Hp.V.own(x, s0, ca) && Cr.Cir.is_cell(ca, image, first, next),
                    Bool.not(Hp.Fl(cells, ca, Mc.F.static())), hca_3)
                  +hcg2 = Equal.trans(Bool, Hp.Cov.go(L, m2, Hp.V.held(s2, rs2, fs, chs2)),
                    Hp.Cov.go(L, m2, List.append(&2, U32, [], List.append(&2, U32, vwx, List.append(&2, U32, m_list, List.append(&2, U32, vc2, r_list))))), True{},
                    Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(L, m2, z), Hp.V.held(s2, rs2, fs, chs2),
                      List.append(&2, U32, [], List.append(&2, U32, vwx, List.append(&2, U32, m_list, List.append(&2, U32, vc2, r_list)))), eh2),
                    wk.cov_go_store_same_hs(L, cells, List.append(&2, U32, [], List.append(&2, U32, vwx, List.append(&2, U32, m_list, List.append(&2, U32, vc2, r_list)))),
                      2n, ca, c2, {==}, {==}, hns_ca, wk.cov_go_swap4(L, cells, [], vc2, m_list, vwx, r_list, hcg1_p)))
                  +hain1_p = Equal.trans(Bool, Hp.V.all.in(List.append(&2, U32, [], List.append(&2, U32, vc2, List.append(&2, U32, m_list, List.append(&2, U32, vwx, r_list)))), x, s0, L),
                    Hp.V.all.in(Hp.V.held(s0, rs1, fs, chs1), x, s0, L), True{},
                    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s0, L),
                      List.append(&2, U32, [], List.append(&2, U32, vc2, List.append(&2, U32, m_list, List.append(&2, U32, vwx, r_list)))),
                      Hp.V.held(s0, rs1, fs, chs1),
                      Equal.sym(List<&2, U32>, Hp.V.held(s0, rs1, fs, chs1),
                        List.append(&2, U32, [], List.append(&2, U32, vc2, List.append(&2, U32, m_list, List.append(&2, U32, vwx, r_list)))), eh1)), hain1)
                  +hain2 = Equal.trans(Bool, Hp.V.all.in(Hp.V.held(s2, rs2, fs, chs2), x, s2, L),
                    Hp.V.all.in(List.append(&2, U32, [], List.append(&2, U32, vwx, List.append(&2, U32, m_list, List.append(&2, U32, vc2, r_list)))), x, s2, L), True{},
                    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s2, L), Hp.V.held(s2, rs2, fs, chs2),
                      List.append(&2, U32, [], List.append(&2, U32, vwx, List.append(&2, U32, m_list, List.append(&2, U32, vc2, r_list)))), eh2),
                    Equal.trans(Bool,
                      Hp.V.all.in(List.append(&2, U32, [], List.append(&2, U32, vwx, List.append(&2, U32, m_list, List.append(&2, U32, vc2, r_list)))), x, s2, L),
                      Hp.V.all.in(List.append(&2, U32, [], List.append(&2, U32, vwx, List.append(&2, U32, m_list, List.append(&2, U32, vc2, r_list)))), x, s0, L), True{},
                      wk.all_in_store_non0(List.append(&2, U32, [], List.append(&2, U32, vwx, List.append(&2, U32, m_list, List.append(&2, U32, vc2, r_list)))),
                        x, s0, L, 2n, ca, c2, {==}, {==}),
                      wk.all_in_swap4(x, s0, L, [], vc2, m_list, vwx, r_list, hain1_p)))
                  +hstat2 = Equal.trans(Bool, Nat.is_le(Hp.V.stat(L, m2), 6144n), Nat.is_le(Hp.V.stat(L, cells), 6144n), True{},
                    Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(L, m2), Hp.V.stat(L, cells),
                      wk.v_stat_store_non0(L, cells, 2n, ca, c2, {==}, {==})), hstat1)
                  +hcov2 = K.bool.and_i(Hp.Cov.go(L, m2, Hp.V.held(s2, rs2, fs, chs2)) && Hp.V.all.in(Hp.V.held(s2, rs2, fs, chs2), x, s2, L),
                    Nat.is_le(Hp.V.stat(L, m2), 6144n),
                    K.bool.and_i(Hp.Cov.go(L, m2, Hp.V.held(s2, rs2, fs, chs2)), Hp.V.all.in(Hp.V.held(s2, rs2, fs, chs2), x, s2, L), hcg2, hain2), hstat2)
                  wk.h_mk(x, s2, L, rs2, fs, chs2, hroom2, hcnt2, hclo2, hrts2, hfrs2, hchs2, hcov2)

def wk.h_prj_replace(+x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +ch: U32, +ag1: A.Ag, +q: Bk.Quan, +k: Bool, +tw: Bk.Term, +xs: List<&2, A.Ag>,
  +c2: U32, +b: Bk.Term,
  +hh: {Hp.H(x, st, L, Con{Hp.Rt{c2, 0n, b}, rs}, fs, Con{Hp.Ch{ch, Con{ag1, Con{A.Ag{q, k, tw}, xs}}}, chs}) == True{} : Bool}) ->
  {Hp.H(x, Lg.St.store(st, 2n, Hp.Fd(1n, Lg.St.cells(st), ch), c2), L,
    Con{Hp.Rt{Hp.Fd(2n, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), ch)), 0n, tw}, rs}, fs,
    Con{Hp.Ch{ch, Con{ag1, Con{A.Ag{q, k, b}, xs}}}, chs}) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +ca = Hp.Fd(1n, cells, ch)
      +wx = Hp.Fd(2n, cells, ca)
      +ca_nxt = Hp.Fd(1n, cells, ca)
      +s2 = Lg.St.store(s0, 2n, ca, c2)
      +m2 = Cr.Cir.Cells.set(cells, ca, Cr.Cir.Cell.set(2n, Cr.Cir.Cells.get(cells, ca), c2))
      +rs1 = {Con{Hp.Rt{c2, 0n, b}, rs} : List<&2, Hp.Rt>}
      +chs1 = {Con{Hp.Ch{ch, Con{ag1, Con{A.Ag{q, k, tw}, xs}}}, chs} : List<&2, Hp.Ch>}
      +hroom = wk.h_room(x, s0, L, rs1, fs, chs1, hh)
      +hpart = K.bool.and_l(Hp.Part(x, s0, L), Hp.Fix(x, s0), hroom)
      +hfix = K.bool.and_r(Hp.Part(x, s0, L), Hp.Fix(x, s0), hroom)
      +hnd_L = wk.part_nodup_L(x, s0, L, hpart)
      +hrts1 = wk.h_rts(x, s0, L, rs1, fs, chs1, hh)
      +hc2_rt = K.bool.and_l((Hp.V.own(x, s0, c2) || Hp.V.img(x, cells, c2)) && Cr.Cir.is_cell(c2, image, first, next) && Hp.V.held.at(x, s0, c2, 0n, b),
        Hp.Rts(rs, x, s0), hrts1)
      +hrts_r = K.bool.and_r((Hp.V.own(x, s0, c2) || Hp.V.img(x, cells, c2)) && Cr.Cir.is_cell(c2, image, first, next) && Hp.V.held.at(x, s0, c2, 0n, b),
        Hp.Rts(rs, x, s0), hrts1)
      +hc2_held = K.bool.and_r((Hp.V.own(x, s0, c2) || Hp.V.img(x, cells, c2)) && Cr.Cir.is_cell(c2, image, first, next),
        Hp.V.held.at(x, s0, c2, 0n, b), hc2_rt)
      +ec2_at = wk.v_is_some(Hp.V.at(x, s0, c2, 0n), b, K.bool.and_l(Hp.V.is(Hp.V.at(x, s0, c2, 0n), b), Hp.V.rc(U32.to_nat(next), cells, c2, 0n), hc2_held))
      +hchs1 = wk.h_chs(x, s0, L, rs1, fs, chs1, hh)
      +hall1 = K.bool.and_l(Hp.Chs.all(chs1, x, s0), Hp.V.nodup(Hp.Chs.nodes(chs1, cells)), hchs1)
      +hnd1 = K.bool.and_r(Hp.Chs.all(chs1, x, s0), Hp.V.nodup(Hp.Chs.nodes(chs1, cells)), hchs1)
      +hgo_ch = K.bool.and_l(Hp.Chs.go(Con{ag1, Con{A.Ag{q, k, tw}, xs}}, x, s0, ch), Hp.Chs.all(chs, x, s0), hall1)
      +hall_r = K.bool.and_r(Hp.Chs.go(Con{ag1, Con{A.Ag{q, k, tw}, xs}}, x, s0, ch), Hp.Chs.all(chs, x, s0), hall1)
      +hch_own = wk.chs_con_own(x, s0, ag1, Con{A.Ag{q, k, tw}, xs}, ch, hgo_ch)
      +hch_nst = wk.chs_con_nst(x, s0, ag1, Con{A.Ag{q, k, tw}, xs}, ch, hgo_ch)
      +hch_tg = wk.chs_con_tg(x, s0, ag1, Con{A.Ag{q, k, tw}, xs}, ch, hgo_ch)
      +hch_p6 = wk.chs_con_p6(x, s0, ag1, Con{A.Ag{q, k, tw}, xs}, ch, hgo_ch)
      +hch_held = wk.chs_con_held(x, s0, ag1, Con{A.Ag{q, k, tw}, xs}, ch, hgo_ch)
      +hgo_ca = wk.chs_con_rest(x, s0, ag1, Con{A.Ag{q, k, tw}, xs}, ch, hgo_ch)
      +hca_own = wk.chs_con_own(x, s0, A.Ag{q, k, tw}, xs, ca, hgo_ca)
      +hca_nst = wk.chs_con_nst(x, s0, A.Ag{q, k, tw}, xs, ca, hgo_ca)
      +hca_tg = wk.chs_con_tg(x, s0, A.Ag{q, k, tw}, xs, ca, hgo_ca)
      +hca_p6 = wk.chs_con_p6(x, s0, A.Ag{q, k, tw}, xs, ca, hgo_ca)
      +hca_held = wk.chs_con_held(x, s0, A.Ag{q, k, tw}, xs, ca, hgo_ca)
      +hgo_xs = wk.chs_con_rest(x, s0, A.Ag{q, k, tw}, xs, ca, hgo_ca)
      +ewx_at = wk.v_is_some(Hp.V.at(x, s0, wx, 0n), tw, K.bool.and_l(Hp.V.is(Hp.V.at(x, s0, wx, 0n), tw), Hp.V.rc(U32.to_nat(next), cells, wx, 0n), hca_held))
      +hheld_in = wk.cov_held_in(x, s0, L, rs1, fs, chs1, hh)
      +hcg = wk.cov_go_of_h(x, s0, L, rs1, fs, chs1, hh)
      +hchs_in = wk.chs_cells_in(x, s0, L, rs1, fs, chs1, hh)
      +hchs_in1 = Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Chs.cells.go(Con{ag1, Con{A.Ag{q, k, tw}, xs}}, s0, ch), x, s0, L),
          Hp.V.all.in(Hp.Chs.cells(chs, s0), x, s0, L)), Hp.V.all.in(Hp.Chs.cells(chs1, s0), x, s0, L), True{},
        Equal.sym(Bool, Hp.V.all.in(Hp.Chs.cells(chs1, s0), x, s0, L),
          Bool.and(Hp.V.all.in(Hp.Chs.cells.go(Con{ag1, Con{A.Ag{q, k, tw}, xs}}, s0, ch), x, s0, L), Hp.V.all.in(Hp.Chs.cells(chs, s0), x, s0, L)),
          wk.all_in_append(Hp.Chs.cells.go(Con{ag1, Con{A.Ag{q, k, tw}, xs}}, s0, ch), Hp.Chs.cells(chs, s0), x, s0, L)), hchs_in)
      +hch_in = K.bool.and_l(Hp.V.all.in(Hp.Chs.cells.go(Con{ag1, Con{A.Ag{q, k, tw}, xs}}, s0, ch), x, s0, L), Hp.V.all.in(Hp.Chs.cells(chs, s0), x, s0, L), hchs_in1)
      +hr_in = K.bool.and_r(Hp.V.all.in(Hp.Chs.cells.go(Con{ag1, Con{A.Ag{q, k, tw}, xs}}, s0, ch), x, s0, L), Hp.V.all.in(Hp.Chs.cells(chs, s0), x, s0, L), hchs_in1)
      +hmem_ch = wk.v_in_nonstatic_mem(x, s0, L, ch, wk.chs_con_c_in(x, s0, L, ch, ag1, Con{A.Ag{q, k, tw}, xs}, hch_in), hch_nst)
      +hch_nb = wk.cov_go_not_build(L, cells, Hp.V.held(s0, rs1, fs, chs1), ch, hcg, hmem_ch)
      +hca_in = wk.chs_con_rest_in(x, s0, L, ch, ag1, Con{A.Ag{q, k, tw}, xs}, hch_in)
      +hxs_in = wk.chs_con_rest_in(x, s0, L, ca, A.Ag{q, k, tw}, xs, hca_in)
      +hmem_ca = wk.v_in_nonstatic_mem(x, s0, L, ca, wk.chs_con_c_in(x, s0, L, ca, A.Ag{q, k, tw}, xs, hca_in), hca_nst)
      +hca_nb = wk.cov_go_not_build(L, cells, Hp.V.held(s0, rs1, fs, chs1), ca, hcg, hmem_ca)
      +ep1_ca = wk.arg_ptrs(cells, ca, hca_tg, hca_nb)
      +hca_ptrs_in = K.bool.and_l(Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), x, s0, L),
        Hp.V.all.in(Hp.Chs.cells.go(xs, s0, ca_nxt), x, s0, L),
        Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), x, s0, L),
            Hp.V.all.in(Hp.Chs.cells.go(xs, s0, ca_nxt), x, s0, L)),
          Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), Hp.Chs.cells.go(xs, s0, ca_nxt)), x, s0, L), True{},
          Equal.sym(Bool, Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), Hp.Chs.cells.go(xs, s0, ca_nxt)), x, s0, L),
            Bool.and(Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), x, s0, L), Hp.V.all.in(Hp.Chs.cells.go(xs, s0, ca_nxt), x, s0, L)),
            wk.all_in_append(Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), Hp.Chs.cells.go(xs, s0, ca_nxt), x, s0, L)),
          K.bool.and_r(Hp.V.in(x, s0, L, ca),
            Hp.V.all.in(List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), Hp.Chs.cells.go(xs, s0, ca_nxt)), x, s0, L), hca_in)))
      +hwx_vc_in = Equal.trans(Bool, Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, wx), x, s0, L),
        Hp.V.all.in(Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), x, s0, L), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, s0, L),
          Hp.V.cells(U32.to_nat(next), cells, wx), Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0),
          Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0), Hp.V.cells(U32.to_nat(next), cells, wx),
            Equal.trans(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(cells, ca), s0),
              List.append(&2, U32, Hp.V.cells(U32.to_nat(next), cells, wx), []), Hp.V.cells(U32.to_nat(next), cells, wx),
              Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, s0), Hp.Ptrs(cells, ca), [wx], ep1_ca),
              wk.append_nil(U32, Hp.V.cells(U32.to_nat(next), cells, wx))))), hca_ptrs_in)
      +hwx_in = wk.v_cells_head_in(U32.to_nat(next), x, s0, L, wx, 0n, tw, ewx_at, hwx_vc_in)
      +hwx_cell = wk.in_is_cell(x, s0, L, wx, hroom, hwx_in)
      +hwx_oi = wk.or_elim(K.Mem(L, wx), Hp.V.img(x, cells, wx), {Hp.V.own(x, s0, wx) || Hp.V.img(x, cells, wx) == True{} : Bool}, hwx_in,
        hm => K.bool.or_l(Hp.V.own(x, s0, wx), Hp.V.img(x, cells, wx), wk.part_mem_own(x, s0, L, wx, hpart, hm)),
        hi => K.bool.or_r(Hp.V.own(x, s0, wx), Hp.V.img(x, cells, wx), hi))
      +hrts_in = K.bool.and_l(Hp.V.all.in(Hp.Rts.cells(rs1, s0), x, s0, L),
        Hp.V.all.in(List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs1, s0)), x, s0, L),
        Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Rts.cells(rs1, s0), x, s0, L),
            Hp.V.all.in(List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs1, s0)), x, s0, L)),
          Hp.V.all.in(Hp.V.held(s0, rs1, fs, chs1), x, s0, L), True{},
          Equal.sym(Bool, Hp.V.all.in(Hp.V.held(s0, rs1, fs, chs1), x, s0, L),
            Bool.and(Hp.V.all.in(Hp.Rts.cells(rs1, s0), x, s0, L),
              Hp.V.all.in(List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs1, s0)), x, s0, L)),
            wk.all_in_append(Hp.Rts.cells(rs1, s0), List.append(&2, U32, Hp.Frs.cells(fs, s0, Lg.St.reg(s0, Mc.R.sp())), Hp.Chs.cells(chs1, s0)), x, s0, L)), hheld_in))
      +hc2_vc_in = K.bool.and_l(Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, c2), x, s0, L), Hp.V.all.in(Hp.Rts.cells(rs, s0), x, s0, L),
        Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, c2), x, s0, L), Hp.V.all.in(Hp.Rts.cells(rs, s0), x, s0, L)),
          Hp.V.all.in(Hp.Rts.cells(rs1, s0), x, s0, L), True{},
          Equal.sym(Bool, Hp.V.all.in(Hp.Rts.cells(rs1, s0), x, s0, L),
            Bool.and(Hp.V.all.in(Hp.V.cells(U32.to_nat(next), cells, c2), x, s0, L), Hp.V.all.in(Hp.Rts.cells(rs, s0), x, s0, L)),
            wk.all_in_append(Hp.V.cells(U32.to_nat(next), cells, c2), Hp.Rts.cells(rs, s0), x, s0, L)), hrts_in))
      +hc2_in = wk.v_cells_head_in(U32.to_nat(next), x, s0, L, c2, 0n, b, ec2_at, hc2_vc_in)
      +hlt_im_ca = wk.u32_lt_of_nat(Hp.Cx.im(x), ca,
        N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(ca),
          wk.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), wk.fix_im_lt_fi(x, s0, hfix)),
          wk.u32_le_nat(Hp.Cx.fi(x), ca, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), ca), U32.is_lt(ca, next), hca_own))))
      +hout = K.bool.or_l(U32.is_lt(Hp.Cx.im(x), ca), U32.is_le(Mc.I.cache(), ca) && U32.is_lt(ca, Mc.I.table()), hlt_im_ca)
      +hroom2 = wk.room_store_live(x, s0, L, 2n, ca, c2, hroom, hmem_ca, hout)
      +hkind = {(%Equal.sym(U32, Hp.Tg(cells, ca), Mc.K.arg(), hca_tg) :
        {Nat.is_eq(2n, 1n) || Bool.not(U32.is_lt(_, 19)) == True{} : Bool}
        {==}) : {Nat.is_eq(2n, 1n) || Bool.not(U32.is_lt(Hp.Tg(cells, ca), 19)) == True{} : Bool}}
      +ho_arg = {(%Equal.sym(U32, Hp.Tg(cells, ca), Mc.K.arg(), hca_tg) :
        {U32.is_lt(_, 19) || U32.is_eq(_, Mc.K.arg()) == True{} : Bool}
        {==}) : {U32.is_lt(Hp.Tg(cells, ca), 19) || U32.is_eq(Hp.Tg(cells, ca), Mc.K.arg()) == True{} : Bool}}
      +ef0_ca = wk.fd_store_other_field(cells, 2n, ca, c2, 0n, ca, {==}, {==}, {==})
      +ef1_ca = wk.fd_store_other_field(cells, 2n, ca, c2, 1n, ca, {==}, {==}, {==})
      +ef2_ca = wk.fd_store_same(cells, 2n, ca, c2, 2n, {==}, {==})
      +htg2_ca = Equal.trans(U32, Hp.Tg(m2, ca), Hp.Tg(cells, ca), Mc.K.arg(),
        Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, ca), Hp.Fd(0n, cells, ca), ef0_ca), hca_tg)
      +hnb2_ca = Equal.trans(Bool, Hp.Fl(m2, ca, Mc.F.build()), Hp.Fl(cells, ca, Mc.F.build()), False{},
        Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, Mc.F.build()), 0), Hp.Fd(0n, m2, ca), Hp.Fd(0n, cells, ca), ef0_ca), hca_nb)
      +ep2_ca = Equal.trans(List<&2, U32>, Hp.Ptrs(m2, ca), [Hp.Fd(2n, m2, ca)], [c2],
        wk.arg_ptrs(m2, ca, htg2_ca, hnb2_ca), Equal.cong(U32, List<&2, U32>, z => [z], Hp.Fd(2n, m2, ca), c2, ef2_ca))
      +hcnt2 = wk.cnt_store_arg_replace(L, cells, L, rs, ca, wx, tw, c2, b, hnd_L, hmem_ca, ep1_ca, ep2_ca, wk.h_cnt(x, s0, L, rs1, fs, chs1, hh))
      +hclo2 = wk.clo_store_arg(L, x, s0, L, ca, c2, hca_tg, hca_nb, hc2_in, wk.h_clo(x, s0, L, rs1, fs, chs1, hh))
      +hwx_oi2 = wk.or_elim(Hp.V.own(x, s0, wx), Hp.V.img(x, cells, wx), {Hp.V.own(x, s2, wx) || Hp.V.img(x, m2, wx) == True{} : Bool}, hwx_oi,
        ho => K.bool.or_l(Hp.V.own(x, s2, wx), Hp.V.img(x, m2, wx), ho),
        hi => K.bool.or_r(Hp.V.own(x, s2, wx), Hp.V.img(x, m2, wx),
          Equal.trans(Bool, Hp.V.img(x, m2, wx), Hp.V.img(x, cells, wx), True{},
            Equal.cong(U32, Bool, z => U32.is_ne(wx, 0) && U32.is_le(wx, Hp.Cx.im(x)) && U32.is_ne(U32.and(z, Mc.F.static()), 0),
              Hp.Fd(0n, m2, wx), Hp.Fd(0n, cells, wx), wk.fd_store_other_field(cells, 2n, ca, c2, 0n, wx, {==}, {==}, {==})), hi)))
      +hwx_held2 = wk.held_at_store(x, s0, 2n, ca, c2, wx, 0n, tw, hca_held, hkind)
      +hrts2_t = wk.rts_store_ok(rs, x, s0, 2n, ca, c2, {==}, {==}, hkind, hrts_r)
      +hrts2 = K.bool.and_i((Hp.V.own(x, s2, wx) || Hp.V.img(x, m2, wx)) && Cr.Cir.is_cell(wx, image, first, next) && Hp.V.held.at(x, s2, wx, 0n, tw),
        Hp.Rts(rs, x, s2),
        K.bool.and_i((Hp.V.own(x, s2, wx) || Hp.V.img(x, m2, wx)) && Cr.Cir.is_cell(wx, image, first, next),
          Hp.V.held.at(x, s2, wx, 0n, tw),
          K.bool.and_i(Hp.V.own(x, s2, wx) || Hp.V.img(x, m2, wx), Cr.Cir.is_cell(wx, image, first, next), hwx_oi2, hwx_cell), hwx_held2), hrts2_t)
      +erts_c = wk.rts_cells_store_eq(rs, x, s0, 2n, ca, c2, hkind, hrts_r)
      +ewx_c = wk.v_cells_store_eq(x, s0, 2n, ca, c2, wx, 0n, tw, ewx_at, hkind)
      +ec2_c = wk.v_cells_store_eq(x, s0, 2n, ca, c2, c2, 0n, b, ec2_at, hkind)
      +hnm_ch_tail = K.bool.not_t(K.Mem(Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells))}, ch),
        K.bool.and_l(Bool.not(K.Mem(Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells))}, ch)),
          Hp.V.nodup(Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells))}), hnd1))
      +hch_ne_ca = wk.u32_eq_sym_f(ca, ch, wk.or_fl(U32.is_eq(ca, ch),
        K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells)), ch), hnm_ch_tail))
      +hnd_ca_tail = K.bool.and_r(Bool.not(K.Mem(Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells))}, ch)),
        Hp.V.nodup(Con{ca, List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells))}), hnd1)
      +hnm_ca_tail = K.bool.not_t(K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells)), ca),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells)), ca)),
          Hp.V.nodup(List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells))), hnd_ca_tail))
      +hnm_ca_tail2 = Equal.trans(Bool, Bool.or(K.Mem(Hp.Chs.nodes.go(xs, cells, ca_nxt), ca), K.Mem(Hp.Chs.nodes(chs, cells), ca)),
        K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells)), ca), False{},
        Equal.sym(Bool, K.Mem(List.append(&2, U32, Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells)), ca),
          Bool.or(K.Mem(Hp.Chs.nodes.go(xs, cells, ca_nxt), ca), K.Mem(Hp.Chs.nodes(chs, cells), ca)),
          wk.mem_append(Hp.Chs.nodes.go(xs, cells, ca_nxt), Hp.Chs.nodes(chs, cells), ca)), hnm_ca_tail)
      +hnm_xs = wk.or_fl(K.Mem(Hp.Chs.nodes.go(xs, cells, ca_nxt), ca), K.Mem(Hp.Chs.nodes(chs, cells), ca), hnm_ca_tail2)
      +hnm_chs = wk.or_fr(K.Mem(Hp.Chs.nodes.go(xs, cells, ca_nxt), ca), K.Mem(Hp.Chs.nodes(chs, cells), ca), hnm_ca_tail2)
      +hca_ne_ch = wk.u32_eq_sym_f(ch, ca, hch_ne_ca)
      +ef0_ch = wk.fd_store_ne(cells, 2n, ca, c2, 0n, ch, hca_ne_ch)
      +ef1_ch = wk.fd_store_ne(cells, 2n, ca, c2, 1n, ch, hca_ne_ch)
      +ef2_ch = wk.fd_store_ne(cells, 2n, ca, c2, 2n, ch, hca_ne_ch)
      +ech_cp = wk.frame_cells_ptrs_1(s0, x, ch, 2n, ca, c2, 0n, Hp.V.ag.t(ag1), hch_nb,
        Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(cells, ch), Mc.K.arg(), hch_tg), hch_held, hkind,
        wk.ptrs_store_other(cells, 2n, ca, c2, ch, hch_ne_ca))
      +hch_p6_2 = Equal.trans(Bool, Hp.V.own(x, s2, ch) && Cr.Cir.is_cell(ch, image, first, next) &&
          Bool.not(Hp.Fl(m2, ch, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, ch), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m2, ch), Mc.Img.quan(Hp.V.ag.q(ag1))) && Hp.V.beq(Hp.Fl(m2, ch, Mc.F.known()), Hp.V.ag.k(ag1)),
        Hp.V.own(x, s0, ch) && Cr.Cir.is_cell(ch, image, first, next) &&
          Bool.not(Hp.Fl(cells, ch, Mc.F.static())) && U32.is_eq(Hp.Tg(cells, ch), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(cells, ch), Mc.Img.quan(Hp.V.ag.q(ag1))) && Hp.V.beq(Hp.Fl(cells, ch, Mc.F.known()), Hp.V.ag.k(ag1)), True{},
        Equal.cong(U32, Bool, z => Hp.V.own(x, s0, ch) && Cr.Cir.is_cell(ch, image, first, next) &&
          Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) && U32.is_eq(U32.and(z, 63), Mc.K.arg()) &&
          U32.is_eq(U32.and(U32.shrn(z, 6n), 3), Mc.Img.quan(Hp.V.ag.q(ag1))) && Hp.V.beq(U32.is_ne(U32.and(z, Mc.F.known()), 0), Hp.V.ag.k(ag1)),
          Hp.Fd(0n, m2, ch), Hp.Fd(0n, cells, ch), ef0_ch), hch_p6)
      +hch_h2 = Equal.trans(Bool, Hp.V.held.at(x, s2, Hp.Fd(2n, m2, ch), 0n, Hp.V.ag.t(ag1)),
        Hp.V.held.at(x, s2, Hp.Fd(2n, cells, ch), 0n, Hp.V.ag.t(ag1)), True{},
        Equal.cong(U32, Bool, z => Hp.V.held.at(x, s2, z, 0n, Hp.V.ag.t(ag1)), Hp.Fd(2n, m2, ch), Hp.Fd(2n, cells, ch), ef2_ch),
        wk.held_at_store(x, s0, 2n, ca, c2, Hp.Fd(2n, cells, ch), 0n, Hp.V.ag.t(ag1), hch_held, hkind))
      +hch_p7 = K.bool.and_i(Hp.V.own(x, s2, ch) && Cr.Cir.is_cell(ch, image, first, next) &&
          Bool.not(Hp.Fl(m2, ch, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, ch), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m2, ch), Mc.Img.quan(Hp.V.ag.q(ag1))) && Hp.V.beq(Hp.Fl(m2, ch, Mc.F.known()), Hp.V.ag.k(ag1)),
        Hp.V.held.at(x, s2, Hp.Fd(2n, m2, ch), 0n, Hp.V.ag.t(ag1)), hch_p6_2, hch_h2)
      +hca_p6_2 = Equal.trans(Bool, Hp.V.own(x, s2, ca) && Cr.Cir.is_cell(ca, image, first, next) &&
          Bool.not(Hp.Fl(m2, ca, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, ca), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m2, ca), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m2, ca, Mc.F.known()), k),
        Hp.V.own(x, s0, ca) && Cr.Cir.is_cell(ca, image, first, next) &&
          Bool.not(Hp.Fl(cells, ca, Mc.F.static())) && U32.is_eq(Hp.Tg(cells, ca), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(cells, ca), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(cells, ca, Mc.F.known()), k), True{},
        Equal.cong(U32, Bool, z => Hp.V.own(x, s0, ca) && Cr.Cir.is_cell(ca, image, first, next) &&
          Bool.not(U32.is_ne(U32.and(z, Mc.F.static()), 0)) && U32.is_eq(U32.and(z, 63), Mc.K.arg()) &&
          U32.is_eq(U32.and(U32.shrn(z, 6n), 3), Mc.Img.quan(q)) && Hp.V.beq(U32.is_ne(U32.and(z, Mc.F.known()), 0), k),
          Hp.Fd(0n, m2, ca), Hp.Fd(0n, cells, ca), ef0_ca), hca_p6)
      +hca_h2 = Equal.trans(Bool, Hp.V.held.at(x, s2, Hp.Fd(2n, m2, ca), 0n, b), Hp.V.held.at(x, s2, c2, 0n, b), True{},
        Equal.cong(U32, Bool, z => Hp.V.held.at(x, s2, z, 0n, b), Hp.Fd(2n, m2, ca), c2, ef2_ca),
        wk.held_at_store(x, s0, 2n, ca, c2, c2, 0n, b, hc2_held, hkind))
      +hca_p7 = K.bool.and_i(Hp.V.own(x, s2, ca) && Cr.Cir.is_cell(ca, image, first, next) &&
          Bool.not(Hp.Fl(m2, ca, Mc.F.static())) && U32.is_eq(Hp.Tg(m2, ca), Mc.K.arg()) &&
          U32.is_eq(Hp.Qn(m2, ca), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m2, ca, Mc.F.known()), k),
        Hp.V.held.at(x, s2, Hp.Fd(2n, m2, ca), 0n, b), hca_p6_2, hca_h2)
      wk.h_prj_replace.fin(x, s0, L, rs, fs, chs, ch, ag1, q, k, tw, xs, c2, b, hh,
        hroom2, hcnt2, hclo2, hrts2, erts_c, ewx_c, ec2_c, ep1_ca, ep2_ca, ech_cp, ef1_ch, ef1_ca, hch_p7, hca_p7,
        wk.frs_store_ok(x, s0, L, rs1, fs, chs1, 2n, ca, c2, hh, ho_arg, hkind),
        wk.chs_go_store_disj(s0, xs, x, L, Hp.V.held(s0, rs1, fs, chs1), ca_nxt, 2n, ca, c2, hkind, hcg, hxs_in, hnm_xs, hgo_xs),
        wk.chs_all_store_disj(s0, chs, x, L, Hp.V.held(s0, rs1, fs, chs1), 2n, ca, c2, hkind, hcg, hr_in, hnm_chs, hall_r))

def wk.poison_ok.of(+x: Hp.Cx, +m2: Cr.Cir.Cells, +n: U32, g: Nat,
  +ec: {Cr.Cir.Cells.get(m2, n) == Cr.Cir.Cell{Mc.T.var(), 1, 0, 0, 0} : Cr.Cir.Cell},
  +hnz: {U32.is_zero(n) == False{} : Bool},
  hg: N.Le(1n, g)) ->
  {Hp.V.is(Hp.V.tm(g, x, m2, n, 0n), Bk.Term.Var{0n}) && Hp.V.rc(g, m2, n, 0n) && R.Cells.is_eq([], Hp.Ptrs(m2, n)) == True{} : Bool}:
  match g:
    case 0n:
      Empty.absurd({Hp.V.is(Hp.V.tm(0n, x, m2, n, 0n), Bk.Term.Var{0n}) && Hp.V.rc(0n, m2, n, 0n) && R.Cells.is_eq([], Hp.Ptrs(m2, n)) == True{} : Bool}, hg)
    case 1n++f:
      +e_tm = {(%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, n), Cr.Cir.Cell{Mc.T.var(), 1, 0, 0, 0}, ec) :
        {Hp.V.is(Hp.V.keep(U32.is_zero(n),
            Hp.V.build(U32.to_nat(U32.and(Cr.Cir.Cell.get(0n, _), 63)), x, m2, n, 0n,
              Hp.V.quan(U32.and(U32.shrn(Cr.Cir.Cell.get(0n, _), 6n), 3)),
              e => Hp.V.tm(f, x, m2, Cr.Cir.Cell.get(2n, _), e),
              e => Hp.V.tm(f, x, m2, Cr.Cir.Cell.get(3n, _), e),
              e => Hp.V.tm(f, x, m2, Cr.Cir.Cell.get(4n, _), e)),
            x, m2, n, 0n), Bk.Term.Var{0n}) == True{} : Bool}
        %Equal.sym(Bool, U32.is_zero(n), False{}, hnz) :
          {Hp.V.is(Hp.V.keep(_, Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m2, n)), 0n, U32.to_nat(Hp.Fd(2n, m2, n)))}}, x, m2, n, 0n), Bk.Term.Var{0n}) == True{} : Bool}
        %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, n), Cr.Cir.Cell{Mc.T.var(), 1, 0, 0, 0}, ec) :
          {Hp.V.is(Bool.pick(Maybe<&2, Bk.Term>,
            Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.build()), 0)) &&
            Hp.V.beq(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.data()), 0), False{}) &&
            (Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Var{Bool.pick(Nat, U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n)), 0n, U32.to_nat(Cr.Cir.Cell.get(2n, _)))}, False{})) &&
            True{} &&
            Bool.pick(Bool, U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n)),
              Nat.is_eq(Bool.pick(Nat, U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n)), 0n, U32.to_nat(Cr.Cir.Cell.get(2n, _))), 0n),
              Nat.is_eq(Bool.pick(Nat, U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n)), 0n, U32.to_nat(Cr.Cir.Cell.get(2n, _))), U32.to_nat(Cr.Cir.Cell.get(2n, _)))) &&
            Bool.pick(Bool, U32.is_zero(U32.and(Cr.Cir.Cell.get(0n, _), 63)),
              U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n)) || U32.is_eq(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n), Hp.V.fv.var(Cr.Cir.Cell.get(2n, _))),
              U32.is_eq(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n), Hp.V.fv.kids(m2, n))) &&
            (Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0)) ||
              (Hp.V.all.static(Hp.Ptrs(m2, n), m2) && (Bool.not(U32.is_zero(U32.and(Cr.Cir.Cell.get(0n, _), 63))) || Bool.not(U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n)))))),
            Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n)), 0n, U32.to_nat(Cr.Cir.Cell.get(2n, _)))}}, None{}), Bk.Term.Var{0n}) == True{} : Bool}
        {==}) : {Hp.V.is(Hp.V.tm(1n+f, x, m2, n, 0n), Bk.Term.Var{0n}) == True{} : Bool}}
      +e_rc = {(%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, n), Cr.Cir.Cell{Mc.T.var(), 1, 0, 0, 0}, ec) :
        {Bool.pick(Bool, U32.is_zero(U32.and(Cr.Cir.Cell.get(0n, _), 63)),
          U32.is_zero(U32.shrn(Cr.Cir.Cell.get(0n, _), 13n)) || Nat.is_lt(U32.to_nat(Cr.Cir.Cell.get(2n, _)), 0n),
          Hp.V.rc.kid(U32.and(Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.build()), 0),
              U32.and(Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, _), 63)), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, _), 57344), 13n))),
              Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, _), 63))), 1),
            Hp.V.rc(f, m2, Cr.Cir.Cell.get(2n, _), Nat.add(0n, Hs.Tbl.bind(U32.and(Cr.Cir.Cell.get(0n, _), 63), 2n)))) &&
          Hp.V.rc.kid(U32.and(Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.build()), 0),
              U32.and(Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, _), 63)), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, _), 57344), 13n))),
              Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, _), 63))), 2),
            Hp.V.rc(f, m2, Cr.Cir.Cell.get(3n, _), Nat.add(0n, Hs.Tbl.bind(U32.and(Cr.Cir.Cell.get(0n, _), 63), 3n)))) &&
          Hp.V.rc.kid(U32.and(Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.build()), 0),
              U32.and(Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, _), 63)), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, _), 57344), 13n))),
              Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, _), 63))), 4),
            Hp.V.rc(f, m2, Cr.Cir.Cell.get(4n, _), Nat.add(0n, Hs.Tbl.bind(U32.and(Cr.Cir.Cell.get(0n, _), 63), 4n))))) == True{} : Bool}
        {==}) : {Hp.V.rc(1n+f, m2, n, 0n) == True{} : Bool}}
      +e_pt = {(%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, n), Cr.Cir.Cell{Mc.T.var(), 1, 0, 0, 0}, ec) :
        {R.Cells.is_eq([], Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.build()), 0),
            U32.and(Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, _), 63)), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, _), 57344), 13n))),
            Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, _), 63))), 1), Cr.Cir.Cell.get(2n, _),
          Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.build()), 0),
            U32.and(Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, _), 63)), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, _), 57344), 13n))),
            Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, _), 63))), 2), Cr.Cir.Cell.get(3n, _),
          Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.build()), 0),
            U32.and(Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, _), 63)), U32.not(U32.shrn(U32.and(Cr.Cir.Cell.get(0n, _), 57344), 13n))),
            Hs.Tbl.mask(U32.and(Cr.Cir.Cell.get(0n, _), 63))), 4), Cr.Cir.Cell.get(4n, _), [])))) == True{} : Bool}
        {==}) : {R.Cells.is_eq([], Hp.Ptrs(m2, n)) == True{} : Bool}}
      K.bool.and_i(Hp.V.is(Hp.V.tm(1n+f, x, m2, n, 0n), Bk.Term.Var{0n}) && Hp.V.rc(1n+f, m2, n, 0n),
        R.Cells.is_eq([], Hp.Ptrs(m2, n)),
        K.bool.and_i(Hp.V.is(Hp.V.tm(1n+f, x, m2, n, 0n), Bk.Term.Var{0n}), Hp.V.rc(1n+f, m2, n, 0n), e_tm, e_rc), e_pt)

def wk.alloc_put_cells(st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell) ->
  {Lg.St.cells(R.Alloc.put(st, c, v)) == Cr.Cir.Cells.set(Lg.St.cells(st), c, v) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def wk.alloc_put_next(st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell) ->
  {Lg.St.next(R.Alloc.put(st, c, v)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def wk.poison_ok(+x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.free())) == True{} : Bool}) ->
  {U32.is_eq(Cr.Cir.Cell.get(1n, Cr.Cir.Cell{Mc.T.var(), 1, 0, 0, 0}), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), Cr.Cir.Cell{Mc.T.var(), 1, 0, 0, 0}), R.Alloc.cell(st)) &&
    R.Node.ok(x, R.Make.st(st, r, Cr.Cir.Cell{Mc.T.var(), 1, 0, 0, 0}), R.Alloc.cell(st), [], Bk.Term.Var{0n}) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +v = {Cr.Cir.Cell{Mc.T.var(), 1, 0, 0, 0} : Cr.Cir.Cell}
      +n = R.Alloc.cell(s0)
      +sa = R.Alloc.st(s0, r)
      +sm = R.Make.st(s0, r, v)
      +hcell = R.alloc.cell(x, s0, L, r, hroom, hr)
      +hfix = K.bool.and_r(Hp.Part(x, s0, L), Hp.Fix(x, s0), hroom)
      +him_ge = wk.imgok_im_ge(x, cells, wk.fix_imgok(x, s0, hfix))
      +him_lt_fi = wk.fix_im_lt_fi(x, s0, hfix)
      +hfi_eq = wk.fix_fi_eq(x, s0, hfix)
      +hfi_ge1_b = wk.fromT(Nat.is_le(1n, U32.to_nat(Hp.Cx.fi(x))),
        N.le_trans(1n, 290n, U32.to_nat(Hp.Cx.fi(x)), wk.le_of_eq(1n, 290n, {==}),
          N.le_trans(290n, U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)),
            wk.u32_le_nat(290, Hp.Cx.im(x), him_ge),
            N.weaken(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), wk.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), him_lt_fi)))))
      +hfi_s = Equal.trans(U32, Lg.St.first(sa), first, Hp.Cx.fi(x),
        K.bool.case(U32.is_zero(Lg.St.reg(s0, Mc.R.free())), {Lg.St.first(sa) == first : U32},
          hz => (
            %Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), True{}, hz) : {Lg.St.first(R.Alloc.st.of(_, s0, r)) == first : U32}
            {==}),
          hnz => (
            %Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), False{}, hnz) : {Lg.St.first(R.Alloc.st.of(_, s0, r)) == first : U32}
            {==})),
        Equal.sym(U32, Hp.Cx.fi(x), first, hfi_eq))
      +hnx_ge_fi = K.bool.case(U32.is_zero(Lg.St.reg(s0, Mc.R.free())), {U32.is_le(Hp.Cx.fi(x), Lg.St.next(sa)) == True{} : Bool},
        hz => (
          +hfi_le = wk.fix_fi_le_nx(x, s0, hfix)
          +hnx_cap = wk.fix_nx_cap(x, s0, hfix)
          +es = {(%Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), True{}, hz) :
            {Lg.St.next(R.Alloc.st.of(_, s0, r)) == U32.inc(next) : U32}
            {==}) : {Lg.St.next(sa) == U32.inc(next) : U32}}
          %Equal.sym(U32, Lg.St.next(sa), U32.inc(next), es) : {U32.is_le(Hp.Cx.fi(x), _) == True{} : Bool}
          wk.u32_le_of_nat(Hp.Cx.fi(x), U32.inc(next),
            N.le_rw_r(U32.to_nat(Hp.Cx.fi(x)), 1n+U32.to_nat(next), U32.to_nat(U32.inc(next)),
              Equal.sym(Nat, U32.to_nat(U32.inc(next)), 1n+U32.to_nat(next), wk.u32_inc_nat_cap(next, hnx_cap)),
              N.le_trans(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(next), 1n+U32.to_nat(next),
                wk.u32_le_nat(Hp.Cx.fi(x), next, hfi_le), N.le_plus(1n, U32.to_nat(next), U32.to_nat(next), N.le_refl(U32.to_nat(next))))))),
        hnz => (
          +es = {(%Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), False{}, hnz) :
            {Lg.St.next(R.Alloc.st.of(_, s0, r)) == next : U32}
            {==}) : {Lg.St.next(sa) == next : U32}}
          %Equal.sym(U32, Lg.St.next(sa), next, es) : {U32.is_le(Hp.Cx.fi(x), _) == True{} : Bool}
          wk.fix_fi_le_nx(x, s0, hfix)))
      hg_sa = N.le_trans(1n, U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(sa)),
        wk.le_of_eq(1n, U32.to_nat(Hp.Cx.fi(x)), hfi_ge1_b), wk.u32_le_nat(Hp.Cx.fi(x), Lg.St.next(sa), hnx_ge_fi))
      hg_sm = N.le_rw_r(1n, U32.to_nat(Lg.St.next(sa)), U32.to_nat(Lg.St.next(sm)),
        Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(sa), Lg.St.next(sm), Equal.sym(U32, Lg.St.next(sm), Lg.St.next(sa), wk.alloc_put_next(sa, n, v))), hg_sa)
      +hnz = wk.or_elim(Bool.not(U32.is_zero(n)) && U32.is_le(n, Lg.St.image(sa)), U32.is_le(Lg.St.first(sa), n) && U32.is_lt(n, Lg.St.next(sa)),
        {U32.is_zero(n) == False{} : Bool}, hcell,
        hi => K.bool.not_t(U32.is_zero(n), K.bool.and_l(Bool.not(U32.is_zero(n)), U32.is_le(n, Lg.St.image(sa)), hi)),
        ho => K.bool.case(U32.is_zero(n), {U32.is_zero(n) == False{} : Bool},
          hz => (
            +ec = wk.u32_eq_ok(n, 0, hz)
            +hge = K.bool.and_l(U32.is_le(Lg.St.first(sa), n), U32.is_lt(n, Lg.St.next(sa)), ho)
            hle = N.le_trans(1n, U32.to_nat(Hp.Cx.fi(x)), 0n, wk.le_of_eq(1n, U32.to_nat(Hp.Cx.fi(x)), hfi_ge1_b),
              N.le_rw_l(U32.to_nat(Lg.St.first(sa)), U32.to_nat(Hp.Cx.fi(x)), 0n,
                Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.first(sa), Hp.Cx.fi(x), hfi_s),
                N.le_rw_r(U32.to_nat(Lg.St.first(sa)), U32.to_nat(n), 0n,
                  Equal.cong(U32, Nat, z => U32.to_nat(z), n, 0, ec), wk.u32_le_nat(Lg.St.first(sa), n, hge))))
            Empty.absurd({U32.is_zero(n) == False{} : Bool}, hle)),
          hf => hf))
      +ec1 = wk.cells_get_set_same(cells, n, v)
      +hcnt = {(%Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(cells, n, v), n), v, ec1) :
        {U32.is_lt(U32.and(Cr.Cir.Cell.get(0n, _), 63), 19) &&
          Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0)) &&
          Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.build()), 0)) == True{} : Bool}
        {==}) : {Hp.V.counted(Cr.Cir.Cells.set(cells, n, v), n) == True{} : Bool}}
      +ec2 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(sm), n),
        Cr.Cir.Cells.get(Cr.Cir.Cells.set(Lg.St.cells(sa), n, v), n), v,
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, n), Lg.St.cells(sm), Cr.Cir.Cells.set(Lg.St.cells(sa), n, v), wk.alloc_put_cells(sa, n, v)),
        wk.cells_get_set_same(Lg.St.cells(sa), n, v))
      +hnd = wk.poison_ok.of(x, Lg.St.cells(sm), n, U32.to_nat(Lg.St.next(sm)), ec2, hnz, hg_sm)
      K.bool.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) && Hp.V.counted(Cr.Cir.Cells.set(cells, n, v), n),
        R.Node.ok(x, sm, n, [], Bk.Term.Var{0n}),
        K.bool.and_i(U32.is_eq(Cr.Cir.Cell.get(1n, v), 1), Hp.V.counted(Cr.Cir.Cells.set(cells, n, v), n), {==}, hcnt), hnd)

# =============================================================================
# Section 5: Walk branch proofs and R.walk.spec
# =============================================================================

# Image agreement transitivity and M.make agreement
# -------------------------------------------------

def wk.v_same_trans(+m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells, +c: U32,
  +h12: {Hp.V.same(m1, m2, c) == True{} : Bool}, +h23: {Hp.V.same(m2, m3, c) == True{} : Bool}) ->
  {Hp.V.same(m1, m3, c) == True{} : Bool}:
  +e0 = Equal.trans(U32, Hp.Fd(0n, m3, c), Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c),
    wk.v_same_f0(m2, m3, c, h23), wk.v_same_f0(m1, m2, c, h12))
  +e2 = Equal.trans(U32, Hp.Fd(2n, m3, c), Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c),
    wk.v_same_f2(m2, m3, c, h23), wk.v_same_f2(m1, m2, c, h12))
  +e3 = Equal.trans(U32, Hp.Fd(3n, m3, c), Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c),
    wk.v_same_f3(m2, m3, c, h23), wk.v_same_f3(m1, m2, c, h12))
  +e4 = Equal.trans(U32, Hp.Fd(4n, m3, c), Hp.Fd(4n, m2, c), Hp.Fd(4n, m1, c),
    wk.v_same_f4(m2, m3, c, h23), wk.v_same_f4(m1, m2, c, h12))
  +b0 = Equal.trans(Bool, U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(0n, m1, c), Hp.Fd(0n, m1, c)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(0n, m1, c)), Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c), e0), wk.u32_eq_refl(Hp.Fd(0n, m1, c)))
  +b2 = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)), U32.is_eq(Hp.Fd(2n, m1, c), Hp.Fd(2n, m1, c)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(2n, m1, c)), Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c), e2), wk.u32_eq_refl(Hp.Fd(2n, m1, c)))
  +b3 = Equal.trans(Bool, U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)), U32.is_eq(Hp.Fd(3n, m1, c), Hp.Fd(3n, m1, c)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(3n, m1, c)), Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c), e3), wk.u32_eq_refl(Hp.Fd(3n, m1, c)))
  +b4 = Equal.trans(Bool, U32.is_eq(Hp.Fd(4n, m3, c), Hp.Fd(4n, m1, c)), U32.is_eq(Hp.Fd(4n, m1, c), Hp.Fd(4n, m1, c)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.Fd(4n, m1, c)), Hp.Fd(4n, m3, c), Hp.Fd(4n, m1, c), e4), wk.u32_eq_refl(Hp.Fd(4n, m1, c)))
  K.bool.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)) &&
    U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)), U32.is_eq(Hp.Fd(4n, m3, c), Hp.Fd(4n, m1, c)),
    K.bool.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)),
      U32.is_eq(Hp.Fd(3n, m3, c), Hp.Fd(3n, m1, c)),
      K.bool.and_i(U32.is_eq(Hp.Fd(0n, m3, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m3, c), Hp.Fd(2n, m1, c)), b0, b2), b3), b4)

def wk.imgok_agree_go_trans(n: Nat, +c: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h12: {I.ImgOK.agree.go(n, c, m1, m2) == True{} : Bool}, +h23: {I.ImgOK.agree.go(n, c, m2, m3) == True{} : Bool}) ->
  {I.ImgOK.agree.go(n, c, m1, m3) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      K.bool.and_i(Hp.V.same(m1, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m3),
        wk.v_same_trans(m1, m2, m3, c,
          K.bool.and_l(Hp.V.same(m1, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m2), h12),
          K.bool.and_l(Hp.V.same(m2, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m2, m3), h23)),
        wk.imgok_agree_go_trans(j, U32.inc(c), m1, m2, m3,
          K.bool.and_r(Hp.V.same(m1, m2, c), I.ImgOK.agree.go(j, U32.inc(c), m1, m2), h12),
          K.bool.and_r(Hp.V.same(m2, m3, c), I.ImgOK.agree.go(j, U32.inc(c), m2, m3), h23)))

def wk.imgok_agree_trans(+x: Hp.Cx, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +m3: Cr.Cir.Cells,
  +h12: {I.ImgOK.agree(x, m1, m2) == True{} : Bool}, +h23: {I.ImgOK.agree(x, m2, m3) == True{} : Bool}) ->
  {I.ImgOK.agree(x, m1, m3) == True{} : Bool}:
  +n = Nat.sub(U32.to_nat(Hp.Cx.im(x)), 271n)
  wk.or_elim(U32.is_lt(Hp.Cx.im(x), 15), I.ImgOK.agree.go(15n, 1, m1, m2) && I.ImgOK.agree.go(n, Mc.I.table(), m1, m2),
    {I.ImgOK.agree(x, m1, m3) == True{} : Bool}, h12,
    hlt => K.bool.or_l(U32.is_lt(Hp.Cx.im(x), 15), I.ImgOK.agree.go(15n, 1, m1, m3) && I.ImgOK.agree.go(n, Mc.I.table(), m1, m3), hlt),
    hg12 => wk.or_elim(U32.is_lt(Hp.Cx.im(x), 15), I.ImgOK.agree.go(15n, 1, m2, m3) && I.ImgOK.agree.go(n, Mc.I.table(), m2, m3),
      {I.ImgOK.agree(x, m1, m3) == True{} : Bool}, h23,
      hlt => K.bool.or_l(U32.is_lt(Hp.Cx.im(x), 15), I.ImgOK.agree.go(15n, 1, m1, m3) && I.ImgOK.agree.go(n, Mc.I.table(), m1, m3), hlt),
      hg23 => K.bool.or_r(U32.is_lt(Hp.Cx.im(x), 15), I.ImgOK.agree.go(15n, 1, m1, m3) && I.ImgOK.agree.go(n, Mc.I.table(), m1, m3),
        K.bool.and_i(I.ImgOK.agree.go(15n, 1, m1, m3), I.ImgOK.agree.go(n, Mc.I.table(), m1, m3),
          wk.imgok_agree_go_trans(15n, 1, m1, m2, m3,
            K.bool.and_l(I.ImgOK.agree.go(15n, 1, m1, m2), I.ImgOK.agree.go(n, Mc.I.table(), m1, m2), hg12),
            K.bool.and_l(I.ImgOK.agree.go(15n, 1, m2, m3), I.ImgOK.agree.go(n, Mc.I.table(), m2, m3), hg23)),
          wk.imgok_agree_go_trans(n, Mc.I.table(), m1, m2, m3,
            K.bool.and_r(I.ImgOK.agree.go(15n, 1, m1, m2), I.ImgOK.agree.go(n, Mc.I.table(), m1, m2), hg12),
            K.bool.and_r(I.ImgOK.agree.go(15n, 1, m2, m3), I.ImgOK.agree.go(n, Mc.I.table(), m2, m3), hg23))))))

def wk.free_list_head_mem(n: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>,
  +hfl: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
  +hnz: {U32.is_zero(c) == False{} : Bool}) -> {K.Mem(F, c) == True{} : Bool}:
  match n:
    case 0n:
      +en = Equal.trans(Maybe<&2, List<&2, U32>>, None{}, Hp.Free.list(0n, m, c), Some{F},
        Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Bool.pick(Maybe<&2, List<&2, U32>>, z, Some{[]}, None{}),
          False{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), False{}, hnz)), hfl)
      wk.none_ne_some(List<&2, U32>, {K.Mem(F, c) == True{} : Bool}, F, en)
    case 1n+k:
      +h1 = Equal.trans(Maybe<&2, List<&2, U32>>,
        Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
        Hp.Free.list(1n+k, m, c), Some{F},
        Equal.cong(Bool, Maybe<&2, List<&2, U32>>,
          z => Hp.V.free.step(z, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
          False{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), False{}, hnz)), hfl)
      K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()), {K.Mem(F, c) == True{} : Bool},
        ht => (
          +h2 = Equal.trans(Maybe<&2, List<&2, U32>>,
            Hp.V.free.step(False{}, True{}, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
            Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))), Some{F},
            Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(False{}, z, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
              True{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), True{}, ht)), h1)
          +ef = wk.free_step_eq(Hp.Free.list(k, m, Hp.Fd(1n, m, c)), c, F, h2)
          %Equal.sym(List<&2, U32>, F, Con{c, wk.free_step_tail(Hp.Free.list(k, m, Hp.Fd(1n, m, c)))}, ef) : {K.Mem(_, c) == True{} : Bool}
          K.bool.or_l(U32.is_eq(c, c), K.Mem(wk.free_step_tail(Hp.Free.list(k, m, Hp.Fd(1n, m, c))), c), wk.u32_eq_refl(c))),
        hf => (
          +en = Equal.trans(Maybe<&2, List<&2, U32>>, None{},
            Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))), Some{F},
            Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Hp.V.free.step(False{}, z, c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))),
              False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), False{}, hf)), h1)
          wk.none_ne_some(List<&2, U32>, {K.Mem(F, c) == True{} : Bool}, F, en)))

def wk.alloc_cell_gt_im.free.of(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hfix: {Hp.Fix(x, st) == True{} : Bool}, +hnz: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) == False{} : Bool},
  p: &F:List<&2, U32> -> {Hp.V.free(st) == Some{F} : Maybe<&2, List<&2, U32>>} &
    {Hp.V.nodup(List.append(&2, U32, L, F)) == True{} : Bool} &
    {Hp.V.all.own(List.append(&2, U32, L, F), x, st) == True{} : Bool} &
    {List.length(&2, U32, List.append(&2, U32, L, F)) == Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))) : Nat}) ->
  {U32.is_lt(Hp.Cx.im(x), Lg.St.reg(st, Mc.R.free())) == True{} : Bool}:
  match p:
    case (+F, (+ef, (_, (+hao, _)))):
      +fr = Lg.St.reg(st, Mc.R.free())
      +hmf = wk.free_list_head_mem(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), fr, F, ef, hnz)
      +hown = wk.all_own_mem(List.append(&2, U32, L, F), x, st, fr, hao, wk.mem_append_r(L, F, fr, hmf))
      wk.u32_lt_of_nat(Hp.Cx.im(x), fr,
        N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(fr),
          wk.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), wk.fix_im_lt_fi(x, st, hfix)),
          wk.u32_le_nat(Hp.Cx.fi(x), fr, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), fr), U32.is_lt(fr, Lg.St.next(st)), hown))))

def wk.alloc_cell_gt_im.free(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +hnz: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) == False{} : Bool}) ->
  {U32.is_lt(Hp.Cx.im(x), Lg.St.reg(st, Mc.R.free())) == True{} : Bool}:
  wk.alloc_cell_gt_im.free.of(x, st, L, K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom), hnz,
    wk.part_of_some(Hp.V.free(st), x, st, L, K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)))

def wk.img_agree_make(+x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}) ->
  {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(R.Make.st(st, r, v))) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +hfix = K.bool.and_r(Hp.Part(x, s0, L), Hp.Fix(x, s0), hroom)
      K.bool.case(U32.is_zero(Lg.St.reg(s0, Mc.R.free())),
        {I.ImgOK.agree(x, cells, Lg.St.cells(R.Make.st(s0, r, v))) == True{} : Bool},
        hz => (
          +hlt = wk.u32_lt_of_nat(Hp.Cx.im(x), next,
            N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(next),
              wk.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), wk.fix_im_lt_fi(x, s0, hfix)),
              wk.u32_le_nat(Hp.Cx.fi(x), next, wk.fix_fi_le_nx(x, s0, hfix))))
          +m1 = Cr.Cir.Cells.set(cells, next, Cr.Cir.Cell.zero())
          +ec = {(%Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), True{}, hz) :
            {Lg.St.cells(R.Alloc.put(R.Alloc.st.of(_, s0, r), Bool.pick(U32, _, next, Lg.St.reg(s0, Mc.R.free())), v)) ==
              Cr.Cir.Cells.set(m1, next, v) : Cr.Cir.Cells}
            {==}) : {Lg.St.cells(R.Make.st(s0, r, v)) == Cr.Cir.Cells.set(m1, next, v) : Cr.Cir.Cells}}
          %Equal.sym(Cr.Cir.Cells, Lg.St.cells(R.Make.st(s0, r, v)), Cr.Cir.Cells.set(m1, next, v), ec) :
            {I.ImgOK.agree(x, cells, _) == True{} : Bool}
          wk.imgok_agree_trans(x, cells, m1, Cr.Cir.Cells.set(m1, next, v),
            I.img.put(x, cells, next, Cr.Cir.Cell.zero(), hlt), I.img.put(x, m1, next, v, hlt))),
        hnz => (
          +fr = Lg.St.reg(s0, Mc.R.free())
          +hlt = wk.alloc_cell_gt_im.free(x, s0, L, hroom, hnz)
          +m1 = Cr.Cir.Cells.set(cells, fr, Cr.Cir.Cell.zero())
          +ec = {(%Equal.sym(Bool, U32.is_zero(Lg.St.reg(s0, Mc.R.free())), False{}, hnz) :
            {Lg.St.cells(R.Alloc.put(R.Alloc.st.of(_, s0, r), Bool.pick(U32, _, next, fr), v)) ==
              Cr.Cir.Cells.set(m1, fr, v) : Cr.Cir.Cells}
            {==}) : {Lg.St.cells(R.Make.st(s0, r, v)) == Cr.Cir.Cells.set(m1, fr, v) : Cr.Cir.Cells}}
          %Equal.sym(Cr.Cir.Cells, Lg.St.cells(R.Make.st(s0, r, v)), Cr.Cir.Cells.set(m1, fr, v), ec) :
            {I.ImgOK.agree(x, cells, _) == True{} : Bool}
          wk.imgok_agree_trans(x, cells, m1, Cr.Cir.Cells.set(m1, fr, v),
            I.img.put(x, cells, fr, Cr.Cir.Cell.zero(), hlt), I.img.put(x, m1, fr, v, hlt))))

# Chain head zero/non-zero and Walk.res helpers
# ---------------------------------------------

def wk.chs_nil_zero(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, []}, chs}}) == True{} : Bool}) ->
  {U32.is_zero(ca) == True{} : Bool}:
  +hchs = wk.h_chs(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, []}, chs}}, hs)
  +hall = K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, []}, chs}}, x, st),
    Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, []}, chs}}, Lg.St.cells(st))), hchs)
  +hall2 = K.bool.and_r(Hp.Chs.go(e, x, st, ce), Hp.Chs.all(Con{Hp.Ch{ca, []}, chs}, x, st), hall)
  K.bool.and_l(U32.is_zero(ca), Hp.Chs.all(chs, x, st), hall2)

def wk.own_nz(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +hfix: {Hp.Fix(x, st) == True{} : Bool}, +hown: {Hp.V.own(x, st, c) == True{} : Bool}) ->
  {U32.is_zero(c) == False{} : Bool}:
  +him_ge = wk.imgok_im_ge(x, Lg.St.cells(st), wk.fix_imgok(x, st, hfix))
  +hle = N.le_trans(1n, 290n, U32.to_nat(c), wk.le_of_eq(1n, 290n, {==}),
    N.le_trans(290n, U32.to_nat(Hp.Cx.im(x)), U32.to_nat(c), wk.u32_le_nat(290, Hp.Cx.im(x), him_ge),
      N.le_trans(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(c),
        N.weaken(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), wk.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), wk.fix_im_lt_fi(x, st, hfix))),
        wk.u32_le_nat(Hp.Cx.fi(x), c, K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hown)))))
  K.bool.case(U32.is_zero(c), {U32.is_zero(c) == False{} : Bool},
    hz => Empty.absurd({U32.is_zero(c) == False{} : Bool},
      N.le_rw_r(1n, U32.to_nat(c), 0n, Equal.cong(U32, Nat, z => U32.to_nat(z), c, 0, wk.u32_eq_ok(c, 0, hz)), hle)),
    hf => hf)

def wk.chs_con_nz(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +ag: A.Ag, +rest: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}}) == True{} : Bool}) ->
  {U32.is_zero(ca) == False{} : Bool}:
  +chs_f = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
  +hchs = wk.h_chs(x, st, L, rs, fs, chs_f, hs)
  +hall = K.bool.and_l(Hp.Chs.all(chs_f, x, st), Hp.V.nodup(Hp.Chs.nodes(chs_f, Lg.St.cells(st))), hchs)
  +hall2 = K.bool.and_r(Hp.Chs.go(e, x, st, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, x, st), hall)
  +hgo = K.bool.and_l(Hp.Chs.go(Con{ag, rest}, x, st, ca), Hp.Chs.all(chs, x, st), hall2)
  wk.own_nz(x, st, ca, wk.h_fix(x, st, L, rs, fs, chs_f, hs), wk.chs_con_own(x, st, ag, rest, ca, hgo))

def wk.res_leaf(+x: Hp.Cx, st1: Cr.Cir.State, +tc: U32, +tt: Bk.Term, +e: List<&2, A.Ag>, +xs: List<&2, A.Ag>,
  +hnr: {Lg.St.nregs(st1) == Mc.Mach.regs() : Nat},
  +hwt: {Lg.Reg(st1, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +himg: {Hp.V.img(x, Lg.St.cells(st1), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, st1, tc, 0n), tt) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), tc), x) == True{} : Bool}) ->
  {R.Walk.res(x, Lg.St.set(st1, Mc.R.wres(), 1), e, xs, A.AW.leaf{tt, e, xs}) == True{} : Bool}:
  match st1:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s1 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +s2 = Lg.St.set(s1, Mc.R.wres(), 1)
      +hlt = Equal.trans(Bool, Nat.is_lt(Mc.R.wres(), Lg.St.nregs(s1)), Nat.is_lt(Mc.R.wres(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wres(), z), Lg.St.nregs(s1), Mc.Mach.regs(), hnr), {==})
      +h1 = wk.mb_is_of(Lg.Reg(s2, Mc.R.wres()), 1, wk.reg_set_same(s1, Mc.R.wres(), 1, hlt))
      +ewt = wk.st_reg_of_some(s2, Mc.R.wt(), tc,
        Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.wt()), Lg.Reg(s1, Mc.R.wt()), Some{tc},
          wk.reg_set_ne(s1, Mc.R.wres(), 1, Mc.R.wt(), hlt, {==}), hwt))
      +himg2 = Equal.trans(Bool, Hp.V.img(x, cells, Lg.St.reg(s2, Mc.R.wt())), Hp.V.img(x, cells, tc), True{},
        Equal.cong(U32, Bool, z => Hp.V.img(x, cells, z), Lg.St.reg(s2, Mc.R.wt()), tc, ewt), himg)
      +hat2 = Equal.trans(Bool, Hp.V.is(Hp.V.at(x, s2, Lg.St.reg(s2, Mc.R.wt()), 0n), tt), Hp.V.is(Hp.V.at(x, s1, tc, 0n), tt), True{},
        Equal.cong(U32, Bool, z => Hp.V.is(Hp.V.at(x, s1, z, 0n), tt), Lg.St.reg(s2, Mc.R.wt()), tc, ewt), hat)
      +hwin2 = Equal.trans(Bool, Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, Lg.St.reg(s2, Mc.R.wt())), x),
        Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, tc), x), True{},
        Equal.cong(U32, Bool, z => Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, z), x), Lg.St.reg(s2, Mc.R.wt()), tc, ewt), hwin)
      +p1 = K.bool.and_i(I.Mb.is(Lg.Reg(s2, Mc.R.wres()), 1), R.Ags.is_eq(e, e), h1, wk.ags_eq_refl(e))
      +p2 = K.bool.and_i(I.Mb.is(Lg.Reg(s2, Mc.R.wres()), 1) && R.Ags.is_eq(e, e), R.Ags.is_eq(xs, xs), p1, wk.ags_eq_refl(xs))
      +p3 = K.bool.and_i(I.Mb.is(Lg.Reg(s2, Mc.R.wres()), 1) && R.Ags.is_eq(e, e) && R.Ags.is_eq(xs, xs),
        Hp.V.img(x, cells, Lg.St.reg(s2, Mc.R.wt())), p2, himg2)
      +p4 = K.bool.and_i(I.Mb.is(Lg.Reg(s2, Mc.R.wres()), 1) && R.Ags.is_eq(e, e) && R.Ags.is_eq(xs, xs) &&
        Hp.V.img(x, cells, Lg.St.reg(s2, Mc.R.wt())), Hp.V.is(Hp.V.at(x, s2, Lg.St.reg(s2, Mc.R.wt()), 0n), tt), p3, hat2)
      K.bool.and_i(I.Mb.is(Lg.Reg(s2, Mc.R.wres()), 1) && R.Ags.is_eq(e, e) && R.Ags.is_eq(xs, xs) &&
        Hp.V.img(x, cells, Lg.St.reg(s2, Mc.R.wt())) && Hp.V.is(Hp.V.at(x, s2, Lg.St.reg(s2, Mc.R.wt()), 0n), tt),
        Hp.ImgOK.within(Hp.V.cells(U32.to_nat(next), cells, Lg.St.reg(s2, Mc.R.wt())), x), p4, hwin2)

def wk.res_waits(+x: Hp.Cx, +st1: Cr.Cir.State, +e: List<&2, A.Ag>, +xs: List<&2, A.Ag>, +ca: U32,
  +hnr: {Lg.St.nregs(st1) == Mc.Mach.regs() : Nat},
  +hwa: {Lg.Reg(st1, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hz: {U32.is_zero(ca) == True{} : Bool}) ->
  {R.Walk.res(x, Lg.St.set(st1, Mc.R.wres(), 2), e, xs, A.AW.waits{}) == True{} : Bool}:
  +s2 = Lg.St.set(st1, Mc.R.wres(), 2)
  +hlt = Equal.trans(Bool, Nat.is_lt(Mc.R.wres(), Lg.St.nregs(st1)), Nat.is_lt(Mc.R.wres(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wres(), z), Lg.St.nregs(st1), Mc.Mach.regs(), hnr), {==})
  +h1 = wk.mb_is_of(Lg.Reg(s2, Mc.R.wres()), 2, wk.reg_set_same(st1, Mc.R.wres(), 2, hlt))
  +ewa = wk.st_reg_of_some(s2, Mc.R.wargs(), ca,
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.wargs()), Lg.Reg(st1, Mc.R.wargs()), Some{ca},
      wk.reg_set_ne(st1, Mc.R.wres(), 2, Mc.R.wargs(), hlt, {==}), hwa))
  +h2 = Equal.trans(Bool, U32.is_zero(Lg.St.reg(s2, Mc.R.wargs())), U32.is_zero(ca), True{},
    Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.reg(s2, Mc.R.wargs()), ca, ewa), hz)
  K.bool.and_i(I.Mb.is(Lg.Reg(s2, Mc.R.wres()), 2), U32.is_zero(Lg.St.reg(s2, Mc.R.wargs())), h1, h2)

def wk.res_none(+x: Hp.Cx, +st1: Cr.Cir.State, +e: List<&2, A.Ag>, +xs: List<&2, A.Ag>,
  +hnr: {Lg.St.nregs(st1) == Mc.Mach.regs() : Nat}) ->
  {R.Walk.res(x, Lg.St.set(st1, Mc.R.wres(), 3), e, xs, A.AW.none{}) == True{} : Bool}:
  +hlt = Equal.trans(Bool, Nat.is_lt(Mc.R.wres(), Lg.St.nregs(st1)), Nat.is_lt(Mc.R.wres(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wres(), z), Lg.St.nregs(st1), Mc.Mach.regs(), hnr), {==})
  wk.mb_is_of(Lg.Reg(Lg.St.set(st1, Mc.R.wres(), 3), Mc.R.wres()), 3, wk.reg_set_same(st1, Mc.R.wres(), 3, hlt))

def wk.set_wres_expr_done(+x: Hp.Cx, +st0: Cr.Cir.State, +st1: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +tt: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +xs: List<&2, A.Ag>,
  +w: A.AW, +ex: Cr.Cir.Expr, +rv: U32, +b: Nat,
  +hs1: {Hp.H(x, st1, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, xs}, chs}}) == True{} : Bool},
  +hsame01: {R.Same(st0, st1, Mc.M.walk.scr()) == True{} : Bool},
  +henx: {Lg.St.next(st1) == Lg.St.next(st0) : U32},
  +hstat01: {Nat.is_le(R.Stat(st1), R.Stat(st0)) == True{} : Bool},
  +hwe: {Lg.Reg(st1, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwa: {Lg.Reg(st1, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwn: {Lg.Reg(st1, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hev: {Cr.Cir.eval(ex, st1) == Some{rv} : Maybe<&2, U32>},
  +hnz: {U32.is_zero(rv) == False{} : Bool},
  +hres: {R.Walk.res(x, Lg.St.set(st1, Mc.R.wres(), rv), e, xs, w) == True{} : Bool}) ->
  Lg.Tot(Cr.Cir.Stmt.set{Mc.R.wres(), ex}, st1, b,
    st2 => Lg.Tot(wk.walk_loop(), st2, b, st3 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, w, st3), Lg.No), Lg.No):
  +st2 = Lg.St.set(st1, Mc.R.wres(), rv)
  +hnr = wk.fix_nregs(x, st1, wk.h_fix(x, st1, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, xs}, chs}}, hs1))
  +hlt_wr = Equal.trans(Bool, Nat.is_lt(Mc.R.wres(), Lg.St.nregs(st1)), Nat.is_lt(Mc.R.wres(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wres(), z), Lg.St.nregs(st1), Mc.Mach.regs(), hnr), {==})
  +hh2 = Hp.h.set(x, st1, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, xs}, chs}}, Mc.R.wres(), rv, hs1, {==})
  +ewe = wk.st_reg_of_some(st2, Mc.R.wenv(), ce, Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.wenv()), Lg.Reg(st1, Mc.R.wenv()), Some{ce},
    wk.reg_set_ne(st1, Mc.R.wres(), rv, Mc.R.wenv(), hlt_wr, {==}), hwe))
  +ewa = wk.st_reg_of_some(st2, Mc.R.wargs(), ca, Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.wargs()), Lg.Reg(st1, Mc.R.wargs()), Some{ca},
    wk.reg_set_ne(st1, Mc.R.wres(), rv, Mc.R.wargs(), hlt_wr, {==}), hwa))
  +hh2b = Equal.trans(Bool,
    Hp.H(x, st2, L, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), xs}, chs}}),
    Hp.H(x, st2, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, xs}, chs}}), True{},
    Equal.trans(Bool,
      Hp.H(x, st2, L, rs, fs, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wenv()), e}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), xs}, chs}}),
      Hp.H(x, st2, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), xs}, chs}}),
      Hp.H(x, st2, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, xs}, chs}}),
      Equal.cong(U32, Bool, z => Hp.H(x, st2, L, rs, fs, Con{Hp.Ch{z, e}, Con{Hp.Ch{Lg.St.reg(st2, Mc.R.wargs()), xs}, chs}}),
        Lg.St.reg(st2, Mc.R.wenv()), ce, ewe),
      Equal.cong(U32, Bool, z => Hp.H(x, st2, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{z, xs}, chs}}),
        Lg.St.reg(st2, Mc.R.wargs()), ca, ewa)), hh2)
  +hsame02 = wk.same_trans(st0, st1, st2, Mc.M.walk.scr(), hsame01, wk.same_set(st1, Mc.R.wres(), rv, Mc.M.walk.scr(), {==}))
  +hlen = wk.fromT(Nat.is_le(List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt)))),
    N.le_add_r(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt))))
  +henx2 = Equal.trans(U32, Lg.St.next(st2), Lg.St.next(st1), Lg.St.next(st0), Lg.next.set(st1, Mc.R.wres(), rv), henx)
  +hhw = wk.hw_same_next(st0, st2, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(tt))), henx2)
  +hstat = Equal.trans(Bool, Nat.is_le(R.Stat(st2), R.Stat(st0)), Nat.is_le(R.Stat(st1), R.Stat(st0)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, R.Stat(st0)), R.Stat(st2), R.Stat(st1), wk.stat_set(st1, Mc.R.wres(), rv)), hstat01)
  +hwn2 = wk.mb_is_of(Lg.Reg(st2, Mc.R.wn()), U32.from_nat(List.length(&2, A.Ag, e)),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.wn()), Lg.Reg(st1, Mc.R.wn()), Some{U32.from_nat(List.length(&2, A.Ag, e))},
      wk.reg_set_ne(st1, Mc.R.wres(), rv, Mc.R.wn(), hlt_wr, {==}), hwn))
  +hwr2 = wk.reg_set_same(st1, Mc.R.wres(), rv, hlt_wr)
  wk.tot_set(Mc.R.wres(), ex, st1, b,
    s => Lg.Tot(wk.walk_loop(), s, b, st3 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, w, st3), Lg.No), Lg.No,
    rv, hev, hlt_wr,
    wk.loop_done(st2, b, st3 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, w, st3), rv, hwr2, hnz,
      (L, (e, (xs, wk.walk_post_mk(x, st0, st2, L, L, rs, fs, chs, tt, e, xs, w, hh2b, hsame02, hlen, hhw, hstat, hwn2, hres))))))

# Body dispatch helpers
# ---------------------

def wk.eval_wt_tag_eq(+st: Cr.Cir.State, +tc: U32, +tg: U32, +k: U32,
  +hwt: {Lg.Reg(st, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, tc) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), tc) == tg : U32}) ->
  {Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(k)), st) == Some{Bool.to_u32(U32.is_eq(tg, k))} : Maybe<&2, U32>}:
  +et = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.wt())), st), Some{Hp.Tg(Lg.St.cells(st), tc)}, Some{tg},
    wk.eval_tag(Mc.M.g(Mc.R.wt()), st, tc, hwt, hc), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(st), tc), tg, htg))
  wk.eval_op(Wa.Wasm.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(k), st, tg, k, et, {==})

def wk.body_lam(+st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, +tc: U32,
  +hwt: {Lg.Reg(st, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, tc) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), tc) == Mc.T.lam() : U32},
  t: Lg.Tot(Mc.M.walk.lam(), st, b, Q, Lg.No)) -> Lg.Tot(wk.walk_body(), st, b, Q, Lg.No):
  wk.tot_if_t(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.lam())), Mc.M.walk.lam(),
    Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.prj())), Mc.M.walk.prj(),
      Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.mat())), Mc.M.walk.mat(),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1)))))),
    st, b, Q, Lg.No, 1, wk.eval_wt_tag_eq(st, tc, Mc.T.lam(), Mc.T.lam(), hwt, hc, htg), {==}, t)

def wk.body_prj(+st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, +tc: U32,
  +hwt: {Lg.Reg(st, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, tc) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), tc) == Mc.T.prj() : U32},
  t: Lg.Tot(Mc.M.walk.prj(), st, b, Q, Lg.No)) -> Lg.Tot(wk.walk_body(), st, b, Q, Lg.No):
  wk.tot_if_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.lam())), Mc.M.walk.lam(),
    Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.prj())), Mc.M.walk.prj(),
      Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.mat())), Mc.M.walk.mat(),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1)))))),
    st, b, Q, Lg.No, 0, wk.eval_wt_tag_eq(st, tc, Mc.T.prj(), Mc.T.lam(), hwt, hc, htg), {==},
    wk.tot_if_t(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.prj())), Mc.M.walk.prj(),
      Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.mat())), Mc.M.walk.mat(),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1))))),
      st, b, Q, Lg.No, 1, wk.eval_wt_tag_eq(st, tc, Mc.T.prj(), Mc.T.prj(), hwt, hc, htg), {==}, t))

def wk.body_mat(+st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, +tc: U32,
  +hwt: {Lg.Reg(st, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, tc) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), tc) == Mc.T.mat() : U32},
  t: Lg.Tot(Mc.M.walk.mat(), st, b, Q, Lg.No)) -> Lg.Tot(wk.walk_body(), st, b, Q, Lg.No):
  wk.tot_if_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.lam())), Mc.M.walk.lam(),
    Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.prj())), Mc.M.walk.prj(),
      Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.mat())), Mc.M.walk.mat(),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1)))))),
    st, b, Q, Lg.No, 0, wk.eval_wt_tag_eq(st, tc, Mc.T.mat(), Mc.T.lam(), hwt, hc, htg), {==},
    wk.tot_if_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.prj())), Mc.M.walk.prj(),
      Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.mat())), Mc.M.walk.mat(),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1))))),
      st, b, Q, Lg.No, 0, wk.eval_wt_tag_eq(st, tc, Mc.T.mat(), Mc.T.prj(), hwt, hc, htg), {==},
      wk.tot_if_t(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.mat())), Mc.M.walk.mat(),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1)))),
        st, b, Q, Lg.No, 1, wk.eval_wt_tag_eq(st, tc, Mc.T.mat(), Mc.T.mat(), hwt, hc, htg), {==}, t)))

def wk.body_app(+st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, +tc: U32,
  +hwt: {Lg.Reg(st, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, tc) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), tc) == Mc.T.app() : U32},
  t: Lg.Tot(Mc.M.walk.app(), st, b, Q, Lg.No)) -> Lg.Tot(wk.walk_body(), st, b, Q, Lg.No):
  wk.tot_if_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.lam())), Mc.M.walk.lam(),
    Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.prj())), Mc.M.walk.prj(),
      Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.mat())), Mc.M.walk.mat(),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1)))))),
    st, b, Q, Lg.No, 0, wk.eval_wt_tag_eq(st, tc, Mc.T.app(), Mc.T.lam(), hwt, hc, htg), {==},
    wk.tot_if_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.prj())), Mc.M.walk.prj(),
      Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.mat())), Mc.M.walk.mat(),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1))))),
      st, b, Q, Lg.No, 0, wk.eval_wt_tag_eq(st, tc, Mc.T.app(), Mc.T.prj(), hwt, hc, htg), {==},
      wk.tot_if_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.mat())), Mc.M.walk.mat(),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1)))),
        st, b, Q, Lg.No, 0, wk.eval_wt_tag_eq(st, tc, Mc.T.app(), Mc.T.mat(), hwt, hc, htg), {==},
        wk.tot_if_t(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1))),
          st, b, Q, Lg.No, 1, wk.eval_wt_tag_eq(st, tc, Mc.T.app(), Mc.T.app(), hwt, hc, htg), {==}, t))))

def wk.body_efq(+st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, +tc: U32,
  +hwt: {Lg.Reg(st, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, tc) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), tc) == Mc.T.efq() : U32},
  t: Lg.Tot(Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))), st, b, Q, Lg.No)) ->
  Lg.Tot(wk.walk_body(), st, b, Q, Lg.No):
  wk.tot_if_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.lam())), Mc.M.walk.lam(),
    Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.prj())), Mc.M.walk.prj(),
      Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.mat())), Mc.M.walk.mat(),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1)))))),
    st, b, Q, Lg.No, 0, wk.eval_wt_tag_eq(st, tc, Mc.T.efq(), Mc.T.lam(), hwt, hc, htg), {==},
    wk.tot_if_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.prj())), Mc.M.walk.prj(),
      Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.mat())), Mc.M.walk.mat(),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1))))),
      st, b, Q, Lg.No, 0, wk.eval_wt_tag_eq(st, tc, Mc.T.efq(), Mc.T.prj(), hwt, hc, htg), {==},
      wk.tot_if_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.mat())), Mc.M.walk.mat(),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1)))),
        st, b, Q, Lg.No, 0, wk.eval_wt_tag_eq(st, tc, Mc.T.efq(), Mc.T.mat(), hwt, hc, htg), {==},
        wk.tot_if_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1))),
          st, b, Q, Lg.No, 0, wk.eval_wt_tag_eq(st, tc, Mc.T.efq(), Mc.T.app(), hwt, hc, htg), {==},
          wk.tot_if_t(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1)),
            st, b, Q, Lg.No, 1, wk.eval_wt_tag_eq(st, tc, Mc.T.efq(), Mc.T.efq(), hwt, hc, htg), {==}, t)))))

def wk.body_other(+st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, +tc: U32, +tg: U32,
  +hwt: {Lg.Reg(st, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hc: {Lg.St.is_cell(st, tc) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(st), tc) == tg : U32},
  +n1: {U32.is_eq(tg, Mc.T.lam()) == False{} : Bool},
  +n2: {U32.is_eq(tg, Mc.T.prj()) == False{} : Bool},
  +n3: {U32.is_eq(tg, Mc.T.mat()) == False{} : Bool},
  +n4: {U32.is_eq(tg, Mc.T.app()) == False{} : Bool},
  +n5: {U32.is_eq(tg, Mc.T.efq()) == False{} : Bool},
  t: Lg.Tot(Mc.M.set(Mc.R.wres(), Mc.M.c(1)), st, b, Q, Lg.No)) -> Lg.Tot(wk.walk_body(), st, b, Q, Lg.No):
  +e1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.lam())), st),
    Some{Bool.to_u32(U32.is_eq(tg, Mc.T.lam()))}, Some{0},
    wk.eval_wt_tag_eq(st, tc, tg, Mc.T.lam(), hwt, hc, htg), Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(tg, Mc.T.lam()), False{}, n1))
  +e2 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.prj())), st),
    Some{Bool.to_u32(U32.is_eq(tg, Mc.T.prj()))}, Some{0},
    wk.eval_wt_tag_eq(st, tc, tg, Mc.T.prj(), hwt, hc, htg), Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(tg, Mc.T.prj()), False{}, n2))
  +e3 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.mat())), st),
    Some{Bool.to_u32(U32.is_eq(tg, Mc.T.mat()))}, Some{0},
    wk.eval_wt_tag_eq(st, tc, tg, Mc.T.mat(), hwt, hc, htg), Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(tg, Mc.T.mat()), False{}, n3))
  +e4 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), st),
    Some{Bool.to_u32(U32.is_eq(tg, Mc.T.app()))}, Some{0},
    wk.eval_wt_tag_eq(st, tc, tg, Mc.T.app(), hwt, hc, htg), Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(tg, Mc.T.app()), False{}, n4))
  +e5 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())), st),
    Some{Bool.to_u32(U32.is_eq(tg, Mc.T.efq()))}, Some{0},
    wk.eval_wt_tag_eq(st, tc, tg, Mc.T.efq(), hwt, hc, htg), Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(tg, Mc.T.efq()), False{}, n5))
  wk.tot_if_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.lam())), Mc.M.walk.lam(),
    Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.prj())), Mc.M.walk.prj(),
      Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.mat())), Mc.M.walk.mat(),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1)))))),
    st, b, Q, Lg.No, 0, e1, {==},
    wk.tot_if_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.prj())), Mc.M.walk.prj(),
      Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.mat())), Mc.M.walk.mat(),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1))))),
      st, b, Q, Lg.No, 0, e2, {==},
      wk.tot_if_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.mat())), Mc.M.walk.mat(),
        Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1)))),
        st, b, Q, Lg.No, 0, e3, {==},
        wk.tot_if_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.app())), Mc.M.walk.app(),
          Mc.M.if(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1))),
          st, b, Q, Lg.No, 0, e4, {==},
          wk.tot_if_f(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wt())), Mc.M.c(Mc.T.efq())),
            Mc.M.set(Mc.R.wres(), Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))),
            Mc.M.set(Mc.R.wres(), Mc.M.c(1)),
            st, b, Q, Lg.No, 0, e5, {==}, t)))))

# Leaf ("other") and Efq branch proofs
# ------------------------------------

def wk.walk_other(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +tt: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +xs: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, xs}, chs}}) == True{} : Bool},
  +hwt: {Lg.Reg(st, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe: {Lg.Reg(st, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwa: {Lg.Reg(st, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwn: {Lg.Reg(st, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr: {Lg.Reg(st, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +himg: {Hp.V.img(x, Lg.St.cells(st), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, st, tc, 0n), tt) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), tc), x) == True{} : Bool},
  +n1: {U32.is_eq(Hp.V.tag(tt), Mc.T.lam()) == False{} : Bool},
  +n2: {U32.is_eq(Hp.V.tag(tt), Mc.T.prj()) == False{} : Bool},
  +n3: {U32.is_eq(Hp.V.tag(tt), Mc.T.mat()) == False{} : Bool},
  +n4: {U32.is_eq(Hp.V.tag(tt), Mc.T.app()) == False{} : Bool},
  +n5: {U32.is_eq(Hp.V.tag(tt), Mc.T.efq()) == False{} : Bool}) ->
  Lg.Tot(wk.walk_loop(), st, R.Walk.budget(x, L, tt),
    st2 => wk.walk_Q(x, st, L, rs, fs, chs, tt, A.AW.leaf{tt, e, xs}, st2), Lg.No):
  +hfix = wk.h_fix(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, xs}, chs}}, hs)
  +hc = wk.fix_is_cell_img(x, st, tc, hfix, himg)
  +et = wk.v_is_some(Hp.V.at(x, st, tc, 0n), tt, hat)
  +htg = Hp.view.tag(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), tc, 0n, tt, et)
  +hres = wk.res_leaf(x, st, tc, tt, e, xs, wk.fix_nregs(x, st, hfix), hwt, himg, hat, hwin)
  wk.loop_step(st, R.Walk.budget(x, L, tt), st2 => wk.walk_Q(x, st, L, rs, fs, chs, tt, A.AW.leaf{tt, e, xs}, st2), hwr,
    wk.body_other(st, R.Walk.budget(x, L, tt),
      st1 => Lg.Tot(wk.walk_loop(), st1, R.Walk.budget(x, L, tt),
        st2 => wk.walk_Q(x, st, L, rs, fs, chs, tt, A.AW.leaf{tt, e, xs}, st2), Lg.No),
      tc, Hp.V.tag(tt), hwt, hc, htg, n1, n2, n3, n4, n5,
      wk.set_wres_done(x, st, st, L, rs, fs, chs, tt, ce, e, ca, xs, A.AW.leaf{tt, e, xs}, 1, R.Walk.budget(x, L, tt),
        hs, wk.same_refl(st, Mc.M.walk.scr()), {==}, wk.nat_le_refl(R.Stat(st)), hwe, hwa, hwn, {==}, hres)))

def wk.walk_efq(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, xs: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, xs}, chs}}) == True{} : Bool},
  +hwt: {Lg.Reg(st, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe: {Lg.Reg(st, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwa: {Lg.Reg(st, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwn: {Lg.Reg(st, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr: {Lg.Reg(st, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +himg: {Hp.V.img(x, Lg.St.cells(st), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, st, tc, 0n), Bk.Term.Efq{}) == True{} : Bool}) ->
  Lg.Tot(wk.walk_loop(), st, R.Walk.budget(x, L, Bk.Term.Efq{}),
    st2 => wk.walk_Q(x, st, L, rs, fs, chs, Bk.Term.Efq{}, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Efq{}, e, xs), st2), Lg.No):
  match xs:
    case Nil{}:
      +hfix = wk.h_fix(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, []}, chs}}, hs)
      +hnr = wk.fix_nregs(x, st, hfix)
      +hc = wk.fix_is_cell_img(x, st, tc, hfix, himg)
      +et = wk.v_is_some(Hp.V.at(x, st, tc, 0n), Bk.Term.Efq{}, hat)
      +htg = Hp.view.tag(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), tc, 0n, Bk.Term.Efq{}, et)
      +ex = Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))
      +hz = wk.chs_nil_zero(x, st, L, rs, fs, chs, ce, e, ca, hs)
      +heq = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), st),
        Some{Bool.to_u32(U32.is_eq(ca, 0))}, Some{1},
        wk.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.wargs()), Mc.M.c(0), st, ca, 0, hwa, {==}),
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(ca, 0), True{}, hz))
      +hev = wk.eval_pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3), st, True{}, 2, 3, heq, {==}, {==})
      +hres = wk.res_waits(x, st, e, [], ca, hnr, hwa, hz)
      wk.loop_step(st, R.Walk.budget(x, L, Bk.Term.Efq{}),
        st2 => wk.walk_Q(x, st, L, rs, fs, chs, Bk.Term.Efq{}, A.AW.waits{}, st2), hwr,
        wk.body_efq(st, R.Walk.budget(x, L, Bk.Term.Efq{}),
          st1 => Lg.Tot(wk.walk_loop(), st1, R.Walk.budget(x, L, Bk.Term.Efq{}),
            st2 => wk.walk_Q(x, st, L, rs, fs, chs, Bk.Term.Efq{}, A.AW.waits{}, st2), Lg.No),
          tc, hwt, hc, htg,
          wk.set_wres_expr_done(x, st, st, L, rs, fs, chs, Bk.Term.Efq{}, ce, e, ca, [], A.AW.waits{}, ex, 2,
            R.Walk.budget(x, L, Bk.Term.Efq{}), hs, wk.same_refl(st, Mc.M.walk.scr()), {==}, wk.nat_le_refl(R.Stat(st)),
            hwe, hwa, hwn, hev, {==}, hres)))
    case Con{+ag, +rest}:
      +hfix = wk.h_fix(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}}, hs)
      +hnr = wk.fix_nregs(x, st, hfix)
      +hc = wk.fix_is_cell_img(x, st, tc, hfix, himg)
      +et = wk.v_is_some(Hp.V.at(x, st, tc, 0n), Bk.Term.Efq{}, hat)
      +htg = Hp.view.tag(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), tc, 0n, Bk.Term.Efq{}, et)
      +ex = Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3))
      +hnz = wk.chs_con_nz(x, st, L, rs, fs, chs, ce, e, ca, ag, rest, hs)
      +heq = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), st),
        Some{Bool.to_u32(U32.is_eq(ca, 0))}, Some{0},
        wk.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.wargs()), Mc.M.c(0), st, ca, 0, hwa, {==}),
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(ca, 0), False{}, hnz))
      +hev = wk.eval_pick(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.c(2), Mc.M.c(3), st, False{}, 2, 3, heq, {==}, {==})
      +hres = wk.res_none(x, st, e, Con{ag, rest}, hnr)
      wk.loop_step(st, R.Walk.budget(x, L, Bk.Term.Efq{}),
        st2 => wk.walk_Q(x, st, L, rs, fs, chs, Bk.Term.Efq{}, A.AW.none{}, st2), hwr,
        wk.body_efq(st, R.Walk.budget(x, L, Bk.Term.Efq{}),
          st1 => Lg.Tot(wk.walk_loop(), st1, R.Walk.budget(x, L, Bk.Term.Efq{}),
            st2 => wk.walk_Q(x, st, L, rs, fs, chs, Bk.Term.Efq{}, A.AW.none{}, st2), Lg.No),
          tc, hwt, hc, htg,
          wk.set_wres_expr_done(x, st, st, L, rs, fs, chs, Bk.Term.Efq{}, ce, e, ca, Con{ag, rest}, A.AW.none{}, ex, 3,
            R.Walk.budget(x, L, Bk.Term.Efq{}), hs, wk.same_refl(st, Mc.M.walk.scr()), {==}, wk.nat_le_refl(R.Stat(st)),
            hwe, hwa, hwn, hev, {==}, hres)))

# Shared recursive-call type and chain-head extraction
# ----------------------------------------------------

def wk.Rec(+x: Hp.Cx, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +sub: Bk.Term) -> Type:
  @+st1: Cr.Cir.State -> @+L1: List<&2, U32> -> @+tc1: U32 -> @+ce1: U32 -> @+e1: List<&2, A.Ag> -> @+ca1: U32 -> @+xs1: List<&2, A.Ag> ->
    @+hs1: {Hp.H(x, st1, L1, rs, fs, Con{Hp.Ch{ce1, e1}, Con{Hp.Ch{ca1, xs1}, chs}}) == True{} : Bool} ->
    @+hwt1: {Lg.Reg(st1, Mc.R.wt()) == Some{tc1} : Maybe<&2, U32>} ->
    @+hwe1: {Lg.Reg(st1, Mc.R.wenv()) == Some{ce1} : Maybe<&2, U32>} ->
    @+hwa1: {Lg.Reg(st1, Mc.R.wargs()) == Some{ca1} : Maybe<&2, U32>} ->
    @+hwn1: {Lg.Reg(st1, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e1))} : Maybe<&2, U32>} ->
    @+hwr1: {Lg.Reg(st1, Mc.R.wres()) == Some{0} : Maybe<&2, U32>} ->
    @+himg1: {Hp.V.img(x, Lg.St.cells(st1), tc1) == True{} : Bool} ->
    @+hat1: {Hp.V.is(Hp.V.at(x, st1, tc1, 0n), sub) == True{} : Bool} ->
    @+hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), tc1), x) == True{} : Bool} ->
    Lg.Tot(wk.walk_loop(), st1, R.Walk.budget(x, L1, sub),
      st2 => wk.walk_Q(x, st1, L1, rs, fs, chs, sub, A.AM.walk(Hp.Cx.ds(x), sub, e1, xs1), st2), Lg.No)

def wk.chs_con_wx_info(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool}) ->
  {Lg.St.is_cell(st, ca) == True{} : Bool} &
  {Hp.Qn(Lg.St.cells(st), ca) == Mc.Img.quan(q) : U32} &
  {Hp.Fl(Lg.St.cells(st), ca, Mc.F.known()) == k : Bool} &
  {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), ca), 0n, ax) == True{} : Bool} &
  {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), ca)), x, st, L) == True{} : Bool} &
  {Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), ca)) == True{} : Bool} &
  {Lg.St.is_cell(st, Hp.Fd(2n, Lg.St.cells(st), ca)) == True{} : Bool}:
  +ag = {A.Ag{q, k, ax} : A.Ag}
  +chs_f = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
  +hchs = wk.h_chs(x, st, L, rs, fs, chs_f, hs)
  +hall = K.bool.and_l(Hp.Chs.all(chs_f, x, st), Hp.V.nodup(Hp.Chs.nodes(chs_f, Lg.St.cells(st))), hchs)
  +hall2 = K.bool.and_r(Hp.Chs.go(e, x, st, ce), Hp.Chs.all(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, x, st), hall)
  +hgo = K.bool.and_l(Hp.Chs.go(Con{ag, rest}, x, st, ca), Hp.Chs.all(chs, x, st), hall2)
  +hca_own = wk.chs_con_own(x, st, ag, rest, ca, hgo)
  +hca_cell = wk.chs_con_cell(x, st, ag, rest, ca, hgo)
  +hca_tg = wk.chs_con_tg(x, st, ag, rest, ca, hgo)
  +hca_qn = wk.chs_con_qn(x, st, ag, rest, ca, hgo)
  +hca_kn = wk.chs_con_kn(x, st, ag, rest, ca, hgo)
  +hca_held = wk.chs_con_held(x, st, ag, rest, ca, hgo)
  +hci = wk.chs_cells_in(x, st, L, rs, fs, chs_f, hs)
  +hci1 = Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Chs.cells.go(e, st, ce), x, st, L),
      Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, st), x, st, L)),
    Hp.V.all.in(Hp.Chs.cells(chs_f, st), x, st, L), True{},
    Equal.sym(Bool, Hp.V.all.in(Hp.Chs.cells(chs_f, st), x, st, L),
      Bool.and(Hp.V.all.in(Hp.Chs.cells.go(e, st, ce), x, st, L),
        Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, st), x, st, L)),
      wk.all_in_append(Hp.Chs.cells.go(e, st, ce), Hp.Chs.cells(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, st), x, st, L)), hci)
  +ha_in = K.bool.and_r(Hp.V.all.in(Hp.Chs.cells.go(e, st, ce), x, st, L),
    Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, st), x, st, L), hci1)
  +hca_in = K.bool.and_l(Hp.V.all.in(Hp.Chs.cells.go(Con{ag, rest}, st, ca), x, st, L),
    Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L),
    Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Chs.cells.go(Con{ag, rest}, st, ca), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L)),
      Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, st), x, st, L), True{},
      Equal.sym(Bool, Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ca, Con{ag, rest}}, chs}, st), x, st, L),
        Bool.and(Hp.V.all.in(Hp.Chs.cells.go(Con{ag, rest}, st, ca), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L)),
        wk.all_in_append(Hp.Chs.cells.go(Con{ag, rest}, st, ca), Hp.Chs.cells(chs, st), x, st, L)), ha_in))
  +hmem = wk.own_in_L(x, st, L, ca, wk.h_fix(x, st, L, rs, fs, chs_f, hs), hca_own, wk.chs_con_c_in(x, st, L, ca, ag, rest, hca_in))
  +hnb = wk.cov_not_build(x, st, L, rs, fs, chs_f, ca, hs, hmem)
  +hwx_ain = wk.chs_con_val_in(x, st, L, ca, ag, rest, hca_tg, hnb, hca_in)
  +wx = Hp.Fd(2n, Lg.St.cells(st), ca)
  +ewx_at = wk.v_is_some(Hp.V.at(x, st, wx, 0n), ax,
    K.bool.and_l(Hp.V.is(Hp.V.at(x, st, wx, 0n), ax), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), wx, 0n), hca_held))
  +hwx_in = wk.v_cells_head_in(U32.to_nat(Lg.St.next(st)), x, st, L, wx, 0n, ax, ewx_at, hwx_ain)
  +hwx_cell = wk.in_is_cell(x, st, L, wx, wk.h_room(x, st, L, rs, fs, chs_f, hs), hwx_in)
  (hca_cell, (hca_qn, (hca_kn, (hca_held, (hwx_ain, (hwx_in, hwx_cell))))))

# Lam branch proof
# ----------------

def wk.lam_lives_as(p: Bk.Quan, q: Bk.Quan) ->
  {U32.is_eq(Bool.to_u32(U32.is_ne(Mc.Img.quan(p), 0)), Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))) == El.Quan.lives_as(p, q) : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def wk.lam_binds_when_f(p: Bk.Quan, q: Bk.Quan, +ax: Bk.Term,
  +hz: {U32.is_zero(U32.and(Bool.to_u32(El.Quan.lives_as(p, q)), Bool.to_u32(U32.is_eq(Mc.Img.quan(p), 2)))) == True{} : Bool}) ->
  {El.Quan.lives_as(p, q) == El.Quan.binds(p, q, ax) : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      K.bool.ff({True{} == El.Term.is_data(ax) : Bool}, hz)
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      K.bool.ff({True{} == El.Term.is_data(ax) : Bool}, hz)

def wk.lam_binds_when_t(p: Bk.Quan, q: Bk.Quan, +ax: Bk.Term,
  +hnz: {U32.is_zero(U32.and(Bool.to_u32(El.Quan.lives_as(p, q)), Bool.to_u32(U32.is_eq(Mc.Img.quan(p), 2)))) == False{} : Bool}) ->
  {El.Term.is_data(ax) == El.Quan.binds(p, q, ax) : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      K.bool.tf({El.Term.is_data(ax) == True{} : Bool}, hnz)
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      K.bool.tf({El.Term.is_data(ax) == False{} : Bool}, hnz)
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      K.bool.tf({El.Term.is_data(ax) == False{} : Bool}, hnz)
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      K.bool.tf({El.Term.is_data(ax) == False{} : Bool}, hnz)
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      K.bool.tf({El.Term.is_data(ax) == True{} : Bool}, hnz)
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      K.bool.tf({El.Term.is_data(ax) == True{} : Bool}, hnz)
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      K.bool.tf({El.Term.is_data(ax) == False{} : Bool}, hnz)
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def wk.ArgCont(+x: Hp.Cx, +st0: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +tt: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +b: Nat, +body: Cr.Cir.Stmt, P: Cr.Cir.State -> Type) -> Type:
  @+s3: Cr.Cir.State ->
  @+hs3: {Hp.H(x, s3, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool} ->
  @+hsame03: {R.Same(st0, s3, Mc.M.walk.scr()) == True{} : Bool} ->
  @+henx03: {Lg.St.next(s3) == Lg.St.next(st0) : U32} ->
  @+hstat03: {Nat.is_le(R.Stat(s3), R.Stat(st0)) == True{} : Bool} ->
  @+hwt3: {Lg.Reg(s3, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>} ->
  @+hwe3: {Lg.Reg(s3, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>} ->
  @+hwargs3: {Lg.Reg(s3, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>} ->
  @+hwa3: {Lg.Reg(s3, Mc.R.wa()) == Some{ca} : Maybe<&2, U32>} ->
  @+hwq3: {Lg.Reg(s3, Mc.R.wq()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>} ->
  @+hwx3: {Lg.Reg(s3, Mc.R.wx()) == Some{Hp.Fd(2n, Lg.St.cells(s3), ca)} : Maybe<&2, U32>} ->
  @+hwn3: {Lg.Reg(s3, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>} ->
  @+hwr3: {Lg.Reg(s3, Mc.R.wres()) == Some{0} : Maybe<&2, U32>} ->
  @+himg3: {Hp.V.img(x, Lg.St.cells(s3), tc) == True{} : Bool} ->
  @+hat3: {Hp.V.is(Hp.V.at(x, s3, tc, 0n), tt) == True{} : Bool} ->
  @+hwin3: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(s3)), Lg.St.cells(s3), tc), x) == True{} : Bool} ->
  @+hca_cell: {Lg.St.is_cell(s3, ca) == True{} : Bool} ->
  @+hca_qn: {Hp.Qn(Lg.St.cells(s3), ca) == Mc.Img.quan(q) : U32} ->
  @+hca_kn: {Hp.Fl(Lg.St.cells(s3), ca, Mc.F.known()) == k : Bool} ->
  @+hca_held: {Hp.V.held.at(x, s3, Hp.Fd(2n, Lg.St.cells(s3), ca), 0n, ax) == True{} : Bool} ->
  @+hwx_cell: {Lg.St.is_cell(s3, Hp.Fd(2n, Lg.St.cells(s3), ca)) == True{} : Bool} ->
  Lg.Tot(body, s3, b, P, Lg.No)

def wk.arg_pro_3(+x: Hp.Cx, +st0: Cr.Cir.State, st2: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +tt: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +b: Nat, +body: Cr.Cir.Stmt, P: Cr.Cir.State -> Type,
  +hs2: {Hp.H(x, st2, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hsame02: {R.Same(st0, st2, Mc.M.walk.scr()) == True{} : Bool},
  +henx02: {Lg.St.next(st2) == Lg.St.next(st0) : U32},
  +hstat02: {Nat.is_le(R.Stat(st2), R.Stat(st0)) == True{} : Bool},
  +hwt2: {Lg.Reg(st2, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe2: {Lg.Reg(st2, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwargs2: {Lg.Reg(st2, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwa2: {Lg.Reg(st2, Mc.R.wa()) == Some{ca} : Maybe<&2, U32>},
  +hwq2: {Lg.Reg(st2, Mc.R.wq()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hwn2: {Lg.Reg(st2, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr2: {Lg.Reg(st2, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +himg2: {Hp.V.img(x, Lg.St.cells(st2), tc) == True{} : Bool},
  +hat2: {Hp.V.is(Hp.V.at(x, st2, tc, 0n), tt) == True{} : Bool},
  +hwin2: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), tc), x) == True{} : Bool},
  +hca_cell: {Lg.St.is_cell(st2, ca) == True{} : Bool},
  +hca_qn: {Hp.Qn(Lg.St.cells(st2), ca) == Mc.Img.quan(q) : U32},
  +hca_kn: {Hp.Fl(Lg.St.cells(st2), ca, Mc.F.known()) == k : Bool},
  +hca_held: {Hp.V.held.at(x, st2, Hp.Fd(2n, Lg.St.cells(st2), ca), 0n, ax) == True{} : Bool},
  +hwx_cell: {Lg.St.is_cell(st2, Hp.Fd(2n, Lg.St.cells(st2), ca)) == True{} : Bool},
  cont: wk.ArgCont(x, st0, L, rs, fs, chs, tc, tt, ce, e, ca, q, k, ax, rest, b, body, P)) ->
  Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wx(), Mc.M.f(2n, Mc.M.g(Mc.R.wa()))), body}, st2, b, P, Lg.No):
  match st2:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s2 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +chs_f = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}} : List<&2, Hp.Ch>}
      +wx = Hp.Fd(2n, cells, ca)
      +hnr2 = wk.fix_nregs(x, s2, wk.h_fix(x, s2, L, rs, fs, chs_f, hs2))
      +hlt = Equal.trans(Bool, Nat.is_lt(Mc.R.wx(), Lg.St.nregs(s2)), Nat.is_lt(Mc.R.wx(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wx(), z), Lg.St.nregs(s2), Mc.Mach.regs(), hnr2), {==})
      +s3 = Lg.St.set(s2, Mc.R.wx(), wx)
      wk.tot_set_seq(Mc.R.wx(), Mc.M.f(2n, Mc.M.g(Mc.R.wa())), body, s2, b, P, Lg.No, wx,
        wk.eval_field(2n, Mc.M.g(Mc.R.wa()), s2, ca, hwa2, hca_cell), hlt,
        cont(s3,
          Hp.h.set(x, s2, L, rs, fs, chs_f, Mc.R.wx(), wx, hs2, {==}),
          wk.same_trans(st0, s2, s3, Mc.M.walk.scr(), hsame02, wk.same_set(s2, Mc.R.wx(), wx, Mc.M.walk.scr(), {==})),
          henx02, hstat02,
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.wt()), Lg.Reg(s2, Mc.R.wt()), Some{tc}, wk.reg_set_ne(s2, Mc.R.wx(), wx, Mc.R.wt(), hlt, {==}), hwt2),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.wenv()), Lg.Reg(s2, Mc.R.wenv()), Some{ce}, wk.reg_set_ne(s2, Mc.R.wx(), wx, Mc.R.wenv(), hlt, {==}), hwe2),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.wargs()), Lg.Reg(s2, Mc.R.wargs()), Some{ca}, wk.reg_set_ne(s2, Mc.R.wx(), wx, Mc.R.wargs(), hlt, {==}), hwargs2),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.wa()), Lg.Reg(s2, Mc.R.wa()), Some{ca}, wk.reg_set_ne(s2, Mc.R.wx(), wx, Mc.R.wa(), hlt, {==}), hwa2),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.wq()), Lg.Reg(s2, Mc.R.wq()), Some{Mc.Img.quan(q)}, wk.reg_set_ne(s2, Mc.R.wx(), wx, Mc.R.wq(), hlt, {==}), hwq2),
          wk.reg_set_same(s2, Mc.R.wx(), wx, hlt),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.wn()), Lg.Reg(s2, Mc.R.wn()), Some{U32.from_nat(List.length(&2, A.Ag, e))}, wk.reg_set_ne(s2, Mc.R.wx(), wx, Mc.R.wn(), hlt, {==}), hwn2),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.wres()), Lg.Reg(s2, Mc.R.wres()), Some{0}, wk.reg_set_ne(s2, Mc.R.wx(), wx, Mc.R.wres(), hlt, {==}), hwr2),
          himg2, hat2, hwin2, hca_cell, hca_qn, hca_kn, hca_held, hwx_cell))

def wk.arg_pro_2(+x: Hp.Cx, +st0: Cr.Cir.State, st1: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +tt: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +b: Nat, +body: Cr.Cir.Stmt, P: Cr.Cir.State -> Type,
  +hs1: {Hp.H(x, st1, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hsame01: {R.Same(st0, st1, Mc.M.walk.scr()) == True{} : Bool},
  +henx01: {Lg.St.next(st1) == Lg.St.next(st0) : U32},
  +hstat01: {Nat.is_le(R.Stat(st1), R.Stat(st0)) == True{} : Bool},
  +hwt1: {Lg.Reg(st1, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe1: {Lg.Reg(st1, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwargs1: {Lg.Reg(st1, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwa1: {Lg.Reg(st1, Mc.R.wa()) == Some{ca} : Maybe<&2, U32>},
  +hwn1: {Lg.Reg(st1, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr1: {Lg.Reg(st1, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +himg1: {Hp.V.img(x, Lg.St.cells(st1), tc) == True{} : Bool},
  +hat1: {Hp.V.is(Hp.V.at(x, st1, tc, 0n), tt) == True{} : Bool},
  +hwin1: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), tc), x) == True{} : Bool},
  +hca_cell: {Lg.St.is_cell(st1, ca) == True{} : Bool},
  +hca_qn: {Hp.Qn(Lg.St.cells(st1), ca) == Mc.Img.quan(q) : U32},
  +hca_kn: {Hp.Fl(Lg.St.cells(st1), ca, Mc.F.known()) == k : Bool},
  +hca_held: {Hp.V.held.at(x, st1, Hp.Fd(2n, Lg.St.cells(st1), ca), 0n, ax) == True{} : Bool},
  +hwx_cell: {Lg.St.is_cell(st1, Hp.Fd(2n, Lg.St.cells(st1), ca)) == True{} : Bool},
  cont: wk.ArgCont(x, st0, L, rs, fs, chs, tc, tt, ce, e, ca, q, k, ax, rest, b, body, P)) ->
  Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wq(), Mc.M.q(Mc.M.g(Mc.R.wa()))),
    Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wx(), Mc.M.f(2n, Mc.M.g(Mc.R.wa()))), body}}, st1, b, P, Lg.No):
  match st1:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s1 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +chs_f = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}} : List<&2, Hp.Ch>}
      +qv = Mc.Img.quan(q)
      +hnr1 = wk.fix_nregs(x, s1, wk.h_fix(x, s1, L, rs, fs, chs_f, hs1))
      +hlt = Equal.trans(Bool, Nat.is_lt(Mc.R.wq(), Lg.St.nregs(s1)), Nat.is_lt(Mc.R.wq(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wq(), z), Lg.St.nregs(s1), Mc.Mach.regs(), hnr1), {==})
      +hev = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.q(Mc.M.g(Mc.R.wa())), s1), Some{Hp.Qn(cells, ca)}, Some{qv},
        wk.eval_q(Mc.M.g(Mc.R.wa()), s1, ca, hwa1, hca_cell), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Qn(cells, ca), qv, hca_qn))
      +s2 = Lg.St.set(s1, Mc.R.wq(), qv)
      wk.tot_set_seq(Mc.R.wq(), Mc.M.q(Mc.M.g(Mc.R.wa())), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wx(), Mc.M.f(2n, Mc.M.g(Mc.R.wa()))), body},
        s1, b, P, Lg.No, qv, hev, hlt,
        wk.arg_pro_3(x, st0, s2, L, rs, fs, chs, tc, tt, ce, e, ca, q, k, ax, rest, b, body, P,
          Hp.h.set(x, s1, L, rs, fs, chs_f, Mc.R.wq(), qv, hs1, {==}),
          wk.same_trans(st0, s1, s2, Mc.M.walk.scr(), hsame01, wk.same_set(s1, Mc.R.wq(), qv, Mc.M.walk.scr(), {==})),
          henx01, hstat01,
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.wt()), Lg.Reg(s1, Mc.R.wt()), Some{tc}, wk.reg_set_ne(s1, Mc.R.wq(), qv, Mc.R.wt(), hlt, {==}), hwt1),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.wenv()), Lg.Reg(s1, Mc.R.wenv()), Some{ce}, wk.reg_set_ne(s1, Mc.R.wq(), qv, Mc.R.wenv(), hlt, {==}), hwe1),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.wargs()), Lg.Reg(s1, Mc.R.wargs()), Some{ca}, wk.reg_set_ne(s1, Mc.R.wq(), qv, Mc.R.wargs(), hlt, {==}), hwargs1),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.wa()), Lg.Reg(s1, Mc.R.wa()), Some{ca}, wk.reg_set_ne(s1, Mc.R.wq(), qv, Mc.R.wa(), hlt, {==}), hwa1),
          wk.reg_set_same(s1, Mc.R.wq(), qv, hlt),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.wn()), Lg.Reg(s1, Mc.R.wn()), Some{U32.from_nat(List.length(&2, A.Ag, e))}, wk.reg_set_ne(s1, Mc.R.wq(), qv, Mc.R.wn(), hlt, {==}), hwn1),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.wres()), Lg.Reg(s1, Mc.R.wres()), Some{0}, wk.reg_set_ne(s1, Mc.R.wq(), qv, Mc.R.wres(), hlt, {==}), hwr1),
          himg1, hat1, hwin1, hca_cell, hca_qn, hca_kn, hca_held, hwx_cell, cont))

def wk.arg_pro_1(+x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +tt: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +b: Nat, +body: Cr.Cir.Stmt, P: Cr.Cir.State -> Type,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hwt: {Lg.Reg(st, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe: {Lg.Reg(st, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwa: {Lg.Reg(st, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwn: {Lg.Reg(st, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr: {Lg.Reg(st, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +himg: {Hp.V.img(x, Lg.St.cells(st), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, st, tc, 0n), tt) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), tc), x) == True{} : Bool},
  +hca_cell: {Lg.St.is_cell(st, ca) == True{} : Bool},
  +hca_qn: {Hp.Qn(Lg.St.cells(st), ca) == Mc.Img.quan(q) : U32},
  +hca_kn: {Hp.Fl(Lg.St.cells(st), ca, Mc.F.known()) == k : Bool},
  +hca_held: {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), ca), 0n, ax) == True{} : Bool},
  +hwx_cell: {Lg.St.is_cell(st, Hp.Fd(2n, Lg.St.cells(st), ca)) == True{} : Bool},
  cont: wk.ArgCont(x, st, L, rs, fs, chs, tc, tt, ce, e, ca, q, k, ax, rest, b, body, P)) ->
  Lg.Tot(Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.set(Mc.R.wres(), Mc.M.c(2)),
    Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wa(), Mc.M.g(Mc.R.wargs())),
      Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wq(), Mc.M.q(Mc.M.g(Mc.R.wa()))),
        Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wx(), Mc.M.f(2n, Mc.M.g(Mc.R.wa()))), body}}}), st, b, P, Lg.No):
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +chs_f = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}} : List<&2, Hp.Ch>}
      +hnr0 = wk.fix_nregs(x, s0, wk.h_fix(x, s0, L, rs, fs, chs_f, hs))
      +hlt = Equal.trans(Bool, Nat.is_lt(Mc.R.wa(), Lg.St.nregs(s0)), Nat.is_lt(Mc.R.wa(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wa(), z), Lg.St.nregs(s0), Mc.Mach.regs(), hnr0), {==})
      +hnz = wk.chs_con_nz(x, s0, L, rs, fs, chs, ce, e, ca, A.Ag{q, k, ax}, rest, hs)
      +heq0 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), s0),
        Some{Bool.to_u32(U32.is_eq(ca, 0))}, Some{0},
        wk.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.wargs()), Mc.M.c(0), s0, ca, 0, hwa, {==}),
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(ca, 0), False{}, hnz))
      +s1 = Lg.St.set(s0, Mc.R.wa(), ca)
      wk.tot_if_f(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.set(Mc.R.wres(), Mc.M.c(2)),
        Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wa(), Mc.M.g(Mc.R.wargs())),
          Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wq(), Mc.M.q(Mc.M.g(Mc.R.wa()))),
            Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wx(), Mc.M.f(2n, Mc.M.g(Mc.R.wa()))), body}}},
        s0, b, P, Lg.No, 0, heq0, {==},
        wk.tot_set_seq(Mc.R.wa(), Mc.M.g(Mc.R.wargs()),
          Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wq(), Mc.M.q(Mc.M.g(Mc.R.wa()))),
            Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wx(), Mc.M.f(2n, Mc.M.g(Mc.R.wa()))), body}},
          s0, b, P, Lg.No, ca, hwa, hlt,
          wk.arg_pro_2(x, s0, s1, L, rs, fs, chs, tc, tt, ce, e, ca, q, k, ax, rest, b, body, P,
            Hp.h.set(x, s0, L, rs, fs, chs_f, Mc.R.wa(), ca, hs, {==}),
            wk.same_set(s0, Mc.R.wa(), ca, Mc.M.walk.scr(), {==}),
            {==}, wk.nat_le_refl(R.Stat(s0)),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.wt()), Lg.Reg(s0, Mc.R.wt()), Some{tc}, wk.reg_set_ne(s0, Mc.R.wa(), ca, Mc.R.wt(), hlt, {==}), hwt),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.wenv()), Lg.Reg(s0, Mc.R.wenv()), Some{ce}, wk.reg_set_ne(s0, Mc.R.wa(), ca, Mc.R.wenv(), hlt, {==}), hwe),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.wargs()), Lg.Reg(s0, Mc.R.wargs()), Some{ca}, wk.reg_set_ne(s0, Mc.R.wa(), ca, Mc.R.wargs(), hlt, {==}), hwa),
            wk.reg_set_same(s0, Mc.R.wa(), ca, hlt),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.wn()), Lg.Reg(s0, Mc.R.wn()), Some{U32.from_nat(List.length(&2, A.Ag, e))}, wk.reg_set_ne(s0, Mc.R.wa(), ca, Mc.R.wn(), hlt, {==}), hwn),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.wres()), Lg.Reg(s0, Mc.R.wres()), Some{0}, wk.reg_set_ne(s0, Mc.R.wa(), ca, Mc.R.wres(), hlt, {==}), hwr),
            himg, hat, hwin, hca_cell, hca_qn, hca_kn, hca_held, hwx_cell, cont)))

def wk.arg_pro.u(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +tt: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +b: Nat, +body: Cr.Cir.Stmt, P: Cr.Cir.State -> Type,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hwt: {Lg.Reg(st, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe: {Lg.Reg(st, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwa: {Lg.Reg(st, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwn: {Lg.Reg(st, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr: {Lg.Reg(st, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +himg: {Hp.V.img(x, Lg.St.cells(st), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, st, tc, 0n), tt) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), tc), x) == True{} : Bool},
  wx_inf: {Lg.St.is_cell(st, ca) == True{} : Bool} &
    {Hp.Qn(Lg.St.cells(st), ca) == Mc.Img.quan(q) : U32} &
    {Hp.Fl(Lg.St.cells(st), ca, Mc.F.known()) == k : Bool} &
    {Hp.V.held.at(x, st, Hp.Fd(2n, Lg.St.cells(st), ca), 0n, ax) == True{} : Bool} &
    {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), ca)), x, st, L) == True{} : Bool} &
    {Hp.V.in(x, st, L, Hp.Fd(2n, Lg.St.cells(st), ca)) == True{} : Bool} &
    {Lg.St.is_cell(st, Hp.Fd(2n, Lg.St.cells(st), ca)) == True{} : Bool},
  cont: wk.ArgCont(x, st, L, rs, fs, chs, tc, tt, ce, e, ca, q, k, ax, rest, b, body, P)) ->
  Lg.Tot(Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.set(Mc.R.wres(), Mc.M.c(2)),
    Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wa(), Mc.M.g(Mc.R.wargs())),
      Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wq(), Mc.M.q(Mc.M.g(Mc.R.wa()))),
        Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wx(), Mc.M.f(2n, Mc.M.g(Mc.R.wa()))), body}}}), st, b, P, Lg.No):
  match wx_inf:
    case (+hca_cell, (+hca_qn, (+hca_kn, (+hca_held, (_, (_, hwx_cell)))))):
      wk.arg_pro_1(x, st, L, rs, fs, chs, tc, tt, ce, e, ca, q, k, ax, rest, b, body, P,
        hs, hwt, hwe, hwa, hwn, hwr, himg, hat, hwin,
        hca_cell, hca_qn, hca_kn, hca_held, hwx_cell, cont)

def wk.arg_pro(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +tt: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>, +b: Nat, +body: Cr.Cir.Stmt, P: Cr.Cir.State -> Type,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hwt: {Lg.Reg(st, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe: {Lg.Reg(st, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwa: {Lg.Reg(st, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwn: {Lg.Reg(st, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr: {Lg.Reg(st, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +himg: {Hp.V.img(x, Lg.St.cells(st), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, st, tc, 0n), tt) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), tc), x) == True{} : Bool},
  cont: wk.ArgCont(x, st, L, rs, fs, chs, tc, tt, ce, e, ca, q, k, ax, rest, b, body, P)) ->
  Lg.Tot(Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.set(Mc.R.wres(), Mc.M.c(2)),
    Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wa(), Mc.M.g(Mc.R.wargs())),
      Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wq(), Mc.M.q(Mc.M.g(Mc.R.wa()))),
        Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.wx(), Mc.M.f(2n, Mc.M.g(Mc.R.wa()))), body}}}), st, b, P, Lg.No):
  wk.arg_pro.u(x, st, L, rs, fs, chs, tc, tt, ce, e, ca, q, k, ax, rest, b, body, P,
    hs, hwt, hwe, hwa, hwn, hwr, himg, hat, hwin,
    wk.chs_con_wx_info(x, st, L, rs, fs, chs, ce, e, ca, q, k, ax, rest, hs), cont)

def wk.walk_lam.b5(+x: Hp.Cx, +st0: Cr.Cir.State, st9: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +tc_f: U32, +p: Bk.Quan, +f: Bk.Term, +e: List<&2, A.Ag>, +ca: U32, +ca_nxt: U32, +ag: A.Ag, +rest: List<&2, A.Ag>,
  +hs9: {Hp.H(x, st9, L, rs, fs, Con{Hp.Ch{ca, Con{ag, e}}, Con{Hp.Ch{ca_nxt, rest}, chs}}) == True{} : Bool},
  +hsame09: {R.Same(st0, st9, Mc.M.walk.scr()) == True{} : Bool},
  +henx09: {Lg.St.next(st9) == Lg.St.next(st0) : U32},
  +hstat09: {Nat.is_le(R.Stat(st9), R.Stat(st0)) == True{} : Bool},
  +hwt9: {Lg.Reg(st9, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe9: {Lg.Reg(st9, Mc.R.wenv()) == Some{ca} : Maybe<&2, U32>},
  +hwargs9: {Lg.Reg(st9, Mc.R.wargs()) == Some{ca_nxt} : Maybe<&2, U32>},
  +hwn9: {Lg.Reg(st9, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, Con{ag, e}))} : Maybe<&2, U32>},
  +hwr9: {Lg.Reg(st9, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +htc_cell: {Lg.St.is_cell(st9, tc) == True{} : Bool},
  +efd_tc: {Hp.Fd(2n, Lg.St.cells(st9), tc) == tc_f : U32},
  +himg9: {Hp.V.img(x, Lg.St.cells(st9), tc_f) == True{} : Bool},
  +eat9: {Hp.V.at(x, st9, tc_f, 0n) == Some{f} : Maybe<&2, Bk.Term>},
  +hwin9: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st9)), Lg.St.cells(st9), tc_f), x) == True{} : Bool},
  rec: wk.Rec(x, rs, fs, chs, f)) ->
  Lg.Tot(Mc.M.do([Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())))]),
    st9, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
    st10 => Lg.Tot(wk.walk_loop(), st10, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Lam{p, f}, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest), st2), Lg.No),
    Lg.No):
  match st9:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s9 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +tt = {Bk.Term.Lam{p, f} : Bk.Term}
      +chs_n = {Con{Hp.Ch{ca, Con{ag, e}}, Con{Hp.Ch{ca_nxt, rest}, chs}} : List<&2, Hp.Ch>}
      +b = R.Walk.budget(x, L, tt)
      +hnr9 = wk.fix_nregs(x, s9, wk.h_fix(x, s9, L, rs, fs, chs_n, hs9))
      +hlt = Equal.trans(Bool, Nat.is_lt(Mc.R.wt(), Lg.St.nregs(s9)), Nat.is_lt(Mc.R.wt(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wt(), z), Lg.St.nregs(s9), Mc.Mach.regs(), hnr9), {==})
      +hev = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.wt())), s9), Some{Hp.Fd(2n, cells, tc)}, Some{tc_f},
        wk.eval_field(2n, Mc.M.g(Mc.R.wt()), s9, tc, hwt9, htc_cell), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(2n, cells, tc), tc_f, efd_tc))
      +s10 = Lg.St.set(s9, Mc.R.wt(), tc_f)
      +hsz = wk.fromT(Nat.is_le(Nat.mul(2n, Pg.Term.size(f)), Nat.mul(2n, Pg.Term.size(tt))),
        wk.nat_mul_le_r(2n, Pg.Term.size(f), Pg.Term.size(tt), N.le_plus(1n, Pg.Term.size(f), Pg.Term.size(f), N.le_refl(Pg.Term.size(f)))))
      +hlen = wk.fromT(Nat.is_le(List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), 0n)),
        N.le_rw_r(List.length(&2, U32, L), List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), 0n),
          Equal.sym(Nat, Nat.add(List.length(&2, U32, L), 0n), List.length(&2, U32, L), N.add_zero(List.length(&2, U32, L))),
          N.le_refl(List.length(&2, U32, L))))
      wk.tot_set_seq(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())), Cr.Cir.Stmt.nop{}, s9, b,
        st10 => Lg.Tot(wk.walk_loop(), st10, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest), st2), Lg.No),
        Lg.No, tc_f, hev, hlt,
        wk.tot_nop(s10, b, st10 => Lg.Tot(wk.walk_loop(), st10, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest), st2), Lg.No), Lg.No,
          wk.walk_tot_step(x, st0, s10, L, L, rs, fs, chs, tt, f, 0n, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest),
            wk.same_trans(st0, s9, s10, Mc.M.walk.scr(), hsame09, wk.same_set(s9, Mc.R.wt(), tc_f, Mc.M.walk.scr(), {==})),
            hlen, wk.hw_same_next(st0, s10, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), 0n), henx09), hstat09, hsz,
            rec(s10, L, tc_f, ca, Con{ag, e}, ca_nxt, rest,
              Hp.h.set(x, s9, L, rs, fs, chs_n, Mc.R.wt(), tc_f, hs9, {==}),
              wk.reg_set_same(s9, Mc.R.wt(), tc_f, hlt),
              Equal.trans(Maybe<&2, U32>, Lg.Reg(s10, Mc.R.wenv()), Lg.Reg(s9, Mc.R.wenv()), Some{ca}, wk.reg_set_ne(s9, Mc.R.wt(), tc_f, Mc.R.wenv(), hlt, {==}), hwe9),
              Equal.trans(Maybe<&2, U32>, Lg.Reg(s10, Mc.R.wargs()), Lg.Reg(s9, Mc.R.wargs()), Some{ca_nxt}, wk.reg_set_ne(s9, Mc.R.wt(), tc_f, Mc.R.wargs(), hlt, {==}), hwargs9),
              Equal.trans(Maybe<&2, U32>, Lg.Reg(s10, Mc.R.wn()), Lg.Reg(s9, Mc.R.wn()), Some{U32.from_nat(List.length(&2, A.Ag, Con{ag, e}))}, wk.reg_set_ne(s9, Mc.R.wt(), tc_f, Mc.R.wn(), hlt, {==}), hwn9),
              Equal.trans(Maybe<&2, U32>, Lg.Reg(s10, Mc.R.wres()), Lg.Reg(s9, Mc.R.wres()), Some{0}, wk.reg_set_ne(s9, Mc.R.wt(), tc_f, Mc.R.wres(), hlt, {==}), hwr9),
              himg9, wk.v_is_of(Hp.V.at(x, s10, tc_f, 0n), f, eat9), hwin9))))

def wk.walk_lam.b4(+x: Hp.Cx, +st0: Cr.Cir.State, st8: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +tc_f: U32, +p: Bk.Quan, +f: Bk.Term, +e: List<&2, A.Ag>, +ca: U32, +ca_nxt: U32, +ag: A.Ag, +rest: List<&2, A.Ag>,
  +hs8: {Hp.H(x, st8, L, rs, fs, Con{Hp.Ch{ca, Con{ag, e}}, Con{Hp.Ch{ca_nxt, rest}, chs}}) == True{} : Bool},
  +hsame08: {R.Same(st0, st8, Mc.M.walk.scr()) == True{} : Bool},
  +henx08: {Lg.St.next(st8) == Lg.St.next(st0) : U32},
  +hstat08: {Nat.is_le(R.Stat(st8), R.Stat(st0)) == True{} : Bool},
  +hwt8: {Lg.Reg(st8, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe8: {Lg.Reg(st8, Mc.R.wenv()) == Some{ca} : Maybe<&2, U32>},
  +hwargs8: {Lg.Reg(st8, Mc.R.wargs()) == Some{ca_nxt} : Maybe<&2, U32>},
  +hwn8: {Lg.Reg(st8, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr8: {Lg.Reg(st8, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +htc_cell: {Lg.St.is_cell(st8, tc) == True{} : Bool},
  +efd_tc: {Hp.Fd(2n, Lg.St.cells(st8), tc) == tc_f : U32},
  +himg8: {Hp.V.img(x, Lg.St.cells(st8), tc_f) == True{} : Bool},
  +eat8: {Hp.V.at(x, st8, tc_f, 0n) == Some{f} : Maybe<&2, Bk.Term>},
  +hwin8: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st8)), Lg.St.cells(st8), tc_f), x) == True{} : Bool},
  rec: wk.Rec(x, rs, fs, chs, f)) ->
  Lg.Tot(Mc.M.do([Mc.M.set(Mc.R.wn(), Mc.M.add(Mc.M.g(Mc.R.wn()), Mc.M.c(1))), Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())))]),
    st8, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
    st10 => Lg.Tot(wk.walk_loop(), st10, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Lam{p, f}, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest), st2), Lg.No),
    Lg.No):
  match st8:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s8 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +tt = {Bk.Term.Lam{p, f} : Bk.Term}
      +chs_n = {Con{Hp.Ch{ca, Con{ag, e}}, Con{Hp.Ch{ca_nxt, rest}, chs}} : List<&2, Hp.Ch>}
      +b = R.Walk.budget(x, L, tt)
      +en = U32.from_nat(List.length(&2, A.Ag, e))
      +en1 = U32.add(en, 1)
      +hnr8 = wk.fix_nregs(x, s8, wk.h_fix(x, s8, L, rs, fs, chs_n, hs8))
      +hlt = Equal.trans(Bool, Nat.is_lt(Mc.R.wn(), Lg.St.nregs(s8)), Nat.is_lt(Mc.R.wn(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wn(), z), Lg.St.nregs(s8), Mc.Mach.regs(), hnr8), {==})
      +s9 = Lg.St.set(s8, Mc.R.wn(), en1)
      +hwn9 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s9, Mc.R.wn()), Some{en1}, Some{U32.inc(en)},
        wk.reg_set_same(s8, Mc.R.wn(), en1, hlt), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, en1, U32.inc(en), wk.u32_add_one(en)))
      wk.tot_set_seq(Mc.R.wn(), Mc.M.add(Mc.M.g(Mc.R.wn()), Mc.M.c(1)), Mc.M.do([Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())))]),
        s8, b, st10 => Lg.Tot(wk.walk_loop(), st10, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest), st2), Lg.No),
        Lg.No, en1, wk.eval_op(Wa.Wasm.Op.add{}, Mc.M.g(Mc.R.wn()), Mc.M.c(1), s8, en, 1, hwn8, {==}), hlt,
        wk.walk_lam.b5(x, st0, s9, L, rs, fs, chs, tc, tc_f, p, f, e, ca, ca_nxt, ag, rest,
          Hp.h.set(x, s8, L, rs, fs, chs_n, Mc.R.wn(), en1, hs8, {==}),
          wk.same_trans(st0, s8, s9, Mc.M.walk.scr(), hsame08, wk.same_set(s8, Mc.R.wn(), en1, Mc.M.walk.scr(), {==})),
          henx08, hstat08,
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s9, Mc.R.wt()), Lg.Reg(s8, Mc.R.wt()), Some{tc}, wk.reg_set_ne(s8, Mc.R.wn(), en1, Mc.R.wt(), hlt, {==}), hwt8),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s9, Mc.R.wenv()), Lg.Reg(s8, Mc.R.wenv()), Some{ca}, wk.reg_set_ne(s8, Mc.R.wn(), en1, Mc.R.wenv(), hlt, {==}), hwe8),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s9, Mc.R.wargs()), Lg.Reg(s8, Mc.R.wargs()), Some{ca_nxt}, wk.reg_set_ne(s8, Mc.R.wn(), en1, Mc.R.wargs(), hlt, {==}), hwargs8),
          hwn9,
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s9, Mc.R.wres()), Lg.Reg(s8, Mc.R.wres()), Some{0}, wk.reg_set_ne(s8, Mc.R.wn(), en1, Mc.R.wres(), hlt, {==}), hwr8),
          htc_cell, efd_tc, himg8, eat8, hwin8, rec))

def wk.walk_lam.b3(+x: Hp.Cx, +st0: Cr.Cir.State, st7: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +tc_f: U32, +p: Bk.Quan, +f: Bk.Term, +e: List<&2, A.Ag>, +ca: U32, +ca_nxt: U32, +ag: A.Ag, +rest: List<&2, A.Ag>,
  +hs7: {Hp.H(x, st7, L, rs, fs, Con{Hp.Ch{ca, Con{ag, e}}, Con{Hp.Ch{ca_nxt, rest}, chs}}) == True{} : Bool},
  +hsame07: {R.Same(st0, st7, Mc.M.walk.scr()) == True{} : Bool},
  +henx07: {Lg.St.next(st7) == Lg.St.next(st0) : U32},
  +hstat07: {Nat.is_le(R.Stat(st7), R.Stat(st0)) == True{} : Bool},
  +hwt7: {Lg.Reg(st7, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwa7: {Lg.Reg(st7, Mc.R.wa()) == Some{ca} : Maybe<&2, U32>},
  +hwargs7: {Lg.Reg(st7, Mc.R.wargs()) == Some{ca_nxt} : Maybe<&2, U32>},
  +hwn7: {Lg.Reg(st7, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr7: {Lg.Reg(st7, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +htc_cell: {Lg.St.is_cell(st7, tc) == True{} : Bool},
  +efd_tc: {Hp.Fd(2n, Lg.St.cells(st7), tc) == tc_f : U32},
  +himg7: {Hp.V.img(x, Lg.St.cells(st7), tc_f) == True{} : Bool},
  +eat7: {Hp.V.at(x, st7, tc_f, 0n) == Some{f} : Maybe<&2, Bk.Term>},
  +hwin7: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st7)), Lg.St.cells(st7), tc_f), x) == True{} : Bool},
  rec: wk.Rec(x, rs, fs, chs, f)) ->
  Lg.Tot(Mc.M.do([Mc.M.set(Mc.R.wenv(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wn(), Mc.M.add(Mc.M.g(Mc.R.wn()), Mc.M.c(1))),
      Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())))]),
    st7, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
    st10 => Lg.Tot(wk.walk_loop(), st10, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Lam{p, f}, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest), st2), Lg.No),
    Lg.No):
  match st7:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s7 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +tt = {Bk.Term.Lam{p, f} : Bk.Term}
      +chs_n = {Con{Hp.Ch{ca, Con{ag, e}}, Con{Hp.Ch{ca_nxt, rest}, chs}} : List<&2, Hp.Ch>}
      +b = R.Walk.budget(x, L, tt)
      +hnr7 = wk.fix_nregs(x, s7, wk.h_fix(x, s7, L, rs, fs, chs_n, hs7))
      +hlt = Equal.trans(Bool, Nat.is_lt(Mc.R.wenv(), Lg.St.nregs(s7)), Nat.is_lt(Mc.R.wenv(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wenv(), z), Lg.St.nregs(s7), Mc.Mach.regs(), hnr7), {==})
      +s8 = Lg.St.set(s7, Mc.R.wenv(), ca)
      wk.tot_set_seq(Mc.R.wenv(), Mc.M.g(Mc.R.wa()),
        Mc.M.do([Mc.M.set(Mc.R.wn(), Mc.M.add(Mc.M.g(Mc.R.wn()), Mc.M.c(1))), Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())))]),
        s7, b, st10 => Lg.Tot(wk.walk_loop(), st10, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest), st2), Lg.No),
        Lg.No, ca, hwa7, hlt,
        wk.walk_lam.b4(x, st0, s8, L, rs, fs, chs, tc, tc_f, p, f, e, ca, ca_nxt, ag, rest,
          Hp.h.set(x, s7, L, rs, fs, chs_n, Mc.R.wenv(), ca, hs7, {==}),
          wk.same_trans(st0, s7, s8, Mc.M.walk.scr(), hsame07, wk.same_set(s7, Mc.R.wenv(), ca, Mc.M.walk.scr(), {==})),
          henx07, hstat07,
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.wt()), Lg.Reg(s7, Mc.R.wt()), Some{tc}, wk.reg_set_ne(s7, Mc.R.wenv(), ca, Mc.R.wt(), hlt, {==}), hwt7),
          wk.reg_set_same(s7, Mc.R.wenv(), ca, hlt),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.wargs()), Lg.Reg(s7, Mc.R.wargs()), Some{ca_nxt}, wk.reg_set_ne(s7, Mc.R.wenv(), ca, Mc.R.wargs(), hlt, {==}), hwargs7),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.wn()), Lg.Reg(s7, Mc.R.wn()), Some{U32.from_nat(List.length(&2, A.Ag, e))}, wk.reg_set_ne(s7, Mc.R.wenv(), ca, Mc.R.wn(), hlt, {==}), hwn7),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.wres()), Lg.Reg(s7, Mc.R.wres()), Some{0}, wk.reg_set_ne(s7, Mc.R.wenv(), ca, Mc.R.wres(), hlt, {==}), hwr7),
          htc_cell, efd_tc, himg7, eat7, hwin7, rec))

def wk.walk_lam.b2.of(+x: Hp.Cx, +st0: Cr.Cir.State, st6: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +p: Bk.Quan, +f: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +ag: A.Ag, +rest: List<&2, A.Ag>,
  +hs6: {Hp.H(x, st6, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}}) == True{} : Bool},
  +hsame06: {R.Same(st0, st6, Mc.M.walk.scr()) == True{} : Bool},
  +henx06: {Lg.St.next(st6) == Lg.St.next(st0) : U32},
  +hstat06: {Nat.is_le(R.Stat(st6), R.Stat(st0)) == True{} : Bool},
  +hwt6: {Lg.Reg(st6, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe6: {Lg.Reg(st6, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwa6: {Lg.Reg(st6, Mc.R.wa()) == Some{ca} : Maybe<&2, U32>},
  +hwargs6: {Lg.Reg(st6, Mc.R.wargs()) == Some{Hp.Fd(1n, Lg.St.cells(st6), ca)} : Maybe<&2, U32>},
  +hwn6: {Lg.Reg(st6, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr6: {Lg.Reg(st6, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +htc_cell: {Lg.St.is_cell(st6, tc) == True{} : Bool},
  +hca_cell: {Lg.St.is_cell(st6, ca) == True{} : Bool},
  +himg7: {Hp.V.img(x, Lg.St.cells(Lg.St.store(st6, 1n, ca, ce)), Hp.Fd(2n, Lg.St.cells(st6), tc)) == True{} : Bool},
  +eat7: {Hp.V.at(x, Lg.St.store(st6, 1n, ca, ce), Hp.Fd(2n, Lg.St.cells(st6), tc), 0n) == Some{f} : Maybe<&2, Bk.Term>},
  +hwin7: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Lg.St.store(st6, 1n, ca, ce))), Lg.St.cells(Lg.St.store(st6, 1n, ca, ce)), Hp.Fd(2n, Lg.St.cells(st6), tc)), x) == True{} : Bool},
  rec: wk.Rec(x, rs, fs, chs, f)) ->
  Lg.Tot(Mc.M.do([Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wenv())), Mc.M.set(Mc.R.wenv(), Mc.M.g(Mc.R.wa())),
      Mc.M.set(Mc.R.wn(), Mc.M.add(Mc.M.g(Mc.R.wn()), Mc.M.c(1))), Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())))]),
    st6, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
    st10 => Lg.Tot(wk.walk_loop(), st10, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Lam{p, f}, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest), st2), Lg.No),
    Lg.No):
  match st6:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s6 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +tt = {Bk.Term.Lam{p, f} : Bk.Term}
      +b = R.Walk.budget(x, L, tt)
      +ca_nxt = Hp.Fd(1n, cells, ca)
      +tc_f = Hp.Fd(2n, cells, tc)
      +s7 = Lg.St.store(s6, 1n, ca, ce)
      +hstat07 = Equal.trans(Bool, Nat.is_le(R.Stat(s7), R.Stat(st0)), Nat.is_le(R.Stat(s6), R.Stat(st0)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, R.Stat(st0)), R.Stat(s7), R.Stat(s6), wk.stat_store_non0(s6, 1n, ca, ce, {==}, {==})), hstat06)
      wk.tot_store_seq(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wenv()),
        Mc.M.do([Mc.M.set(Mc.R.wenv(), Mc.M.g(Mc.R.wa())), Mc.M.set(Mc.R.wn(), Mc.M.add(Mc.M.g(Mc.R.wn()), Mc.M.c(1))),
          Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())))]),
        s6, b, st10 => Lg.Tot(wk.walk_loop(), st10, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest), st2), Lg.No),
        Lg.No, ca, ce, hwa6, hwe6, hca_cell,
        wk.walk_lam.b3(x, st0, s7, L, rs, fs, chs, tc, tc_f, p, f, e, ca, ca_nxt, ag, rest,
          wk.h_move_arg(x, s6, L, rs, fs, chs, ce, e, ca, ag, rest, hs6),
          wk.same_trans(st0, s6, s7, Mc.M.walk.scr(), hsame06, wk.same_store(s6, 1n, ca, ce, Mc.M.walk.scr())),
          henx06, hstat07,
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.wt()), Lg.Reg(s6, Mc.R.wt()), Some{tc}, Lg.reg.store(s6, 1n, ca, ce, Mc.R.wt()), hwt6),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.wa()), Lg.Reg(s6, Mc.R.wa()), Some{ca}, Lg.reg.store(s6, 1n, ca, ce, Mc.R.wa()), hwa6),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.wargs()), Lg.Reg(s6, Mc.R.wargs()), Some{ca_nxt}, Lg.reg.store(s6, 1n, ca, ce, Mc.R.wargs()), hwargs6),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.wn()), Lg.Reg(s6, Mc.R.wn()), Some{U32.from_nat(List.length(&2, A.Ag, e))}, Lg.reg.store(s6, 1n, ca, ce, Mc.R.wn()), hwn6),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.wres()), Lg.Reg(s6, Mc.R.wres()), Some{0}, Lg.reg.store(s6, 1n, ca, ce, Mc.R.wres()), hwr6),
          htc_cell, wk.fd_store_other_field(cells, 1n, ca, ce, 2n, tc, {==}, {==}, {==}), himg7, eat7, hwin7, rec))

def wk.walk_lam.b2.u(+x: Hp.Cx, +st0: Cr.Cir.State, +st6: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +p: Bk.Quan, +f: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +ag: A.Ag, +rest: List<&2, A.Ag>,
  +hs6: {Hp.H(x, st6, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}}) == True{} : Bool},
  +hsame06: {R.Same(st0, st6, Mc.M.walk.scr()) == True{} : Bool},
  +henx06: {Lg.St.next(st6) == Lg.St.next(st0) : U32},
  +hstat06: {Nat.is_le(R.Stat(st6), R.Stat(st0)) == True{} : Bool},
  +hwt6: {Lg.Reg(st6, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe6: {Lg.Reg(st6, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwa6: {Lg.Reg(st6, Mc.R.wa()) == Some{ca} : Maybe<&2, U32>},
  +hwargs6: {Lg.Reg(st6, Mc.R.wargs()) == Some{Hp.Fd(1n, Lg.St.cells(st6), ca)} : Maybe<&2, U32>},
  +hwn6: {Lg.Reg(st6, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr6: {Lg.Reg(st6, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +htc_cell: {Lg.St.is_cell(st6, tc) == True{} : Bool},
  +hca_cell: {Lg.St.is_cell(st6, ca) == True{} : Bool},
  hkeep: {Hp.V.img(x, Lg.St.cells(Lg.St.store(st6, 1n, ca, ce)), Hp.Fd(2n, Lg.St.cells(st6), tc)) == True{} : Bool} &
    {Hp.V.at(x, Lg.St.store(st6, 1n, ca, ce), Hp.Fd(2n, Lg.St.cells(st6), tc), 0n) == Some{f} : Maybe<&2, Bk.Term>} &
    {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Lg.St.store(st6, 1n, ca, ce))), Lg.St.cells(Lg.St.store(st6, 1n, ca, ce)), Hp.Fd(2n, Lg.St.cells(st6), tc)), x) == True{} : Bool},
  rec: wk.Rec(x, rs, fs, chs, f)) ->
  Lg.Tot(Mc.M.do([Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wenv())), Mc.M.set(Mc.R.wenv(), Mc.M.g(Mc.R.wa())),
      Mc.M.set(Mc.R.wn(), Mc.M.add(Mc.M.g(Mc.R.wn()), Mc.M.c(1))), Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())))]),
    st6, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
    st10 => Lg.Tot(wk.walk_loop(), st10, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Lam{p, f}, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest), st2), Lg.No),
    Lg.No):
  match hkeep:
    case (+himg7, (+eat7, hwin7)):
      wk.walk_lam.b2.of(x, st0, st6, L, rs, fs, chs, tc, p, f, ce, e, ca, ag, rest,
        hs6, hsame06, henx06, hstat06, hwt6, hwe6, hwa6, hwargs6, hwn6, hwr6, htc_cell, hca_cell, himg7, eat7, hwin7, rec)

def wk.fix_im_le_cap(+x: Hp.Cx, +st: Cr.Cir.State, +hfix: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_le(Hp.Cx.im(x), 214748364) == True{} : Bool}:
  wk.u32_le_of_nat(Hp.Cx.im(x), 214748364,
    N.le_trans(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st)), U32.to_nat(214748364),
      N.le_trans(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)),
        N.weaken(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), wk.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), wk.fix_im_lt_fi(x, st, hfix))),
        wk.u32_le_nat(Hp.Cx.fi(x), Lg.St.next(st), wk.fix_fi_le_nx(x, st, hfix))),
      wk.u32_le_nat(Lg.St.next(st), 214748364, wk.fix_nx_cap(x, st, hfix))))

def wk.walk_lam.b2.k(+x: Hp.Cx, +st6: Cr.Cir.State, +tc: U32, +f: Bk.Term, +ce: U32, +ca: U32,
  +hfix6: {Hp.Fix(x, st6) == True{} : Bool},
  hc_f: {Hp.V.img(x, Lg.St.cells(st6), Hp.Fd(2n, Lg.St.cells(st6), tc)) == True{} : Bool} &
    {Hp.V.tm(U32.to_nat(Lg.St.next(st6)), x, Lg.St.cells(st6), Hp.Fd(2n, Lg.St.cells(st6), tc), 0n) == Some{f} : Maybe<&2, Bk.Term>} &
    {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st6)), Lg.St.cells(st6), Hp.Fd(2n, Lg.St.cells(st6), tc)), x) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(Lg.St.store(st6, 1n, ca, ce)), Hp.Fd(2n, Lg.St.cells(st6), tc)) == True{} : Bool} &
  {Hp.V.at(x, Lg.St.store(st6, 1n, ca, ce), Hp.Fd(2n, Lg.St.cells(st6), tc), 0n) == Some{f} : Maybe<&2, Bk.Term>} &
  {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Lg.St.store(st6, 1n, ca, ce))), Lg.St.cells(Lg.St.store(st6, 1n, ca, ce)), Hp.Fd(2n, Lg.St.cells(st6), tc)), x) == True{} : Bool}:
  match hc_f:
    case (+hi_f, (+et_f, hw_f)):
      +s7 = Lg.St.store(st6, 1n, ca, ce)
      +him_ge = wk.imgok_im_ge(x, Lg.St.cells(st6), wk.fix_imgok(x, st6, hfix6))
      +hcap = wk.fix_im_le_cap(x, st6, hfix6)
      +hnx = wk.u32_le_of_nat(Lg.St.next(st6), Lg.St.next(s7),
        N.le_rw_r(U32.to_nat(Lg.St.next(st6)), U32.to_nat(Lg.St.next(st6)), U32.to_nat(Lg.St.next(s7)),
          Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(st6), Lg.St.next(s7), Equal.sym(U32, Lg.St.next(s7), Lg.St.next(st6), Lg.next.store(st6, 1n, ca, ce))),
          N.le_refl(U32.to_nat(Lg.St.next(st6)))))
      +hag = {(%Equal.sym(Cr.Cir.Cells, Lg.St.cells(s7), Cr.Cir.Cells.set(Lg.St.cells(st6), ca, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(st6), ca), ce)), Lg.cells.store(st6, 1n, ca, ce)) :
        {I.ImgOK.agree(x, Lg.St.cells(st6), _) == True{} : Bool} I.img.store(x, Lg.St.cells(st6), ca, 1n, ce, {==})) :
        {I.ImgOK.agree(x, Lg.St.cells(st6), Lg.St.cells(s7)) == True{} : Bool}}
      wk.img_keep(x, st6, s7, Hp.Fd(2n, Lg.St.cells(st6), tc), f, him_ge, hcap, hnx, hag, hi_f, et_f, hw_f)

def wk.walk_lam.b1(+x: Hp.Cx, +st0: Cr.Cir.State, st5: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +p: Bk.Quan, +f: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +ag: A.Ag, +rest: List<&2, A.Ag>,
  +hs5: {Hp.H(x, st5, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}}) == True{} : Bool},
  +hsame05: {R.Same(st0, st5, Mc.M.walk.scr()) == True{} : Bool},
  +henx05: {Lg.St.next(st5) == Lg.St.next(st0) : U32},
  +hstat05: {Nat.is_le(R.Stat(st5), R.Stat(st0)) == True{} : Bool},
  +hwt5: {Lg.Reg(st5, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe5: {Lg.Reg(st5, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwa5: {Lg.Reg(st5, Mc.R.wa()) == Some{ca} : Maybe<&2, U32>},
  +hwn5: {Lg.Reg(st5, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr5: {Lg.Reg(st5, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +himg5: {Hp.V.img(x, Lg.St.cells(st5), tc) == True{} : Bool},
  +hat5: {Hp.V.is(Hp.V.at(x, st5, tc, 0n), Bk.Term.Lam{p, f}) == True{} : Bool},
  +hwin5: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st5)), Lg.St.cells(st5), tc), x) == True{} : Bool},
  +hca_cell: {Lg.St.is_cell(st5, ca) == True{} : Bool},
  rec: wk.Rec(x, rs, fs, chs, f)) ->
  Lg.Tot(Mc.M.do([
      Mc.M.set(Mc.R.wargs(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))),
      Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wenv())),
      Mc.M.set(Mc.R.wenv(), Mc.M.g(Mc.R.wa())),
      Mc.M.set(Mc.R.wn(), Mc.M.add(Mc.M.g(Mc.R.wn()), Mc.M.c(1))),
      Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())))]),
    st5, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
    st6 => Lg.Tot(wk.walk_loop(), st6, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Lam{p, f}, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest), st2), Lg.No),
    Lg.No):
  match st5:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s5 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +tt = {Bk.Term.Lam{p, f} : Bk.Term}
      +chs_f = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +b = R.Walk.budget(x, L, tt)
      +hfix5 = wk.h_fix(x, s5, L, rs, fs, chs_f, hs5)
      +hnr5 = wk.fix_nregs(x, s5, hfix5)
      +hlt = Equal.trans(Bool, Nat.is_lt(Mc.R.wargs(), Lg.St.nregs(s5)), Nat.is_lt(Mc.R.wargs(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wargs(), z), Lg.St.nregs(s5), Mc.Mach.regs(), hnr5), {==})
      +ca_nxt = Hp.Fd(1n, cells, ca)
      +s6 = Lg.St.set(s5, Mc.R.wargs(), ca_nxt)
      +hs6 = Hp.h.set(x, s5, L, rs, fs, chs_f, Mc.R.wargs(), ca_nxt, hs5, {==})
      +hfix6 = wk.h_fix(x, s6, L, rs, fs, chs_f, hs6)
      +et5 = wk.v_is_some(Hp.V.at(x, s5, tc, 0n), tt, hat5)
      +htg5 = Hp.view.tag(U32.to_nat(next), x, cells, tc, 0n, tt, et5)
      +hm_lam = {(%Equal.sym(U32, Hp.Tg(cells, tc), Mc.T.lam(), htg5) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool} {==}) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(cells, tc)), 1)) == False{} : Bool}}
      hc_f = wk.img_child_2(U32.to_nat(next), x, cells, tc, tt, f, wk.imgok_im_ge(x, cells, wk.fix_imgok(x, s5, hfix5)), himg5, et5, hwin5, hm_lam, {==})
      wk.tot_set_seq(Mc.R.wargs(), Mc.M.f(1n, Mc.M.g(Mc.R.wa())),
        Mc.M.do([Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wenv())), Mc.M.set(Mc.R.wenv(), Mc.M.g(Mc.R.wa())),
          Mc.M.set(Mc.R.wn(), Mc.M.add(Mc.M.g(Mc.R.wn()), Mc.M.c(1))), Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())))]),
        s5, b, st6 => Lg.Tot(wk.walk_loop(), st6, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest), st2), Lg.No),
        Lg.No, ca_nxt, wk.eval_field(1n, Mc.M.g(Mc.R.wa()), s5, ca, hwa5, hca_cell), hlt,
        wk.walk_lam.b2.u(x, st0, s6, L, rs, fs, chs, tc, p, f, ce, e, ca, ag, rest,
          hs6, wk.same_trans(st0, s5, s6, Mc.M.walk.scr(), hsame05, wk.same_set(s5, Mc.R.wargs(), ca_nxt, Mc.M.walk.scr(), {==})),
          henx05, hstat05,
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.wt()), Lg.Reg(s5, Mc.R.wt()), Some{tc}, wk.reg_set_ne(s5, Mc.R.wargs(), ca_nxt, Mc.R.wt(), hlt, {==}), hwt5),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.wenv()), Lg.Reg(s5, Mc.R.wenv()), Some{ce}, wk.reg_set_ne(s5, Mc.R.wargs(), ca_nxt, Mc.R.wenv(), hlt, {==}), hwe5),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.wa()), Lg.Reg(s5, Mc.R.wa()), Some{ca}, wk.reg_set_ne(s5, Mc.R.wargs(), ca_nxt, Mc.R.wa(), hlt, {==}), hwa5),
          wk.reg_set_same(s5, Mc.R.wargs(), ca_nxt, hlt),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.wn()), Lg.Reg(s5, Mc.R.wn()), Some{U32.from_nat(List.length(&2, A.Ag, e))}, wk.reg_set_ne(s5, Mc.R.wargs(), ca_nxt, Mc.R.wn(), hlt, {==}), hwn5),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.wres()), Lg.Reg(s5, Mc.R.wres()), Some{0}, wk.reg_set_ne(s5, Mc.R.wargs(), ca_nxt, Mc.R.wres(), hlt, {==}), hwr5),
          wk.fix_is_cell_img(x, s5, tc, hfix5, himg5), hca_cell,
          wk.walk_lam.b2.k(x, s6, tc, f, ce, ca, hfix6, hc_f), rec))

def wk.walk_lam.after_when(+x: Hp.Cx, +st0: Cr.Cir.State, +st5: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +p: Bk.Quan, +f: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +hs5: {Hp.H(x, st5, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hsame05: {R.Same(st0, st5, Mc.M.walk.scr()) == True{} : Bool},
  +henx05: {Lg.St.next(st5) == Lg.St.next(st0) : U32},
  +hstat05: {Nat.is_le(R.Stat(st5), R.Stat(st0)) == True{} : Bool},
  +hwt5: {Lg.Reg(st5, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe5: {Lg.Reg(st5, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwargs5: {Lg.Reg(st5, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwa5: {Lg.Reg(st5, Mc.R.wa()) == Some{ca} : Maybe<&2, U32>},
  +hwn5: {Lg.Reg(st5, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr5: {Lg.Reg(st5, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +hwok5: {Lg.Reg(st5, Mc.R.wok()) == Some{Bool.to_u32(El.Quan.binds(p, q, ax))} : Maybe<&2, U32>},
  +himg5: {Hp.V.img(x, Lg.St.cells(st5), tc) == True{} : Bool},
  +hat5: {Hp.V.is(Hp.V.at(x, st5, tc, 0n), Bk.Term.Lam{p, f}) == True{} : Bool},
  +hwin5: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st5)), Lg.St.cells(st5), tc), x) == True{} : Bool},
  +hca_cell: {Lg.St.is_cell(st5, ca) == True{} : Bool},
  rec: wk.Rec(x, rs, fs, chs, f)) ->
  Lg.Tot(Mc.M.do([
      Mc.M.if(Mc.M.g(Mc.R.wok()), Mc.M.do([
        Mc.M.set(Mc.R.wargs(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))),
        Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wenv())),
        Mc.M.set(Mc.R.wenv(), Mc.M.g(Mc.R.wa())),
        Mc.M.set(Mc.R.wn(), Mc.M.add(Mc.M.g(Mc.R.wn()), Mc.M.c(1))),
        Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())))]),
        Mc.M.set(Mc.R.wres(), Mc.M.c(3)))]),
    st5, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
    st6 => Lg.Tot(wk.walk_loop(), st6, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Lam{p, f},
        A.AM.walk.if(El.Quan.binds(p, q, ax), A.AM.walk(Hp.Cx.ds(x), f, Con{A.Ag{q, k, ax}, e}, rest)), st2), Lg.No),
    Lg.No):
  +tt = {Bk.Term.Lam{p, f} : Bk.Term}
  +ag = {A.Ag{q, k, ax} : A.Ag}
  +b = R.Walk.budget(x, L, tt)
  +st_then = Mc.M.do([
    Mc.M.set(Mc.R.wargs(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))),
    Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wenv())),
    Mc.M.set(Mc.R.wenv(), Mc.M.g(Mc.R.wa())),
    Mc.M.set(Mc.R.wn(), Mc.M.add(Mc.M.g(Mc.R.wn()), Mc.M.c(1))),
    Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())))])
  +st_else = Mc.M.set(Mc.R.wres(), Mc.M.c(3))
  K.bool.case(El.Quan.binds(p, q, ax),
    Lg.Tot(Mc.M.do([Mc.M.if(Mc.M.g(Mc.R.wok()), st_then, st_else)]), st5, b,
      st6 => Lg.Tot(wk.walk_loop(), st6, b,
        st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk.if(El.Quan.binds(p, q, ax), A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest)), st2), Lg.No), Lg.No),
    ht => (
      %Equal.sym(Bool, El.Quan.binds(p, q, ax), True{}, ht) :
        Lg.Tot(Mc.M.do([Mc.M.if(Mc.M.g(Mc.R.wok()), st_then, st_else)]), st5, b,
          st6 => Lg.Tot(wk.walk_loop(), st6, b,
            st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk.if(_, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest)), st2), Lg.No), Lg.No)
      +hwok_t = Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.wok()), Some{Bool.to_u32(El.Quan.binds(p, q, ax))}, Some{1},
        hwok5, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, El.Quan.binds(p, q, ax), True{}, ht))
      Lg.tot.seq(Mc.M.if(Mc.M.g(Mc.R.wok()), st_then, st_else), Cr.Cir.Stmt.nop{}, st5, b,
        st6 => Lg.Tot(wk.walk_loop(), st6, b,
          st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest), st2), Lg.No), Lg.No,
        wk.tot_if_t(Mc.M.g(Mc.R.wok()), st_then, st_else, st5, b,
          st6 => Lg.Tot(Cr.Cir.Stmt.nop{}, st6, b,
            st7 => Lg.Tot(wk.walk_loop(), st7, b,
              st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest), st2), Lg.No), Lg.No),
          Lg.No, 1, hwok_t, {==},
          Lg.tot.wk(st_then, st5, b, b,
            st6 => Lg.Tot(wk.walk_loop(), st6, b,
              st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest), st2), Lg.No),
            st6 => Lg.Tot(Cr.Cir.Stmt.nop{}, st6, b,
              st7 => Lg.Tot(wk.walk_loop(), st7, b,
                st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest), st2), Lg.No), Lg.No),
            Lg.No, Lg.No, wk.nat_le_refl(b),
            st6 => t => wk.tot_nop(st6, b, st7 => Lg.Tot(wk.walk_loop(), st7, b,
              st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest), st2), Lg.No), Lg.No, t),
            _ => _ => e0 => e0,
            wk.walk_lam.b1(x, st0, st5, L, rs, fs, chs, tc, p, f, ce, e, ca, ag, rest,
              hs5, hsame05, henx05, hstat05, hwt5, hwe5, hwa5, hwn5, hwr5, himg5, hat5, hwin5, hca_cell, rec))))),
    hf => (
      %Equal.sym(Bool, El.Quan.binds(p, q, ax), False{}, hf) :
        Lg.Tot(Mc.M.do([Mc.M.if(Mc.M.g(Mc.R.wok()), st_then, st_else)]), st5, b,
          st6 => Lg.Tot(wk.walk_loop(), st6, b,
            st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk.if(_, A.AM.walk(Hp.Cx.ds(x), f, Con{ag, e}, rest)), st2), Lg.No), Lg.No)
      +hwok_f = Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.wok()), Some{Bool.to_u32(El.Quan.binds(p, q, ax))}, Some{0},
        hwok5, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, El.Quan.binds(p, q, ax), False{}, hf))
      +hnr5 = wk.fix_nregs(x, st5, wk.h_fix(x, st5, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}}, hs5))
      +hres = wk.res_none(x, st5, e, Con{ag, rest}, hnr5)
      Lg.tot.seq(Mc.M.if(Mc.M.g(Mc.R.wok()), st_then, st_else), Cr.Cir.Stmt.nop{}, st5, b,
        st6 => Lg.Tot(wk.walk_loop(), st6, b,
          st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AW.none{}, st2), Lg.No), Lg.No,
        wk.tot_if_f(Mc.M.g(Mc.R.wok()), st_then, st_else, st5, b,
          st6 => Lg.Tot(Cr.Cir.Stmt.nop{}, st6, b,
            st7 => Lg.Tot(wk.walk_loop(), st7, b,
              st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AW.none{}, st2), Lg.No), Lg.No),
          Lg.No, 0, hwok_f, {==},
          Lg.tot.wk(st_else, st5, b, b,
            st6 => Lg.Tot(wk.walk_loop(), st6, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AW.none{}, st2), Lg.No),
            st6 => Lg.Tot(Cr.Cir.Stmt.nop{}, st6, b,
              st7 => Lg.Tot(wk.walk_loop(), st7, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AW.none{}, st2), Lg.No), Lg.No),
            Lg.No, Lg.No, wk.nat_le_refl(b),
            st6 => t => wk.tot_nop(st6, b, st7 => Lg.Tot(wk.walk_loop(), st7, b,
              st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AW.none{}, st2), Lg.No), Lg.No, t),
            _ => _ => e0 => e0,
            wk.set_wres_done(x, st0, st5, L, rs, fs, chs, tt, ce, e, ca, Con{ag, rest}, A.AW.none{}, 3, b,
              hs5, hsame05, henx05, hstat05, hwe5, hwargs5, hwn5, {==}, hres))))))

def wk.walk_lam.c5(+x: Hp.Cx, +st0: Cr.Cir.State, st4: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +p: Bk.Quan, +f: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +hs4: {Hp.H(x, st4, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hsame04: {R.Same(st0, st4, Mc.M.walk.scr()) == True{} : Bool},
  +henx04: {Lg.St.next(st4) == Lg.St.next(st0) : U32},
  +hstat04: {Nat.is_le(R.Stat(st4), R.Stat(st0)) == True{} : Bool},
  +hwt4: {Lg.Reg(st4, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe4: {Lg.Reg(st4, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwargs4: {Lg.Reg(st4, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwa4: {Lg.Reg(st4, Mc.R.wa()) == Some{ca} : Maybe<&2, U32>},
  +hwx4: {Lg.Reg(st4, Mc.R.wx()) == Some{Hp.Fd(2n, Lg.St.cells(st4), ca)} : Maybe<&2, U32>},
  +hwn4: {Lg.Reg(st4, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr4: {Lg.Reg(st4, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +hwok4: {Lg.Reg(st4, Mc.R.wok()) == Some{Bool.to_u32(El.Quan.lives_as(p, q))} : Maybe<&2, U32>},
  +himg4: {Hp.V.img(x, Lg.St.cells(st4), tc) == True{} : Bool},
  +hat4: {Hp.V.is(Hp.V.at(x, st4, tc, 0n), Bk.Term.Lam{p, f}) == True{} : Bool},
  +hwin4: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st4)), Lg.St.cells(st4), tc), x) == True{} : Bool},
  +hca_cell: {Lg.St.is_cell(st4, ca) == True{} : Bool},
  +hca_held: {Hp.V.held.at(x, st4, Hp.Fd(2n, Lg.St.cells(st4), ca), 0n, ax) == True{} : Bool},
  +hwx_cell: {Lg.St.is_cell(st4, Hp.Fd(2n, Lg.St.cells(st4), ca)) == True{} : Bool},
  rec: wk.Rec(x, rs, fs, chs, f)) ->
  Lg.Tot(Mc.M.do([
      Mc.M.when(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.wt())), Mc.M.c(2))),
        Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.wx()), Mc.F.data()))),
      Mc.M.if(Mc.M.g(Mc.R.wok()), Mc.M.do([
        Mc.M.set(Mc.R.wargs(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))),
        Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wenv())),
        Mc.M.set(Mc.R.wenv(), Mc.M.g(Mc.R.wa())),
        Mc.M.set(Mc.R.wn(), Mc.M.add(Mc.M.g(Mc.R.wn()), Mc.M.c(1))),
        Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())))]),
        Mc.M.set(Mc.R.wres(), Mc.M.c(3)))]),
    st4, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
    st1 => Lg.Tot(wk.walk_loop(), st1, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Lam{p, f},
        A.AM.walk.if(El.Quan.binds(p, q, ax), A.AM.walk(Hp.Cx.ds(x), f, Con{A.Ag{q, k, ax}, e}, rest)), st2), Lg.No),
    Lg.No):
  match st4:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s4 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +tt = {Bk.Term.Lam{p, f} : Bk.Term}
      +chs_f = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}} : List<&2, Hp.Ch>}
      +b = R.Walk.budget(x, L, tt)
      +w = A.AM.walk.if(El.Quan.binds(p, q, ax), A.AM.walk(Hp.Cx.ds(x), f, Con{A.Ag{q, k, ax}, e}, rest))
      +hfix = wk.h_fix(x, s4, L, rs, fs, chs_f, hs4)
      +hnr4 = wk.fix_nregs(x, s4, hfix)
      +hlt = Equal.trans(Bool, Nat.is_lt(Mc.R.wok(), Lg.St.nregs(s4)), Nat.is_lt(Mc.R.wok(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wok(), z), Lg.St.nregs(s4), Mc.Mach.regs(), hnr4), {==})
      +htc_qn = wk.u32_eq_ok(Hp.Qn(cells, tc), Mc.Img.quan(p), wk.v_chk_q_ok(x, cells, tc, 0n, tt, Hp.view.chk(U32.to_nat(next), x, cells, tc, 0n, tt, wk.v_is_some(Hp.V.at(x, s4, tc, 0n), tt, hat4))))
      +hev_qwt = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.q(Mc.M.g(Mc.R.wt())), s4), Some{Hp.Qn(cells, tc)}, Some{Mc.Img.quan(p)},
        wk.eval_q(Mc.M.g(Mc.R.wt()), s4, tc, hwt4, wk.fix_is_cell_img(x, s4, tc, hfix, himg4)), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Qn(cells, tc), Mc.Img.quan(p), htc_qn))
      +w0 = Bool.to_u32(El.Quan.lives_as(p, q))
      +cond_v = U32.and(w0, Bool.to_u32(U32.is_eq(Mc.Img.quan(p), 2)))
      +hev_cond = wk.eval_op(Wa.Wasm.Op.and{}, Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.wt())), Mc.M.c(2)), s4,
        w0, Bool.to_u32(U32.is_eq(Mc.Img.quan(p), 2)), hwok4,
        wk.eval_op(Wa.Wasm.Op.eq{}, Mc.M.q(Mc.M.g(Mc.R.wt())), Mc.M.c(2), s4, Mc.Img.quan(p), 2, hev_qwt, {==}))
      +st_when = Mc.M.when(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.wt())), Mc.M.c(2))),
        Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.wx()), Mc.F.data())))
      +st_after = Mc.M.do([
        Mc.M.if(Mc.M.g(Mc.R.wok()), Mc.M.do([
          Mc.M.set(Mc.R.wargs(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))),
          Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wenv())),
          Mc.M.set(Mc.R.wenv(), Mc.M.g(Mc.R.wa())),
          Mc.M.set(Mc.R.wn(), Mc.M.add(Mc.M.g(Mc.R.wn()), Mc.M.c(1))),
          Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())))]),
          Mc.M.set(Mc.R.wres(), Mc.M.c(3)))])
      Lg.tot.seq(st_when, st_after, s4, b,
        st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, w, st2), Lg.No), Lg.No,
        K.bool.case(U32.is_zero(cond_v),
          wk.Rec(x, rs, fs, chs, f) -> Lg.Tot(st_when, s4, b, st5 => Lg.Tot(st_after, st5, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, w, st2), Lg.No), Lg.No), Lg.No),
          hz => r => wk.tot_if_f(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.wt())), Mc.M.c(2))),
            Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.wx()), Mc.F.data())), Cr.Cir.Stmt.nop{}, s4, b,
            st5 => Lg.Tot(st_after, st5, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, w, st2), Lg.No), Lg.No), Lg.No,
            cond_v, hev_cond, hz,
            wk.tot_nop(s4, b, st5 => Lg.Tot(st_after, st5, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, w, st2), Lg.No), Lg.No), Lg.No,
              wk.walk_lam.after_when(x, st0, s4, L, rs, fs, chs, tc, p, f, ce, e, ca, q, k, ax, rest,
                hs4, hsame04, henx04, hstat04, hwt4, hwe4, hwargs4, hwa4, hwn4, hwr4,
                Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wok()), Some{w0}, Some{Bool.to_u32(El.Quan.binds(p, q, ax))},
                  hwok4, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, El.Quan.lives_as(p, q), El.Quan.binds(p, q, ax), wk.lam_binds_when_f(p, q, ax, hz))),
                himg4, hat4, hwin4, hca_cell, r))),
          hnz => r => (
            +wx = Hp.Fd(2n, cells, ca)
            +dv = Bool.to_u32(El.Term.is_data(ax))
            +hwx_data = wk.v_chk_data(x, cells, wx, 0n, ax, Hp.view.chk(U32.to_nat(next), x, cells, wx, 0n, ax,
              wk.v_is_some(Hp.V.at(x, s4, wx, 0n), ax, K.bool.and_l(Hp.V.is(Hp.V.at(x, s4, wx, 0n), ax), Hp.V.rc(U32.to_nat(next), cells, wx, 0n), hca_held))))
            +hev_fl = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.flag(Mc.M.g(Mc.R.wx()), Mc.F.data()), s4),
              Some{Bool.to_u32(Hp.Fl(cells, wx, Mc.F.data()))}, Some{dv},
              wk.eval_flag(Mc.M.g(Mc.R.wx()), Mc.F.data(), s4, wx, hwx4, hwx_cell),
              Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, Hp.Fl(cells, wx, Mc.F.data()), El.Term.is_data(ax), hwx_data))
            +s5 = Lg.St.set(s4, Mc.R.wok(), dv)
            wk.tot_if_t(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.wt())), Mc.M.c(2))),
              Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.wx()), Mc.F.data())), Cr.Cir.Stmt.nop{}, s4, b,
              st5 => Lg.Tot(st_after, st5, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, w, st2), Lg.No), Lg.No), Lg.No,
              cond_v, hev_cond, hnz,
              wk.tot_set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.wx()), Mc.F.data()), s4, b,
                st5 => Lg.Tot(st_after, st5, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, w, st2), Lg.No), Lg.No), Lg.No, dv, hev_fl, hlt,
                wk.walk_lam.after_when(x, st0, s5, L, rs, fs, chs, tc, p, f, ce, e, ca, q, k, ax, rest,
                  Hp.h.set(x, s4, L, rs, fs, chs_f, Mc.R.wok(), dv, hs4, {==}),
                  wk.same_trans(st0, s4, s5, Mc.M.walk.scr(), hsame04, wk.same_set(s4, Mc.R.wok(), dv, Mc.M.walk.scr(), {==})),
                  henx04, hstat04,
                  Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.wt()), Lg.Reg(s4, Mc.R.wt()), Some{tc}, wk.reg_set_ne(s4, Mc.R.wok(), dv, Mc.R.wt(), hlt, {==}), hwt4),
                  Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.wenv()), Lg.Reg(s4, Mc.R.wenv()), Some{ce}, wk.reg_set_ne(s4, Mc.R.wok(), dv, Mc.R.wenv(), hlt, {==}), hwe4),
                  Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.wargs()), Lg.Reg(s4, Mc.R.wargs()), Some{ca}, wk.reg_set_ne(s4, Mc.R.wok(), dv, Mc.R.wargs(), hlt, {==}), hwargs4),
                  Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.wa()), Lg.Reg(s4, Mc.R.wa()), Some{ca}, wk.reg_set_ne(s4, Mc.R.wok(), dv, Mc.R.wa(), hlt, {==}), hwa4),
                  Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.wn()), Lg.Reg(s4, Mc.R.wn()), Some{U32.from_nat(List.length(&2, A.Ag, e))}, wk.reg_set_ne(s4, Mc.R.wok(), dv, Mc.R.wn(), hlt, {==}), hwn4),
                  Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.wres()), Lg.Reg(s4, Mc.R.wres()), Some{0}, wk.reg_set_ne(s4, Mc.R.wok(), dv, Mc.R.wres(), hlt, {==}), hwr4),
                  Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.wok()), Some{dv}, Some{Bool.to_u32(El.Quan.binds(p, q, ax))},
                    wk.reg_set_same(s4, Mc.R.wok(), dv, hlt), Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, El.Term.is_data(ax), El.Quan.binds(p, q, ax), wk.lam_binds_when_t(p, q, ax, hnz))),
                  himg4, hat4, hwin4, hca_cell, r)))))(rec))

def wk.walk_lam.c4(+x: Hp.Cx, +st0: Cr.Cir.State, st3: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +p: Bk.Quan, +f: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +q: Bk.Quan, +k: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +hs3: {Hp.H(x, st3, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}) == True{} : Bool},
  +hsame03: {R.Same(st0, st3, Mc.M.walk.scr()) == True{} : Bool},
  +henx03: {Lg.St.next(st3) == Lg.St.next(st0) : U32},
  +hstat03: {Nat.is_le(R.Stat(st3), R.Stat(st0)) == True{} : Bool},
  +hwt3: {Lg.Reg(st3, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe3: {Lg.Reg(st3, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwargs3: {Lg.Reg(st3, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwa3: {Lg.Reg(st3, Mc.R.wa()) == Some{ca} : Maybe<&2, U32>},
  +hwq3: {Lg.Reg(st3, Mc.R.wq()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hwx3: {Lg.Reg(st3, Mc.R.wx()) == Some{Hp.Fd(2n, Lg.St.cells(st3), ca)} : Maybe<&2, U32>},
  +hwn3: {Lg.Reg(st3, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr3: {Lg.Reg(st3, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +himg3: {Hp.V.img(x, Lg.St.cells(st3), tc) == True{} : Bool},
  +hat3: {Hp.V.is(Hp.V.at(x, st3, tc, 0n), Bk.Term.Lam{p, f}) == True{} : Bool},
  +hwin3: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st3)), Lg.St.cells(st3), tc), x) == True{} : Bool},
  +hca_cell: {Lg.St.is_cell(st3, ca) == True{} : Bool},
  +hca_held: {Hp.V.held.at(x, st3, Hp.Fd(2n, Lg.St.cells(st3), ca), 0n, ax) == True{} : Bool},
  +hwx_cell: {Lg.St.is_cell(st3, Hp.Fd(2n, Lg.St.cells(st3), ca)) == True{} : Bool},
  rec: wk.Rec(x, rs, fs, chs, f)) ->
  Lg.Tot(Mc.M.do([
      Mc.M.set(Mc.R.wok(), Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wt())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.wq()), Mc.M.c(0)))),
      Mc.M.when(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.wt())), Mc.M.c(2))),
        Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.wx()), Mc.F.data()))),
      Mc.M.if(Mc.M.g(Mc.R.wok()), Mc.M.do([
        Mc.M.set(Mc.R.wargs(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))),
        Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wenv())),
        Mc.M.set(Mc.R.wenv(), Mc.M.g(Mc.R.wa())),
        Mc.M.set(Mc.R.wn(), Mc.M.add(Mc.M.g(Mc.R.wn()), Mc.M.c(1))),
        Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())))]),
        Mc.M.set(Mc.R.wres(), Mc.M.c(3)))]),
    st3, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
    st1 => Lg.Tot(wk.walk_loop(), st1, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Lam{p, f},
        A.AM.walk.if(El.Quan.binds(p, q, ax), A.AM.walk(Hp.Cx.ds(x), f, Con{A.Ag{q, k, ax}, e}, rest)), st2), Lg.No),
    Lg.No):
  match st3:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s3 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +tt = {Bk.Term.Lam{p, f} : Bk.Term}
      +chs_f = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}} : List<&2, Hp.Ch>}
      +b = R.Walk.budget(x, L, tt)
      +w = A.AM.walk.if(El.Quan.binds(p, q, ax), A.AM.walk(Hp.Cx.ds(x), f, Con{A.Ag{q, k, ax}, e}, rest))
      +hfix = wk.h_fix(x, s3, L, rs, fs, chs_f, hs3)
      +hnr3 = wk.fix_nregs(x, s3, hfix)
      +hlt = Equal.trans(Bool, Nat.is_lt(Mc.R.wok(), Lg.St.nregs(s3)), Nat.is_lt(Mc.R.wok(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wok(), z), Lg.St.nregs(s3), Mc.Mach.regs(), hnr3), {==})
      +htc_qn = wk.u32_eq_ok(Hp.Qn(cells, tc), Mc.Img.quan(p), wk.v_chk_q_ok(x, cells, tc, 0n, tt, Hp.view.chk(U32.to_nat(next), x, cells, tc, 0n, tt, wk.v_is_some(Hp.V.at(x, s3, tc, 0n), tt, hat3))))
      +hev_qwt = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.q(Mc.M.g(Mc.R.wt())), s3), Some{Hp.Qn(cells, tc)}, Some{Mc.Img.quan(p)},
        wk.eval_q(Mc.M.g(Mc.R.wt()), s3, tc, hwt3, wk.fix_is_cell_img(x, s3, tc, hfix, himg3)), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Qn(cells, tc), Mc.Img.quan(p), htc_qn))
      +w0 = Bool.to_u32(El.Quan.lives_as(p, q))
      +hev_wok = Equal.trans(Maybe<&2, U32>,
        Cr.Cir.eval(Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wt())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.wq()), Mc.M.c(0))), s3),
        Some{Bool.to_u32(U32.is_eq(Bool.to_u32(U32.is_ne(Mc.Img.quan(p), 0)), Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))))}, Some{w0},
        wk.eval_op(Wa.Wasm.Op.eq{}, Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wt())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.wq()), Mc.M.c(0)), s3,
          Bool.to_u32(U32.is_ne(Mc.Img.quan(p), 0)), Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)),
          wk.eval_op(Wa.Wasm.Op.ne{}, Mc.M.q(Mc.M.g(Mc.R.wt())), Mc.M.c(0), s3, Mc.Img.quan(p), 0, hev_qwt, {==}),
          wk.eval_op(Wa.Wasm.Op.ne{}, Mc.M.g(Mc.R.wq()), Mc.M.c(0), s3, Mc.Img.quan(q), 0, hwq3, {==})),
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)},
          U32.is_eq(Bool.to_u32(U32.is_ne(Mc.Img.quan(p), 0)), Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))),
          El.Quan.lives_as(p, q), wk.lam_lives_as(p, q)))
      +s4 = Lg.St.set(s3, Mc.R.wok(), w0)
      wk.tot_set_seq(Mc.R.wok(), Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wt())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.wq()), Mc.M.c(0))),
        Mc.M.do([
          Mc.M.when(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.wt())), Mc.M.c(2))),
            Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.wx()), Mc.F.data()))),
          Mc.M.if(Mc.M.g(Mc.R.wok()), Mc.M.do([
            Mc.M.set(Mc.R.wargs(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))),
            Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wenv())),
            Mc.M.set(Mc.R.wenv(), Mc.M.g(Mc.R.wa())),
            Mc.M.set(Mc.R.wn(), Mc.M.add(Mc.M.g(Mc.R.wn()), Mc.M.c(1))),
            Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())))]),
            Mc.M.set(Mc.R.wres(), Mc.M.c(3)))]),
        s3, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, w, st2), Lg.No), Lg.No, w0, hev_wok, hlt,
        wk.walk_lam.c5(x, st0, s4, L, rs, fs, chs, tc, p, f, ce, e, ca, q, k, ax, rest,
          Hp.h.set(x, s3, L, rs, fs, chs_f, Mc.R.wok(), w0, hs3, {==}),
          wk.same_trans(st0, s3, s4, Mc.M.walk.scr(), hsame03, wk.same_set(s3, Mc.R.wok(), w0, Mc.M.walk.scr(), {==})),
          henx03, hstat03,
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wt()), Lg.Reg(s3, Mc.R.wt()), Some{tc}, wk.reg_set_ne(s3, Mc.R.wok(), w0, Mc.R.wt(), hlt, {==}), hwt3),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wenv()), Lg.Reg(s3, Mc.R.wenv()), Some{ce}, wk.reg_set_ne(s3, Mc.R.wok(), w0, Mc.R.wenv(), hlt, {==}), hwe3),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wargs()), Lg.Reg(s3, Mc.R.wargs()), Some{ca}, wk.reg_set_ne(s3, Mc.R.wok(), w0, Mc.R.wargs(), hlt, {==}), hwargs3),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wa()), Lg.Reg(s3, Mc.R.wa()), Some{ca}, wk.reg_set_ne(s3, Mc.R.wok(), w0, Mc.R.wa(), hlt, {==}), hwa3),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wx()), Lg.Reg(s3, Mc.R.wx()), Some{Hp.Fd(2n, cells, ca)}, wk.reg_set_ne(s3, Mc.R.wok(), w0, Mc.R.wx(), hlt, {==}), hwx3),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wn()), Lg.Reg(s3, Mc.R.wn()), Some{U32.from_nat(List.length(&2, A.Ag, e))}, wk.reg_set_ne(s3, Mc.R.wok(), w0, Mc.R.wn(), hlt, {==}), hwn3),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wres()), Lg.Reg(s3, Mc.R.wres()), Some{0}, wk.reg_set_ne(s3, Mc.R.wok(), w0, Mc.R.wres(), hlt, {==}), hwr3),
          wk.reg_set_same(s3, Mc.R.wok(), w0, hlt),
          himg3, hat3, hwin3, hca_cell, hca_held, hwx_cell, rec))

def wk.walk_lam(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +p: Bk.Quan, +f: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, xs: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, xs}, chs}}) == True{} : Bool},
  +hwt: {Lg.Reg(st, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe: {Lg.Reg(st, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwa: {Lg.Reg(st, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwn: {Lg.Reg(st, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr: {Lg.Reg(st, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +himg: {Hp.V.img(x, Lg.St.cells(st), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, st, tc, 0n), Bk.Term.Lam{p, f}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), tc), x) == True{} : Bool},
  rec: wk.Rec(x, rs, fs, chs, f)) ->
  Lg.Tot(wk.walk_loop(), st, R.Walk.budget(x, L, Bk.Term.Lam{p, f}),
    st2 => wk.walk_Q(x, st, L, rs, fs, chs, Bk.Term.Lam{p, f}, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Lam{p, f}, e, xs), st2), Lg.No):
  match xs:
    case Nil{}:
      +tt = {Bk.Term.Lam{p, f} : Bk.Term}
      +hfix = wk.h_fix(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, []}, chs}}, hs)
      +hnr = wk.fix_nregs(x, st, hfix)
      +hc = wk.fix_is_cell_img(x, st, tc, hfix, himg)
      +htg = Hp.view.tag(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), tc, 0n, tt, wk.v_is_some(Hp.V.at(x, st, tc, 0n), tt, hat))
      +hz = wk.chs_nil_zero(x, st, L, rs, fs, chs, ce, e, ca, hs)
      +heq = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), st),
        Some{Bool.to_u32(U32.is_eq(ca, 0))}, Some{1},
        wk.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.wargs()), Mc.M.c(0), st, ca, 0, hwa, {==}),
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(ca, 0), True{}, hz))
      +b = R.Walk.budget(x, L, tt)
      wk.loop_step(st, b, st2 => wk.walk_Q(x, st, L, rs, fs, chs, tt, A.AW.waits{}, st2), hwr,
        wk.body_lam(st, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st, L, rs, fs, chs, tt, A.AW.waits{}, st2), Lg.No),
          tc, hwt, hc, htg,
          wk.tot_if_t(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.set(Mc.R.wres(), Mc.M.c(2)),
            Mc.M.do([
              Mc.M.set(Mc.R.wa(), Mc.M.g(Mc.R.wargs())),
              Mc.M.set(Mc.R.wq(), Mc.M.q(Mc.M.g(Mc.R.wa()))),
              Mc.M.set(Mc.R.wx(), Mc.M.f(2n, Mc.M.g(Mc.R.wa()))),
              Mc.M.set(Mc.R.wok(), Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wt())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.wq()), Mc.M.c(0)))),
              Mc.M.when(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.wt())), Mc.M.c(2))),
                Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.wx()), Mc.F.data()))),
              Mc.M.if(Mc.M.g(Mc.R.wok()), Mc.M.do([
                Mc.M.set(Mc.R.wargs(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))),
                Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wenv())),
                Mc.M.set(Mc.R.wenv(), Mc.M.g(Mc.R.wa())),
                Mc.M.set(Mc.R.wn(), Mc.M.add(Mc.M.g(Mc.R.wn()), Mc.M.c(1))),
                Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())))]),
                Mc.M.set(Mc.R.wres(), Mc.M.c(3)))]),
            st, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st, L, rs, fs, chs, tt, A.AW.waits{}, st2), Lg.No), Lg.No, 1, heq, {==},
            wk.set_wres_done(x, st, st, L, rs, fs, chs, tt, ce, e, ca, [], A.AW.waits{}, 2, b,
              hs, wk.same_refl(st, Mc.M.walk.scr()), {==}, wk.nat_le_refl(R.Stat(st)), hwe, hwa, hwn, {==},
              wk.res_waits(x, st, e, [], ca, hnr, hwa, hz)))))
    case Con{A.Ag{+q, +k, +ax}, +rest}:
      +tt = {Bk.Term.Lam{p, f} : Bk.Term}
      +hfix = wk.h_fix(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, k, ax}, rest}}, chs}}, hs)
      +hc = wk.fix_is_cell_img(x, st, tc, hfix, himg)
      +htg = Hp.view.tag(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), tc, 0n, tt, wk.v_is_some(Hp.V.at(x, st, tc, 0n), tt, hat))
      +b = R.Walk.budget(x, L, tt)
      +w = A.AM.walk.if(El.Quan.binds(p, q, ax), A.AM.walk(Hp.Cx.ds(x), f, Con{A.Ag{q, k, ax}, e}, rest))
      +lam_body = Mc.M.do([
        Mc.M.set(Mc.R.wok(), Mc.M.eq(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.wt())), Mc.M.c(0)), Mc.M.ne(Mc.M.g(Mc.R.wq()), Mc.M.c(0)))),
        Mc.M.when(Mc.M.and(Mc.M.g(Mc.R.wok()), Mc.M.eq(Mc.M.q(Mc.M.g(Mc.R.wt())), Mc.M.c(2))),
          Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.wx()), Mc.F.data()))),
        Mc.M.if(Mc.M.g(Mc.R.wok()), Mc.M.do([
          Mc.M.set(Mc.R.wargs(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))),
          Mc.M.st(1n, Mc.M.g(Mc.R.wa()), Mc.M.g(Mc.R.wenv())),
          Mc.M.set(Mc.R.wenv(), Mc.M.g(Mc.R.wa())),
          Mc.M.set(Mc.R.wn(), Mc.M.add(Mc.M.g(Mc.R.wn()), Mc.M.c(1))),
          Mc.M.set(Mc.R.wt(), Mc.M.f(2n, Mc.M.g(Mc.R.wt())))]),
          Mc.M.set(Mc.R.wres(), Mc.M.c(3)))])
      wk.loop_step(st, b, st2 => wk.walk_Q(x, st, L, rs, fs, chs, tt, w, st2), hwr,
        wk.body_lam(st, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st, L, rs, fs, chs, tt, w, st2), Lg.No),
          tc, hwt, hc, htg,
          wk.arg_pro(x, st, L, rs, fs, chs, tc, tt, ce, e, ca, q, k, ax, rest, b, lam_body,
            st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st, L, rs, fs, chs, tt, w, st2), Lg.No),
            hs, hwt, hwe, hwa, hwn, hwr, himg, hat, hwin,
            s3 => hs3 => hsame03 => henx03 => hstat03 => hwt3 => hwe3 => hwargs3 => hwa3 => hwq3 => hwx3 => hwn3 => hwr3 =>
            himg3 => hat3 => hwin3 => hca_cell => _ => _ => hca_held => hwx_cell =>
              wk.walk_lam.c4(x, st, s3, L, rs, fs, chs, tc, p, f, ce, e, ca, q, k, ax, rest,
                hs3, hsame03, henx03, hstat03, hwt3, hwe3, hwargs3, hwa3, hwq3, hwx3, hwn3, hwr3,
                himg3, hat3, hwin3, hca_cell, hca_held, hwx_cell, rec))))

def wk.nat_le_add_r(+a: Nat, +b: Nat) -> N.Le(a, Nat.add(a, b)):
  N.le_rw_l(Nat.add(a, 0n), a, Nat.add(a, b), N.add_zero(a), wk.nat_add_le_r(a, 0n, b, N.le_zero(b)))

def wk.quan_live_ne(q: Bk.Quan) -> {U32.is_ne(Mc.Img.quan(q), 0) == El.Quan.live(q) : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def wk.u32_and_zero_r(b: Bool) -> {U32.and(Bool.to_u32(b), 0) == 0 : U32}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def wk.img_same_tc(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +tc: U32, +tt: Bk.Term,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +ha: {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)) == True{} : Bool},
  +et: {Hp.V.at(x, st, tc, 0n) == Some{tt} : Maybe<&2, Bk.Term>},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), tc), x) == True{} : Bool}) ->
  {Hp.V.same(Lg.St.cells(st), Lg.St.cells(st2), tc) == True{} : Bool}:
  +hin = wk.img_agree_tc_in(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), tc, tt, et, hwin)
  wk.img_agree_at(x, Lg.St.cells(st), Lg.St.cells(st2), tc,
    wk.imgok_im_ge(x, Lg.St.cells(st), wk.fix_imgok(x, st, hfix)), wk.fix_im_le_cap(x, st, hfix), ha, hin)

def wk.case_lab(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +e: List<&2, A.Ag>,
  +q: Bk.Quan, +kn: Bool, ax: Bk.Term, +rest: List<&2, A.Ag>, R: Type,
  on_lab: @+j: List<&2, Word(8n)> -> @+eq: {ax == Bk.Term.Lab{j} : Bk.Term} ->
    @+ew: {A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e, Con{A.Ag{q, kn, ax}, rest}) ==
      A.AM.walk.if(El.Quan.live(q), A.AM.walk.pick(Sd.Name.is_eq(j, k), A.AM.walk(ds, h, e, rest), A.AM.walk(ds, m, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}))) : A.AW} -> R,
  on_other: @+hnt: {U32.is_eq(Hp.V.tag(ax), Mc.T.lab()) == False{} : Bool} ->
    @+ew: {A.AM.walk(ds, Bk.Term.Mat{k, h, m}, e, Con{A.Ag{q, kn, ax}, rest}) == A.AW.none{} : A.AW} -> R) -> R:
  match ax:
    case Bk.Term.Lab{+j}:
      on_lab(j, {==}, {==})
    case Bk.Term.Var{_}:
      on_other({==}, {==})
    case Bk.Term.Ref{_}:
      on_other({==}, {==})
    case Bk.Term.Ann{_, _}:
      on_other({==}, {==})
    case Bk.Term.Let{_, _, _}:
      on_other({==}, {==})
    case Bk.Term.Typ{_}:
      on_other({==}, {==})
    case Bk.Term.Min{_, _}:
      on_other({==}, {==})
    case Bk.Term.All{_, _, _}:
      on_other({==}, {==})
    case Bk.Term.Lam{_, _}:
      on_other({==}, {==})
    case Bk.Term.App{_, _, _}:
      on_other({==}, {==})
    case Bk.Term.Sig{_, _, _}:
      on_other({==}, {==})
    case Bk.Term.Tup{_, _, _}:
      on_other({==}, {==})
    case Bk.Term.Prj{_}:
      on_other({==}, {==})
    case Bk.Term.Enu{_}:
      on_other({==}, {==})
    case Bk.Term.Mat{_, _, _}:
      on_other({==}, {==})
    case Bk.Term.Efq{}:
      on_other({==}, {==})
    case Bk.Term.Eql{_, _, _}:
      on_other({==}, {==})
    case Bk.Term.Rfl{}:
      on_other({==}, {==})
    case Bk.Term.Rwt{_, _, _}:
      on_other({==}, {==})

def wk.walk_mat.ne.of(+x: Hp.Cx, +st0: Cr.Cir.State, st3: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +ag: A.Ag, +rest: List<&2, A.Ag>,
  +hs3: {Hp.H(x, st3, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}}) == True{} : Bool},
  +hsame03: {R.Same(st0, st3, Mc.M.walk.scr()) == True{} : Bool},
  +henx03: {Lg.St.next(st3) == Lg.St.next(st0) : U32},
  +hstat03: {Nat.is_le(R.Stat(st3), R.Stat(st0)) == True{} : Bool},
  +hwt3: {Lg.Reg(st3, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe3: {Lg.Reg(st3, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwargs3: {Lg.Reg(st3, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwn3: {Lg.Reg(st3, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr3: {Lg.Reg(st3, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +htc_cell: {Lg.St.is_cell(st3, tc) == True{} : Bool},
  +hi_m: {Hp.V.img(x, Lg.St.cells(st3), Hp.Fd(4n, Lg.St.cells(st3), tc)) == True{} : Bool},
  +et_m: {Hp.V.tm(U32.to_nat(Lg.St.next(st3)), x, Lg.St.cells(st3), Hp.Fd(4n, Lg.St.cells(st3), tc), 0n) == Some{m} : Maybe<&2, Bk.Term>},
  +hw_m: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st3)), Lg.St.cells(st3), Hp.Fd(4n, Lg.St.cells(st3), tc)), x) == True{} : Bool},
  rec_m: wk.Rec(x, rs, fs, chs, m)) ->
  Lg.Tot(Mc.M.set(Mc.R.wt(), Mc.M.f(4n, Mc.M.g(Mc.R.wt()))), st3, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
    st1 => Lg.Tot(wk.walk_loop(), st1, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Mat{k, h, m}, A.AM.walk(Hp.Cx.ds(x), m, e, Con{ag, rest}), st2), Lg.No), Lg.No):
  match st3:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s3 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +tt = {Bk.Term.Mat{k, h, m} : Bk.Term}
      +chs_f = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +b = R.Walk.budget(x, L, tt)
      +tc_m = Hp.Fd(4n, cells, tc)
      +hnr3 = wk.fix_nregs(x, s3, wk.h_fix(x, s3, L, rs, fs, chs_f, hs3))
      +hlt = Equal.trans(Bool, Nat.is_lt(Mc.R.wt(), Lg.St.nregs(s3)), Nat.is_lt(Mc.R.wt(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wt(), z), Lg.St.nregs(s3), Mc.Mach.regs(), hnr3), {==})
      +s4 = Lg.St.set(s3, Mc.R.wt(), tc_m)
      +hsz = wk.fromT(Nat.is_le(Nat.mul(2n, Pg.Term.size(m)), Nat.mul(2n, Pg.Term.size(tt))),
        wk.nat_mul_le_r(2n, Pg.Term.size(m), Pg.Term.size(tt),
          N.le_plus(1n, Pg.Term.size(m), Nat.add(Pg.Term.size(h), Pg.Term.size(m)), N.le_add_l(Pg.Term.size(h), Pg.Term.size(m)))))
      +hlen = wk.fromT(Nat.is_le(List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), 0n)),
        N.le_rw_r(List.length(&2, U32, L), List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), 0n),
          Equal.sym(Nat, Nat.add(List.length(&2, U32, L), 0n), List.length(&2, U32, L), N.add_zero(List.length(&2, U32, L))),
          N.le_refl(List.length(&2, U32, L))))
      wk.tot_set(Mc.R.wt(), Mc.M.f(4n, Mc.M.g(Mc.R.wt())), s3, b,
        st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), m, e, Con{ag, rest}), st2), Lg.No),
        Lg.No, tc_m, wk.eval_field(4n, Mc.M.g(Mc.R.wt()), s3, tc, hwt3, htc_cell), hlt,
        wk.walk_tot_step(x, st0, s4, L, L, rs, fs, chs, tt, m, 0n, A.AM.walk(Hp.Cx.ds(x), m, e, Con{ag, rest}),
          wk.same_trans(st0, s3, s4, Mc.M.walk.scr(), hsame03, wk.same_set(s3, Mc.R.wt(), tc_m, Mc.M.walk.scr(), {==})),
          hlen, wk.hw_same_next(st0, s4, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), 0n), henx03), hstat03, hsz,
          rec_m(s4, L, tc_m, ce, e, ca, Con{ag, rest},
            Hp.h.set(x, s3, L, rs, fs, chs_f, Mc.R.wt(), tc_m, hs3, {==}),
            wk.reg_set_same(s3, Mc.R.wt(), tc_m, hlt),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wenv()), Lg.Reg(s3, Mc.R.wenv()), Some{ce}, wk.reg_set_ne(s3, Mc.R.wt(), tc_m, Mc.R.wenv(), hlt, {==}), hwe3),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wargs()), Lg.Reg(s3, Mc.R.wargs()), Some{ca}, wk.reg_set_ne(s3, Mc.R.wt(), tc_m, Mc.R.wargs(), hlt, {==}), hwargs3),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wn()), Lg.Reg(s3, Mc.R.wn()), Some{U32.from_nat(List.length(&2, A.Ag, e))}, wk.reg_set_ne(s3, Mc.R.wt(), tc_m, Mc.R.wn(), hlt, {==}), hwn3),
            Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wres()), Lg.Reg(s3, Mc.R.wres()), Some{0}, wk.reg_set_ne(s3, Mc.R.wt(), tc_m, Mc.R.wres(), hlt, {==}), hwr3),
            hi_m, wk.v_is_of(Hp.V.at(x, s4, tc_m, 0n), m, et_m), hw_m)))

def wk.walk_mat.ne.u(+x: Hp.Cx, +st0: Cr.Cir.State, +st3: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +ag: A.Ag, +rest: List<&2, A.Ag>,
  +hs3: {Hp.H(x, st3, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}}) == True{} : Bool},
  +hsame03: {R.Same(st0, st3, Mc.M.walk.scr()) == True{} : Bool},
  +henx03: {Lg.St.next(st3) == Lg.St.next(st0) : U32},
  +hstat03: {Nat.is_le(R.Stat(st3), R.Stat(st0)) == True{} : Bool},
  +hwt3: {Lg.Reg(st3, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe3: {Lg.Reg(st3, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwargs3: {Lg.Reg(st3, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwn3: {Lg.Reg(st3, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr3: {Lg.Reg(st3, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +htc_cell: {Lg.St.is_cell(st3, tc) == True{} : Bool},
  hc_m: {Hp.V.img(x, Lg.St.cells(st3), Hp.Fd(4n, Lg.St.cells(st3), tc)) == True{} : Bool} &
    {Hp.V.tm(U32.to_nat(Lg.St.next(st3)), x, Lg.St.cells(st3), Hp.Fd(4n, Lg.St.cells(st3), tc), 0n) == Some{m} : Maybe<&2, Bk.Term>} &
    {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st3)), Lg.St.cells(st3), Hp.Fd(4n, Lg.St.cells(st3), tc)), x) == True{} : Bool},
  rec_m: wk.Rec(x, rs, fs, chs, m)) ->
  Lg.Tot(Mc.M.set(Mc.R.wt(), Mc.M.f(4n, Mc.M.g(Mc.R.wt()))), st3, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
    st1 => Lg.Tot(wk.walk_loop(), st1, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Mat{k, h, m}, A.AM.walk(Hp.Cx.ds(x), m, e, Con{ag, rest}), st2), Lg.No), Lg.No):
  match hc_m:
    case (+hi_m, (+et_m, hw_m)):
      wk.walk_mat.ne.of(x, st0, st3, L, rs, fs, chs, tc, k, h, m, ce, e, ca, ag, rest,
        hs3, hsame03, henx03, hstat03, hwt3, hwe3, hwargs3, hwn3, hwr3, htc_cell, hi_m, et_m, hw_m, rec_m)

def wk.walk_mat.ne(+x: Hp.Cx, +st0: Cr.Cir.State, +st3: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +ca: U32,
  +ag: A.Ag, +rest: List<&2, A.Ag>,
  +hs3: {Hp.H(x, st3, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}}) == True{} : Bool},
  +hsame03: {R.Same(st0, st3, Mc.M.walk.scr()) == True{} : Bool},
  +henx03: {Lg.St.next(st3) == Lg.St.next(st0) : U32},
  +hstat03: {Nat.is_le(R.Stat(st3), R.Stat(st0)) == True{} : Bool},
  +hwt3: {Lg.Reg(st3, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe3: {Lg.Reg(st3, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwargs3: {Lg.Reg(st3, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwn3: {Lg.Reg(st3, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr3: {Lg.Reg(st3, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +himg3: {Hp.V.img(x, Lg.St.cells(st3), tc) == True{} : Bool},
  +hat3: {Hp.V.is(Hp.V.at(x, st3, tc, 0n), Bk.Term.Mat{k, h, m}) == True{} : Bool},
  +hwin3: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st3)), Lg.St.cells(st3), tc), x) == True{} : Bool},
  rec_m: wk.Rec(x, rs, fs, chs, m)) ->
  Lg.Tot(Mc.M.set(Mc.R.wt(), Mc.M.f(4n, Mc.M.g(Mc.R.wt()))), st3, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
    st1 => Lg.Tot(wk.walk_loop(), st1, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Mat{k, h, m}, A.AM.walk(Hp.Cx.ds(x), m, e, Con{ag, rest}), st2), Lg.No), Lg.No):
  +tt = {Bk.Term.Mat{k, h, m} : Bk.Term}
  +hfix = wk.h_fix(x, st3, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}}, hs3)
  +et = wk.v_is_some(Hp.V.at(x, st3, tc, 0n), tt, hat3)
  +htg = Hp.view.tag(U32.to_nat(Lg.St.next(st3)), x, Lg.St.cells(st3), tc, 0n, tt, et)
  +hm4 = {(%Equal.sym(U32, Hp.Tg(Lg.St.cells(st3), tc), Mc.T.mat(), htg) :
    {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool} {==}) :
    {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(st3), tc)), 4)) == False{} : Bool}}
  wk.walk_mat.ne.u(x, st0, st3, L, rs, fs, chs, tc, k, h, m, ce, e, ca, ag, rest,
    hs3, hsame03, henx03, hstat03, hwt3, hwe3, hwargs3, hwn3, hwr3, wk.fix_is_cell_img(x, st3, tc, hfix, himg3),
    wk.img_child_4(U32.to_nat(Lg.St.next(st3)), x, Lg.St.cells(st3), tc, tt, m, wk.imgok_im_ge(x, Lg.St.cells(st3), wk.fix_imgok(x, st3, hfix)), himg3, et, hwin3, hm4, {==}),
    rec_m)

def wk.walk_mat.eq3(+x: Hp.Cx, +st0: Cr.Cir.State, st5: Cr.Cir.State, +L: List<&2, U32>, +L5: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +tc: U32, +tc_h: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +ce: U32, +e: List<&2, A.Ag>, +ca_nxt: U32, +rest: List<&2, A.Ag>,
  +hs5: {Hp.H(x, st5, L5, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca_nxt, rest}, chs}}) == True{} : Bool},
  +hsame05: {R.Same(st0, st5, Mc.M.walk.scr()) == True{} : Bool},
  +hlen05: {Nat.is_le(List.length(&2, U32, L5), List.length(&2, U32, L)) == True{} : Bool},
  +henx05: {Lg.St.next(st5) == Lg.St.next(st0) : U32},
  +hstat05: {Nat.is_le(R.Stat(st5), R.Stat(st0)) == True{} : Bool},
  +hwt5: {Lg.Reg(st5, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe5: {Lg.Reg(st5, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwargs5: {Lg.Reg(st5, Mc.R.wargs()) == Some{ca_nxt} : Maybe<&2, U32>},
  +hwn5: {Lg.Reg(st5, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr5: {Lg.Reg(st5, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +htc_cell: {Lg.St.is_cell(st5, tc) == True{} : Bool},
  +efd_tc: {Hp.Fd(3n, Lg.St.cells(st5), tc) == tc_h : U32},
  +hi5: {Hp.V.img(x, Lg.St.cells(st5), tc_h) == True{} : Bool},
  +eat5: {Hp.V.at(x, st5, tc_h, 0n) == Some{h} : Maybe<&2, Bk.Term>},
  +hwin5: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st5)), Lg.St.cells(st5), tc_h), x) == True{} : Bool},
  rec_h: wk.Rec(x, rs, fs, chs, h)) ->
  Lg.Tot(Mc.M.do([Mc.M.set(Mc.R.wt(), Mc.M.f(3n, Mc.M.g(Mc.R.wt())))]),
    st5, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
    st1 => Lg.Tot(wk.walk_loop(), st1, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Mat{k, h, m}, A.AM.walk(Hp.Cx.ds(x), h, e, rest), st2), Lg.No), Lg.No):
  match st5:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s5 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +tt = {Bk.Term.Mat{k, h, m} : Bk.Term}
      +chs_n = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca_nxt, rest}, chs}} : List<&2, Hp.Ch>}
      +b = R.Walk.budget(x, L, tt)
      +hnr5 = wk.fix_nregs(x, s5, wk.h_fix(x, s5, L5, rs, fs, chs_n, hs5))
      +hlt = Equal.trans(Bool, Nat.is_lt(Mc.R.wt(), Lg.St.nregs(s5)), Nat.is_lt(Mc.R.wt(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wt(), z), Lg.St.nregs(s5), Mc.Mach.regs(), hnr5), {==})
      +hev = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(3n, Mc.M.g(Mc.R.wt())), s5), Some{Hp.Fd(3n, cells, tc)}, Some{tc_h},
        wk.eval_field(3n, Mc.M.g(Mc.R.wt()), s5, tc, hwt5, htc_cell), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(3n, cells, tc), tc_h, efd_tc))
      +s6 = Lg.St.set(s5, Mc.R.wt(), tc_h)
      +hsz = wk.fromT(Nat.is_le(Nat.mul(2n, Pg.Term.size(h)), Nat.mul(2n, Pg.Term.size(tt))),
        wk.nat_mul_le_r(2n, Pg.Term.size(h), Pg.Term.size(tt),
          N.le_plus(1n, Pg.Term.size(h), Nat.add(Pg.Term.size(h), Pg.Term.size(m)), wk.nat_le_add_r(Pg.Term.size(h), Pg.Term.size(m)))))
      +hlen = wk.fromT(Nat.is_le(List.length(&2, U32, L5), Nat.add(List.length(&2, U32, L), 0n)),
        N.le_rw_r(List.length(&2, U32, L5), List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), 0n),
          Equal.sym(Nat, Nat.add(List.length(&2, U32, L), 0n), List.length(&2, U32, L), N.add_zero(List.length(&2, U32, L))),
          wk.le_of_eq(List.length(&2, U32, L5), List.length(&2, U32, L), hlen05)))
      wk.tot_set_seq(Mc.R.wt(), Mc.M.f(3n, Mc.M.g(Mc.R.wt())), Cr.Cir.Stmt.nop{}, s5, b,
        st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), h, e, rest), st2), Lg.No),
        Lg.No, tc_h, hev, hlt,
        wk.tot_nop(s6, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), h, e, rest), st2), Lg.No), Lg.No,
          wk.walk_tot_step(x, st0, s6, L, L5, rs, fs, chs, tt, h, 0n, A.AM.walk(Hp.Cx.ds(x), h, e, rest),
            wk.same_trans(st0, s5, s6, Mc.M.walk.scr(), hsame05, wk.same_set(s5, Mc.R.wt(), tc_h, Mc.M.walk.scr(), {==})),
            hlen, wk.hw_same_next(st0, s6, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), 0n), henx05), hstat05, hsz,
            rec_h(s6, L5, tc_h, ce, e, ca_nxt, rest,
              Hp.h.set(x, s5, L5, rs, fs, chs_n, Mc.R.wt(), tc_h, hs5, {==}),
              wk.reg_set_same(s5, Mc.R.wt(), tc_h, hlt),
              Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.wenv()), Lg.Reg(s5, Mc.R.wenv()), Some{ce}, wk.reg_set_ne(s5, Mc.R.wt(), tc_h, Mc.R.wenv(), hlt, {==}), hwe5),
              Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.wargs()), Lg.Reg(s5, Mc.R.wargs()), Some{ca_nxt}, wk.reg_set_ne(s5, Mc.R.wt(), tc_h, Mc.R.wargs(), hlt, {==}), hwargs5),
              Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.wn()), Lg.Reg(s5, Mc.R.wn()), Some{U32.from_nat(List.length(&2, A.Ag, e))}, wk.reg_set_ne(s5, Mc.R.wt(), tc_h, Mc.R.wn(), hlt, {==}), hwn5),
              Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.wres()), Lg.Reg(s5, Mc.R.wres()), Some{0}, wk.reg_set_ne(s5, Mc.R.wt(), tc_h, Mc.R.wres(), hlt, {==}), hwr5),
              hi5, wk.v_is_of(Hp.V.at(x, s6, tc_h, 0n), h, eat5), hwin5))))

def wk.walk_mat.eq3.u(+x: Hp.Cx, +st0: Cr.Cir.State, +st5: Cr.Cir.State, +L: List<&2, U32>, +L5: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +tc: U32, +tc_h: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +ce: U32, +e: List<&2, A.Ag>, +ca_nxt: U32, +rest: List<&2, A.Ag>,
  +hs5: {Hp.H(x, st5, L5, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca_nxt, rest}, chs}}) == True{} : Bool},
  +hsame05: {R.Same(st0, st5, Mc.M.walk.scr()) == True{} : Bool},
  +hlen05: {Nat.is_le(List.length(&2, U32, L5), List.length(&2, U32, L)) == True{} : Bool},
  +henx05: {Lg.St.next(st5) == Lg.St.next(st0) : U32},
  +hstat05: {Nat.is_le(R.Stat(st5), R.Stat(st0)) == True{} : Bool},
  +hwt5: {Lg.Reg(st5, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe5: {Lg.Reg(st5, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwargs5: {Lg.Reg(st5, Mc.R.wargs()) == Some{ca_nxt} : Maybe<&2, U32>},
  +hwn5: {Lg.Reg(st5, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr5: {Lg.Reg(st5, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +htc_cell: {Lg.St.is_cell(st5, tc) == True{} : Bool},
  +efd_tc: {Hp.Fd(3n, Lg.St.cells(st5), tc) == tc_h : U32},
  hkeep: {Hp.V.img(x, Lg.St.cells(st5), tc_h) == True{} : Bool} &
    {Hp.V.at(x, st5, tc_h, 0n) == Some{h} : Maybe<&2, Bk.Term>} &
    {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st5)), Lg.St.cells(st5), tc_h), x) == True{} : Bool},
  rec_h: wk.Rec(x, rs, fs, chs, h)) ->
  Lg.Tot(Mc.M.do([Mc.M.set(Mc.R.wt(), Mc.M.f(3n, Mc.M.g(Mc.R.wt())))]),
    st5, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
    st1 => Lg.Tot(wk.walk_loop(), st1, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Mat{k, h, m}, A.AM.walk(Hp.Cx.ds(x), h, e, rest), st2), Lg.No), Lg.No):
  match hkeep:
    case (+hi5, (+eat5, hwin5)):
      wk.walk_mat.eq3(x, st0, st5, L, L5, rs, fs, chs, tc, tc_h, k, h, m, ce, e, ca_nxt, rest,
        hs5, hsame05, hlen05, henx05, hstat05, hwt5, hwe5, hwargs5, hwn5, hwr5, htc_cell, efd_tc, hi5, eat5, hwin5, rec_h)

def wk.walk_mat.eq2.u(+x: Hp.Cx, +st0: Cr.Cir.State, +st4: Cr.Cir.State, +st5: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +tc: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +rest: List<&2, A.Ag>,
  +hfix4: {Hp.Fix(x, st4) == True{} : Bool},
  +hsame04: {R.Same(st0, st4, Mc.M.walk.scr()) == True{} : Bool},
  +henx04: {Lg.St.next(st4) == Lg.St.next(st0) : U32},
  +hstat04: {Nat.is_le(R.Stat(st4), R.Stat(st0)) == True{} : Bool},
  +hwt4: {Lg.Reg(st4, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe4: {Lg.Reg(st4, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwargs4: {Lg.Reg(st4, Mc.R.wargs()) == Some{Hp.Fd(1n, Lg.St.cells(st4), ca)} : Maybe<&2, U32>},
  +hwn4: {Lg.Reg(st4, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr4: {Lg.Reg(st4, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +himg4: {Hp.V.img(x, Lg.St.cells(st4), tc) == True{} : Bool},
  +et4: {Hp.V.at(x, st4, tc, 0n) == Some{Bk.Term.Mat{k, h, m}} : Maybe<&2, Bk.Term>},
  +hwin4: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st4)), Lg.St.cells(st4), tc), x) == True{} : Bool},
  +hi_h: {Hp.V.img(x, Lg.St.cells(st4), Hp.Fd(3n, Lg.St.cells(st4), tc)) == True{} : Bool},
  +et_h: {Hp.V.at(x, st4, Hp.Fd(3n, Lg.St.cells(st4), tc), 0n) == Some{h} : Maybe<&2, Bk.Term>},
  +hw_h: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st4)), Lg.St.cells(st4), Hp.Fd(3n, Lg.St.cells(st4), tc)), x) == True{} : Bool},
  p: &L5:List<&2, U32> -> {Hp.H(x, st5, L5, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st4), ca), rest}, Con{Hp.Ch{ce, e}, chs}}) &&
    R.Kept(st4, st5, L5, Mc.M.release.arg.scr()) && R.Shrunk(L5, L) &&
    U32.is_eq(Lg.St.next(st5), Lg.St.next(st4)) && Nat.is_le(R.Stat(st5), R.Stat(st4)) &&
    I.ImgOK.agree(x, Lg.St.cells(st4), Lg.St.cells(st5)) == True{} : Bool},
  rec_h: wk.Rec(x, rs, fs, chs, h)) ->
  Lg.Tot(Mc.M.do([Mc.M.set(Mc.R.wt(), Mc.M.f(3n, Mc.M.g(Mc.R.wt())))]),
    st5, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
    st1 => Lg.Tot(wk.walk_loop(), st1, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Mat{k, h, m}, A.AM.walk(Hp.Cx.ds(x), h, e, rest), st2), Lg.No), Lg.No):
  match p:
    case (+L5, hrel):
      +ca_nxt = Hp.Fd(1n, Lg.St.cells(st4), ca)
      +tc_h = Hp.Fd(3n, Lg.St.cells(st4), tc)
      +a1 = K.bool.and_l(Hp.H(x, st5, L5, rs, fs, Con{Hp.Ch{ca_nxt, rest}, Con{Hp.Ch{ce, e}, chs}}) &&
        R.Kept(st4, st5, L5, Mc.M.release.arg.scr()) && R.Shrunk(L5, L) &&
        U32.is_eq(Lg.St.next(st5), Lg.St.next(st4)) && Nat.is_le(R.Stat(st5), R.Stat(st4)),
        I.ImgOK.agree(x, Lg.St.cells(st4), Lg.St.cells(st5)), hrel)
      +hag = K.bool.and_r(Hp.H(x, st5, L5, rs, fs, Con{Hp.Ch{ca_nxt, rest}, Con{Hp.Ch{ce, e}, chs}}) &&
        R.Kept(st4, st5, L5, Mc.M.release.arg.scr()) && R.Shrunk(L5, L) &&
        U32.is_eq(Lg.St.next(st5), Lg.St.next(st4)) && Nat.is_le(R.Stat(st5), R.Stat(st4)),
        I.ImgOK.agree(x, Lg.St.cells(st4), Lg.St.cells(st5)), hrel)
      +a2 = K.bool.and_l(Hp.H(x, st5, L5, rs, fs, Con{Hp.Ch{ca_nxt, rest}, Con{Hp.Ch{ce, e}, chs}}) &&
        R.Kept(st4, st5, L5, Mc.M.release.arg.scr()) && R.Shrunk(L5, L) && U32.is_eq(Lg.St.next(st5), Lg.St.next(st4)),
        Nat.is_le(R.Stat(st5), R.Stat(st4)), a1)
      +hstat45 = K.bool.and_r(Hp.H(x, st5, L5, rs, fs, Con{Hp.Ch{ca_nxt, rest}, Con{Hp.Ch{ce, e}, chs}}) &&
        R.Kept(st4, st5, L5, Mc.M.release.arg.scr()) && R.Shrunk(L5, L) && U32.is_eq(Lg.St.next(st5), Lg.St.next(st4)),
        Nat.is_le(R.Stat(st5), R.Stat(st4)), a1)
      +a3 = K.bool.and_l(Hp.H(x, st5, L5, rs, fs, Con{Hp.Ch{ca_nxt, rest}, Con{Hp.Ch{ce, e}, chs}}) &&
        R.Kept(st4, st5, L5, Mc.M.release.arg.scr()) && R.Shrunk(L5, L),
        U32.is_eq(Lg.St.next(st5), Lg.St.next(st4)), a2)
      +henx45 = wk.u32_eq_ok(Lg.St.next(st5), Lg.St.next(st4),
        K.bool.and_r(Hp.H(x, st5, L5, rs, fs, Con{Hp.Ch{ca_nxt, rest}, Con{Hp.Ch{ce, e}, chs}}) &&
          R.Kept(st4, st5, L5, Mc.M.release.arg.scr()) && R.Shrunk(L5, L),
          U32.is_eq(Lg.St.next(st5), Lg.St.next(st4)), a2))
      +a4 = K.bool.and_l(Hp.H(x, st5, L5, rs, fs, Con{Hp.Ch{ca_nxt, rest}, Con{Hp.Ch{ce, e}, chs}}) &&
        R.Kept(st4, st5, L5, Mc.M.release.arg.scr()), R.Shrunk(L5, L), a3)
      +hshr = K.bool.and_r(Hp.H(x, st5, L5, rs, fs, Con{Hp.Ch{ca_nxt, rest}, Con{Hp.Ch{ce, e}, chs}}) &&
        R.Kept(st4, st5, L5, Mc.M.release.arg.scr()), R.Shrunk(L5, L), a3)
      +hs5_sw = K.bool.and_l(Hp.H(x, st5, L5, rs, fs, Con{Hp.Ch{ca_nxt, rest}, Con{Hp.Ch{ce, e}, chs}}),
        R.Kept(st4, st5, L5, Mc.M.release.arg.scr()), a4)
      +hkept = K.bool.and_r(Hp.H(x, st5, L5, rs, fs, Con{Hp.Ch{ca_nxt, rest}, Con{Hp.Ch{ce, e}, chs}}),
        R.Kept(st4, st5, L5, Mc.M.release.arg.scr()), a4)
      +hsame45_r = K.bool.and_r(Hp.Agree(L5, Lg.St.cells(st4), Lg.St.cells(st5)), R.Same(st4, st5, Mc.M.release.arg.scr()), hkept)
      +hs5 = Hp.h.chs_swap(x, st5, L5, rs, fs, [], Hp.Ch{ca_nxt, rest}, Hp.Ch{ce, e}, chs, hs5_sw)
      +hsame45 = wk.same_wk(st4, st5, Mc.M.release.arg.scr(), Mc.M.walk.scr(), {==}, hsame45_r)
      +himg_tc5 = wk.img_same_tc(x, st4, st5, tc, Bk.Term.Mat{k, h, m}, hfix4, hag, et4, hwin4)
      +htc_img5 = wk.v_img_agree(x, Lg.St.cells(st4), Lg.St.cells(st5), tc, himg4, wk.v_same_f0(Lg.St.cells(st4), Lg.St.cells(st5), tc, himg_tc5))
      +hnx_le = wk.u32_le_of_nat(Lg.St.next(st4), Lg.St.next(st5),
        N.le_rw_r(U32.to_nat(Lg.St.next(st4)), U32.to_nat(Lg.St.next(st4)), U32.to_nat(Lg.St.next(st5)),
          Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(st4), Lg.St.next(st5), Equal.sym(U32, Lg.St.next(st5), Lg.St.next(st4), henx45)),
          N.le_refl(U32.to_nat(Lg.St.next(st4)))))
      wk.walk_mat.eq3.u(x, st0, st5, L, L5, rs, fs, chs, tc, tc_h, k, h, m, ce, e, ca_nxt, rest,
        hs5, wk.same_trans(st0, st4, st5, Mc.M.walk.scr(), hsame04, hsame45),
        K.bool.and_r(R.Live.sub(L5, L), Nat.is_le(List.length(&2, U32, L5), List.length(&2, U32, L)), hshr),
        Equal.trans(U32, Lg.St.next(st5), Lg.St.next(st4), Lg.St.next(st0), henx45, henx04),
        wk.nat_le_trans(R.Stat(st5), R.Stat(st4), R.Stat(st0), hstat45, hstat04),
        Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.wt()), Lg.Reg(st4, Mc.R.wt()), Some{tc}, wk.same_reg(st4, st5, Mc.M.release.arg.scr(), Mc.R.wt(), hsame45_r, {==}), hwt4),
        Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.wenv()), Lg.Reg(st4, Mc.R.wenv()), Some{ce}, wk.same_reg(st4, st5, Mc.M.release.arg.scr(), Mc.R.wenv(), hsame45_r, {==}), hwe4),
        Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.wargs()), Lg.Reg(st4, Mc.R.wargs()), Some{ca_nxt}, wk.same_reg(st4, st5, Mc.M.release.arg.scr(), Mc.R.wargs(), hsame45_r, {==}), hwargs4),
        Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.wn()), Lg.Reg(st4, Mc.R.wn()), Some{U32.from_nat(List.length(&2, A.Ag, e))}, wk.same_reg(st4, st5, Mc.M.release.arg.scr(), Mc.R.wn(), hsame45_r, {==}), hwn4),
        Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.wres()), Lg.Reg(st4, Mc.R.wres()), Some{0}, wk.same_reg(st4, st5, Mc.M.release.arg.scr(), Mc.R.wres(), hsame45_r, {==}), hwr4),
        wk.fix_is_cell_img(x, st5, tc, wk.h_fix(x, st5, L5, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca_nxt, rest}, chs}}, hs5), htc_img5),
        wk.v_same_f3(Lg.St.cells(st4), Lg.St.cells(st5), tc, himg_tc5),
        wk.img_keep(x, st4, st5, tc_h, h, wk.imgok_im_ge(x, Lg.St.cells(st4), wk.fix_imgok(x, st4, hfix4)),
          wk.fix_im_le_cap(x, st4, hfix4), hnx_le, hag, hi_h, et_h, hw_h),
        rec_h)

def wk.walk_mat.eq2(+x: Hp.Cx, +st0: Cr.Cir.State, +st4: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +ag: A.Ag, +rest: List<&2, A.Ag>,
  +hs4: {Hp.H(x, st4, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}}) == True{} : Bool},
  +hsame04: {R.Same(st0, st4, Mc.M.walk.scr()) == True{} : Bool},
  +henx04: {Lg.St.next(st4) == Lg.St.next(st0) : U32},
  +hstat04: {Nat.is_le(R.Stat(st4), R.Stat(st0)) == True{} : Bool},
  +hwt4: {Lg.Reg(st4, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe4: {Lg.Reg(st4, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwargs4: {Lg.Reg(st4, Mc.R.wargs()) == Some{Hp.Fd(1n, Lg.St.cells(st4), ca)} : Maybe<&2, U32>},
  +hwa4: {Lg.Reg(st4, Mc.R.wa()) == Some{ca} : Maybe<&2, U32>},
  +hwn4: {Lg.Reg(st4, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr4: {Lg.Reg(st4, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +himg4: {Hp.V.img(x, Lg.St.cells(st4), tc) == True{} : Bool},
  +et4: {Hp.V.at(x, st4, tc, 0n) == Some{Bk.Term.Mat{k, h, m}} : Maybe<&2, Bk.Term>},
  +hwin4: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st4)), Lg.St.cells(st4), tc), x) == True{} : Bool},
  hc_h: {Hp.V.img(x, Lg.St.cells(st4), Hp.Fd(3n, Lg.St.cells(st4), tc)) == True{} : Bool} &
    {Hp.V.at(x, st4, Hp.Fd(3n, Lg.St.cells(st4), tc), 0n) == Some{h} : Maybe<&2, Bk.Term>} &
    {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st4)), Lg.St.cells(st4), Hp.Fd(3n, Lg.St.cells(st4), tc)), x) == True{} : Bool},
  rec_h: wk.Rec(x, rs, fs, chs, h)) ->
  Lg.Tot(Mc.M.do([Mc.M.release.arg(Mc.R.wa()), Mc.M.set(Mc.R.wt(), Mc.M.f(3n, Mc.M.g(Mc.R.wt())))]),
    st4, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
    st1 => Lg.Tot(wk.walk_loop(), st1, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Mat{k, h, m}, A.AM.walk(Hp.Cx.ds(x), h, e, rest), st2), Lg.No), Lg.No):
  match hc_h:
    case (+hi_h, (+et_h, hw_h)):
      +tt = {Bk.Term.Mat{k, h, m} : Bk.Term}
      +b = R.Walk.budget(x, L, tt)
      +hfix4 = wk.h_fix(x, st4, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}}, hs4)
      +hs4_sw = Hp.h.chs_swap(x, st4, L, rs, fs, [], Hp.Ch{ce, e}, Hp.Ch{ca, Con{ag, rest}}, chs, hs4)
      Lg.tot.seq(Mc.M.release.arg(Mc.R.wa()), Mc.M.do([Mc.M.set(Mc.R.wt(), Mc.M.f(3n, Mc.M.g(Mc.R.wt())))]), st4, b,
        st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), h, e, rest), st2), Lg.No), Lg.No,
        Lg.tot.wk(Mc.M.release.arg(Mc.R.wa()), st4, 0n, b,
          st5 => &L5:List<&2, U32> -> {Hp.H(x, st5, L5, rs, fs, Con{Hp.Ch{Hp.Fd(1n, Lg.St.cells(st4), ca), rest}, Con{Hp.Ch{ce, e}, chs}}) &&
            R.Kept(st4, st5, L5, Mc.M.release.arg.scr()) && R.Shrunk(L5, L) &&
            U32.is_eq(Lg.St.next(st5), Lg.St.next(st4)) && Nat.is_le(R.Stat(st5), R.Stat(st4)) &&
            I.ImgOK.agree(x, Lg.St.cells(st4), Lg.St.cells(st5)) == True{} : Bool},
          st5 => Lg.Tot(Mc.M.do([Mc.M.set(Mc.R.wt(), Mc.M.f(3n, Mc.M.g(Mc.R.wt())))]), st5, b,
            st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), h, e, rest), st2), Lg.No), Lg.No),
          Lg.No, Lg.No, wk.fromT(Nat.is_le(0n, b), N.le_zero(b)),
          st5 => p => wk.walk_mat.eq2.u(x, st0, st4, st5, L, rs, fs, chs, tc, k, h, m, ce, e, ca, rest,
            hfix4, hsame04, henx04, hstat04, hwt4, hwe4, hwargs4, hwn4, hwr4, himg4, et4, hwin4, hi_h, et_h, hw_h, p, rec_h),
          _ => _ => e0 => e0,
          R.release_arg.spec(x, st4, L, rs, fs, Con{Hp.Ch{ce, e}, chs}, Mc.R.wa(), ca, ag, rest, hs4_sw, hwa4, {==})))

def wk.walk_mat.eq1(+x: Hp.Cx, +st0: Cr.Cir.State, st3: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +ag: A.Ag, +rest: List<&2, A.Ag>,
  +hs3: {Hp.H(x, st3, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}}) == True{} : Bool},
  +hsame03: {R.Same(st0, st3, Mc.M.walk.scr()) == True{} : Bool},
  +henx03: {Lg.St.next(st3) == Lg.St.next(st0) : U32},
  +hstat03: {Nat.is_le(R.Stat(st3), R.Stat(st0)) == True{} : Bool},
  +hwt3: {Lg.Reg(st3, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe3: {Lg.Reg(st3, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwa3: {Lg.Reg(st3, Mc.R.wa()) == Some{ca} : Maybe<&2, U32>},
  +hwn3: {Lg.Reg(st3, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr3: {Lg.Reg(st3, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +himg3: {Hp.V.img(x, Lg.St.cells(st3), tc) == True{} : Bool},
  +hat3: {Hp.V.is(Hp.V.at(x, st3, tc, 0n), Bk.Term.Mat{k, h, m}) == True{} : Bool},
  +hwin3: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st3)), Lg.St.cells(st3), tc), x) == True{} : Bool},
  +hca_cell: {Lg.St.is_cell(st3, ca) == True{} : Bool},
  rec_h: wk.Rec(x, rs, fs, chs, h)) ->
  Lg.Tot(Mc.M.do([Mc.M.set(Mc.R.wargs(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))), Mc.M.release.arg(Mc.R.wa()),
      Mc.M.set(Mc.R.wt(), Mc.M.f(3n, Mc.M.g(Mc.R.wt())))]),
    st3, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
    st1 => Lg.Tot(wk.walk_loop(), st1, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Mat{k, h, m}, A.AM.walk(Hp.Cx.ds(x), h, e, rest), st2), Lg.No), Lg.No):
  match st3:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s3 = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +tt = {Bk.Term.Mat{k, h, m} : Bk.Term}
      +chs_f = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
      +b = R.Walk.budget(x, L, tt)
      +hfix3 = wk.h_fix(x, s3, L, rs, fs, chs_f, hs3)
      +hnr3 = wk.fix_nregs(x, s3, hfix3)
      +hlt = Equal.trans(Bool, Nat.is_lt(Mc.R.wargs(), Lg.St.nregs(s3)), Nat.is_lt(Mc.R.wargs(), Mc.Mach.regs()), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.wargs(), z), Lg.St.nregs(s3), Mc.Mach.regs(), hnr3), {==})
      +ca_nxt = Hp.Fd(1n, cells, ca)
      +s4 = Lg.St.set(s3, Mc.R.wargs(), ca_nxt)
      +et3 = wk.v_is_some(Hp.V.at(x, s3, tc, 0n), tt, hat3)
      +htg3 = Hp.view.tag(U32.to_nat(next), x, cells, tc, 0n, tt, et3)
      +hm3 = {(%Equal.sym(U32, Hp.Tg(cells, tc), Mc.T.mat(), htg3) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool} {==}) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(cells, tc)), 2)) == False{} : Bool}}
      hc_h = wk.img_child_3(U32.to_nat(next), x, cells, tc, tt, h, wk.imgok_im_ge(x, cells, wk.fix_imgok(x, s3, hfix3)), himg3, et3, hwin3, hm3, {==})
      wk.tot_set_seq(Mc.R.wargs(), Mc.M.f(1n, Mc.M.g(Mc.R.wa())),
        Mc.M.do([Mc.M.release.arg(Mc.R.wa()), Mc.M.set(Mc.R.wt(), Mc.M.f(3n, Mc.M.g(Mc.R.wt())))]),
        s3, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), h, e, rest), st2), Lg.No),
        Lg.No, ca_nxt, wk.eval_field(1n, Mc.M.g(Mc.R.wa()), s3, ca, hwa3, hca_cell), hlt,
        wk.walk_mat.eq2(x, st0, s4, L, rs, fs, chs, tc, k, h, m, ce, e, ca, ag, rest,
          Hp.h.set(x, s3, L, rs, fs, chs_f, Mc.R.wargs(), ca_nxt, hs3, {==}),
          wk.same_trans(st0, s3, s4, Mc.M.walk.scr(), hsame03, wk.same_set(s3, Mc.R.wargs(), ca_nxt, Mc.M.walk.scr(), {==})),
          henx03, hstat03,
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wt()), Lg.Reg(s3, Mc.R.wt()), Some{tc}, wk.reg_set_ne(s3, Mc.R.wargs(), ca_nxt, Mc.R.wt(), hlt, {==}), hwt3),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wenv()), Lg.Reg(s3, Mc.R.wenv()), Some{ce}, wk.reg_set_ne(s3, Mc.R.wargs(), ca_nxt, Mc.R.wenv(), hlt, {==}), hwe3),
          wk.reg_set_same(s3, Mc.R.wargs(), ca_nxt, hlt),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wa()), Lg.Reg(s3, Mc.R.wa()), Some{ca}, wk.reg_set_ne(s3, Mc.R.wargs(), ca_nxt, Mc.R.wa(), hlt, {==}), hwa3),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wn()), Lg.Reg(s3, Mc.R.wn()), Some{U32.from_nat(List.length(&2, A.Ag, e))}, wk.reg_set_ne(s3, Mc.R.wargs(), ca_nxt, Mc.R.wn(), hlt, {==}), hwn3),
          Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.wres()), Lg.Reg(s3, Mc.R.wres()), Some{0}, wk.reg_set_ne(s3, Mc.R.wargs(), ca_nxt, Mc.R.wres(), hlt, {==}), hwr3),
          himg3, et3, hwin3, hc_h, rec_h))

def wk.walk_mat.lab(+x: Hp.Cx, +st0: Cr.Cir.State, +st3: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +q: Bk.Quan, +kn: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, A.Ag>,
  +hs3: {Hp.H(x, st3, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}}, chs}}) == True{} : Bool},
  +hsame03: {R.Same(st0, st3, Mc.M.walk.scr()) == True{} : Bool},
  +henx03: {Lg.St.next(st3) == Lg.St.next(st0) : U32},
  +hstat03: {Nat.is_le(R.Stat(st3), R.Stat(st0)) == True{} : Bool},
  +hwt3: {Lg.Reg(st3, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe3: {Lg.Reg(st3, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwargs3: {Lg.Reg(st3, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwa3: {Lg.Reg(st3, Mc.R.wa()) == Some{ca} : Maybe<&2, U32>},
  +hwq3: {Lg.Reg(st3, Mc.R.wq()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hwx3: {Lg.Reg(st3, Mc.R.wx()) == Some{Hp.Fd(2n, Lg.St.cells(st3), ca)} : Maybe<&2, U32>},
  +hwn3: {Lg.Reg(st3, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr3: {Lg.Reg(st3, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +himg3: {Hp.V.img(x, Lg.St.cells(st3), tc) == True{} : Bool},
  +hat3: {Hp.V.is(Hp.V.at(x, st3, tc, 0n), Bk.Term.Mat{k, h, m}) == True{} : Bool},
  +hwin3: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st3)), Lg.St.cells(st3), tc), x) == True{} : Bool},
  +hca_cell: {Lg.St.is_cell(st3, ca) == True{} : Bool},
  +hca_held: {Hp.V.held.at(x, st3, Hp.Fd(2n, Lg.St.cells(st3), ca), 0n, Bk.Term.Lab{j}) == True{} : Bool},
  +hwx_cell: {Lg.St.is_cell(st3, Hp.Fd(2n, Lg.St.cells(st3), ca)) == True{} : Bool},
  rec_h: wk.Rec(x, rs, fs, chs, h), rec_m: wk.Rec(x, rs, fs, chs, m)) ->
  Lg.Tot(Mc.M.do([
      Mc.M.if(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.wq()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wx())), Mc.M.c(Mc.T.lab()))),
        Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.wx())), Mc.M.f(2n, Mc.M.g(Mc.R.wt()))), Mc.M.do([
          Mc.M.set(Mc.R.wargs(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))),
          Mc.M.release.arg(Mc.R.wa()),
          Mc.M.set(Mc.R.wt(), Mc.M.f(3n, Mc.M.g(Mc.R.wt())))]),
          Mc.M.set(Mc.R.wt(), Mc.M.f(4n, Mc.M.g(Mc.R.wt())))),
        Mc.M.set(Mc.R.wres(), Mc.M.c(3)))]),
    st3, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
    st1 => Lg.Tot(wk.walk_loop(), st1, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Mat{k, h, m},
        A.AM.walk.if(El.Quan.live(q), A.AM.walk.pick(Sd.Name.is_eq(j, k), A.AM.walk(Hp.Cx.ds(x), h, e, rest),
          A.AM.walk(Hp.Cx.ds(x), m, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}))), st2), Lg.No), Lg.No):
  +tt = {Bk.Term.Mat{k, h, m} : Bk.Term}
  +ag = {A.Ag{q, kn, Bk.Term.Lab{j}} : A.Ag}
  +chs_f = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{ag, rest}}, chs}} : List<&2, Hp.Ch>}
  +b = R.Walk.budget(x, L, tt)
  +wx = Hp.Fd(2n, Lg.St.cells(st3), ca)
  +hfix = wk.h_fix(x, st3, L, rs, fs, chs_f, hs3)
  +ewx = wk.v_is_some(Hp.V.at(x, st3, wx, 0n), Bk.Term.Lab{j},
    K.bool.and_l(Hp.V.is(Hp.V.at(x, st3, wx, 0n), Bk.Term.Lab{j}), Hp.V.rc(U32.to_nat(Lg.St.next(st3)), Lg.St.cells(st3), wx, 0n), hca_held))
  +htg_wx = Hp.view.tag(U32.to_nat(Lg.St.next(st3)), x, Lg.St.cells(st3), wx, 0n, Bk.Term.Lab{j}, ewx)
  +hev_tg = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wx())), Mc.M.c(Mc.T.lab())), st3),
    Some{Bool.to_u32(U32.is_eq(Hp.Tg(Lg.St.cells(st3), wx), Mc.T.lab()))}, Some{1},
    wk.eval_op(Wa.Wasm.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.wx())), Mc.M.c(Mc.T.lab()), st3, Hp.Tg(Lg.St.cells(st3), wx), Mc.T.lab(),
      wk.eval_tag(Mc.M.g(Mc.R.wx()), st3, wx, hwx3, hwx_cell), {==}),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{Bool.to_u32(U32.is_eq(z, Mc.T.lab()))}, Hp.Tg(Lg.St.cells(st3), wx), Mc.T.lab(), htg_wx))
  +hev_q = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.g(Mc.R.wq()), Mc.M.c(0)), st3),
    Some{Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))}, Some{Bool.to_u32(El.Quan.live(q))},
    wk.eval_op(Wa.Wasm.Op.ne{}, Mc.M.g(Mc.R.wq()), Mc.M.c(0), st3, Mc.Img.quan(q), 0, hwq3, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_ne(Mc.Img.quan(q), 0), El.Quan.live(q), wk.quan_live_ne(q)))
  +c_and = Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.wq()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wx())), Mc.M.c(Mc.T.lab())))
  +st_eq = Mc.M.do([Mc.M.set(Mc.R.wargs(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))), Mc.M.release.arg(Mc.R.wa()), Mc.M.set(Mc.R.wt(), Mc.M.f(3n, Mc.M.g(Mc.R.wt())))])
  +st_ne = Mc.M.set(Mc.R.wt(), Mc.M.f(4n, Mc.M.g(Mc.R.wt())))
  +st_in = Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.wx())), Mc.M.f(2n, Mc.M.g(Mc.R.wt()))), st_eq, st_ne)
  +st_el = Mc.M.set(Mc.R.wres(), Mc.M.c(3))
  K.bool.case(El.Quan.live(q),
    wk.Rec(x, rs, fs, chs, h) -> wk.Rec(x, rs, fs, chs, m) ->
    Lg.Tot(Mc.M.do([Mc.M.if(c_and, st_in, st_el)]), st3, b,
      st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt,
        A.AM.walk.if(El.Quan.live(q), A.AM.walk.pick(Sd.Name.is_eq(j, k), A.AM.walk(Hp.Cx.ds(x), h, e, rest),
          A.AM.walk(Hp.Cx.ds(x), m, e, Con{ag, rest}))), st2), Lg.No), Lg.No),
    hq => rh => rm => (
      %Equal.sym(Bool, El.Quan.live(q), True{}, hq) :
        Lg.Tot(Mc.M.do([Mc.M.if(c_and, st_in, st_el)]), st3, b,
          st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt,
            A.AM.walk.if(_, A.AM.walk.pick(Sd.Name.is_eq(j, k), A.AM.walk(Hp.Cx.ds(x), h, e, rest),
              A.AM.walk(Hp.Cx.ds(x), m, e, Con{ag, rest}))), st2), Lg.No), Lg.No)
      +hev_qt = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.g(Mc.R.wq()), Mc.M.c(0)), st3), Some{Bool.to_u32(El.Quan.live(q))}, Some{1},
        hev_q, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, El.Quan.live(q), True{}, hq))
      +hev_and = wk.eval_op(Wa.Wasm.Op.and{}, Mc.M.ne(Mc.M.g(Mc.R.wq()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wx())), Mc.M.c(Mc.T.lab())),
        st3, 1, 1, hev_qt, hev_tg)
      +et_tc = wk.v_is_some(Hp.V.at(x, st3, tc, 0n), tt, hat3)
      +heq_nm = wk.name_eq_iff(U32.to_nat(Lg.St.next(st3)), x, Lg.St.cells(st3), wx, tc, j, k, h, m, ewx, et_tc)
      +hev_nm = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.wx())), Mc.M.f(2n, Mc.M.g(Mc.R.wt()))), st3),
        Some{Bool.to_u32(U32.is_eq(Hp.Fd(2n, Lg.St.cells(st3), wx), Hp.Fd(2n, Lg.St.cells(st3), tc)))}, Some{Bool.to_u32(Sd.Name.is_eq(j, k))},
        wk.eval_op(Wa.Wasm.Op.eq{}, Mc.M.f(2n, Mc.M.g(Mc.R.wx())), Mc.M.f(2n, Mc.M.g(Mc.R.wt())), st3,
          Hp.Fd(2n, Lg.St.cells(st3), wx), Hp.Fd(2n, Lg.St.cells(st3), tc),
          wk.eval_field(2n, Mc.M.g(Mc.R.wx()), st3, wx, hwx3, hwx_cell),
          wk.eval_field(2n, Mc.M.g(Mc.R.wt()), st3, tc, hwt3, wk.fix_is_cell_img(x, st3, tc, hfix, himg3))),
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(Hp.Fd(2n, Lg.St.cells(st3), wx), Hp.Fd(2n, Lg.St.cells(st3), tc)), Sd.Name.is_eq(j, k), heq_nm))
      K.bool.case(Sd.Name.is_eq(j, k),
        wk.Rec(x, rs, fs, chs, h) -> wk.Rec(x, rs, fs, chs, m) ->
        Lg.Tot(Mc.M.do([Mc.M.if(c_and, st_in, st_el)]), st3, b,
          st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt,
            A.AM.walk.pick(Sd.Name.is_eq(j, k), A.AM.walk(Hp.Cx.ds(x), h, e, rest), A.AM.walk(Hp.Cx.ds(x), m, e, Con{ag, rest})), st2), Lg.No), Lg.No),
        hnm => rh2 => _ => (
          %Equal.sym(Bool, Sd.Name.is_eq(j, k), True{}, hnm) :
            Lg.Tot(Mc.M.do([Mc.M.if(c_and, st_in, st_el)]), st3, b,
              st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt,
                A.AM.walk.pick(_, A.AM.walk(Hp.Cx.ds(x), h, e, rest), A.AM.walk(Hp.Cx.ds(x), m, e, Con{ag, rest})), st2), Lg.No), Lg.No)
          +hev_nmt = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.wx())), Mc.M.f(2n, Mc.M.g(Mc.R.wt()))), st3),
            Some{Bool.to_u32(Sd.Name.is_eq(j, k))}, Some{1}, hev_nm, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, Sd.Name.is_eq(j, k), True{}, hnm))
          Lg.tot.seq(Mc.M.if(c_and, st_in, st_el), Cr.Cir.Stmt.nop{}, st3, b,
            st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), h, e, rest), st2), Lg.No), Lg.No,
            wk.tot_if_t(c_and, st_in, st_el, st3, b,
              st6 => Lg.Tot(Cr.Cir.Stmt.nop{}, st6, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), h, e, rest), st2), Lg.No), Lg.No),
              Lg.No, 1, hev_and, {==},
              wk.tot_if_t(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.wx())), Mc.M.f(2n, Mc.M.g(Mc.R.wt()))), st_eq, st_ne, st3, b,
                st6 => Lg.Tot(Cr.Cir.Stmt.nop{}, st6, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), h, e, rest), st2), Lg.No), Lg.No),
                Lg.No, 1, hev_nmt, {==},
                Lg.tot.wk(st_eq, st3, b, b,
                  st6 => Lg.Tot(wk.walk_loop(), st6, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), h, e, rest), st2), Lg.No),
                  st6 => Lg.Tot(Cr.Cir.Stmt.nop{}, st6, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), h, e, rest), st2), Lg.No), Lg.No),
                  Lg.No, Lg.No, wk.nat_le_refl(b),
                  st6 => t => wk.tot_nop(st6, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), h, e, rest), st2), Lg.No), Lg.No, t),
                  _ => _ => e0 => e0,
                  wk.walk_mat.eq1(x, st0, st3, L, rs, fs, chs, tc, k, h, m, ce, e, ca, ag, rest,
                    hs3, hsame03, henx03, hstat03, hwt3, hwe3, hwa3, hwn3, hwr3, himg3, hat3, hwin3, hca_cell, rh2)))))),
        hnm => _ => rm2 => (
          %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, hnm) :
            Lg.Tot(Mc.M.do([Mc.M.if(c_and, st_in, st_el)]), st3, b,
              st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt,
                A.AM.walk.pick(_, A.AM.walk(Hp.Cx.ds(x), h, e, rest), A.AM.walk(Hp.Cx.ds(x), m, e, Con{ag, rest})), st2), Lg.No), Lg.No)
          +hev_nmf = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.wx())), Mc.M.f(2n, Mc.M.g(Mc.R.wt()))), st3),
            Some{Bool.to_u32(Sd.Name.is_eq(j, k))}, Some{0}, hev_nm, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, Sd.Name.is_eq(j, k), False{}, hnm))
          Lg.tot.seq(Mc.M.if(c_and, st_in, st_el), Cr.Cir.Stmt.nop{}, st3, b,
            st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), m, e, Con{ag, rest}), st2), Lg.No), Lg.No,
            wk.tot_if_t(c_and, st_in, st_el, st3, b,
              st6 => Lg.Tot(Cr.Cir.Stmt.nop{}, st6, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), m, e, Con{ag, rest}), st2), Lg.No), Lg.No),
              Lg.No, 1, hev_and, {==},
              wk.tot_if_f(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.wx())), Mc.M.f(2n, Mc.M.g(Mc.R.wt()))), st_eq, st_ne, st3, b,
                st6 => Lg.Tot(Cr.Cir.Stmt.nop{}, st6, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), m, e, Con{ag, rest}), st2), Lg.No), Lg.No),
                Lg.No, 0, hev_nmf, {==},
                Lg.tot.wk(st_ne, st3, b, b,
                  st6 => Lg.Tot(wk.walk_loop(), st6, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), m, e, Con{ag, rest}), st2), Lg.No),
                  st6 => Lg.Tot(Cr.Cir.Stmt.nop{}, st6, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), m, e, Con{ag, rest}), st2), Lg.No), Lg.No),
                  Lg.No, Lg.No, wk.nat_le_refl(b),
                  st6 => t => wk.tot_nop(st6, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AM.walk(Hp.Cx.ds(x), m, e, Con{ag, rest}), st2), Lg.No), Lg.No, t),
                  _ => _ => e0 => e0,
                  wk.walk_mat.ne(x, st0, st3, L, rs, fs, chs, tc, k, h, m, ce, e, ca, ag, rest,
                    hs3, hsame03, henx03, hstat03, hwt3, hwe3, hwargs3, hwn3, hwr3, himg3, hat3, hwin3, rm2))))))(rh, rm)),
    hq => _ => _ => (
      %Equal.sym(Bool, El.Quan.live(q), False{}, hq) :
        Lg.Tot(Mc.M.do([Mc.M.if(c_and, st_in, st_el)]), st3, b,
          st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt,
            A.AM.walk.if(_, A.AM.walk.pick(Sd.Name.is_eq(j, k), A.AM.walk(Hp.Cx.ds(x), h, e, rest),
              A.AM.walk(Hp.Cx.ds(x), m, e, Con{ag, rest}))), st2), Lg.No), Lg.No)
      +hev_qf = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.g(Mc.R.wq()), Mc.M.c(0)), st3), Some{Bool.to_u32(El.Quan.live(q))}, Some{0},
        hev_q, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, El.Quan.live(q), False{}, hq))
      +hev_and = wk.eval_op(Wa.Wasm.Op.and{}, Mc.M.ne(Mc.M.g(Mc.R.wq()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wx())), Mc.M.c(Mc.T.lab())),
        st3, 0, 1, hev_qf, hev_tg)
      +hres = wk.res_none(x, st3, e, Con{ag, rest}, wk.fix_nregs(x, st3, hfix))
      Lg.tot.seq(Mc.M.if(c_and, st_in, st_el), Cr.Cir.Stmt.nop{}, st3, b,
        st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AW.none{}, st2), Lg.No), Lg.No,
        wk.tot_if_f(c_and, st_in, st_el, st3, b,
          st6 => Lg.Tot(Cr.Cir.Stmt.nop{}, st6, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AW.none{}, st2), Lg.No), Lg.No),
          Lg.No, 0, hev_and, {==},
          Lg.tot.wk(st_el, st3, b, b,
            st6 => Lg.Tot(wk.walk_loop(), st6, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AW.none{}, st2), Lg.No),
            st6 => Lg.Tot(Cr.Cir.Stmt.nop{}, st6, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AW.none{}, st2), Lg.No), Lg.No),
            Lg.No, Lg.No, wk.nat_le_refl(b),
            st6 => t => wk.tot_nop(st6, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AW.none{}, st2), Lg.No), Lg.No, t),
            _ => _ => e0 => e0,
            wk.set_wres_done(x, st0, st3, L, rs, fs, chs, tt, ce, e, ca, Con{ag, rest}, A.AW.none{}, 3, b,
              hs3, hsame03, henx03, hstat03, hwe3, hwargs3, hwn3, {==}, hres)))))))(rec_h, rec_m)

def wk.walk_mat.c4(+x: Hp.Cx, +st0: Cr.Cir.State, +st3: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +q: Bk.Quan, +kn: Bool, +ax: Bk.Term, +rest: List<&2, A.Ag>,
  +hs3: {Hp.H(x, st3, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, kn, ax}, rest}}, chs}}) == True{} : Bool},
  +hsame03: {R.Same(st0, st3, Mc.M.walk.scr()) == True{} : Bool},
  +henx03: {Lg.St.next(st3) == Lg.St.next(st0) : U32},
  +hstat03: {Nat.is_le(R.Stat(st3), R.Stat(st0)) == True{} : Bool},
  +hwt3: {Lg.Reg(st3, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe3: {Lg.Reg(st3, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwargs3: {Lg.Reg(st3, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwa3: {Lg.Reg(st3, Mc.R.wa()) == Some{ca} : Maybe<&2, U32>},
  +hwq3: {Lg.Reg(st3, Mc.R.wq()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hwx3: {Lg.Reg(st3, Mc.R.wx()) == Some{Hp.Fd(2n, Lg.St.cells(st3), ca)} : Maybe<&2, U32>},
  +hwn3: {Lg.Reg(st3, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr3: {Lg.Reg(st3, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +himg3: {Hp.V.img(x, Lg.St.cells(st3), tc) == True{} : Bool},
  +hat3: {Hp.V.is(Hp.V.at(x, st3, tc, 0n), Bk.Term.Mat{k, h, m}) == True{} : Bool},
  +hwin3: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st3)), Lg.St.cells(st3), tc), x) == True{} : Bool},
  +hca_cell: {Lg.St.is_cell(st3, ca) == True{} : Bool},
  +hca_held: {Hp.V.held.at(x, st3, Hp.Fd(2n, Lg.St.cells(st3), ca), 0n, ax) == True{} : Bool},
  +hwx_cell: {Lg.St.is_cell(st3, Hp.Fd(2n, Lg.St.cells(st3), ca)) == True{} : Bool},
  rec_h: wk.Rec(x, rs, fs, chs, h), rec_m: wk.Rec(x, rs, fs, chs, m)) ->
  Lg.Tot(Mc.M.do([
      Mc.M.if(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.wq()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wx())), Mc.M.c(Mc.T.lab()))),
        Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.wx())), Mc.M.f(2n, Mc.M.g(Mc.R.wt()))), Mc.M.do([
          Mc.M.set(Mc.R.wargs(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))),
          Mc.M.release.arg(Mc.R.wa()),
          Mc.M.set(Mc.R.wt(), Mc.M.f(3n, Mc.M.g(Mc.R.wt())))]),
          Mc.M.set(Mc.R.wt(), Mc.M.f(4n, Mc.M.g(Mc.R.wt())))),
        Mc.M.set(Mc.R.wres(), Mc.M.c(3)))]),
    st3, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
    st1 => Lg.Tot(wk.walk_loop(), st1, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
      st2 => wk.walk_Q(x, st0, L, rs, fs, chs, Bk.Term.Mat{k, h, m},
        A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k, h, m}, e, Con{A.Ag{q, kn, ax}, rest}), st2), Lg.No), Lg.No):
  +tt = {Bk.Term.Mat{k, h, m} : Bk.Term}
  +b = R.Walk.budget(x, L, tt)
  +c_and = Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.wq()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wx())), Mc.M.c(Mc.T.lab())))
  +st_in = Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.wx())), Mc.M.f(2n, Mc.M.g(Mc.R.wt()))),
    Mc.M.do([Mc.M.set(Mc.R.wargs(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))), Mc.M.release.arg(Mc.R.wa()), Mc.M.set(Mc.R.wt(), Mc.M.f(3n, Mc.M.g(Mc.R.wt())))]),
    Mc.M.set(Mc.R.wt(), Mc.M.f(4n, Mc.M.g(Mc.R.wt()))))
  +st_el = Mc.M.set(Mc.R.wres(), Mc.M.c(3))
  wk.case_lab(Hp.Cx.ds(x), k, h, m, e, q, kn, ax, rest,
    wk.Rec(x, rs, fs, chs, h) -> wk.Rec(x, rs, fs, chs, m) ->
    Lg.Tot(Mc.M.do([Mc.M.if(c_and, st_in, st_el)]), st3, b,
      st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt,
        A.AM.walk(Hp.Cx.ds(x), tt, e, Con{A.Ag{q, kn, ax}, rest}), st2), Lg.No), Lg.No),
    j => eq => ew => rh => rm => (
      %Equal.sym(A.AW, A.AM.walk(Hp.Cx.ds(x), tt, e, Con{A.Ag{q, kn, ax}, rest}),
        A.AM.walk.if(El.Quan.live(q), A.AM.walk.pick(Sd.Name.is_eq(j, k), A.AM.walk(Hp.Cx.ds(x), h, e, rest),
          A.AM.walk(Hp.Cx.ds(x), m, e, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}))), ew) :
        Lg.Tot(Mc.M.do([Mc.M.if(c_and, st_in, st_el)]), st3, b,
          st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, _, st2), Lg.No), Lg.No)
      +hs3_l = {(%eq : {Hp.H(x, st3, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, kn, _}, rest}}, chs}}) == True{} : Bool} hs3) :
        {Hp.H(x, st3, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, kn, Bk.Term.Lab{j}}, rest}}, chs}}) == True{} : Bool}}
      +hheld_l = {(%eq : {Hp.V.held.at(x, st3, Hp.Fd(2n, Lg.St.cells(st3), ca), 0n, _) == True{} : Bool} hca_held) :
        {Hp.V.held.at(x, st3, Hp.Fd(2n, Lg.St.cells(st3), ca), 0n, Bk.Term.Lab{j}) == True{} : Bool}}
      wk.walk_mat.lab(x, st0, st3, L, rs, fs, chs, tc, k, h, m, ce, e, ca, q, kn, j, rest,
        hs3_l, hsame03, henx03, hstat03, hwt3, hwe3, hwargs3, hwa3, hwq3, hwx3, hwn3, hwr3,
        himg3, hat3, hwin3, hca_cell, hheld_l, hwx_cell, rh, rm)),
    hnt => ew => _ => _ => (
      %Equal.sym(A.AW, A.AM.walk(Hp.Cx.ds(x), tt, e, Con{A.Ag{q, kn, ax}, rest}), A.AW.none{}, ew) :
        Lg.Tot(Mc.M.do([Mc.M.if(c_and, st_in, st_el)]), st3, b,
          st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, _, st2), Lg.No), Lg.No)
      +wx = Hp.Fd(2n, Lg.St.cells(st3), ca)
      +ewx = wk.v_is_some(Hp.V.at(x, st3, wx, 0n), ax,
        K.bool.and_l(Hp.V.is(Hp.V.at(x, st3, wx, 0n), ax), Hp.V.rc(U32.to_nat(Lg.St.next(st3)), Lg.St.cells(st3), wx, 0n), hca_held))
      +htg_wx = Hp.view.tag(U32.to_nat(Lg.St.next(st3)), x, Lg.St.cells(st3), wx, 0n, ax, ewx)
      +hev_tg = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wx())), Mc.M.c(Mc.T.lab())), st3),
        Some{Bool.to_u32(U32.is_eq(Hp.Tg(Lg.St.cells(st3), wx), Mc.T.lab()))}, Some{0},
        wk.eval_op(Wa.Wasm.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.wx())), Mc.M.c(Mc.T.lab()), st3, Hp.Tg(Lg.St.cells(st3), wx), Mc.T.lab(),
          wk.eval_tag(Mc.M.g(Mc.R.wx()), st3, wx, hwx3, hwx_cell), {==}),
        Equal.trans(Maybe<&2, U32>, Some{Bool.to_u32(U32.is_eq(Hp.Tg(Lg.St.cells(st3), wx), Mc.T.lab()))},
          Some{Bool.to_u32(U32.is_eq(Hp.V.tag(ax), Mc.T.lab()))}, Some{0},
          Equal.cong(U32, Maybe<&2, U32>, z => Some{Bool.to_u32(U32.is_eq(z, Mc.T.lab()))}, Hp.Tg(Lg.St.cells(st3), wx), Hp.V.tag(ax), htg_wx),
          Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(Hp.V.tag(ax), Mc.T.lab()), False{}, hnt)))
      +hev_q = wk.eval_op(Wa.Wasm.Op.ne{}, Mc.M.g(Mc.R.wq()), Mc.M.c(0), st3, Mc.Img.quan(q), 0, hwq3, {==})
      +hev_and = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(c_and, st3),
        Some{U32.and(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), 0)}, Some{0},
        wk.eval_op(Wa.Wasm.Op.and{}, Mc.M.ne(Mc.M.g(Mc.R.wq()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wx())), Mc.M.c(Mc.T.lab())),
          st3, Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), 0, hev_q, hev_tg),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0)), 0), 0, wk.u32_and_zero_r(U32.is_ne(Mc.Img.quan(q), 0))))
      +hnr3 = wk.fix_nregs(x, st3, wk.h_fix(x, st3, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, kn, ax}, rest}}, chs}}, hs3))
      Lg.tot.seq(Mc.M.if(c_and, st_in, st_el), Cr.Cir.Stmt.nop{}, st3, b,
        st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AW.none{}, st2), Lg.No), Lg.No,
        wk.tot_if_f(c_and, st_in, st_el, st3, b,
          st6 => Lg.Tot(Cr.Cir.Stmt.nop{}, st6, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AW.none{}, st2), Lg.No), Lg.No),
          Lg.No, 0, hev_and, {==},
          Lg.tot.wk(st_el, st3, b, b,
            st6 => Lg.Tot(wk.walk_loop(), st6, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AW.none{}, st2), Lg.No),
            st6 => Lg.Tot(Cr.Cir.Stmt.nop{}, st6, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AW.none{}, st2), Lg.No), Lg.No),
            Lg.No, Lg.No, wk.nat_le_refl(b),
            st6 => t => wk.tot_nop(st6, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st0, L, rs, fs, chs, tt, A.AW.none{}, st2), Lg.No), Lg.No, t),
            _ => _ => e0 => e0,
            wk.set_wres_done(x, st0, st3, L, rs, fs, chs, tt, ce, e, ca, Con{A.Ag{q, kn, ax}, rest}, A.AW.none{}, 3, b,
              hs3, hsame03, henx03, hstat03, hwe3, hwargs3, hwn3, {==}, wk.res_none(x, st3, e, Con{A.Ag{q, kn, ax}, rest}, hnr3)))))))(rec_h, rec_m)

def wk.walk_mat(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tc: U32, +k: List<&2, Word(8n)>, +h: Bk.Term, +m: Bk.Term,
  +ce: U32, +e: List<&2, A.Ag>, +ca: U32, xs: List<&2, A.Ag>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, xs}, chs}}) == True{} : Bool},
  +hwt: {Lg.Reg(st, Mc.R.wt()) == Some{tc} : Maybe<&2, U32>},
  +hwe: {Lg.Reg(st, Mc.R.wenv()) == Some{ce} : Maybe<&2, U32>},
  +hwa: {Lg.Reg(st, Mc.R.wargs()) == Some{ca} : Maybe<&2, U32>},
  +hwn: {Lg.Reg(st, Mc.R.wn()) == Some{U32.from_nat(List.length(&2, A.Ag, e))} : Maybe<&2, U32>},
  +hwr: {Lg.Reg(st, Mc.R.wres()) == Some{0} : Maybe<&2, U32>},
  +himg: {Hp.V.img(x, Lg.St.cells(st), tc) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, st, tc, 0n), Bk.Term.Mat{k, h, m}) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), tc), x) == True{} : Bool},
  rec_h: wk.Rec(x, rs, fs, chs, h), rec_m: wk.Rec(x, rs, fs, chs, m)) ->
  Lg.Tot(wk.walk_loop(), st, R.Walk.budget(x, L, Bk.Term.Mat{k, h, m}),
    st2 => wk.walk_Q(x, st, L, rs, fs, chs, Bk.Term.Mat{k, h, m}, A.AM.walk(Hp.Cx.ds(x), Bk.Term.Mat{k, h, m}, e, xs), st2), Lg.No):
  match xs:
    case Nil{}:
      +tt = {Bk.Term.Mat{k, h, m} : Bk.Term}
      +hfix = wk.h_fix(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, []}, chs}}, hs)
      +hnr = wk.fix_nregs(x, st, hfix)
      +hc = wk.fix_is_cell_img(x, st, tc, hfix, himg)
      +htg = Hp.view.tag(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), tc, 0n, tt, wk.v_is_some(Hp.V.at(x, st, tc, 0n), tt, hat))
      +hz = wk.chs_nil_zero(x, st, L, rs, fs, chs, ce, e, ca, hs)
      +heq = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), st),
        Some{Bool.to_u32(U32.is_eq(ca, 0))}, Some{1},
        wk.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.wargs()), Mc.M.c(0), st, ca, 0, hwa, {==}),
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(ca, 0), True{}, hz))
      +b = R.Walk.budget(x, L, tt)
      wk.loop_step(st, b, st2 => wk.walk_Q(x, st, L, rs, fs, chs, tt, A.AW.waits{}, st2), hwr,
        wk.body_mat(st, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st, L, rs, fs, chs, tt, A.AW.waits{}, st2), Lg.No),
          tc, hwt, hc, htg,
          wk.tot_if_t(Mc.M.eq(Mc.M.g(Mc.R.wargs()), Mc.M.c(0)), Mc.M.set(Mc.R.wres(), Mc.M.c(2)),
            Mc.M.do([
              Mc.M.set(Mc.R.wa(), Mc.M.g(Mc.R.wargs())),
              Mc.M.set(Mc.R.wq(), Mc.M.q(Mc.M.g(Mc.R.wa()))),
              Mc.M.set(Mc.R.wx(), Mc.M.f(2n, Mc.M.g(Mc.R.wa()))),
              Mc.M.if(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.wq()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wx())), Mc.M.c(Mc.T.lab()))),
                Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.wx())), Mc.M.f(2n, Mc.M.g(Mc.R.wt()))), Mc.M.do([
                  Mc.M.set(Mc.R.wargs(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))),
                  Mc.M.release.arg(Mc.R.wa()),
                  Mc.M.set(Mc.R.wt(), Mc.M.f(3n, Mc.M.g(Mc.R.wt())))]),
                  Mc.M.set(Mc.R.wt(), Mc.M.f(4n, Mc.M.g(Mc.R.wt())))),
                Mc.M.set(Mc.R.wres(), Mc.M.c(3)))]),
            st, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st, L, rs, fs, chs, tt, A.AW.waits{}, st2), Lg.No), Lg.No, 1, heq, {==},
            wk.set_wres_done(x, st, st, L, rs, fs, chs, tt, ce, e, ca, [], A.AW.waits{}, 2, b,
              hs, wk.same_refl(st, Mc.M.walk.scr()), {==}, wk.nat_le_refl(R.Stat(st)), hwe, hwa, hwn, {==},
              wk.res_waits(x, st, e, [], ca, hnr, hwa, hz)))))
    case Con{A.Ag{+q, +kn, +ax}, +rest}:
      +tt = {Bk.Term.Mat{k, h, m} : Bk.Term}
      +hfix = wk.h_fix(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, Con{A.Ag{q, kn, ax}, rest}}, chs}}, hs)
      +hc = wk.fix_is_cell_img(x, st, tc, hfix, himg)
      +htg = Hp.view.tag(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), tc, 0n, tt, wk.v_is_some(Hp.V.at(x, st, tc, 0n), tt, hat))
      +b = R.Walk.budget(x, L, tt)
      +w = A.AM.walk(Hp.Cx.ds(x), tt, e, Con{A.Ag{q, kn, ax}, rest})
      +mat_body = Mc.M.do([
        Mc.M.if(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.wq()), Mc.M.c(0)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.wx())), Mc.M.c(Mc.T.lab()))),
          Mc.M.if(Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.wx())), Mc.M.f(2n, Mc.M.g(Mc.R.wt()))), Mc.M.do([
            Mc.M.set(Mc.R.wargs(), Mc.M.f(1n, Mc.M.g(Mc.R.wa()))),
            Mc.M.release.arg(Mc.R.wa()),
            Mc.M.set(Mc.R.wt(), Mc.M.f(3n, Mc.M.g(Mc.R.wt())))]),
            Mc.M.set(Mc.R.wt(), Mc.M.f(4n, Mc.M.g(Mc.R.wt())))),
          Mc.M.set(Mc.R.wres(), Mc.M.c(3)))])
      wk.loop_step(st, b, st2 => wk.walk_Q(x, st, L, rs, fs, chs, tt, w, st2), hwr,
        wk.body_mat(st, b, st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st, L, rs, fs, chs, tt, w, st2), Lg.No),
          tc, hwt, hc, htg,
          wk.arg_pro(x, st, L, rs, fs, chs, tc, tt, ce, e, ca, q, kn, ax, rest, b, mat_body,
            st1 => Lg.Tot(wk.walk_loop(), st1, b, st2 => wk.walk_Q(x, st, L, rs, fs, chs, tt, w, st2), Lg.No),
            hs, hwt, hwe, hwa, hwn, hwr, himg, hat, hwin,
            s3 => hs3 => hsame03 => henx03 => hstat03 => hwt3 => hwe3 => hwargs3 => hwa3 => hwq3 => hwx3 => hwn3 => hwr3 =>
            himg3 => hat3 => hwin3 => hca_cell => _ => _ => hca_held => hwx_cell =>
              wk.walk_mat.c4(x, st, s3, L, rs, fs, chs, tc, k, h, m, ce, e, ca, q, kn, ax, rest,
                hs3, hsame03, henx03, hstat03, hwt3, hwe3, hwargs3, hwa3, hwq3, hwx3, hwn3, hwr3,
                himg3, hat3, hwin3, hca_cell, hca_held, hwx_cell, rec_h, rec_m))))

def R.walk.spec(x, st, L, rs, fs, chs, tc, tt, ca, xs, hs, hw, hb):
  ?TODO

