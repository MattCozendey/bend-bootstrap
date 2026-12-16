# compiler: layer B4, the proofs of the small routines of routines/spec.bend
# ==========================================================================
#
# One def per law (alloc, make, release, inc, push, pop, swap, one (tot.wp and
# the rewrite kit), and the heap lemmas h.node and h.arg). A body that is
# ?TODO is open.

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
# import ../am/impl.bend as AP
# import ../heap/view.bend as HpV
# import ../heap/count.bend as HpC
# import ../image/impl.bend as IP

# =============================================================================
# Section 1: Basic Bool, Nat, U32, List, Cells, State helpers
# =============================================================================

def pr.fromT(b: Bool, h: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, h)

def pr.or_fl(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      h

def pr.or_fr(a: Bool, -b: Bool, +h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      K.bool.tf({b == False{} : Bool}, h)

def pr.or_elim(a: Bool, b: Bool, -G: Type, +h: {Bool.or(a, b) == True{} : Bool},
  fa: @+ha: {a == True{} : Bool} -> G, fb: @+hb: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      fa({==})
    case False{}:
      fb(h)

def pr.not_f_inv(a: Bool, +h: {Bool.not(a) == False{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.bool.tf({False{} == True{} : Bool}, h)

def pr.some_eq(-A: Data, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, a), Some{a}, Some{b}, e)

def pr.none_ne_some(-A: Data, -G: Type, +a: A, +e: {None{} == Some{a} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%e : K.maybe.T(A, _); Unit{}))

def pr.nat_add_comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, N.add_zero(b))
    case 1n+p:
      %Equal.sym(Nat, Nat.add(p, b), Nat.add(b, p), pr.nat_add_comm(p, b)) : {1n+_ == Nat.add(b, 1n+p) : Nat}
      Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), N.add_succ_r(b, p))

def pr.nat_add_assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), pr.nat_add_assoc(p, b, c))

def pr.nat_sub_add(+a: Nat, +b: Nat, h: N.Le(a, b)) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({1n+Nat.add(p, 0n) == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, Nat.sub(q, p)), q, pr.nat_sub_add(p, q, h))

def pr.nat_sub_succ_l(+a: Nat, +b: Nat, h: N.Le(a, b)) -> {Nat.sub(1n+b, a) == 1n+Nat.sub(b, a) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({Nat.sub(0n, p) == 1n+0n : Nat}, h)
    case 1n+p 1n+q:
      pr.nat_sub_succ_l(p, q, h)

def pr.nat_lt_of_le_succ(a: Nat, b: Nat, h: N.Le(1n+a, b)) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      Empty.absurd({False{} == True{} : Bool}, h)
    case 1n+p 1n+q:
      pr.nat_lt_of_le_succ(p, q, h)

def pr.nat_le_succ_of_lt(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      K.bool.ff(N.Le(1n, 0n), h)
    case 0n 1n+q:
      N.le_zero(q)
    case 1n+p 0n:
      K.bool.ff(N.Le(2n+p, 0n), h)
    case 1n+p 1n+q:
      pr.nat_le_succ_of_lt(p, q, h)

def pr.nat_lt_le(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_lt(a, c) == True{} : Bool}:
  pr.nat_lt_of_le_succ(a, c, N.le_trans(1n+a, b, c, pr.nat_le_succ_of_lt(a, b, h1), N.toLe(b, c, h2)))

def pr.le_double_inv(a: Nat, b: Nat, h: N.Le(Nat.double(a), Nat.double(b))) -> N.Le(a, b):
  match a b:
    case 0n _:
      N.le_zero(b)
    case 1n+p 0n:
      Empty.absurd(N.Le(1n+p, 0n), h)
    case 1n+p 1n+q:
      pr.le_double_inv(p, q, h)

def pr.le_odd_even_inv(a: Nat, b: Nat, h: N.Le(1n+Nat.double(a), Nat.double(b))) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      h
    case 0n 1n+q:
      N.le_zero(q)
    case 1n+p 0n:
      Empty.absurd(N.Le(2n+p, 0n), h)
    case 1n+p 1n+q:
      pr.le_odd_even_inv(p, q, h)

# U32 comparison and arithmetic
# -----------------------------

def pr.cmp_eq_bit(ab: Bool, bb: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(ab, bb, c)) == True{} : Bool}) ->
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

def pr.cmp_eq_tail(ab: Bool, bb: Bool, c: Cmp, +h: {Cmp.is_eq(Word.cmp.fin(ab, bb, c)) == True{} : Bool}) ->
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

def pr.word_eq_ok(+n: Nat, +a: Word(n), +b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) ->
  {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +eb = pr.cmp_eq_bit(ab, bb, Word.cmp(p, at, bt), h)
          +et = pr.word_eq_ok(p, at, bt, pr.cmp_eq_tail(ab, bb, Word.cmp(p, at, bt), h))
          %eb : {WCon{ab, at} == WCon{_, bt} : Word(1n+p)}
          %et : {WCon{ab, at} == WCon{ab, _} : Word(1n+p)}
          {==}

def pr.u32_eq_ok(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{aw} U32{bw}:
      Equal.cong(Word(32n), U32, w => U32{w}, aw, bw, pr.word_eq_ok(32n, aw, bw, h))

def pr.word_cmp_refl(+n: Nat, a: Word(n)) -> {Word.cmp(n, a, a) == EQ{} : Cmp}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          %Equal.sym(Cmp, Word.cmp(p, at, at), EQ{}, pr.word_cmp_refl(p, at)) :
            {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
          {==}
        case WCon{True{}, +at}:
          %Equal.sym(Cmp, Word.cmp(p, at, at), EQ{}, pr.word_cmp_refl(p, at)) :
            {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
          {==}

def pr.u32_eq_refl(a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{w}:
      Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, w, w), EQ{}, pr.word_cmp_refl(32n, w))

def pr.cmp_lt_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: N.T(Cmp.is_lt(c))) -> N.Le(1n+x, y):
  match c:
    case LT{}:
      h
    case EQ{}:
      Empty.absurd(N.Le(1n+x, y), e)
    case GT{}:
      Empty.absurd(N.Le(1n+x, y), e)

def pr.u32_lt_nat(+a: U32, +b: U32, +e: {U32.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  pr.cmp_lt_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_lt(a, b), e))

def pr.u32_le_nat(+a: U32, +b: U32, +e: {U32.is_le(a, b) == True{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  N.rel_le(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_le(a, b), e))

def pr.cmp_le_of_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), le: N.Le(x, y)) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, h, le)))

def pr.u32_le_of_nat(+a: U32, +b: U32, le: N.Le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_le(a, b) == True{} : Bool}:
  pr.cmp_le_of_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), le)

def pr.cmp_lt_of_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), lt: N.Le(1n+x, y)) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, h), lt)))
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, h, N.weaken(x, y, lt))))

def pr.u32_lt_of_nat(+a: U32, +b: U32, lt: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) -> {U32.is_lt(a, b) == True{} : Bool}:
  pr.cmp_lt_of_nat(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), lt)

def pr.word_inc_nat(+n: Nat, w: Word(n), u: Word(n), h: N.Le(1n+Word.to_nat(n, w), Word.to_nat(n, u))) ->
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
          +ht = pr.le_double_inv(1n+Word.to_nat(p, wt), Word.to_nat(p, ut), h)
          %Equal.sym(Nat, Word.to_nat(p, Word.inc(p, wt)), 1n+Word.to_nat(p, wt), pr.word_inc_nat(p, wt, ut, ht)) :
            {Nat.double(_) == 2n+Nat.double(Word.to_nat(p, wt)) : Nat}
          {==}
        case WCon{True{}, +wt} WCon{True{}, +ut}:
          +ht = pr.le_odd_even_inv(Word.to_nat(p, wt), Word.to_nat(p, ut), h)
          %Equal.sym(Nat, Word.to_nat(p, Word.inc(p, wt)), 1n+Word.to_nat(p, wt), pr.word_inc_nat(p, wt, ut, ht)) :
            {Nat.double(_) == 2n+Nat.double(Word.to_nat(p, wt)) : Nat}
          {==}

def pr.u32_inc_nat(a: U32, b: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a b:
    case U32{w} U32{u}:
      pr.word_inc_nat(32n, w, u, h)

def pr.u32_inc_le_bound(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.is_le(U32.inc(a), b) == True{} : Bool}:
  pr.u32_le_of_nat(U32.inc(a), b,
    N.le_trans(U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), U32.to_nat(b), N.U32.inc_le(a), pr.u32_lt_nat(a, b, h)))

def pr.u32_inc_nat_of_le_lt(+a: U32, +b: U32, +c: U32,
  +h1: {U32.is_le(a, b) == True{} : Bool}, +h2: {U32.is_lt(b, c) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  +hlt = N.le_trans(1n+U32.to_nat(a), 1n+U32.to_nat(b), U32.to_nat(c),
    pr.u32_le_nat(a, b, h1), pr.u32_lt_nat(b, c, h2))
  pr.u32_inc_nat(a, c, hlt)

def pr.u32_lt_inc_of_le_lt(+a: U32, +b: U32, +c: U32,
  +h1: {U32.is_le(a, b) == True{} : Bool}, +h2: {U32.is_lt(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, U32.inc(a)) == True{} : Bool}:
  +einc = pr.u32_inc_nat_of_le_lt(a, b, c, h1, h2)
  pr.u32_lt_of_nat(a, U32.inc(a),
    N.le_rw_r(1n+U32.to_nat(a), 1n+U32.to_nat(a), U32.to_nat(U32.inc(a)),
      Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), einc), N.le_refl(1n+U32.to_nat(a))))

def pr.u32_lt_inc_of_le_cap(+a: U32, +h: {U32.is_le(a, 214748364) == True{} : Bool}) ->
  {U32.is_lt(a, U32.inc(a)) == True{} : Bool}:
  pr.u32_lt_inc_of_le_lt(a, 214748364, 214748365, h, {==})

def pr.u32_inc_nat_cap(+a: U32, +h: {U32.is_le(a, 214748364) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  pr.u32_inc_nat_of_le_lt(a, 214748364, 214748365, h, {==})

def pr.u32_ne_of_lt(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  K.bool.case(U32.is_eq(a, b), {U32.is_eq(a, b) == False{} : Bool},
    ht => (
      +e = pr.u32_eq_ok(a, b, ht)
      +h1 = pr.u32_lt_nat(a, b, h)
      Empty.absurd({U32.is_eq(a, b) == False{} : Bool},
        N.not_succ_le(U32.to_nat(a), N.le_rw_r(1n+U32.to_nat(a), U32.to_nat(b), U32.to_nat(a),
          Equal.cong(U32, Nat, z => U32.to_nat(z), b, a, Equal.sym(U32, a, b, e)), h1)))),
    hf => hf)

def pr.u32_lt_trans(+a: U32, +b: U32, +c: U32, +h1: {U32.is_lt(a, b) == True{} : Bool},
  +h2: {U32.is_lt(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  pr.u32_lt_of_nat(a, c, N.le_trans(1n+U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
    pr.u32_lt_nat(a, b, h1), N.weaken(U32.to_nat(b), U32.to_nat(c), pr.u32_lt_nat(b, c, h2))))

def pr.u32_lt_le_trans(+a: U32, +b: U32, +c: U32, +h1: {U32.is_lt(a, b) == True{} : Bool},
  +h2: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  pr.u32_lt_of_nat(a, c, N.le_trans(1n+U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
    pr.u32_lt_nat(a, b, h1), pr.u32_le_nat(b, c, h2)))

def pr.u32_le_lt_trans(+a: U32, +b: U32, +c: U32, +h1: {U32.is_le(a, b) == True{} : Bool},
  +h2: {U32.is_lt(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  pr.u32_lt_of_nat(a, c, N.le_trans(1n+U32.to_nat(a), 1n+U32.to_nat(b), U32.to_nat(c),
    pr.u32_le_nat(a, b, h1), pr.u32_lt_nat(b, c, h2)))

# Cells helpers
# -------------

def pr.cells_set_at_over(+n: Nat, +w: Word(n), m: Cr.Cir.Cells, x: Cr.Cir.Cell, y: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.set.at(n, w, Cr.Cir.Cells.set.at(n, w, m, x), y) == Cr.Cir.Cells.set.at(n, w, m, y) : Cr.Cir.Cells}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{bit, +t}:
          match bit m:
            case False{} Cr.Cir.Cells.node{lo, hi}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, hi},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, lo, x), y), Cr.Cir.Cells.set.at(p, t, lo, y),
                pr.cells_set_at_over(p, t, lo, x, y))
            case True{} Cr.Cir.Cells.node{lo, hi}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{lo, z},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, hi, x), y), Cr.Cir.Cells.set.at(p, t, hi, y),
                pr.cells_set_at_over(p, t, hi, x, y))
            case False{} Cr.Cir.Cells.none{}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, Cr.Cir.Cells.none{}},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, x), y),
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, y), pr.cells_set_at_over(p, t, Cr.Cir.Cells.none{}, x, y))
            case True{} Cr.Cir.Cells.none{}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{Cr.Cir.Cells.none{}, z},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, x), y),
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, y), pr.cells_set_at_over(p, t, Cr.Cir.Cells.none{}, x, y))
            case False{} Cr.Cir.Cells.one{_}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, Cr.Cir.Cells.none{}},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, x), y),
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, y), pr.cells_set_at_over(p, t, Cr.Cir.Cells.none{}, x, y))
            case True{} Cr.Cir.Cells.one{_}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{Cr.Cir.Cells.none{}, z},
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, x), y),
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, y), pr.cells_set_at_over(p, t, Cr.Cir.Cells.none{}, x, y))

def pr.cells_set_over(m: Cr.Cir.Cells, c: U32, x: Cr.Cir.Cell, y: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.set(Cr.Cir.Cells.set(m, c, x), c, y) == Cr.Cir.Cells.set(m, c, y) : Cr.Cir.Cells}:
  match c:
    case U32{w}:
      pr.cells_set_at_over(32n, w, m, x, y)

def pr.cells_get_set_same(+m: Cr.Cir.Cells, +c: U32, +v: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), c) == v : Cr.Cir.Cell}:
  +e1 = Lg.cells.get_set(m, c, v, c)
  +e2 = Equal.cong(Bool, Cr.Cir.Cell, z => Bool.pick(Cr.Cir.Cell, z, v, Cr.Cir.Cells.get(m, c)),
    U32.is_eq(c, c), True{}, pr.u32_eq_refl(c))
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), c),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(c, c), v, Cr.Cir.Cells.get(m, c)), v, e1, e2)

def pr.cells_get_set_ne(+m: Cr.Cir.Cells, +c: U32, +v: Cr.Cir.Cell, +j: U32, +hn: {U32.is_eq(c, j) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), j) == Cr.Cir.Cells.get(m, j) : Cr.Cir.Cell}:
  +e1 = Lg.cells.get_set(m, c, v, j)
  +e2 = Equal.cong(Bool, Cr.Cir.Cell, z => Bool.pick(Cr.Cir.Cell, z, v, Cr.Cir.Cells.get(m, j)),
    U32.is_eq(c, j), False{}, hn)
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, c, v), j),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(c, j), v, Cr.Cir.Cells.get(m, j)), Cr.Cir.Cells.get(m, j), e1, e2)

def pr.st_store_put(st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell, +k: Nat, +fv: U32) ->
  {Lg.St.store(R.Alloc.put(st, c, v), k, c, fv) == R.Alloc.put(st, c, Cr.Cir.Cell.set(k, v, fv)) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{regs, +cells, next, first, image, pages, limit, input, out, outn}:
      +eg = pr.cells_get_set_same(cells, c, v)
      +e1 = Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, c, v), c, Cr.Cir.Cell.set(k, z, fv)),
        Cr.Cir.Cells.get(Cr.Cir.Cells.set(cells, c, v), c), v, eg)
      +e2 = pr.cells_set_over(cells, c, v, Cr.Cir.Cell.set(k, v, fv))
      Equal.cong(Cr.Cir.Cells, Cr.Cir.State, z => Cr.Cir.State{regs, z, next, first, image, pages, limit, input, out, outn},
        Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, c, v), c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Cr.Cir.Cells.set(cells, c, v), c), fv)),
        Cr.Cir.Cells.set(cells, c, Cr.Cir.Cell.set(k, v, fv)),
        Equal.trans(Cr.Cir.Cells,
          Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, c, v), c, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Cr.Cir.Cells.set(cells, c, v), c), fv)),
          Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, c, v), c, Cr.Cir.Cell.set(k, v, fv)),
          Cr.Cir.Cells.set(cells, c, Cr.Cir.Cell.set(k, v, fv)), e1, e2))

def pr.put_reg(st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell, +q: Nat) ->
  {Lg.Reg(R.Alloc.put(st, c, v), q) == Lg.Reg(st, q) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.put_next(st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell) ->
  {Lg.St.next(R.Alloc.put(st, c, v)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.put_cells(st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell) ->
  {Lg.St.cells(R.Alloc.put(st, c, v)) == Cr.Cir.Cells.set(Lg.St.cells(st), c, v) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.put_is_cell(st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell, +i: U32) ->
  {Lg.St.is_cell(R.Alloc.put(st, c, v), i) == Lg.St.is_cell(st, i) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.put_input(st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell) ->
  {Lg.St.input(R.Alloc.put(st, c, v)) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.put_over(st: Cr.Cir.State, +c: U32, +v1: Cr.Cir.Cell, +v2: Cr.Cir.Cell) ->
  {R.Alloc.put(R.Alloc.put(st, c, v1), c, v2) == R.Alloc.put(st, c, v2) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      Equal.cong(Cr.Cir.Cells, Cr.Cir.State, z => Cr.Cir.State{regs, z, next, first, image, pages, limit, input, out, outn},
        Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, c, v1), c, v2), Cr.Cir.Cells.set(cells, c, v2),
        pr.cells_set_over(cells, c, v1, v2))

def pr.put_alloc_cells(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.cells(R.Make.st(st, r, v)) == Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v) : Cr.Cir.Cells}:
  K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
    {Lg.St.cells(R.Make.st(st, r, v)) == Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v) : Cr.Cir.Cells},
    ht => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, ht) :
        {Lg.St.cells(R.Alloc.put(R.Alloc.st.of(_, st, r), Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free())), v)) ==
          Cr.Cir.Cells.set(Lg.St.cells(st), Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free())), v) : Cr.Cir.Cells}
      +s0 = Lg.St.alloc(st, r, R.Alloc.pages(st))
      +e1 = pr.put_cells(s0, Lg.St.next(st), v)
      +e2 = Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, Lg.St.next(st), v),
        Lg.St.cells(s0), Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), Cr.Cir.Cell.zero()),
        Lg.cells.alloc(st, r, R.Alloc.pages(st)))
      Equal.trans(Cr.Cir.Cells, Lg.St.cells(R.Alloc.put(s0, Lg.St.next(st), v)),
        Cr.Cir.Cells.set(Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), Cr.Cir.Cell.zero()), Lg.St.next(st), v),
        Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), v),
        Equal.trans(Cr.Cir.Cells, Lg.St.cells(R.Alloc.put(s0, Lg.St.next(st), v)),
          Cr.Cir.Cells.set(Lg.St.cells(s0), Lg.St.next(st), v),
          Cr.Cir.Cells.set(Cr.Cir.Cells.set(Lg.St.cells(st), Lg.St.next(st), Cr.Cir.Cell.zero()), Lg.St.next(st), v), e1, e2),
        pr.cells_set_over(Lg.St.cells(st), Lg.St.next(st), Cr.Cir.Cell.zero(), v))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hf) :
        {Lg.St.cells(R.Alloc.put(R.Alloc.st.of(_, st, r), Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free())), v)) ==
          Cr.Cir.Cells.set(Lg.St.cells(st), Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free())), v) : Cr.Cir.Cells}
      +f = Lg.St.reg(st, Mc.R.free())
      +s2 = Lg.St.set(Lg.St.set(st, r, f), Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f))
      +e1 = Equal.cong(Cr.Cir.State, Cr.Cir.Cells, z => Lg.St.cells(z),
        R.Alloc.put(R.Alloc.put(s2, f, Cr.Cir.Cell.zero()), f, v), R.Alloc.put(s2, f, v),
        pr.put_over(s2, f, Cr.Cir.Cell.zero(), v))
      +e2 = pr.put_cells(s2, f, v)
      +e3 = Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, f, v), Lg.St.cells(s2), Lg.St.cells(st),
        Equal.trans(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(Lg.St.set(st, r, f)), Lg.St.cells(st),
          Lg.cells.set(Lg.St.set(st, r, f), Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f)), Lg.cells.set(st, r, f)))
      Equal.trans(Cr.Cir.Cells, Lg.St.cells(R.Alloc.put(R.Alloc.put(s2, f, Cr.Cir.Cell.zero()), f, v)),
        Cr.Cir.Cells.set(Lg.St.cells(s2), f, v), Cr.Cir.Cells.set(Lg.St.cells(st), f, v),
        Equal.trans(Cr.Cir.Cells, Lg.St.cells(R.Alloc.put(R.Alloc.put(s2, f, Cr.Cir.Cell.zero()), f, v)),
          Lg.St.cells(R.Alloc.put(s2, f, v)), Cr.Cir.Cells.set(Lg.St.cells(s2), f, v), e1, e2), e3)))

def pr.alloc_cells(+st: Cr.Cir.State, +r: Nat) ->
  {Lg.St.cells(R.Alloc.st(st, r)) == Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), Cr.Cir.Cell.zero()) : Cr.Cir.Cells}:
  K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
    {Lg.St.cells(R.Alloc.st(st, r)) == Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), Cr.Cir.Cell.zero()) : Cr.Cir.Cells},
    ht => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, ht) :
        {Lg.St.cells(R.Alloc.st.of(_, st, r)) == Cr.Cir.Cells.set(Lg.St.cells(st), Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free())), Cr.Cir.Cell.zero()) : Cr.Cir.Cells}
      Lg.cells.alloc(st, r, R.Alloc.pages(st))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hf) :
        {Lg.St.cells(R.Alloc.st.of(_, st, r)) == Cr.Cir.Cells.set(Lg.St.cells(st), Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free())), Cr.Cir.Cell.zero()) : Cr.Cir.Cells}
      +f = Lg.St.reg(st, Mc.R.free())
      +s2 = Lg.St.set(Lg.St.set(st, r, f), Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f))
      Equal.trans(Cr.Cir.Cells, Lg.St.cells(R.Alloc.put(s2, f, Cr.Cir.Cell.zero())),
        Cr.Cir.Cells.set(Lg.St.cells(s2), f, Cr.Cir.Cell.zero()),
        Cr.Cir.Cells.set(Lg.St.cells(st), f, Cr.Cir.Cell.zero()),
        pr.put_cells(s2, f, Cr.Cir.Cell.zero()),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, f, Cr.Cir.Cell.zero()), Lg.St.cells(s2), Lg.St.cells(st),
          Equal.trans(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(Lg.St.set(st, r, f)), Lg.St.cells(st),
            Lg.cells.set(Lg.St.set(st, r, f), Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f)), Lg.cells.set(st, r, f))))))

# =============================================================================
# Section 2: alloc.regs, make.regs, alloc.cell, release.spec
# =============================================================================

def R.alloc.regs(st, r, q, hr):
  +h12 = K.bool.and_l(Nat.is_lt(r, Lg.St.nregs(st)) && Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)),
    Bool.not(Nat.is_eq(r, Mc.R.free())), hr)
  +hnf = K.bool.not_t(Nat.is_eq(r, Mc.R.free()),
    K.bool.and_r(Nat.is_lt(r, Lg.St.nregs(st)) && Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)),
      Bool.not(Nat.is_eq(r, Mc.R.free())), hr))
  +hrlt = K.bool.and_l(Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), h12)
  +hflt = K.bool.and_r(Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), h12)
  K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
    {Lg.Reg(R.Alloc.st(st, r), q) == Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{R.Alloc.cell(st)},
      Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{R.Alloc.free(st)}, Lg.Reg(st, q))) : Maybe<&2, U32>},
    ht => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, ht) :
        {Lg.Reg(R.Alloc.st.of(_, st, r), q) == Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q),
          Some{Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free()))},
          Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q),
            Some{Bool.pick(U32, _, 0, Hp.Fd(1n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.free())))}, Lg.Reg(st, q))) : Maybe<&2, U32>}
      +ea = Lg.reg.alloc(st, r, R.Alloc.pages(st), q, hrlt)
      K.bool.case(Nat.is_eq(r, q),
        {Lg.Reg(Lg.St.alloc(st, r, R.Alloc.pages(st)), q) == Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q),
          Some{Lg.St.next(st)}, Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{0}, Lg.Reg(st, q))) : Maybe<&2, U32>},
        hrq => (
          %Equal.sym(Bool, Nat.is_eq(r, q), True{}, hrq) :
            {Lg.Reg(Lg.St.alloc(st, r, R.Alloc.pages(st)), q) == Bool.pick(Maybe<&2, U32>, _,
              Some{Lg.St.next(st)}, Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{0}, Lg.Reg(st, q))) : Maybe<&2, U32>}
          Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.alloc(st, r, R.Alloc.pages(st)), q),
            Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{Lg.St.next(st)}, Lg.Reg(st, q)), Some{Lg.St.next(st)},
            ea, Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{Lg.St.next(st)}, Lg.Reg(st, q)),
              Nat.is_eq(r, q), True{}, hrq))),
        hrqf => (
          %Equal.sym(Bool, Nat.is_eq(r, q), False{}, hrqf) :
            {Lg.Reg(Lg.St.alloc(st, r, R.Alloc.pages(st)), q) == Bool.pick(Maybe<&2, U32>, _,
              Some{Lg.St.next(st)}, Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{0}, Lg.Reg(st, q))) : Maybe<&2, U32>}
          +ea2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.alloc(st, r, R.Alloc.pages(st)), q),
            Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{Lg.St.next(st)}, Lg.Reg(st, q)), Lg.Reg(st, q),
            ea, Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{Lg.St.next(st)}, Lg.Reg(st, q)),
              Nat.is_eq(r, q), False{}, hrqf))
          K.bool.case(Nat.is_eq(Mc.R.free(), q),
            {Lg.Reg(Lg.St.alloc(st, r, R.Alloc.pages(st)), q) == Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{0}, Lg.Reg(st, q)) : Maybe<&2, U32>},
            hfq => (
              %Equal.sym(Bool, Nat.is_eq(Mc.R.free(), q), True{}, hfq) :
                {Lg.Reg(Lg.St.alloc(st, r, R.Alloc.pages(st)), q) == Bool.pick(Maybe<&2, U32>, _, Some{0}, Lg.Reg(st, q)) : Maybe<&2, U32>}
              +eqf = K.nat.is_eq_ok(Mc.R.free(), q, hfq)
              +ef = Equal.trans(Maybe<&2, U32>, Lg.Reg(st, q), Lg.Reg(st, Mc.R.free()), Some{0},
                Equal.cong(Nat, Maybe<&2, U32>, z => Lg.Reg(st, z), q, Mc.R.free(), Equal.sym(Nat, Mc.R.free(), q, eqf)),
                Equal.trans(Maybe<&2, U32>, Lg.Reg(st, Mc.R.free()), Some{Lg.St.reg(st, Mc.R.free())}, Some{0},
                  Lg.reg.some(st, Mc.R.free(), hflt),
                  Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Lg.St.reg(st, Mc.R.free()), 0,
                    K.u32.is_zero_t(Lg.St.reg(st, Mc.R.free()), ht))))
              Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.alloc(st, r, R.Alloc.pages(st)), q), Lg.Reg(st, q), Some{0}, ea2, ef)),
            hfqf => (
              %Equal.sym(Bool, Nat.is_eq(Mc.R.free(), q), False{}, hfqf) :
                {Lg.Reg(Lg.St.alloc(st, r, R.Alloc.pages(st)), q) == Bool.pick(Maybe<&2, U32>, _, Some{0}, Lg.Reg(st, q)) : Maybe<&2, U32>}
              ea2))))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hf) :
        {Lg.Reg(R.Alloc.st.of(_, st, r), q) == Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q),
          Some{Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free()))},
          Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q),
            Some{Bool.pick(U32, _, 0, Hp.Fd(1n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.free())))}, Lg.Reg(st, q))) : Maybe<&2, U32>}
      +f = Lg.St.reg(st, Mc.R.free())
      +f1 = Hp.Fd(1n, Lg.St.cells(st), f)
      +s1 = Lg.St.set(st, r, f)
      +s2 = Lg.St.set(s1, Mc.R.free(), f1)
      +hflt1 = Equal.trans(Bool, Nat.is_lt(Mc.R.free(), Lg.St.nregs(s1)), Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.free(), z), Lg.St.nregs(s1), Lg.St.nregs(st), Lg.nregs.set(st, r, f)), hflt)
      +ep = pr.put_reg(s2, f, Cr.Cir.Cell.zero(), q)
      +e2 = Lg.reg.set(s1, Mc.R.free(), f1, q, hflt1)
      +e1 = Lg.reg.set(st, r, f, q, hrlt)
      +elhs = Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Alloc.put(s2, f, Cr.Cir.Cell.zero()), q), Lg.Reg(s2, q),
        Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{f1},
          Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{f}, Lg.Reg(st, q))),
        ep, Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, q),
          Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{f1}, Lg.Reg(s1, q)),
          Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{f1},
            Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{f}, Lg.Reg(st, q))),
          e2, Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>,
            z => Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{f1}, z), Lg.Reg(s1, q),
            Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{f}, Lg.Reg(st, q)), e1)))
      K.bool.case(Nat.is_eq(r, q),
        {Lg.Reg(R.Alloc.put(s2, f, Cr.Cir.Cell.zero()), q) == Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{f},
          Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{f1}, Lg.Reg(st, q))) : Maybe<&2, U32>},
        hrq => (
          %Equal.sym(Bool, Nat.is_eq(r, q), True{}, hrq) :
            {Lg.Reg(R.Alloc.put(s2, f, Cr.Cir.Cell.zero()), q) == Bool.pick(Maybe<&2, U32>, _, Some{f},
              Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{f1}, Lg.Reg(st, q))) : Maybe<&2, U32>}
          +erq = K.nat.is_eq_ok(r, q, hrq)
          +hfnq = Equal.trans(Bool, Nat.is_eq(Mc.R.free(), q), Nat.is_eq(r, Mc.R.free()), False{},
            Equal.trans(Bool, Nat.is_eq(Mc.R.free(), q), Nat.is_eq(Mc.R.free(), r), Nat.is_eq(r, Mc.R.free()),
              Equal.cong(Nat, Bool, z => Nat.is_eq(Mc.R.free(), z), q, r, Equal.sym(Nat, r, q, erq)),
              K.nat.is_eq_sym(Mc.R.free(), r)), hnf)
          Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Alloc.put(s2, f, Cr.Cir.Cell.zero()), q),
            Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{f1},
              Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{f}, Lg.Reg(st, q))), Some{f}, elhs,
            Equal.trans(Maybe<&2, U32>,
              Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{f1},
                Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{f}, Lg.Reg(st, q))),
              Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{f}, Lg.Reg(st, q)), Some{f},
              Equal.cong(Bool, Maybe<&2, U32>,
                z => Bool.pick(Maybe<&2, U32>, z, Some{f1}, Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{f}, Lg.Reg(st, q))),
                Nat.is_eq(Mc.R.free(), q), False{}, hfnq),
              Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{f}, Lg.Reg(st, q)),
                Nat.is_eq(r, q), True{}, hrq)))),
        hrqf => (
          %Equal.sym(Bool, Nat.is_eq(r, q), False{}, hrqf) :
            {Lg.Reg(R.Alloc.put(s2, f, Cr.Cir.Cell.zero()), q) == Bool.pick(Maybe<&2, U32>, _, Some{f},
              Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{f1}, Lg.Reg(st, q))) : Maybe<&2, U32>}
          Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Alloc.put(s2, f, Cr.Cir.Cell.zero()), q),
            Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{f1},
              Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{f}, Lg.Reg(st, q))),
            Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{f1}, Lg.Reg(st, q)), elhs,
            Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>,
              z => Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{f1}, z),
              Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{f}, Lg.Reg(st, q)), Lg.Reg(st, q),
              Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{f}, Lg.Reg(st, q)),
                Nat.is_eq(r, q), False{}, hrqf)))))))

def R.make.regs(st, r, v, q, hr):
  Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(st, r, v), q), Lg.Reg(R.Alloc.st(st, r), q),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{R.Alloc.cell(st)},
      Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{R.Alloc.free(st)}, Lg.Reg(st, q))),
    pr.put_reg(R.Alloc.st(st, r), R.Alloc.cell(st), v, q), R.alloc.regs(st, r, q, hr))

# Unpacking Fix(x, st)
# --------------------

def pr.fix_free(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_zero(Lg.St.reg(st, Mc.R.free())) ||
    Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.reg(st, Mc.R.free())) ||
      Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hf)

def pr.fix_9(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.reg(st, Mc.R.free())) ||
      Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hf)

def pr.fix_8(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)),
    Hp.V.no_out(Lg.St.out(st)), pr.fix_9(x, st, hf))

def pr.fix_no_out(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.V.no_out(Lg.St.out(st)) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)),
    Hp.V.no_out(Lg.St.out(st)), pr.fix_9(x, st, hf))

def pr.fix_7(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()),
    U32.is_zero(Lg.St.outn(st)), pr.fix_8(x, st, hf))

def pr.fix_outn(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Lg.St.outn(st) == 0 : U32}:
  K.u32.is_zero_t(Lg.St.outn(st),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
      U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
      U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
      Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()),
      U32.is_zero(Lg.St.outn(st)), pr.fix_8(x, st, hf)))

def pr.fix_6(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), pr.fix_7(x, st, hf))

def pr.fix_nregs(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}:
  K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
      U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
      U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364),
      Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), pr.fix_7(x, st, hf)))

def pr.fix_5(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)),
    U32.is_le(Lg.St.next(st), 214748364), pr.fix_6(x, st, hf))

def pr.fix_cap(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)),
    U32.is_le(Lg.St.next(st), 214748364), pr.fix_6(x, st, hf))

def pr.fix_4(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)),
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), pr.fix_5(x, st, hf))

def pr.fix_fi_le_next(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)),
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), pr.fix_5(x, st, hf))

def pr.fix_3(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), pr.fix_4(x, st, hf))

def pr.fix_im_lt_fi(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), pr.fix_4(x, st, hf))

def pr.fix_fi_eq(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.Cx.fi(x) == Lg.St.first(st) : U32}:
  pr.u32_eq_ok(Hp.Cx.fi(x), Lg.St.first(st),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)),
      U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), pr.fix_3(x, st, hf)))

def pr.fix_2(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)),
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), pr.fix_3(x, st, hf))

def pr.fix_im_eq(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.Cx.im(x) == Lg.St.image(st) : U32}:
  pr.u32_eq_ok(Hp.Cx.im(x), Lg.St.image(st),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), pr.fix_2(x, st, hf)))

def pr.fix_img(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), pr.fix_2(x, st, hf))

def pr.st_is_cell_alloc(st: Cr.Cir.State, +r: Nat, +p: U32, +i: U32) ->
  {Lg.St.is_cell(Lg.St.alloc(st, r, p), i) == Cr.Cir.is_cell(i, Lg.St.image(st), Lg.St.first(st), U32.inc(Lg.St.next(st))) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_is_cell_set(st: Cr.Cir.State, +r: Nat, +v: U32, +i: U32) ->
  {Lg.St.is_cell(Lg.St.set(st, r, v), i) == Lg.St.is_cell(st, i) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_is_cell_store(st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32, +i: U32) ->
  {Lg.St.is_cell(Lg.St.store(st, k, c, v), i) == Lg.St.is_cell(st, i) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def R.alloc.cell(x, st, L, r, hs, hr):
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
    {Lg.St.is_cell(R.Alloc.st(st, r), R.Alloc.cell(st)) == True{} : Bool},
    ht => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, ht) :
        {Lg.St.is_cell(R.Alloc.st.of(_, st, r), Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free()))) == True{} : Bool}
      +e1 = pr.st_is_cell_alloc(st, r, R.Alloc.pages(st), Lg.St.next(st))
      +hfi = Equal.trans(Bool, U32.is_le(Lg.St.first(st), Lg.St.next(st)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), True{},
        Equal.cong(U32, Bool, z => U32.is_le(z, Lg.St.next(st)), Lg.St.first(st), Hp.Cx.fi(x),
          Equal.sym(U32, Hp.Cx.fi(x), Lg.St.first(st), pr.fix_fi_eq(x, st, hfix))),
        pr.fix_fi_le_next(x, st, hfix))
      +hlt = pr.u32_lt_inc_of_le_cap(Lg.St.next(st), pr.fix_cap(x, st, hfix))
      Equal.trans(Bool, Lg.St.is_cell(Lg.St.alloc(st, r, R.Alloc.pages(st)), Lg.St.next(st)),
        Cr.Cir.is_cell(Lg.St.next(st), Lg.St.image(st), Lg.St.first(st), U32.inc(Lg.St.next(st))), True{}, e1,
        K.bool.or_r(Bool.not(U32.is_zero(Lg.St.next(st))) && U32.is_le(Lg.St.next(st), Lg.St.image(st)),
          U32.is_le(Lg.St.first(st), Lg.St.next(st)) && U32.is_lt(Lg.St.next(st), U32.inc(Lg.St.next(st))),
          K.bool.and_i(U32.is_le(Lg.St.first(st), Lg.St.next(st)), U32.is_lt(Lg.St.next(st), U32.inc(Lg.St.next(st))), hfi, hlt)))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hf) :
        {Lg.St.is_cell(R.Alloc.st.of(_, st, r), Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free()))) == True{} : Bool}
      +f = Lg.St.reg(st, Mc.R.free())
      +s2 = Lg.St.set(Lg.St.set(st, r, f), Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f))
      +hfc = pr.or_elim(U32.is_zero(f), Lg.St.is_cell(st, f), {Lg.St.is_cell(st, f) == True{} : Bool},
        pr.fix_free(x, st, hfix), hzt => K.bool.tf2({Lg.St.is_cell(st, f) == True{} : Bool}, U32.is_zero(f), hzt, hf), h => h)
      Equal.trans(Bool, Lg.St.is_cell(R.Alloc.put(s2, f, Cr.Cir.Cell.zero()), f), Lg.St.is_cell(st, f), True{},
        Equal.trans(Bool, Lg.St.is_cell(R.Alloc.put(s2, f, Cr.Cir.Cell.zero()), f), Lg.St.is_cell(s2, f), Lg.St.is_cell(st, f),
          pr.put_is_cell(s2, f, Cr.Cir.Cell.zero(), f),
          Equal.trans(Bool, Lg.St.is_cell(s2, f), Lg.St.is_cell(Lg.St.set(st, r, f), f), Lg.St.is_cell(st, f),
            pr.st_is_cell_set(Lg.St.set(st, r, f), Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f), f),
            pr.st_is_cell_set(st, r, f, f))), hfc)))

# Helper: eval of M.f(k, M.g(r)) and M.release
# --------------------------------------------

def pr.eval_field_g(+k: Nat, +r: Nat, st: Cr.Cir.State, +c: U32,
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

def R.release.spec(st, r, c, hr, hc):
  +hcell = K.bool.and_l(Lg.St.is_cell(st, c), Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), hc)
  +hflt = K.bool.and_r(Lg.St.is_cell(st, c), Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), hc)
  +s1 = Lg.St.store(st, 0n, c, Mc.K.free())
  +hr1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, r), Lg.Reg(st, r), Some{c}, Lg.reg.store(st, 0n, c, Mc.K.free(), r), hr)
  +hcell1 = Equal.trans(Bool, Lg.St.is_cell(s1, c), Lg.St.is_cell(st, c), True{}, pr.st_is_cell_store(st, 0n, c, Mc.K.free(), c), hcell)
  +hfree1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.free()), Lg.Reg(st, Mc.R.free()), Some{Lg.St.reg(st, Mc.R.free())},
    Lg.reg.store(st, 0n, c, Mc.K.free(), Mc.R.free()), Lg.reg.some(st, Mc.R.free(), hflt))
  +s2 = Lg.St.store(s1, 1n, c, Lg.St.reg(st, Mc.R.free()))
  +hr2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, r), Lg.Reg(s1, r), Some{c}, Lg.reg.store(s1, 1n, c, Lg.St.reg(st, Mc.R.free()), r), hr1)
  +hflt2 = Equal.trans(Bool, Nat.is_lt(Mc.R.free(), Lg.St.nregs(s2)), Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.free(), z), Lg.St.nregs(s2), Lg.St.nregs(st),
      Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), Lg.St.nregs(st),
        Lg.nregs.store(s1, 1n, c, Lg.St.reg(st, Mc.R.free())), Lg.nregs.store(st, 0n, c, Mc.K.free()))), hflt)
  Lg.tot.of_wp(Mc.M.release(r), st, 0n, h => st2 => {st2 == R.Release.st(st, c) : Cr.Cir.State}, Lg.No,
    Lg.wp.store(0n, Mc.M.g(r), Mc.M.c(Mc.K.free()), st, 0n,
      h => t => Lg.WP(Cr.Cir.Stmt.seq{Mc.M.st(1n, Mc.M.g(r), Mc.M.g(Mc.R.free())),
        Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.free(), Mc.M.g(r)), Cr.Cir.Stmt.nop{}}}, 0n,
        k => x => {x == R.Release.st(st, c) : Cr.Cir.State}, j => y => h(j, y), t),
      j => y => Lg.No(j, y), c, Mc.K.free(), hr, {==}, hcell,
      Lg.wp.store(1n, Mc.M.g(r), Mc.M.g(Mc.R.free()), s1, 0n,
        h => t => Lg.WP(Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.free(), Mc.M.g(r)), Cr.Cir.Stmt.nop{}}, 0n,
          k => x => {x == R.Release.st(st, c) : Cr.Cir.State}, j => y => h(j, y), t),
        j => y => Lg.No(j, y), c, Lg.St.reg(st, Mc.R.free()), hr1, hfree1, hcell1,
        Lg.wp.set(Mc.R.free(), Mc.M.g(r), s2, 0n, k => x => {x == R.Release.st(st, c) : Cr.Cir.State},
          j => y => Lg.No(j, y), c, hr2, hflt2, {==}))))

# =============================================================================
# Section 3: alloc.spec and make.spec
# =============================================================================

def pr.free_list_zero(n: Nat, +m: Cr.Cir.Cells) -> {Hp.Free.list(n, m, 0) == Some{[]} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def pr.append_nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, []) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z}, List.append(&2, A, rest, []), rest, pr.append_nil(A, rest))

def pr.room_zero_next(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) == True{} : Bool}) ->
  {Nat.add(U32.to_nat(Lg.St.next(st)), 1n) == Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)) : Nat}:
  +hp = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +ez = K.u32.is_zero_t(Lg.St.reg(st, Mc.R.free()), hz)
  +efree = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(st),
    Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), 0), Some{[]},
    Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), z),
      Lg.St.reg(st, Mc.R.free()), 0, ez),
    pr.free_list_zero(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st)))
  +hp2 = Equal.trans(Bool, Hp.Part.of(Some{[]}, x, st, L), Hp.Part.of(Hp.V.free(st), x, st, L), True{},
    Equal.cong(Maybe<&2, List<&2, U32>>, Bool, z => Hp.Part.of(z, x, st, L), Some{[]}, Hp.V.free(st),
      Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(st), Some{[]}, efree)), hp)
  +all = List.append(&2, U32, L, [])
  +heq = K.nat.is_eq_ok(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
    K.bool.and_r(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
      Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp2))
  +hlen = Equal.trans(Nat, List.length(&2, U32, L), List.length(&2, U32, all),
    Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
    Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), L, all, Equal.sym(List<&2, U32>, all, L, pr.append_nil(U32, L))), heq)
  +esum = Equal.trans(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
    Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), U32.to_nat(Lg.St.next(st)),
    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(Hp.Cx.fi(x)), z), List.length(&2, U32, L),
      Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), hlen),
    pr.nat_sub_add(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)),
      pr.u32_le_nat(Hp.Cx.fi(x), Lg.St.next(st), pr.fix_fi_le_next(x, st, hfix))))
  Equal.trans(Nat, Nat.add(U32.to_nat(Lg.St.next(st)), 1n), 1n+U32.to_nat(Lg.St.next(st)),
    Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
    pr.nat_add_comm(U32.to_nat(Lg.St.next(st)), 1n),
    Equal.trans(Nat, 1n+U32.to_nat(Lg.St.next(st)), 1n+Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
      Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
      Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
        Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)), U32.to_nat(Lg.St.next(st)), esum)),
      Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
        1n+Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
        N.add_succ_r(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)))))

def pr.is_oom(o: Cr.Cir.Out) -> Type:
  match o:
    case Cr.Cir.Out.out_of_memory{}:
      Unit
    case _:
      Empty

def pr.oom_ne_next(-G: Type, +s: Cr.Cir.State, +e: {Cr.Cir.Out.out_of_memory{} == Cr.Cir.Out.next{s} : Cr.Cir.Out}) -> G:
  Empty.absurd(G, (%e : pr.is_oom(_); Unit{}))

def pr.Alloc.ok(r: Nat, st: Cr.Cir.State) -> Type:
  &p:U32 -> {Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st) == Cr.Cir.Out.next{Lg.St.alloc(st, r, p)} : Cr.Cir.Out}

def pr.exec_alloc_oom_next(+r: Nat, +st: Cr.Cir.State,
  +eoom: {Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out},
  t: pr.Alloc.ok(r, st)) ->
  {Nat.is_lt(Lg.Lim(st), Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool}:
  match t:
    case Tuple{+p, en}:
      pr.oom_ne_next({Nat.is_lt(Lg.Lim(st), Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool},
        Lg.St.alloc(st, r, p), Equal.trans(Cr.Cir.Out, Cr.Cir.Out.out_of_memory{}, Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st),
          Cr.Cir.Out.next{Lg.St.alloc(st, r, p)}, Equal.sym(Cr.Cir.Out, Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st), Cr.Cir.Out.out_of_memory{}, eoom), en))

def pr.exec_alloc_oom_r(+r: Nat, +st: Cr.Cir.State,
  t: {Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(Lg.Lim(st), Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool}) ->
  {Nat.is_lt(Lg.Lim(st), Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool}:
  match t:
    case Tuple{_, hl}:
      hl

def pr.exec_alloc_oom(+r: Nat, +st: Cr.Cir.State,
  +eoom: {Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out},
  h: Or(pr.Alloc.ok(r, st),
    {Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out} &
    {Nat.is_lt(Lg.Lim(st), Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool})) ->
  {Nat.is_lt(Lg.Lim(st), Nat.mul(20n, Nat.add(U32.to_nat(Lg.St.next(st)), 1n))) == True{} : Bool}:
  match h:
    case Inl{t}:
      pr.exec_alloc_oom_next(r, st, eoom, t)
    case Inr{t}:
      pr.exec_alloc_oom_r(r, st, t)

def pr.alloc_oom_lim(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) == True{} : Bool},
  +hrlt: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +eoom: {Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}) ->
  {Nat.is_lt(Lg.Lim(st), I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L))) == True{} : Bool}:
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +hlim = pr.exec_alloc_oom(r, st, eoom, Lg.exec.alloc(0n, r, st, hrlt, pr.fix_outn(x, st, hfix)))
  %pr.room_zero_next(x, st, L, hs, hz) :
    {Nat.is_lt(Lg.Lim(st), Nat.mul(20n, _)) == True{} : Bool}
  hlim

def pr.alloc_else_room(rm: Maybe<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) == True{} : Bool},
  +hrlt: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  +hlt: {U32.is_lt(Lg.St.next(st), 214748364) == True{} : Bool},
  +erm: {Cr.Cir.room(U32.add(Cr.Cir.at(Lg.St.next(st)), 19), Lg.St.pages(st), Lg.St.limit(st)) == rm : Maybe<&2, U32>},
  +eex: {Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, st) == Cr.Cir.exec.bump.of(r, Lg.St.next(st), st, rm) : Cr.Cir.Out}) ->
  Lg.WP.ok(Cr.Cir.exec.bump.of(r, Lg.St.next(st), st, rm), Lg.Lim(st), I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    h => st2 => {st2 == Lg.St.alloc(st, r, R.Alloc.or(rm, Lg.St.pages(st))) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No):
  match rm:
    case Some{+p}:
      match st:
        case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
          %Equal.sym(Bool, Nat.is_lt(r, List.length(&2, U32, regs)), True{}, hrlt) :
            Lg.WP.ok(Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, regs, r, next),
              Cr.Cir.State{regs, Cr.Cir.Cells.set(cells, next, Cr.Cir.Cell.zero()), U32.inc(next), first, image, p, limit, input, out, outn}),
              Lg.Lim(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}),
              I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
              h => st2 => {st2 == Lg.St.alloc(Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}, r, p) : Cr.Cir.State} &
                {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No)
          ({==}, pr.u32_inc_le_bound(next, 214748364, hlt))
    case None{}:
      pr.alloc_oom_lim(x, st, L, r, hs, hz, hrlt, eex)

def pr.alloc_else(+x: Hp.Cx, st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hz: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) == True{} : Bool},
  +hrlt: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  Lg.WP(Cr.Cir.Stmt.alloc{r}, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    h => st2 => {st2 == Lg.St.alloc(st, r, R.Alloc.pages(st)) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No, st):
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +hfix = K.bool.and_r(Hp.Part(x, s, L), Hp.Fix(x, s), hs)
      +hzo = Equal.cong(U32, Bool, z => U32.is_zero(z), outn, 0, pr.fix_outn(x, s, hfix))
      %Equal.sym(Bool, U32.is_zero(outn), True{}, hzo) :
        Lg.WP.ok(Cr.Cir.exec.alloc.if(_, r, s), Lg.Lim(s), I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
          h => st2 => {st2 == Lg.St.alloc(s, r, R.Alloc.pages(s)) : Cr.Cir.State} &
            {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No)
      K.bool.case(U32.is_lt(next, 214748364),
        Lg.WP.ok(Cr.Cir.exec.bump.if(U32.is_lt(next, 214748364), r, next, pages, limit, s), Lg.Lim(s),
          I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
          h => st2 => {st2 == Lg.St.alloc(s, r, R.Alloc.pages(s)) : Cr.Cir.State} &
            {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No),
        hlt => (
          %Equal.sym(Bool, U32.is_lt(next, 214748364), True{}, hlt) :
            Lg.WP.ok(Cr.Cir.exec.bump.if(_, r, next, pages, limit, s), Lg.Lim(s),
              I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
              h => st2 => {st2 == Lg.St.alloc(s, r, R.Alloc.pages(s)) : Cr.Cir.State} &
                {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No)
          +eex = Equal.trans(Cr.Cir.Out, Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, s),
            Cr.Cir.exec.bump.if(U32.is_lt(next, 214748364), r, next, pages, limit, s),
            Cr.Cir.exec.bump.of(r, next, s, Cr.Cir.room(U32.add(Cr.Cir.at(next), 19), pages, limit)),
            Equal.cong(Bool, Cr.Cir.Out, z => Cr.Cir.exec.alloc.if(z, r, s), U32.is_zero(outn), True{}, hzo),
            Equal.cong(Bool, Cr.Cir.Out, z => Cr.Cir.exec.bump.if(z, r, next, pages, limit, s), U32.is_lt(next, 214748364), True{}, hlt))
          pr.alloc_else_room(Cr.Cir.room(U32.add(Cr.Cir.at(next), 19), pages, limit), x, s, L, r, hs, hz, hrlt, hlt, {==}, eex)),
        hlf => (
          %Equal.sym(Bool, U32.is_lt(next, 214748364), False{}, hlf) :
            Lg.WP.ok(Cr.Cir.exec.bump.if(_, r, next, pages, limit, s), Lg.Lim(s),
              I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
              h => st2 => {st2 == Lg.St.alloc(s, r, R.Alloc.pages(s)) : Cr.Cir.State} &
                {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No)
          +eoom = Equal.trans(Cr.Cir.Out, Cr.Cir.exec(0n, Cr.Cir.Stmt.alloc{r}, s),
            Cr.Cir.exec.bump.if(U32.is_lt(next, 214748364), r, next, pages, limit, s), Cr.Cir.Out.out_of_memory{},
            Equal.cong(Bool, Cr.Cir.Out, z => Cr.Cir.exec.alloc.if(z, r, s), U32.is_zero(outn), True{}, hzo),
            Equal.cong(Bool, Cr.Cir.Out, z => Cr.Cir.exec.bump.if(z, r, next, pages, limit, s), U32.is_lt(next, 214748364), False{}, hlf))
          pr.alloc_oom_lim(x, s, L, r, hs, hz, hrlt, eoom)))

def pr.cell_zero_5(c: Cr.Cir.Cell) ->
  {Cr.Cir.Cell.set(4n, Cr.Cir.Cell.set(3n, Cr.Cir.Cell.set(2n, Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, c, 0), 0), 0), 0), 0) == Cr.Cir.Cell.zero() : Cr.Cir.Cell}:
  match c:
    case Cr.Cir.Cell{_, _, _, _, _}:
      {==}

def pr.st_zero_5(st: Cr.Cir.State, +f: U32) ->
  {Lg.St.store(Lg.St.store(Lg.St.store(Lg.St.store(Lg.St.store(st, 0n, f, 0), 1n, f, 0), 2n, f, 0), 3n, f, 0), 4n, f, 0) ==
    R.Alloc.put(st, f, Cr.Cir.Cell.zero()) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{regs, +cells, next, first, image, pages, limit, input, out, outn}:
      +s = {Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +c0 = Cr.Cir.Cells.get(cells, f)
      +c1 = Cr.Cir.Cell.set(0n, c0, 0)
      +c2 = Cr.Cir.Cell.set(1n, c1, 0)
      +c3 = Cr.Cir.Cell.set(2n, c2, 0)
      +c4 = Cr.Cir.Cell.set(3n, c3, 0)
      +c5 = Cr.Cir.Cell.set(4n, c4, 0)
      +e1 = {{==} : {Lg.St.store(s, 0n, f, 0) == R.Alloc.put(s, f, c1) : Cr.Cir.State}}
      +e2 = Equal.trans(Cr.Cir.State, Lg.St.store(Lg.St.store(s, 0n, f, 0), 1n, f, 0),
        Lg.St.store(R.Alloc.put(s, f, c1), 1n, f, 0), R.Alloc.put(s, f, c2),
        Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.store(z, 1n, f, 0), Lg.St.store(s, 0n, f, 0), R.Alloc.put(s, f, c1), e1),
        pr.st_store_put(s, f, c1, 1n, 0))
      +e3 = Equal.trans(Cr.Cir.State, Lg.St.store(Lg.St.store(Lg.St.store(s, 0n, f, 0), 1n, f, 0), 2n, f, 0),
        Lg.St.store(R.Alloc.put(s, f, c2), 2n, f, 0), R.Alloc.put(s, f, c3),
        Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.store(z, 2n, f, 0),
          Lg.St.store(Lg.St.store(s, 0n, f, 0), 1n, f, 0), R.Alloc.put(s, f, c2), e2),
        pr.st_store_put(s, f, c2, 2n, 0))
      +e4 = Equal.trans(Cr.Cir.State, Lg.St.store(Lg.St.store(Lg.St.store(Lg.St.store(s, 0n, f, 0), 1n, f, 0), 2n, f, 0), 3n, f, 0),
        Lg.St.store(R.Alloc.put(s, f, c3), 3n, f, 0), R.Alloc.put(s, f, c4),
        Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.store(z, 3n, f, 0),
          Lg.St.store(Lg.St.store(Lg.St.store(s, 0n, f, 0), 1n, f, 0), 2n, f, 0), R.Alloc.put(s, f, c3), e3),
        pr.st_store_put(s, f, c3, 3n, 0))
      +e5 = Equal.trans(Cr.Cir.State, Lg.St.store(Lg.St.store(Lg.St.store(Lg.St.store(Lg.St.store(s, 0n, f, 0), 1n, f, 0), 2n, f, 0), 3n, f, 0), 4n, f, 0),
        Lg.St.store(R.Alloc.put(s, f, c4), 4n, f, 0), R.Alloc.put(s, f, c5),
        Equal.cong(Cr.Cir.State, Cr.Cir.State, z => Lg.St.store(z, 4n, f, 0),
          Lg.St.store(Lg.St.store(Lg.St.store(Lg.St.store(s, 0n, f, 0), 1n, f, 0), 2n, f, 0), 3n, f, 0), R.Alloc.put(s, f, c4), e4),
        pr.st_store_put(s, f, c4, 4n, 0))
      Equal.trans(Cr.Cir.State, Lg.St.store(Lg.St.store(Lg.St.store(Lg.St.store(Lg.St.store(s, 0n, f, 0), 1n, f, 0), 2n, f, 0), 3n, f, 0), 4n, f, 0),
        R.Alloc.put(s, f, c5), R.Alloc.put(s, f, Cr.Cir.Cell.zero()), e5,
        Equal.cong(Cr.Cir.Cell, Cr.Cir.State, z => R.Alloc.put(s, f, z), c5, Cr.Cir.Cell.zero(), pr.cell_zero_5(c0)))

def pr.alloc_then(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +b: Nat,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.free())) == True{} : Bool},
  +hf: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) == False{} : Bool}) ->
  Lg.WP(Mc.M.do([
    Mc.M.set(r, Mc.M.g(Mc.R.free())),
    Mc.M.set(Mc.R.free(), Mc.M.f(1n, Mc.M.g(r))),
    Mc.M.st(0n, Mc.M.g(r), Mc.M.c(0)),
    Mc.M.st(1n, Mc.M.g(r), Mc.M.c(0)),
    Mc.M.st(2n, Mc.M.g(r), Mc.M.c(0)),
    Mc.M.st(3n, Mc.M.g(r), Mc.M.c(0)),
    Mc.M.st(4n, Mc.M.g(r), Mc.M.c(0))]), b,
    h => st2 => {st2 == R.Alloc.st.of(False{}, st, r) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No, st):
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +enr = pr.fix_nregs(x, st, hfix)
  +hrlt0 = K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr)
  +hnf = K.bool.not_t(Nat.is_eq(r, Mc.R.free()), K.bool.and_r(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr))
  +hrlt = Equal.trans(Bool, Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(r, Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), Lg.St.nregs(st), Mc.Mach.regs(), enr), hrlt0)
  +hflt = Equal.trans(Bool, Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.free(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.free(), z), Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
  +f = Lg.St.reg(st, Mc.R.free())
  +hfree = Lg.reg.some(st, Mc.R.free(), hflt)
  +hfc = pr.or_elim(U32.is_zero(f), Lg.St.is_cell(st, f), {Lg.St.is_cell(st, f) == True{} : Bool},
    pr.fix_free(x, st, hfix), hzt => K.bool.tf2({Lg.St.is_cell(st, f) == True{} : Bool}, U32.is_zero(f), hzt, hf), h => h)
  +s1 = Lg.St.set(st, r, f)
  +hr1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, r), Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, r), Some{f}, Lg.Reg(st, r)), Some{f},
    Lg.reg.set(st, r, f, r, hrlt),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{f}, Lg.Reg(st, r)), Nat.is_eq(r, r), True{}, K.nat.is_eq_refl(r)))
  +hfc1 = Equal.trans(Bool, Lg.St.is_cell(s1, f), Lg.St.is_cell(st, f), True{}, pr.st_is_cell_set(st, r, f, f), hfc)
  +hflt1 = Equal.trans(Bool, Nat.is_lt(Mc.R.free(), Lg.St.nregs(s1)), Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.free(), z), Lg.St.nregs(s1), Lg.St.nregs(st), Lg.nregs.set(st, r, f)), hflt)
  +f1 = Hp.Fd(1n, Lg.St.cells(st), f)
  +ef1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(1n, Mc.M.g(r)), s1), Some{Hp.Fd(1n, Lg.St.cells(s1), f)}, Some{f1},
    pr.eval_field_g(1n, r, s1, f, hr1, hfc1),
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(1n, z, f)}, Lg.St.cells(s1), Lg.St.cells(st), Lg.cells.set(st, r, f)))
  +s2 = Lg.St.set(s1, Mc.R.free(), f1)
  +hfnr = Equal.trans(Bool, Nat.is_eq(Mc.R.free(), r), Nat.is_eq(r, Mc.R.free()), False{}, K.nat.is_eq_sym(Mc.R.free(), r), hnf)
  +hr2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, r), Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), r), Some{f1}, Lg.Reg(s1, r)), Some{f},
    Lg.reg.set(s1, Mc.R.free(), f1, r, hflt1),
    Equal.trans(Maybe<&2, U32>, Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), r), Some{f1}, Lg.Reg(s1, r)), Lg.Reg(s1, r), Some{f},
      Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{f1}, Lg.Reg(s1, r)), Nat.is_eq(Mc.R.free(), r), False{}, hfnr), hr1))
  +hfc2 = Equal.trans(Bool, Lg.St.is_cell(s2, f), Lg.St.is_cell(s1, f), True{}, pr.st_is_cell_set(s1, Mc.R.free(), f1, f), hfc1)
  +s3 = Lg.St.store(s2, 0n, f, 0)
  +hr3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, r), Lg.Reg(s2, r), Some{f}, Lg.reg.store(s2, 0n, f, 0, r), hr2)
  +hfc3 = Equal.trans(Bool, Lg.St.is_cell(s3, f), Lg.St.is_cell(s2, f), True{}, pr.st_is_cell_store(s2, 0n, f, 0, f), hfc2)
  +s4 = Lg.St.store(s3, 1n, f, 0)
  +hr4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, r), Lg.Reg(s3, r), Some{f}, Lg.reg.store(s3, 1n, f, 0, r), hr3)
  +hfc4 = Equal.trans(Bool, Lg.St.is_cell(s4, f), Lg.St.is_cell(s3, f), True{}, pr.st_is_cell_store(s3, 1n, f, 0, f), hfc3)
  +s5 = Lg.St.store(s4, 2n, f, 0)
  +hr5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, r), Lg.Reg(s4, r), Some{f}, Lg.reg.store(s4, 2n, f, 0, r), hr4)
  +hfc5 = Equal.trans(Bool, Lg.St.is_cell(s5, f), Lg.St.is_cell(s4, f), True{}, pr.st_is_cell_store(s4, 2n, f, 0, f), hfc4)
  +s6 = Lg.St.store(s5, 3n, f, 0)
  +hr6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, r), Lg.Reg(s5, r), Some{f}, Lg.reg.store(s5, 3n, f, 0, r), hr5)
  +hfc6 = Equal.trans(Bool, Lg.St.is_cell(s6, f), Lg.St.is_cell(s5, f), True{}, pr.st_is_cell_store(s5, 3n, f, 0, f), hfc5)
  +s7 = Lg.St.store(s6, 4n, f, 0)
  +efin = pr.st_zero_5(s2, f)
  +enext = Equal.trans(U32, Lg.St.next(s7), Lg.St.next(R.Alloc.put(s2, f, Cr.Cir.Cell.zero())), Lg.St.next(st),
    Equal.cong(Cr.Cir.State, U32, z => Lg.St.next(z), s7, R.Alloc.put(s2, f, Cr.Cir.Cell.zero()), efin),
    Equal.trans(U32, Lg.St.next(R.Alloc.put(s2, f, Cr.Cir.Cell.zero())), Lg.St.next(s2), Lg.St.next(st),
      pr.put_next(s2, f, Cr.Cir.Cell.zero()),
      Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), Lg.St.next(st), Lg.next.set(s1, Mc.R.free(), f1), Lg.next.set(st, r, f))))
  +hcap = Equal.trans(Bool, U32.is_le(Lg.St.next(s7), 214748364), U32.is_le(Lg.St.next(st), 214748364), True{},
    Equal.cong(U32, Bool, z => U32.is_le(z, 214748364), Lg.St.next(s7), Lg.St.next(st), enext), pr.fix_cap(x, st, hfix))
  Lg.wp.set(r, Mc.M.g(Mc.R.free()), st, b,
    h => t => Lg.WP(Mc.M.do([
      Mc.M.set(Mc.R.free(), Mc.M.f(1n, Mc.M.g(r))),
      Mc.M.st(0n, Mc.M.g(r), Mc.M.c(0)),
      Mc.M.st(1n, Mc.M.g(r), Mc.M.c(0)),
      Mc.M.st(2n, Mc.M.g(r), Mc.M.c(0)),
      Mc.M.st(3n, Mc.M.g(r), Mc.M.c(0)),
      Mc.M.st(4n, Mc.M.g(r), Mc.M.c(0))]), b,
      k => st2 => {st2 == R.Alloc.st.of(False{}, st, r) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool},
      j => y => h(j, y), t),
    j => y => Lg.No(j, y), f, hfree, hrlt,
    Lg.wp.set(Mc.R.free(), Mc.M.f(1n, Mc.M.g(r)), s1, b,
      h => t => Lg.WP(Mc.M.do([
        Mc.M.st(0n, Mc.M.g(r), Mc.M.c(0)),
        Mc.M.st(1n, Mc.M.g(r), Mc.M.c(0)),
        Mc.M.st(2n, Mc.M.g(r), Mc.M.c(0)),
        Mc.M.st(3n, Mc.M.g(r), Mc.M.c(0)),
        Mc.M.st(4n, Mc.M.g(r), Mc.M.c(0))]), b,
        k => st2 => {st2 == R.Alloc.st.of(False{}, st, r) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool},
        j => y => h(j, y), t),
      j => y => Lg.No(j, y), f1, ef1, hflt1,
      Lg.wp.store(0n, Mc.M.g(r), Mc.M.c(0), s2, b,
        h => t => Lg.WP(Mc.M.do([
          Mc.M.st(1n, Mc.M.g(r), Mc.M.c(0)),
          Mc.M.st(2n, Mc.M.g(r), Mc.M.c(0)),
          Mc.M.st(3n, Mc.M.g(r), Mc.M.c(0)),
          Mc.M.st(4n, Mc.M.g(r), Mc.M.c(0))]), b,
          k => st2 => {st2 == R.Alloc.st.of(False{}, st, r) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool},
          j => y => h(j, y), t),
        j => y => Lg.No(j, y), f, 0, hr2, {==}, hfc2,
        Lg.wp.store(1n, Mc.M.g(r), Mc.M.c(0), s3, b,
          h => t => Lg.WP(Mc.M.do([
            Mc.M.st(2n, Mc.M.g(r), Mc.M.c(0)),
            Mc.M.st(3n, Mc.M.g(r), Mc.M.c(0)),
            Mc.M.st(4n, Mc.M.g(r), Mc.M.c(0))]), b,
            k => st2 => {st2 == R.Alloc.st.of(False{}, st, r) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool},
            j => y => h(j, y), t),
          j => y => Lg.No(j, y), f, 0, hr3, {==}, hfc3,
          Lg.wp.store(2n, Mc.M.g(r), Mc.M.c(0), s4, b,
            h => t => Lg.WP(Mc.M.do([
              Mc.M.st(3n, Mc.M.g(r), Mc.M.c(0)),
              Mc.M.st(4n, Mc.M.g(r), Mc.M.c(0))]), b,
              k => st2 => {st2 == R.Alloc.st.of(False{}, st, r) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool},
              j => y => h(j, y), t),
            j => y => Lg.No(j, y), f, 0, hr4, {==}, hfc4,
            Lg.wp.store(3n, Mc.M.g(r), Mc.M.c(0), s5, b,
              h => t => Lg.WP(Mc.M.do([Mc.M.st(4n, Mc.M.g(r), Mc.M.c(0))]), b,
                k => st2 => {st2 == R.Alloc.st.of(False{}, st, r) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool},
                j => y => h(j, y), t),
              j => y => Lg.No(j, y), f, 0, hr5, {==}, hfc5,
              Lg.wp.store(4n, Mc.M.g(r), Mc.M.c(0), s6, b,
                k => st2 => {st2 == R.Alloc.st.of(False{}, st, r) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool},
                j => y => Lg.No(j, y), f, 0, hr6, {==}, hfc6, (efin, hcap))))))))

def R.alloc.spec(x, st, L, r, hs, hr):
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +enr = pr.fix_nregs(x, st, hfix)
  +hrlt0 = K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr)
  +hrlt = Equal.trans(Bool, Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(r, Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), Lg.St.nregs(st), Mc.Mach.regs(), enr), hrlt0)
  +hflt = Equal.trans(Bool, Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.free(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.free(), z), Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
  +f = Lg.St.reg(st, Mc.R.free())
  +hfree = Lg.reg.some(st, Mc.R.free(), hflt)
  +b = I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
  +ec = Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.op(Wa.Wasm.Op.ne{}, z, Some{0}),
    Lg.Reg(st, Mc.R.free()), Some{f}, hfree)
  Lg.tot.of_wp(Mc.M.alloc(r), st, b,
    h => st2 => {st2 == R.Alloc.st(st, r) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No,
    (
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.g(Mc.R.free()), Mc.M.c(0)), st), Some{Bool.to_u32(U32.is_ne(f, 0))}, ec) :
        Lg.WP.if(_, k => h => Lg.WP(Mc.M.do([
          Mc.M.set(r, Mc.M.g(Mc.R.free())),
          Mc.M.set(Mc.R.free(), Mc.M.f(1n, Mc.M.g(r))),
          Mc.M.st(0n, Mc.M.g(r), Mc.M.c(0)),
          Mc.M.st(1n, Mc.M.g(r), Mc.M.c(0)),
          Mc.M.st(2n, Mc.M.g(r), Mc.M.c(0)),
          Mc.M.st(3n, Mc.M.g(r), Mc.M.c(0)),
          Mc.M.st(4n, Mc.M.g(r), Mc.M.c(0))]), b, q => y => k(q, y), j => y => h(j, y), st),
          k => h => Lg.WP(Cr.Cir.Stmt.alloc{r}, b, q => y => k(q, y), j => y => h(j, y), st),
          h => st2 => {st2 == R.Alloc.st(st, r) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No)
      K.bool.case(U32.is_zero(f),
        Lg.WP.pick(U32.is_zero(Bool.to_u32(Bool.not(U32.is_zero(f)))),
          k => h => Lg.WP(Mc.M.do([
            Mc.M.set(r, Mc.M.g(Mc.R.free())),
            Mc.M.set(Mc.R.free(), Mc.M.f(1n, Mc.M.g(r))),
            Mc.M.st(0n, Mc.M.g(r), Mc.M.c(0)),
            Mc.M.st(1n, Mc.M.g(r), Mc.M.c(0)),
            Mc.M.st(2n, Mc.M.g(r), Mc.M.c(0)),
            Mc.M.st(3n, Mc.M.g(r), Mc.M.c(0)),
            Mc.M.st(4n, Mc.M.g(r), Mc.M.c(0))]), b, q => y => k(q, y), j => y => h(j, y), st),
          k => h => Lg.WP(Cr.Cir.Stmt.alloc{r}, b, q => y => k(q, y), j => y => h(j, y), st),
          h => st2 => {st2 == R.Alloc.st(st, r) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No),
        ht => (
          %Equal.sym(Bool, U32.is_zero(f), True{}, ht) :
            Lg.WP.pick(U32.is_zero(Bool.to_u32(Bool.not(_))),
              k => h => Lg.WP(Mc.M.do([
                Mc.M.set(r, Mc.M.g(Mc.R.free())),
                Mc.M.set(Mc.R.free(), Mc.M.f(1n, Mc.M.g(r))),
                Mc.M.st(0n, Mc.M.g(r), Mc.M.c(0)),
                Mc.M.st(1n, Mc.M.g(r), Mc.M.c(0)),
                Mc.M.st(2n, Mc.M.g(r), Mc.M.c(0)),
                Mc.M.st(3n, Mc.M.g(r), Mc.M.c(0)),
                Mc.M.st(4n, Mc.M.g(r), Mc.M.c(0))]), b, q => y => k(q, y), j => y => h(j, y), st),
              k => h => Lg.WP(Cr.Cir.Stmt.alloc{r}, b, q => y => k(q, y), j => y => h(j, y), st),
              h => st2 => {st2 == R.Alloc.st.of(_, st, r) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No)
          pr.alloc_else(x, st, L, r, hs, ht, hrlt)),
        hf => (
          %Equal.sym(Bool, U32.is_zero(f), False{}, hf) :
            Lg.WP.pick(U32.is_zero(Bool.to_u32(Bool.not(_))),
              k => h => Lg.WP(Mc.M.do([
                Mc.M.set(r, Mc.M.g(Mc.R.free())),
                Mc.M.set(Mc.R.free(), Mc.M.f(1n, Mc.M.g(r))),
                Mc.M.st(0n, Mc.M.g(r), Mc.M.c(0)),
                Mc.M.st(1n, Mc.M.g(r), Mc.M.c(0)),
                Mc.M.st(2n, Mc.M.g(r), Mc.M.c(0)),
                Mc.M.st(3n, Mc.M.g(r), Mc.M.c(0)),
                Mc.M.st(4n, Mc.M.g(r), Mc.M.c(0))]), b, q => y => k(q, y), j => y => h(j, y), st),
              k => h => Lg.WP(Cr.Cir.Stmt.alloc{r}, b, q => y => k(q, y), j => y => h(j, y), st),
              h => st2 => {st2 == R.Alloc.st.of(_, st, r) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No)
          pr.alloc_then(x, st, L, r, b, hs, hr, hf)))))

# Ev evaluation under a state that agrees on live/image cells and non-ws regs
# ---------------------------------------------------------------------------

def pr.ev_field_elim(+k: Nat, r: Maybe<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +v: U32, -G: Type,
  +h: {R.Ev.field(k, r, x, st, L) == Some{v} : Maybe<&2, U32>},
  cont: @+c: U32 -> @+ec: {r == Some{c} : Maybe<&2, U32>} -> @+hin: {Hp.V.in(x, st, L, c) == True{} : Bool} ->
    @+efd: {Hp.Fd(k, Lg.St.cells(st), c) == v : U32} -> G) -> G:
  match r:
    case None{}:
      pr.none_ne_some(U32, G, v, h)
    case Some{+c}:
      K.bool.case(Hp.V.in(x, st, L, c), G,
        ht => (
          +e1 = Equal.trans(Maybe<&2, U32>, Some{Hp.Fd(k, Lg.St.cells(st), c)},
            Bool.pick(Maybe<&2, U32>, Hp.V.in(x, st, L, c), Some{Hp.Fd(k, Lg.St.cells(st), c)}, None{}), Some{v},
            Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{Hp.Fd(k, Lg.St.cells(st), c)}, None{}),
              True{}, Hp.V.in(x, st, L, c), Equal.sym(Bool, Hp.V.in(x, st, L, c), True{}, ht)), h)
          cont(c, {==}, ht, pr.some_eq(U32, Hp.Fd(k, Lg.St.cells(st), c), v, e1))),
        hf => (
          +en = Equal.trans(Maybe<&2, U32>, None{},
            Bool.pick(Maybe<&2, U32>, Hp.V.in(x, st, L, c), Some{Hp.Fd(k, Lg.St.cells(st), c)}, None{}), Some{v},
            Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{Hp.Fd(k, Lg.St.cells(st), c)}, None{}),
              False{}, Hp.V.in(x, st, L, c), Equal.sym(Bool, Hp.V.in(x, st, L, c), False{}, hf)), h)
          pr.none_ne_some(U32, G, v, en)))

def pr.eval_op_elim(o: Wa.Wasm.Op, a: Maybe<&2, U32>, b: Maybe<&2, U32>, +v: U32, -G: Type,
  +h: {Cr.Cir.eval.op(o, a, b) == Some{v} : Maybe<&2, U32>},
  cont: @+va: U32 -> @+vb: U32 -> @+ea: {a == Some{va} : Maybe<&2, U32>} -> @+eb: {b == Some{vb} : Maybe<&2, U32>} ->
    @+eop: {Wa.Wasm.op(o, va, vb) == v : U32} -> G) -> G:
  match a b:
    case Some{+va} Some{+vb}:
      cont(va, vb, {==}, {==}, pr.some_eq(U32, Wa.Wasm.op(o, va, vb), v, h))
    case None{} _:
      pr.none_ne_some(U32, G, v, h)
    case Some{_} None{}:
      pr.none_ne_some(U32, G, v, h)

def pr.eval_eqz_elim(a: Maybe<&2, U32>, +v: U32, -G: Type, +h: {Cr.Cir.eval.eqz(a) == Some{v} : Maybe<&2, U32>},
  cont: @+va: U32 -> @+ea: {a == Some{va} : Maybe<&2, U32>} -> @+eez: {Bool.to_u32(U32.is_zero(va)) == v : U32} -> G) -> G:
  match a:
    case Some{+va}:
      cont(va, {==}, pr.some_eq(U32, Bool.to_u32(U32.is_zero(va)), v, h))
    case None{}:
      pr.none_ne_some(U32, G, v, h)

def pr.eval_byte_elim(a: Maybe<&2, U32>, +inp: List<&2, Word(8n)>, +v: U32, -G: Type,
  +h: {Cr.Cir.eval.byte(a, inp) == Some{v} : Maybe<&2, U32>},
  cont: @+va: U32 -> @+ea: {a == Some{va} : Maybe<&2, U32>} ->
    @+eb: {Cr.Cir.eval.byte.of(List.get(&2, Word(8n), inp, U32.to_nat(va))) == Some{v} : Maybe<&2, U32>} -> G) -> G:
  match a:
    case Some{+va}:
      cont(va, {==}, h)
    case None{}:
      pr.none_ne_some(U32, G, v, h)

def pr.eval_field_cell(+k: Nat, +c: U32, st: Cr.Cir.State, +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval.field(k, Some{c}, st) == Some{Hp.Fd(k, Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, cells, next, first, image, _, _, _, _, _}:
      %Equal.sym(Bool, Cr.Cir.is_cell(c, image, first, next), True{}, hc) :
        {Cr.Cir.eval.field.if(_, k, cells, c) == Some{Hp.Fd(k, cells, c)} : Maybe<&2, U32>}
      {==}

def pr.eval_input_eq(st: Cr.Cir.State) -> {Cr.Cir.eval.input(st) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.eval_size_eq(st1: Cr.Cir.State, st2: Cr.Cir.State, +hi: {Lg.St.input(st1) == Lg.St.input(st2) : List<&2, Word(8n)>}) ->
  {Cr.Cir.eval.size(st1) == Cr.Cir.eval.size(st2) : Maybe<&2, U32>}:
  match st1 st2:
    case Cr.Cir.State{_, _, _, _, _, _, _, inp1, _, _} Cr.Cir.State{_, _, _, _, _, _, _, inp2, _, _}:
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, U32>, z => Some{Cr.Wasm.encode.len(Word(8n), z)}, inp1, inp2, hi)



def pr.u32_head(l: List<&2, U32>, d: U32) -> U32:
  match l:
    case Nil{}:
      d
    case Con{h, _}:
      h

def pr.u32_tail(l: List<&2, U32>) -> List<&2, U32>:
  match l:
    case Nil{}:
      []
    case Con{_, t}:
      t

def pr.evs_con_l(r: Maybe<&2, U32>, rs: Maybe<&2, List<&2, U32>>, +v: U32, +vs: List<&2, U32>,
  +h: {R.Evs.con(r, rs) == Some{Con{v, vs}} : Maybe<&2, List<&2, U32>>}) -> {r == Some{v} : Maybe<&2, U32>}:
  match r rs:
    case Some{+a} Some{+as}:
      +el = pr.some_eq(List<&2, U32>, Con{a, as}, Con{v, vs}, h)
      +ea = Equal.cong(List<&2, U32>, U32, l => pr.u32_head(l, a), Con{a, as}, Con{v, vs}, el)
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, a, v, ea)
    case None{} _:
      pr.none_ne_some(List<&2, U32>, {None{} == Some{v} : Maybe<&2, U32>}, Con{v, vs}, h)
    case Some{+a} None{}:
      pr.none_ne_some(List<&2, U32>, {Some{a} == Some{v} : Maybe<&2, U32>}, Con{v, vs}, h)

def pr.evs_con_r(r: Maybe<&2, U32>, rs: Maybe<&2, List<&2, U32>>, +v: U32, +vs: List<&2, U32>,
  +h: {R.Evs.con(r, rs) == Some{Con{v, vs}} : Maybe<&2, List<&2, U32>>}) -> {rs == Some{vs} : Maybe<&2, List<&2, U32>>}:
  match r rs:
    case Some{+a} Some{+as}:
      +el = pr.some_eq(List<&2, U32>, Con{a, as}, Con{v, vs}, h)
      +eas = Equal.cong(List<&2, U32>, List<&2, U32>, l => pr.u32_tail(l), Con{a, as}, Con{v, vs}, el)
      Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, as, vs, eas)
    case None{} _:
      pr.none_ne_some(List<&2, U32>, {rs == Some{vs} : Maybe<&2, List<&2, U32>>}, Con{v, vs}, h)
    case Some{_} None{}:
      pr.none_ne_some(List<&2, U32>, {None{} == Some{vs} : Maybe<&2, List<&2, U32>>}, Con{v, vs}, h)

# Fresh cell properties for Alloc.cell(st)
# ----------------------------------------

def pr.all_own_mem(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +ha: {Hp.V.all.own(cs, x, st) == True{} : Bool}, +hm: {K.Mem(cs, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.V.own(x, st, c) == True{} : Bool}, hm)
    case Con{+y, +rest}:
      +h1 = K.bool.and_l(Hp.V.own(x, st, y), Hp.V.all.own(rest, x, st), ha)
      +h2 = K.bool.and_r(Hp.V.own(x, st, y), Hp.V.all.own(rest, x, st), ha)
      pr.or_elim(U32.is_eq(y, c), K.Mem(rest, c), {Hp.V.own(x, st, c) == True{} : Bool}, hm,
        heq => (
          %pr.u32_eq_ok(y, c, heq) : {Hp.V.own(x, st, _) == True{} : Bool}
          h1),
        hrest => pr.all_own_mem(rest, x, st, c, h2, hrest))

def pr.mem_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32, +h: {K.Mem(xs, c) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, xs, ys), c) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Mem(ys, c) == True{} : Bool}, h)
    case Con{+x, +rest}:
      pr.or_elim(U32.is_eq(x, c), K.Mem(rest, c), {K.Mem(Con{x, List.append(&2, U32, rest, ys)}, c) == True{} : Bool}, h,
        heq => K.bool.or_l(U32.is_eq(x, c), K.Mem(List.append(&2, U32, rest, ys), c), heq),
        hr => K.bool.or_r(U32.is_eq(x, c), K.Mem(List.append(&2, U32, rest, ys), c), pr.mem_app_l(rest, ys, c, hr)))

def pr.mem_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32, +h: {K.Mem(ys, c) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, xs, ys), c) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      K.bool.or_r(U32.is_eq(x, c), K.Mem(List.append(&2, U32, rest, ys), c), pr.mem_app_r(rest, ys, c, h))

def pr.nodup_app_disj(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +hnd: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool},
  +hx: {K.Mem(xs, c) == True{} : Bool}, +hy: {K.Mem(ys, c) == True{} : Bool}) -> Empty:
  match xs:
    case Nil{}:
      K.bool.ff(Empty, hx)
    case Con{+x, +rest}:
      +h1 = K.bool.not_t(K.Mem(List.append(&2, U32, rest, ys), x),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), hnd))
      +h2 = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), x)), Hp.V.nodup(List.append(&2, U32, rest, ys)), hnd)
      pr.or_elim(U32.is_eq(x, c), K.Mem(rest, c), Empty, hx,
        heq => (
          +ec = pr.u32_eq_ok(x, c, heq)
          +hm = Equal.trans(Bool, K.Mem(List.append(&2, U32, rest, ys), x), K.Mem(List.append(&2, U32, rest, ys), c), True{},
            Equal.cong(U32, Bool, z => K.Mem(List.append(&2, U32, rest, ys), z), x, c, ec), pr.mem_app_r(rest, ys, c, hy))
          K.bool.tf2(Empty, K.Mem(List.append(&2, U32, rest, ys), x), hm, h1)),
        hr => pr.nodup_app_disj(rest, ys, c, h2, hr, hy))

def pr.free_list_cons_elim(r: Maybe<&2, List<&2, U32>>, +f: U32, +F: List<&2, U32>, -G: Type,
  +he: {Hp.V.cons(f, r) == Some{F} : Maybe<&2, List<&2, U32>>},
  cont: @+F2: List<&2, U32> -> @+eF: {F == Con{f, F2} : List<&2, U32>} ->
    @+hr: {r == Some{F2} : Maybe<&2, List<&2, U32>>} -> G) -> G:
  match r:
    case None{}:
      pr.none_ne_some(List<&2, U32>, G, F, he)
    case Some{+F2}:
      cont(F2, Equal.sym(List<&2, U32>, Con{f, F2}, F, pr.some_eq(List<&2, U32>, Con{f, F2}, F, he)), {==})

def pr.free_list_head_elim(n: Nat, +m: Cr.Cir.Cells, +f: U32, +F: List<&2, U32>, -G: Type,
  +hf: {U32.is_zero(f) == False{} : Bool},
  +he: {Hp.Free.list(n, m, f) == Some{F} : Maybe<&2, List<&2, U32>>},
  cont: @+k: Nat -> @+F2: List<&2, U32> -> @+ek: {n == 1n+k : Nat} -> @+eF: {F == Con{f, F2} : List<&2, U32>} ->
    @+ht: {U32.is_eq(Hp.Tg(m, f), Mc.K.free()) == True{} : Bool} ->
    @+hr: {Hp.Free.list(k, m, Hp.Fd(1n, m, f)) == Some{F2} : Maybe<&2, List<&2, U32>>} -> G) -> G:
  match n:
    case 0n:
      +en = Equal.trans(Maybe<&2, List<&2, U32>>, None{},
        Bool.pick(Maybe<&2, List<&2, U32>>, U32.is_zero(f), Some{[]}, None{}), Some{F},
        Equal.cong(Bool, Maybe<&2, List<&2, U32>>, z => Bool.pick(Maybe<&2, List<&2, U32>>, z, Some{[]}, None{}),
          False{}, U32.is_zero(f), Equal.sym(Bool, U32.is_zero(f), False{}, hf)), he)
      pr.none_ne_some(List<&2, U32>, G, F, en)
    case 1n++k:
      +he1 = Equal.trans(Maybe<&2, List<&2, U32>>,
        Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))),
        Hp.V.free.step(U32.is_zero(f), U32.is_eq(Hp.Tg(m, f), Mc.K.free()), f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))),
        Some{F}, Equal.cong(Bool, Maybe<&2, List<&2, U32>>,
          z => Hp.V.free.step(z, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))),
          False{}, U32.is_zero(f), Equal.sym(Bool, U32.is_zero(f), False{}, hf)), he)
      K.bool.case(U32.is_eq(Hp.Tg(m, f), Mc.K.free()), G,
        htg => (
          +he2 = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.cons(f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))),
            Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))), Some{F},
            Equal.cong(Bool, Maybe<&2, List<&2, U32>>,
              z => Hp.V.free.step(False{}, z, f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))),
              True{}, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), Equal.sym(Bool, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), True{}, htg)), he1)
          pr.free_list_cons_elim(Hp.Free.list(k, m, Hp.Fd(1n, m, f)), f, F, G, he2,
            F2 => eF => hr => cont(k, F2, {==}, eF, htg, hr))),
        hfg => (
          +en = Equal.trans(Maybe<&2, List<&2, U32>>, None{},
            Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))), Some{F},
            Equal.cong(Bool, Maybe<&2, List<&2, U32>>,
              z => Hp.V.free.step(False{}, z, f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))),
              False{}, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), Equal.sym(Bool, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), False{}, hfg)), he1)
          pr.none_ne_some(List<&2, U32>, G, F, en)))

def pr.part_elim(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, -G: Type,
  +hp: {Hp.Part.of(r, x, st, L) == True{} : Bool},
  cont: @+F: List<&2, U32> -> @+er: {r == Some{F} : Maybe<&2, List<&2, U32>>} ->
    @+hnd: {Hp.V.nodup(List.append(&2, U32, L, F)) == True{} : Bool} ->
    @+hown: {Hp.V.all.own(List.append(&2, U32, L, F), x, st) == True{} : Bool} ->
    @+hlen: {Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool} -> G) -> G:
  match r:
    case None{}:
      K.bool.ff(G, hp)
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      +h12 = K.bool.and_l(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)
      +h3 = K.bool.and_r(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)
      cont(F, {==}, K.bool.and_l(Hp.V.nodup(all), Hp.V.all.own(all, x, st), h12),
        K.bool.and_r(Hp.V.nodup(all), Hp.V.all.own(all, x, st), h12), h3)

def pr.fresh_not_in_L(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs: {Hp.Room(x, st, L) == True{} : Bool}) ->
  {K.Mem(L, R.Alloc.cell(st)) == False{} : Bool}:
  +hp = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  pr.part_elim(Hp.V.free(st), x, st, L, {K.Mem(L, R.Alloc.cell(st)) == False{} : Bool}, hp,
    F => efree => hnd => hown => hlen =>
      K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
        {K.Mem(L, R.Alloc.cell(st)) == False{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, ht) :
            {K.Mem(L, Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free()))) == False{} : Bool}
          K.bool.case(K.Mem(L, Lg.St.next(st)), {K.Mem(L, Lg.St.next(st)) == False{} : Bool},
            hm => (
              +ho = pr.all_own_mem(List.append(&2, U32, L, F), x, st, Lg.St.next(st), hown, pr.mem_app_l(L, F, Lg.St.next(st), hm))
              +hlt = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_lt(Lg.St.next(st), Lg.St.next(st)), ho)
              K.bool.tf2({K.Mem(L, Lg.St.next(st)) == False{} : Bool}, U32.is_eq(Lg.St.next(st), Lg.St.next(st)),
                pr.u32_eq_refl(Lg.St.next(st)), pr.u32_ne_of_lt(Lg.St.next(st), Lg.St.next(st), hlt))),
            hf => hf)),
        hf => (
          %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hf) :
            {K.Mem(L, Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free()))) == False{} : Bool}
          +f = Lg.St.reg(st, Mc.R.free())
          pr.free_list_head_elim(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), f, F, {K.Mem(L, f) == False{} : Bool}, hf, efree,
            k => F2 => ek => eF => htg => hr => (
              +hmF = Equal.trans(Bool, K.Mem(F, f), K.Mem(Con{f, F2}, f), True{},
                Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, f), F, Con{f, F2}, eF),
                K.bool.or_l(U32.is_eq(f, f), K.Mem(F2, f), pr.u32_eq_refl(f)))
              K.bool.case(K.Mem(L, f), {K.Mem(L, f) == False{} : Bool},
                hmL => Empty.absurd({K.Mem(L, f) == False{} : Bool}, pr.nodup_app_disj(L, F, f, hnd, hmL, hmF)),
                hfL => hfL))))))

def pr.fresh_gt_im(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hs: {Hp.Room(x, st, L) == True{} : Bool}) ->
  {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(st)) == True{} : Bool}:
  +hp = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +himfi = pr.fix_im_lt_fi(x, st, hfix)
  K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
    {U32.is_lt(Hp.Cx.im(x), R.Alloc.cell(st)) == True{} : Bool},
    ht => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, ht) :
        {U32.is_lt(Hp.Cx.im(x), Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free()))) == True{} : Bool}
      pr.u32_lt_le_trans(Hp.Cx.im(x), Hp.Cx.fi(x), Lg.St.next(st), himfi, pr.fix_fi_le_next(x, st, hfix))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hf) :
        {U32.is_lt(Hp.Cx.im(x), Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free()))) == True{} : Bool}
      +f = Lg.St.reg(st, Mc.R.free())
      pr.part_elim(Hp.V.free(st), x, st, L, {U32.is_lt(Hp.Cx.im(x), f) == True{} : Bool}, hp,
        F => efree => hnd => hown => hlen =>
          pr.free_list_head_elim(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), f, F, {U32.is_lt(Hp.Cx.im(x), f) == True{} : Bool}, hf, efree,
            k => F2 => ek => eF => htg => hr => (
              +hmF = Equal.trans(Bool, K.Mem(F, f), K.Mem(Con{f, F2}, f), True{},
                Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, f), F, Con{f, F2}, eF),
                K.bool.or_l(U32.is_eq(f, f), K.Mem(F2, f), pr.u32_eq_refl(f)))
              +ho = pr.all_own_mem(List.append(&2, U32, L, F), x, st, f, hown, pr.mem_app_r(L, F, f, hmF))
              +hfif = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), f), U32.is_lt(f, Lg.St.next(st)), ho)
              pr.u32_lt_le_trans(Hp.Cx.im(x), Hp.Cx.fi(x), f, himfi, hfif))))))

def pr.in_ne_fresh(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hs: {Hp.Room(x, st, L) == True{} : Bool}, +hin: {Hp.V.in(x, st, L, c) == True{} : Bool}) ->
  {U32.is_eq(R.Alloc.cell(st), c) == False{} : Bool}:
  +n = R.Alloc.cell(st)
  K.bool.case(U32.is_eq(n, c), {U32.is_eq(n, c) == False{} : Bool},
    heq => (
      +ec = pr.u32_eq_ok(n, c, heq)
      +hin2 = Equal.trans(Bool, Hp.V.in(x, st, L, n), Hp.V.in(x, st, L, c), True{},
        Equal.cong(U32, Bool, z => Hp.V.in(x, st, L, z), n, c, ec), hin)
      pr.or_elim(K.Mem(L, n), Hp.V.img(x, Lg.St.cells(st), n), {U32.is_eq(n, c) == False{} : Bool}, hin2,
        hmL => K.bool.tf2({U32.is_eq(n, c) == False{} : Bool}, K.Mem(L, n), hmL, pr.fresh_not_in_L(x, st, L, hs)),
        himg => (
          +hle = K.bool.and_r(Bool.not(U32.is_zero(n)), U32.is_le(n, Hp.Cx.im(x)),
            K.bool.and_l(Bool.not(U32.is_zero(n)) && U32.is_le(n, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), n, Mc.F.static()), himg))
          +h1 = pr.u32_lt_nat(Hp.Cx.im(x), n, pr.fresh_gt_im(x, st, L, hs))
          +h2 = pr.u32_le_nat(n, Hp.Cx.im(x), hle)
          Empty.absurd({U32.is_eq(n, c) == False{} : Bool},
            N.not_succ_le(U32.to_nat(Hp.Cx.im(x)), N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(n), U32.to_nat(Hp.Cx.im(x)), h1, h2)))))),
    hf => hf)

def pr.in_is_cell(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hs: {Hp.Room(x, st, L) == True{} : Bool}, +hin: {Hp.V.in(x, st, L, c) == True{} : Bool}) ->
  {Lg.St.is_cell(st, c) == True{} : Bool}:
  +hp = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  pr.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {Lg.St.is_cell(st, c) == True{} : Bool}, hin,
    hmL =>
      pr.part_elim(Hp.V.free(st), x, st, L, {Lg.St.is_cell(st, c) == True{} : Bool}, hp,
        F => efree => hnd => hown => hlen => (
          +ho = pr.all_own_mem(List.append(&2, U32, L, F), x, st, c, hown, pr.mem_app_l(L, F, c, hmL))
          +h1 = Equal.trans(Bool, U32.is_le(Lg.St.first(st), c), U32.is_le(Hp.Cx.fi(x), c), True{},
            Equal.cong(U32, Bool, z => U32.is_le(z, c), Lg.St.first(st), Hp.Cx.fi(x),
              Equal.sym(U32, Hp.Cx.fi(x), Lg.St.first(st), pr.fix_fi_eq(x, st, hfix))),
            K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), ho))
          +h2 = K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), ho)
          K.bool.or_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
            U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)),
            K.bool.and_i(U32.is_le(Lg.St.first(st), c), U32.is_lt(c, Lg.St.next(st)), h1, h2)))),
    himg => (
      +h12 = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), himg)
      +h1 = K.bool.and_l(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), h12)
      +h2 = Equal.trans(Bool, U32.is_le(c, Lg.St.image(st)), U32.is_le(c, Hp.Cx.im(x)), True{},
        Equal.cong(U32, Bool, z => U32.is_le(c, z), Lg.St.image(st), Hp.Cx.im(x),
          Equal.sym(U32, Hp.Cx.im(x), Lg.St.image(st), pr.fix_im_eq(x, st, hfix))),
        K.bool.and_r(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), h12))
      K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
        U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)),
        K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Lg.St.image(st)), h1, h2))))

def pr.is_cell_alloc_mono(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +c: U32,
  +hs: {Hp.Room(x, st, L) == True{} : Bool}, +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Lg.St.is_cell(R.Alloc.st(st, r), c) == True{} : Bool}:
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
    {Lg.St.is_cell(R.Alloc.st(st, r), c) == True{} : Bool},
    ht => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, ht) :
        {Lg.St.is_cell(R.Alloc.st.of(_, st, r), c) == True{} : Bool}
      Equal.trans(Bool, Lg.St.is_cell(Lg.St.alloc(st, r, R.Alloc.pages(st)), c),
        Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), U32.inc(Lg.St.next(st))), True{},
        pr.st_is_cell_alloc(st, r, R.Alloc.pages(st), c),
        pr.or_elim(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
          U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)),
          {Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), U32.inc(Lg.St.next(st))) == True{} : Bool}, hc,
          h1 => K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
            U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, U32.inc(Lg.St.next(st))), h1),
          h2 => (
            +hf = K.bool.and_l(U32.is_le(Lg.St.first(st), c), U32.is_lt(c, Lg.St.next(st)), h2)
            +hl = pr.u32_lt_trans(c, Lg.St.next(st), U32.inc(Lg.St.next(st)),
              K.bool.and_r(U32.is_le(Lg.St.first(st), c), U32.is_lt(c, Lg.St.next(st)), h2),
              pr.u32_lt_inc_of_le_cap(Lg.St.next(st), pr.fix_cap(x, st, hfix)))
            K.bool.or_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
              U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, U32.inc(Lg.St.next(st))),
              K.bool.and_i(U32.is_le(Lg.St.first(st), c), U32.is_lt(c, U32.inc(Lg.St.next(st))), hf, hl)))))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hf) :
        {Lg.St.is_cell(R.Alloc.st.of(_, st, r), c) == True{} : Bool}
      +f = Lg.St.reg(st, Mc.R.free())
      +s2 = Lg.St.set(Lg.St.set(st, r, f), Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f))
      Equal.trans(Bool, Lg.St.is_cell(R.Alloc.put(s2, f, Cr.Cir.Cell.zero()), c), Lg.St.is_cell(st, c), True{},
        Equal.trans(Bool, Lg.St.is_cell(R.Alloc.put(s2, f, Cr.Cir.Cell.zero()), c), Lg.St.is_cell(s2, c), Lg.St.is_cell(st, c),
          pr.put_is_cell(s2, f, Cr.Cir.Cell.zero(), c),
          Equal.trans(Bool, Lg.St.is_cell(s2, c), Lg.St.is_cell(Lg.St.set(st, r, f), c), Lg.St.is_cell(st, c),
            pr.st_is_cell_set(Lg.St.set(st, r, f), Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f), c),
            pr.st_is_cell_set(st, r, f, c))), hc)))

def pr.st_alloc_input(st: Cr.Cir.State, +r: Nat, +p: U32) -> {Lg.St.input(Lg.St.alloc(st, r, p)) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_set_input(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.input(Lg.St.set(st, r, v)) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.alloc_input(+st: Cr.Cir.State, +r: Nat) -> {Lg.St.input(R.Alloc.st(st, r)) == Lg.St.input(st) : List<&2, Word(8n)>}:
  K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
    {Lg.St.input(R.Alloc.st(st, r)) == Lg.St.input(st) : List<&2, Word(8n)>},
    ht => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, ht) :
        {Lg.St.input(R.Alloc.st.of(_, st, r)) == Lg.St.input(st) : List<&2, Word(8n)>}
      pr.st_alloc_input(st, r, R.Alloc.pages(st))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hf) :
        {Lg.St.input(R.Alloc.st.of(_, st, r)) == Lg.St.input(st) : List<&2, Word(8n)>}
      +f = Lg.St.reg(st, Mc.R.free())
      +s2 = Lg.St.set(Lg.St.set(st, r, f), Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f))
      Equal.trans(List<&2, Word(8n)>, Lg.St.input(R.Alloc.put(s2, f, Cr.Cir.Cell.zero())), Lg.St.input(s2), Lg.St.input(st),
        pr.put_input(s2, f, Cr.Cir.Cell.zero()),
        Equal.trans(List<&2, Word(8n)>, Lg.St.input(s2), Lg.St.input(Lg.St.set(st, r, f)), Lg.St.input(st),
          pr.st_set_input(Lg.St.set(st, r, f), Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f)),
          pr.st_set_input(st, r, f)))))

def pr.ev_eval_reg_make(+st: Cr.Cir.State, +r: Nat, +cv: Cr.Cir.Cell, +ws: List<&2, Nat>, +q: Nat,
  +hr3: {Nat.is_lt(r, Lg.St.nregs(st)) && Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)) && Bool.not(Nat.is_eq(r, Mc.R.free())) == True{} : Bool},
  +hwr: {K.Has(ws, r) == True{} : Bool}, +hwf: {K.Has(ws, Mc.R.free()) == True{} : Bool},
  +hn: {K.Has(ws, q) == False{} : Bool}) ->
  {Lg.Reg(R.Make.st(st, r, cv), q) == Lg.Reg(st, q) : Maybe<&2, U32>}:
  +hrq = K.has.ne(Nat.is_eq(r, q), q, ws, r, K.nat.is_eq_sym(q, r), hn, hwr)
  +hfq = K.has.ne(Nat.is_eq(Mc.R.free(), q), q, ws, Mc.R.free(), K.nat.is_eq_sym(q, Mc.R.free()), hn, hwf)
  Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(st, r, cv), q),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{R.Alloc.cell(st)},
      Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{R.Alloc.free(st)}, Lg.Reg(st, q))), Lg.Reg(st, q),
    R.make.regs(st, r, cv, q, hr3),
    Equal.trans(Maybe<&2, U32>,
      Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{R.Alloc.cell(st)},
        Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{R.Alloc.free(st)}, Lg.Reg(st, q))),
      Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{R.Alloc.free(st)}, Lg.Reg(st, q)), Lg.Reg(st, q),
      Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{R.Alloc.cell(st)},
        Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), q), Some{R.Alloc.free(st)}, Lg.Reg(st, q))),
        Nat.is_eq(r, q), False{}, hrq),
      Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{R.Alloc.free(st)}, Lg.Reg(st, q)),
        Nat.is_eq(Mc.R.free(), q), False{}, hfq)))

def pr.ev_eval_make(e: Cr.Cir.Expr, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +cv: Cr.Cir.Cell, +ws: List<&2, Nat>, +v: U32,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hr3: {Nat.is_lt(r, Lg.St.nregs(st)) && Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)) && Bool.not(Nat.is_eq(r, Mc.R.free())) == True{} : Bool},
  +hwr: {K.Has(ws, r) == True{} : Bool}, +hwf: {K.Has(ws, Mc.R.free()) == True{} : Bool},
  +he: {R.Ev(e, x, st, L, ws) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(e, R.Make.st(st, r, cv)) == Some{v} : Maybe<&2, U32>}:
  match e:
    case Cr.Cir.Expr.const{_}:
      he
    case Cr.Cir.Expr.get{+q}:
      +st2 = R.Make.st(st, r, cv)
      K.bool.case(K.Has(ws, q), {Lg.Reg(st2, q) == Some{v} : Maybe<&2, U32>},
        ht => (
          +en = Equal.trans(Maybe<&2, U32>, None{}, Bool.pick(Maybe<&2, U32>, K.Has(ws, q), None{}, Lg.Reg(st, q)), Some{v},
            Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, None{}, Lg.Reg(st, q)), True{}, K.Has(ws, q),
              Equal.sym(Bool, K.Has(ws, q), True{}, ht)), he)
          pr.none_ne_some(U32, {Lg.Reg(st2, q) == Some{v} : Maybe<&2, U32>}, v, en)),
        hf => (
          +er = Equal.trans(Maybe<&2, U32>, Lg.Reg(st, q), Bool.pick(Maybe<&2, U32>, K.Has(ws, q), None{}, Lg.Reg(st, q)), Some{v},
            Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, None{}, Lg.Reg(st, q)), False{}, K.Has(ws, q),
              Equal.sym(Bool, K.Has(ws, q), False{}, hf)), he)
          Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, q), Lg.Reg(st, q), Some{v},
            pr.ev_eval_reg_make(st, r, cv, ws, q, hr3, hwr, hwf, hf), er)))
    case Cr.Cir.Expr.op{+o, +a, +b}:
      +st2 = R.Make.st(st, r, cv)
      pr.eval_op_elim(o, R.Ev(a, x, st, L, ws), R.Ev(b, x, st, L, ws), v,
        {Cr.Cir.eval.op(o, Cr.Cir.eval(a, st2), Cr.Cir.eval(b, st2)) == Some{v} : Maybe<&2, U32>}, he,
        va => vb => ea => eb => eop => (
          +ia = pr.ev_eval_make(a, x, st, L, r, cv, ws, va, hs, hr3, hwr, hwf, ea)
          +ib = pr.ev_eval_make(b, x, st, L, r, cv, ws, vb, hs, hr3, hwr, hwf, eb)
          %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st2), Some{va}, ia) : {Cr.Cir.eval.op(o, _, Cr.Cir.eval(b, st2)) == Some{v} : Maybe<&2, U32>}
          %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(b, st2), Some{vb}, ib) : {Cr.Cir.eval.op(o, Some{va}, _) == Some{v} : Maybe<&2, U32>}
          Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Wa.Wasm.op(o, va, vb), v, eop)))
    case Cr.Cir.Expr.eqz{+a}:
      +st2 = R.Make.st(st, r, cv)
      pr.eval_eqz_elim(R.Ev(a, x, st, L, ws), v, {Cr.Cir.eval.eqz(Cr.Cir.eval(a, st2)) == Some{v} : Maybe<&2, U32>}, he,
        va => ea => eez => (
          +ia = pr.ev_eval_make(a, x, st, L, r, cv, ws, va, hs, hr3, hwr, hwf, ea)
          %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st2), Some{va}, ia) : {Cr.Cir.eval.eqz(_) == Some{v} : Maybe<&2, U32>}
          Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Bool.to_u32(U32.is_zero(va)), v, eez)))
    case Cr.Cir.Expr.field{+k, +ce}:
      +st2 = R.Make.st(st, r, cv)
      pr.ev_field_elim(k, R.Ev(ce, x, st, L, ws), x, st, L, v, {Cr.Cir.eval.field(k, Cr.Cir.eval(ce, st2), st2) == Some{v} : Maybe<&2, U32>}, he,
        c => ec => hin => efd => (
          +ic = pr.ev_eval_make(ce, x, st, L, r, cv, ws, c, hs, hr3, hwr, hwf, ec)
          +his = Equal.trans(Bool, Lg.St.is_cell(st2, c), Lg.St.is_cell(R.Alloc.st(st, r), c), True{},
            pr.put_is_cell(R.Alloc.st(st, r), R.Alloc.cell(st), cv, c),
            pr.is_cell_alloc_mono(x, st, L, r, c, hs, pr.in_is_cell(x, st, L, c, hs, hin)))
          +eg = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Lg.St.cells(st2), c),
            Cr.Cir.Cells.get(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), cv), c), Cr.Cir.Cells.get(Lg.St.cells(st), c),
            Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, c), Lg.St.cells(st2),
              Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), cv), pr.put_alloc_cells(st, r, cv)),
            pr.cells_get_set_ne(Lg.St.cells(st), R.Alloc.cell(st), cv, c, pr.in_ne_fresh(x, st, L, c, hs, hin)))
          %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(ce, st2), Some{c}, ic) : {Cr.Cir.eval.field(k, _, st2) == Some{v} : Maybe<&2, U32>}
          Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.field(k, Some{c}, st2), Some{Hp.Fd(k, Lg.St.cells(st2), c)}, Some{v},
            pr.eval_field_cell(k, c, st2, his),
            Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(k, Lg.St.cells(st2), c), v,
              Equal.trans(U32, Hp.Fd(k, Lg.St.cells(st2), c), Hp.Fd(k, Lg.St.cells(st), c), v,
                Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(k, z),
                  Cr.Cir.Cells.get(Lg.St.cells(st2), c), Cr.Cir.Cells.get(Lg.St.cells(st), c), eg), efd)))))
    case Cr.Cir.Expr.byte{+ie}:
      +st2 = R.Make.st(st, r, cv)
      pr.eval_byte_elim(R.Ev(ie, x, st, L, ws), Lg.St.input(st), v,
        {Cr.Cir.eval.byte(Cr.Cir.eval(ie, st2), Cr.Cir.eval.input(st2)) == Some{v} : Maybe<&2, U32>}, he,
        i => ei => eb => (
          +ii = pr.ev_eval_make(ie, x, st, L, r, cv, ws, i, hs, hr3, hwr, hwf, ei)
          +hinp = Equal.trans(List<&2, Word(8n)>, Lg.St.input(st2), Lg.St.input(R.Alloc.st(st, r)), Lg.St.input(st),
            pr.put_input(R.Alloc.st(st, r), R.Alloc.cell(st), cv), pr.alloc_input(st, r))
          %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(ie, st2), Some{i}, ii) :
            {Cr.Cir.eval.byte(_, Cr.Cir.eval.input(st2)) == Some{v} : Maybe<&2, U32>}
          %Equal.sym(List<&2, Word(8n)>, Cr.Cir.eval.input(st2), Lg.St.input(st),
            Equal.trans(List<&2, Word(8n)>, Cr.Cir.eval.input(st2), Lg.St.input(st2), Lg.St.input(st), pr.eval_input_eq(st2), hinp)) :
            {Cr.Cir.eval.byte(Some{i}, _) == Some{v} : Maybe<&2, U32>}
          eb))
    case Cr.Cir.Expr.size{}:
      +st2 = R.Make.st(st, r, cv)
      +hinp = Equal.trans(List<&2, Word(8n)>, Lg.St.input(st2), Lg.St.input(R.Alloc.st(st, r)), Lg.St.input(st),
        pr.put_input(R.Alloc.st(st, r), R.Alloc.cell(st), cv), pr.alloc_input(st, r))
      Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.size(st2), Cr.Cir.eval.size(st), Some{v}, pr.eval_size_eq(st2, st, hinp), he)

def pr.ev_after_make_st(+e: Cr.Cir.Expr, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +cv: Cr.Cir.Cell, +v: U32,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.free())) == True{} : Bool},
  +he: {R.Ev(e, x, st, L, [r, Mc.R.free()]) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(e, R.Make.st(st, r, cv)) == Some{v} : Maybe<&2, U32>}:
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +enr = pr.fix_nregs(x, st, hfix)
  +hrlt0 = K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr)
  +hnf = K.bool.and_r(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr)
  +hrlt = Equal.trans(Bool, Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(r, Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), Lg.St.nregs(st), Mc.Mach.regs(), enr), hrlt0)
  +hflt = Equal.trans(Bool, Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.free(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.free(), z), Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
  +hr3 = K.bool.and_i(Nat.is_lt(r, Lg.St.nregs(st)) && Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)),
    Bool.not(Nat.is_eq(r, Mc.R.free())),
    K.bool.and_i(Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), hrlt, hflt), hnf)
  +hwr = K.bool.or_l(Nat.is_eq(r, r), K.Has([Mc.R.free()], r), K.nat.is_eq_refl(r))
  +hwf = K.bool.or_r(Nat.is_eq(r, Mc.R.free()), K.Has([Mc.R.free()], Mc.R.free()), {==})
  pr.ev_eval_make(e, x, st, L, r, cv, [r, Mc.R.free()], v, hs, hr3, hwr, hwf, he)

def pr.st_put_alloc_zero(st: Cr.Cir.State, +r: Nat, +p: U32) ->
  {R.Alloc.put(Lg.St.alloc(st, r, p), Lg.St.next(st), Cr.Cir.Cell.zero()) == Lg.St.alloc(st, r, p) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{regs, cells, +next, first, image, pages, limit, input, out, outn}:
      Equal.cong(Cr.Cir.Cells, Cr.Cir.State,
        z => Cr.Cir.State{List.set(&2, U32, regs, r, next), z, U32.inc(next), first, image, p, limit, input, out, outn},
        Cr.Cir.Cells.set(Cr.Cir.Cells.set(cells, next, Cr.Cir.Cell.zero()), next, Cr.Cir.Cell.zero()),
        Cr.Cir.Cells.set(cells, next, Cr.Cir.Cell.zero()),
        pr.cells_set_over(cells, next, Cr.Cir.Cell.zero(), Cr.Cir.Cell.zero()))

def pr.make_st_zero(+st: Cr.Cir.State, +r: Nat) -> {R.Make.st(st, r, Cr.Cir.Cell.zero()) == R.Alloc.st(st, r) : Cr.Cir.State}:
  K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
    {R.Make.st(st, r, Cr.Cir.Cell.zero()) == R.Alloc.st(st, r) : Cr.Cir.State},
    ht => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, ht) :
        {R.Alloc.put(R.Alloc.st.of(_, st, r), Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free())), Cr.Cir.Cell.zero()) ==
          R.Alloc.st.of(_, st, r) : Cr.Cir.State}
      pr.st_put_alloc_zero(st, r, R.Alloc.pages(st))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hf) :
        {R.Alloc.put(R.Alloc.st.of(_, st, r), Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free())), Cr.Cir.Cell.zero()) ==
          R.Alloc.st.of(_, st, r) : Cr.Cir.State}
      +f = Lg.St.reg(st, Mc.R.free())
      pr.put_over(Lg.St.set(Lg.St.set(st, r, f), Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f)), f, Cr.Cir.Cell.zero(), Cr.Cir.Cell.zero())))

def pr.make_reg_self(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell,
  +hr3: {Nat.is_lt(r, Lg.St.nregs(st)) && Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)) && Bool.not(Nat.is_eq(r, Mc.R.free())) == True{} : Bool}) ->
  {Lg.Reg(R.Make.st(st, r, v), r) == Some{R.Alloc.cell(st)} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(st, r, v), r),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, r), Some{R.Alloc.cell(st)},
      Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), r), Some{R.Alloc.free(st)}, Lg.Reg(st, r))),
    Some{R.Alloc.cell(st)}, R.make.regs(st, r, v, r, hr3),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{R.Alloc.cell(st)},
      Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), r), Some{R.Alloc.free(st)}, Lg.Reg(st, r))),
      Nat.is_eq(r, r), True{}, K.nat.is_eq_refl(r)))

def pr.make_is_cell_self(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.free())) == True{} : Bool}) ->
  {Lg.St.is_cell(R.Make.st(st, r, v), R.Alloc.cell(st)) == True{} : Bool}:
  Equal.trans(Bool, Lg.St.is_cell(R.Make.st(st, r, v), R.Alloc.cell(st)), Lg.St.is_cell(R.Alloc.st(st, r), R.Alloc.cell(st)), True{},
    pr.put_is_cell(R.Alloc.st(st, r), R.Alloc.cell(st), v, R.Alloc.cell(st)), R.alloc.cell(x, st, L, r, hs, hr))

def pr.make_stores(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +b: Nat,
  +h: Cr.Cir.Expr, +a: Cr.Cir.Expr, +be: Cr.Cir.Expr, +ce: Cr.Cir.Expr,
  +hv: U32, +av: U32, +bv: U32, +cv: U32,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.free())) == True{} : Bool},
  +eh: {R.Ev(h, x, st, L, [r, Mc.R.free()]) == Some{hv} : Maybe<&2, U32>},
  +ea: {R.Ev(a, x, st, L, [r, Mc.R.free()]) == Some{av} : Maybe<&2, U32>},
  +eb: {R.Ev(be, x, st, L, [r, Mc.R.free()]) == Some{bv} : Maybe<&2, U32>},
  +ec: {R.Ev(ce, x, st, L, [r, Mc.R.free()]) == Some{cv} : Maybe<&2, U32>},
  +hcap: {U32.is_le(Lg.St.next(R.Alloc.st(st, r)), 214748364) == True{} : Bool}) ->
  Lg.WP(Mc.M.do([
    Mc.M.st(0n, Mc.M.g(r), h),
    Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)),
    Mc.M.st(2n, Mc.M.g(r), a),
    Mc.M.st(3n, Mc.M.g(r), be),
    Mc.M.st(4n, Mc.M.g(r), ce)]), b,
    k => st2 => {st2 == R.Make.st(st, r, Cr.Cir.Cell{hv, 1, av, bv, cv}) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No, R.Alloc.st(st, r)):
  +n = R.Alloc.cell(st)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +enr = pr.fix_nregs(x, st, hfix)
  +hrlt0 = K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr)
  +hnf = K.bool.and_r(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr)
  +hrlt = Equal.trans(Bool, Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(r, Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), Lg.St.nregs(st), Mc.Mach.regs(), enr), hrlt0)
  +hflt = Equal.trans(Bool, Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.free(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.free(), z), Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
  +hr3 = K.bool.and_i(Nat.is_lt(r, Lg.St.nregs(st)) && Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)),
    Bool.not(Nat.is_eq(r, Mc.R.free())),
    K.bool.and_i(Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), hrlt, hflt), hnf)
  +s0 = R.Alloc.st(st, r)
  +es0 = Equal.sym(Cr.Cir.State, R.Make.st(st, r, Cr.Cir.Cell.zero()), s0, pr.make_st_zero(st, r))
  +v0 = Cr.Cir.Cell.zero()
  +v1 = {Cr.Cir.Cell{hv, 0, 0, 0, 0} : Cr.Cir.Cell}
  +v2 = {Cr.Cir.Cell{hv, 1, 0, 0, 0} : Cr.Cir.Cell}
  +v3 = {Cr.Cir.Cell{hv, 1, av, 0, 0} : Cr.Cir.Cell}
  +v4 = {Cr.Cir.Cell{hv, 1, av, bv, 0} : Cr.Cir.Cell}
  +v5 = {Cr.Cir.Cell{hv, 1, av, bv, cv} : Cr.Cir.Cell}
  +m0 = R.Make.st(st, r, v0)
  +m1 = R.Make.st(st, r, v1)
  +m2 = R.Make.st(st, r, v2)
  +m3 = R.Make.st(st, r, v3)
  +m4 = R.Make.st(st, r, v4)
  +m5 = R.Make.st(st, r, v5)
  +hcap5 = Equal.trans(Bool, U32.is_le(Lg.St.next(m5), 214748364), U32.is_le(Lg.St.next(s0), 214748364), True{},
    Equal.cong(U32, Bool, z => U32.is_le(z, 214748364), Lg.St.next(m5), Lg.St.next(s0), pr.put_next(s0, n, v5)), hcap)
  %Equal.sym(Cr.Cir.State, s0, m0, es0) :
    Lg.WP(Mc.M.do([
      Mc.M.st(0n, Mc.M.g(r), h),
      Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)),
      Mc.M.st(2n, Mc.M.g(r), a),
      Mc.M.st(3n, Mc.M.g(r), be),
      Mc.M.st(4n, Mc.M.g(r), ce)]), b,
      k => st2 => {st2 == m5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No, _)
  Lg.wp.store(0n, Mc.M.g(r), h, m0, b,
    k0 => t => Lg.WP(Mc.M.do([
      Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)),
      Mc.M.st(2n, Mc.M.g(r), a),
      Mc.M.st(3n, Mc.M.g(r), be),
      Mc.M.st(4n, Mc.M.g(r), ce)]), b,
      k => st2 => {st2 == m5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, j => y => k0(j, y), t),
    j => y => Lg.No(j, y), n, hv, pr.make_reg_self(st, r, v0, hr3), pr.ev_after_make_st(h, x, st, L, r, v0, hv, hs, hr, eh), pr.make_is_cell_self(x, st, L, r, v0, hs, hr),
    (
      %Equal.sym(Cr.Cir.State, Lg.St.store(m0, 0n, n, hv), m1, pr.st_store_put(s0, n, v0, 0n, hv)) :
        Lg.WP(Mc.M.do([
          Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)),
          Mc.M.st(2n, Mc.M.g(r), a),
          Mc.M.st(3n, Mc.M.g(r), be),
          Mc.M.st(4n, Mc.M.g(r), ce)]), b,
          k => st2 => {st2 == m5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No, _)
      Lg.wp.store(1n, Mc.M.g(r), Mc.M.c(1), m1, b,
        k0 => t => Lg.WP(Mc.M.do([
          Mc.M.st(2n, Mc.M.g(r), a),
          Mc.M.st(3n, Mc.M.g(r), be),
          Mc.M.st(4n, Mc.M.g(r), ce)]), b,
          k => st2 => {st2 == m5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, j => y => k0(j, y), t),
        j => y => Lg.No(j, y), n, 1, pr.make_reg_self(st, r, v1, hr3), {==}, pr.make_is_cell_self(x, st, L, r, v1, hs, hr),
        (
          %Equal.sym(Cr.Cir.State, Lg.St.store(m1, 1n, n, 1), m2, pr.st_store_put(s0, n, v1, 1n, 1)) :
            Lg.WP(Mc.M.do([
              Mc.M.st(2n, Mc.M.g(r), a),
              Mc.M.st(3n, Mc.M.g(r), be),
              Mc.M.st(4n, Mc.M.g(r), ce)]), b,
              k => st2 => {st2 == m5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No, _)
          Lg.wp.store(2n, Mc.M.g(r), a, m2, b,
            k0 => t => Lg.WP(Mc.M.do([
              Mc.M.st(3n, Mc.M.g(r), be),
              Mc.M.st(4n, Mc.M.g(r), ce)]), b,
              k => st2 => {st2 == m5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, j => y => k0(j, y), t),
            j => y => Lg.No(j, y), n, av, pr.make_reg_self(st, r, v2, hr3), pr.ev_after_make_st(a, x, st, L, r, v2, av, hs, hr, ea), pr.make_is_cell_self(x, st, L, r, v2, hs, hr),
            (
              %Equal.sym(Cr.Cir.State, Lg.St.store(m2, 2n, n, av), m3, pr.st_store_put(s0, n, v2, 2n, av)) :
                Lg.WP(Mc.M.do([
                  Mc.M.st(3n, Mc.M.g(r), be),
                  Mc.M.st(4n, Mc.M.g(r), ce)]), b,
                  k => st2 => {st2 == m5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No, _)
              Lg.wp.store(3n, Mc.M.g(r), be, m3, b,
                k0 => t => Lg.WP(Mc.M.do([Mc.M.st(4n, Mc.M.g(r), ce)]), b,
                  k => st2 => {st2 == m5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, j => y => k0(j, y), t),
                j => y => Lg.No(j, y), n, bv, pr.make_reg_self(st, r, v3, hr3), pr.ev_after_make_st(be, x, st, L, r, v3, bv, hs, hr, eb), pr.make_is_cell_self(x, st, L, r, v3, hs, hr),
                (
                  %Equal.sym(Cr.Cir.State, Lg.St.store(m3, 3n, n, bv), m4, pr.st_store_put(s0, n, v3, 3n, bv)) :
                    Lg.WP(Mc.M.do([Mc.M.st(4n, Mc.M.g(r), ce)]), b,
                      k => st2 => {st2 == m5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No, _)
                  Lg.wp.store(4n, Mc.M.g(r), ce, m4, b,
                    k => st2 => {st2 == m5 : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool},
                    j => y => Lg.No(j, y), n, cv, pr.make_reg_self(st, r, v4, hr3), pr.ev_after_make_st(ce, x, st, L, r, v4, cv, hs, hr, ec), pr.make_is_cell_self(x, st, L, r, v4, hs, hr),
                    (pr.st_store_put(s0, n, v4, 4n, cv),
                     Equal.trans(Bool, U32.is_le(Lg.St.next(Lg.St.store(m4, 4n, n, cv)), 214748364),
                       U32.is_le(Lg.St.next(m5), 214748364), True{},
                       Equal.cong(Cr.Cir.State, Bool, z => U32.is_le(Lg.St.next(z), 214748364),
                         Lg.St.store(m4, 4n, n, cv), m5, pr.st_store_put(s0, n, v4, 4n, cv)), hcap5)))))))))))

def pr.make_after_alloc(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +bg: Nat,
  +h: Cr.Cir.Expr, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +c: Cr.Cir.Expr,
  +hv: U32, +av: U32, +bv: U32, +cv: U32,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.free())) == True{} : Bool},
  +eh: {R.Ev(h, x, st, L, [r, Mc.R.free()]) == Some{hv} : Maybe<&2, U32>},
  +ea: {R.Ev(a, x, st, L, [r, Mc.R.free()]) == Some{av} : Maybe<&2, U32>},
  +eb: {R.Ev(b, x, st, L, [r, Mc.R.free()]) == Some{bv} : Maybe<&2, U32>},
  +ec: {R.Ev(c, x, st, L, [r, Mc.R.free()]) == Some{cv} : Maybe<&2, U32>},
  +t: Cr.Cir.State,
  p: {t == R.Alloc.st(st, r) : Cr.Cir.State} & {U32.is_le(Lg.St.next(t), 214748364) == True{} : Bool}) ->
  Lg.WP(Mc.M.do([
    Mc.M.st(0n, Mc.M.g(r), h),
    Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)),
    Mc.M.st(2n, Mc.M.g(r), a),
    Mc.M.st(3n, Mc.M.g(r), b),
    Mc.M.st(4n, Mc.M.g(r), c)]), bg,
    k => st2 => {st2 == R.Make.st(st, r, Cr.Cir.Cell{hv, 1, av, bv, cv}) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No, t):
  match p:
    case (+et, +hcap):
      %Equal.sym(Cr.Cir.State, t, R.Alloc.st(st, r), et) :
        Lg.WP(Mc.M.do([
          Mc.M.st(0n, Mc.M.g(r), h),
          Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)),
          Mc.M.st(2n, Mc.M.g(r), a),
          Mc.M.st(3n, Mc.M.g(r), b),
          Mc.M.st(4n, Mc.M.g(r), c)]), bg,
          k => st2 => {st2 == R.Make.st(st, r, Cr.Cir.Cell{hv, 1, av, bv, cv}) : Cr.Cir.State} &
            {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No, _)
      +hcap0 = Equal.trans(Bool, U32.is_le(Lg.St.next(R.Alloc.st(st, r)), 214748364), U32.is_le(Lg.St.next(t), 214748364), True{},
        Equal.cong(Cr.Cir.State, Bool, z => U32.is_le(Lg.St.next(z), 214748364), R.Alloc.st(st, r), t,
          Equal.sym(Cr.Cir.State, t, R.Alloc.st(st, r), et)), hcap)
      pr.make_stores(x, st, L, r, bg, h, a, b, c, hv, av, bv, cv, hs, hr, eh, ea, eb, ec, hcap0)

def R.make.spec(x, st, L, r, h, a, b, c, hv, av, bv, cv, hs, hr, he):
  +eh = pr.evs_con_l(R.Ev(h, x, st, L, [r, Mc.R.free()]), R.Evs([a, b, c], x, st, L, [r, Mc.R.free()]), hv, [av, bv, cv], he)
  +hr1 = pr.evs_con_r(R.Ev(h, x, st, L, [r, Mc.R.free()]), R.Evs([a, b, c], x, st, L, [r, Mc.R.free()]), hv, [av, bv, cv], he)
  +ea = pr.evs_con_l(R.Ev(a, x, st, L, [r, Mc.R.free()]), R.Evs([b, c], x, st, L, [r, Mc.R.free()]), av, [bv, cv], hr1)
  +hr2 = pr.evs_con_r(R.Ev(a, x, st, L, [r, Mc.R.free()]), R.Evs([b, c], x, st, L, [r, Mc.R.free()]), av, [bv, cv], hr1)
  +eb = pr.evs_con_l(R.Ev(b, x, st, L, [r, Mc.R.free()]), R.Evs([c], x, st, L, [r, Mc.R.free()]), bv, [cv], hr2)
  +hr3 = pr.evs_con_r(R.Ev(b, x, st, L, [r, Mc.R.free()]), R.Evs([c], x, st, L, [r, Mc.R.free()]), bv, [cv], hr2)
  +ec = pr.evs_con_l(R.Ev(c, x, st, L, [r, Mc.R.free()]), Some{[]}, cv, [], hr3)
  +bg = I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
  ta = R.alloc.spec(x, st, L, r, hs, hr)
  tw = Lg.tot.wk(Mc.M.alloc(r), st, bg, bg,
    st2 => {st2 == R.Alloc.st(st, r) : Cr.Cir.State} & {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool},
    t => Lg.WP(Mc.M.do([
      Mc.M.st(0n, Mc.M.g(r), h),
      Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)),
      Mc.M.st(2n, Mc.M.g(r), a),
      Mc.M.st(3n, Mc.M.g(r), b),
      Mc.M.st(4n, Mc.M.g(r), c)]), bg,
      k => st2 => {st2 == R.Make.st(st, r, Cr.Cir.Cell{hv, 1, av, bv, cv}) : Cr.Cir.State} &
        {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No, t),
    Lg.No, Lg.No, pr.fromT(Nat.is_le(bg, bg), N.le_refl(bg)),
    t => p => pr.make_after_alloc(x, st, L, r, bg, h, a, b, c, hv, av, bv, cv, hs, hr, eh, ea, eb, ec, t, p),
    k => y => h0 => h0, ta)
  Lg.tot.of_wp(Mc.M.make(r, h, a, b, c), st, bg,
    k => st2 => {st2 == R.Make.st(st, r, Cr.Cir.Cell{hv, 1, av, bv, cv}) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, Lg.No,
    Lg.wp.of_tot(Mc.M.alloc(r), st, bg,
      k0 => t => Lg.WP(Mc.M.do([
        Mc.M.st(0n, Mc.M.g(r), h),
        Mc.M.st(1n, Mc.M.g(r), Mc.M.c(1)),
        Mc.M.st(2n, Mc.M.g(r), a),
        Mc.M.st(3n, Mc.M.g(r), b),
        Mc.M.st(4n, Mc.M.g(r), c)]), bg,
        k => st2 => {st2 == R.Make.st(st, r, Cr.Cir.Cell{hv, 1, av, bv, cv}) : Cr.Cir.State} &
          {U32.is_le(Lg.St.next(st2), 214748364) == True{} : Bool}, j => y => k0(j, y), t),
      Lg.No, tw))

# =============================================================================
# Section 4A: List, Mem, Nodup, Remove, Counting, and V.all.in Helpers
# =============================================================================

def pr.mem_app_or(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +hm: {K.Mem(List.append(&2, U32, xs, ys), c) == True{} : Bool}) ->
  {Bool.or(K.Mem(xs, c), K.Mem(ys, c)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hm
    case Con{+a, +rest}:
      pr.or_elim(U32.is_eq(a, c), K.Mem(List.append(&2, U32, rest, ys), c),
        {Bool.or(Bool.or(U32.is_eq(a, c), K.Mem(rest, c)), K.Mem(ys, c)) == True{} : Bool}, hm,
        heq => K.bool.or_l(Bool.or(U32.is_eq(a, c), K.Mem(rest, c)), K.Mem(ys, c),
          K.bool.or_l(U32.is_eq(a, c), K.Mem(rest, c), heq)),
        hrest => pr.or_elim(K.Mem(rest, c), K.Mem(ys, c),
          {Bool.or(Bool.or(U32.is_eq(a, c), K.Mem(rest, c)), K.Mem(ys, c)) == True{} : Bool},
          pr.mem_app_or(rest, ys, c, hrest),
          hl => K.bool.or_l(Bool.or(U32.is_eq(a, c), K.Mem(rest, c)), K.Mem(ys, c),
            K.bool.or_r(U32.is_eq(a, c), K.Mem(rest, c), hl)),
          hr => K.bool.or_r(Bool.or(U32.is_eq(a, c), K.Mem(rest, c)), K.Mem(ys, c), hr)))

def pr.mem_app_elim(+xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32, -G: Type,
  +hm: {K.Mem(List.append(&2, U32, xs, ys), c) == True{} : Bool},
  fl: @+hl: {K.Mem(xs, c) == True{} : Bool} -> G,
  fr: @+hr: {K.Mem(ys, c) == True{} : Bool} -> G) -> G:
  pr.or_elim(K.Mem(xs, c), K.Mem(ys, c), G, pr.mem_app_or(xs, ys, c, hm), fl, fr)

def pr.mem_app_f(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +h1: {K.Mem(xs, c) == False{} : Bool}, +h2: {K.Mem(ys, c) == False{} : Bool}) ->
  {K.Mem(List.append(&2, U32, xs, ys), c) == False{} : Bool}:
  match xs:
    case Nil{}:
      h2
    case Con{+a, +rest}:
      +ha = pr.or_fl(U32.is_eq(a, c), K.Mem(rest, c), h1)
      +hr = pr.or_fr(U32.is_eq(a, c), K.Mem(rest, c), h1)
      K.bool.or_f(U32.is_eq(a, c), K.Mem(List.append(&2, U32, rest, ys), c), ha, pr.mem_app_f(rest, ys, c, hr, h2))

def pr.mem_app_nil(xs: List<&2, U32>) -> {List.append(&2, U32, xs, Nil{}) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{a, z},
        List.append(&2, U32, rest, Nil{}), rest, pr.mem_app_nil(rest))

def pr.mem_con_self(+a: U32, +xs: List<&2, U32>) -> {K.Mem(Con{a, xs}, a) == True{} : Bool}:
  K.bool.or_l(U32.is_eq(a, a), K.Mem(xs, a), pr.u32_eq_refl(a))

def pr.mem_con_ne(+a: U32, +xs: List<&2, U32>, +c: U32,
  +hne: {U32.is_eq(a, c) == False{} : Bool}, +hxs: {K.Mem(xs, c) == False{} : Bool}) ->
  {K.Mem(Con{a, xs}, c) == False{} : Bool}:
  K.bool.or_f(U32.is_eq(a, c), K.Mem(xs, c), hne, hxs)

def pr.u32_eq_sym(+a: U32, +b: U32) -> {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool}:
  K.bool.case(U32.is_eq(a, b), {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool},
    ht => (
      +e = pr.u32_eq_ok(a, b, ht)
      +hr = Equal.trans(Bool, U32.is_eq(b, a), U32.is_eq(a, a), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, a), b, a, Equal.sym(U32, a, b, e)), pr.u32_eq_refl(a))
      Equal.trans(Bool, U32.is_eq(a, b), True{}, U32.is_eq(b, a), ht, Equal.sym(Bool, U32.is_eq(b, a), True{}, hr))),
    hf => K.bool.case(U32.is_eq(b, a), {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool},
      ht2 => (
        +e = pr.u32_eq_ok(b, a, ht2)
        +hl = Equal.trans(Bool, U32.is_eq(a, b), U32.is_eq(b, b), True{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, b), a, b, Equal.sym(U32, b, a, e)), pr.u32_eq_refl(b))
        K.bool.tf2({U32.is_eq(a, b) == U32.is_eq(b, a) : Bool}, U32.is_eq(a, b), hl, hf)),
      hf2 => Equal.trans(Bool, U32.is_eq(a, b), False{}, U32.is_eq(b, a), hf, Equal.sym(Bool, U32.is_eq(b, a), False{}, hf2))))

def pr.u32_ne_sym(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(b, a), U32.is_eq(a, b), False{}, pr.u32_eq_sym(b, a), h)

def pr.nodup_app_l(xs: List<&2, U32>, +ys: List<&2, U32>,
  +h: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}) -> {Hp.V.nodup(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +hm = K.bool.not_t(K.Mem(List.append(&2, U32, rest, ys), a),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)), h))
      +hr = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)), h)
      +hnm = K.bool.case(K.Mem(rest, a), {K.Mem(rest, a) == False{} : Bool},
        ht => K.bool.tf2({K.Mem(rest, a) == False{} : Bool}, K.Mem(List.append(&2, U32, rest, ys), a),
          pr.mem_app_l(rest, ys, a, ht), hm),
        hf => hf)
      K.bool.and_i(Bool.not(K.Mem(rest, a)), Hp.V.nodup(rest),
        Equal.cong(Bool, Bool, z => Bool.not(z), K.Mem(rest, a), False{}, hnm), pr.nodup_app_l(rest, ys, hr))

def pr.nodup_app_r(xs: List<&2, U32>, +ys: List<&2, U32>,
  +h: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}) -> {Hp.V.nodup(ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+a, +rest}:
      pr.nodup_app_r(rest, ys,
        K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)), h))

def pr.nodup_move_mid(xs: List<&2, U32>, +a: U32, +ys: List<&2, U32>,
  +h: {Hp.V.nodup(List.append(&2, U32, xs, Con{a, ys})) == True{} : Bool}) ->
  {Hp.V.nodup(Con{a, List.append(&2, U32, xs, ys)}) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+b, +rest}:
      +hnb = K.bool.not_t(K.Mem(List.append(&2, U32, rest, Con{a, ys}), b),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, Con{a, ys}), b)), Hp.V.nodup(List.append(&2, U32, rest, Con{a, ys})), h))
      +hnd = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, Con{a, ys}), b)), Hp.V.nodup(List.append(&2, U32, rest, Con{a, ys})), h)
      +ih = pr.nodup_move_mid(rest, a, ys, hnd)
      +hna = K.bool.not_t(K.Mem(List.append(&2, U32, rest, ys), a),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)), ih))
      +hnd2 = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)), ih)
      +hba = K.bool.case(U32.is_eq(b, a), {U32.is_eq(b, a) == False{} : Bool},
        ht => (
          +e = pr.u32_eq_ok(b, a, ht)
          +hm = pr.mem_app_r(rest, Con{a, ys}, b,
            Equal.trans(Bool, K.Mem(Con{a, ys}, b), K.Mem(Con{a, ys}, a), True{},
              Equal.cong(U32, Bool, z => K.Mem(Con{a, ys}, z), b, a, e), pr.mem_con_self(a, ys)))
          K.bool.tf2({U32.is_eq(b, a) == False{} : Bool}, K.Mem(List.append(&2, U32, rest, Con{a, ys}), b), hm, hnb)),
        hf => hf)
      +hnb2 = K.bool.case(K.Mem(List.append(&2, U32, rest, ys), b), {K.Mem(List.append(&2, U32, rest, ys), b) == False{} : Bool},
        ht => pr.mem_app_elim(rest, ys, b, {K.Mem(List.append(&2, U32, rest, ys), b) == False{} : Bool}, ht,
          hl => K.bool.tf2({K.Mem(List.append(&2, U32, rest, ys), b) == False{} : Bool},
            K.Mem(List.append(&2, U32, rest, Con{a, ys}), b), pr.mem_app_l(rest, Con{a, ys}, b, hl), hnb),
          hr => K.bool.tf2({K.Mem(List.append(&2, U32, rest, ys), b) == False{} : Bool},
            K.Mem(List.append(&2, U32, rest, Con{a, ys}), b),
            pr.mem_app_r(rest, Con{a, ys}, b, K.bool.or_r(U32.is_eq(a, b), K.Mem(ys, b), hr)), hnb)),
        hf => hf)
      +hna2 = pr.mem_con_ne(b, List.append(&2, U32, rest, ys), a, hba, hna)
      +hnd3 = K.bool.and_i(Bool.not(K.Mem(List.append(&2, U32, rest, ys), b)), Hp.V.nodup(List.append(&2, U32, rest, ys)),
        Equal.cong(Bool, Bool, z => Bool.not(z), K.Mem(List.append(&2, U32, rest, ys), b), False{}, hnb2), hnd2)
      K.bool.and_i(Bool.not(K.Mem(Con{b, List.append(&2, U32, rest, ys)}, a)),
        Hp.V.nodup(Con{b, List.append(&2, U32, rest, ys)}),
        Equal.cong(Bool, Bool, z => Bool.not(z), K.Mem(Con{b, List.append(&2, U32, rest, ys)}, a), False{}, hna2), hnd3)

def pr.all_own_move_mid(xs: List<&2, U32>, +a: U32, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +h: {Hp.V.all.own(List.append(&2, U32, xs, Con{a, ys}), x, st) == True{} : Bool}) ->
  {Hp.V.all.own(Con{a, List.append(&2, U32, xs, ys)}, x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+b, +rest}:
      +hb = K.bool.and_l(Hp.V.own(x, st, b), Hp.V.all.own(List.append(&2, U32, rest, Con{a, ys}), x, st), h)
      +hr = K.bool.and_r(Hp.V.own(x, st, b), Hp.V.all.own(List.append(&2, U32, rest, Con{a, ys}), x, st), h)
      +ih = pr.all_own_move_mid(rest, a, ys, x, st, hr)
      +ha = K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), ih)
      +hr2 = K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), ih)
      K.bool.and_i(Hp.V.own(x, st, a), Hp.V.all.own(Con{b, List.append(&2, U32, rest, ys)}, x, st), ha,
        K.bool.and_i(Hp.V.own(x, st, b), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), hb, hr2))

def pr.len_app_con(xs: List<&2, U32>, +a: U32, +ys: List<&2, U32>) ->
  {List.length(&2, U32, List.append(&2, U32, xs, Con{a, ys})) == 1n+List.length(&2, U32, List.append(&2, U32, xs, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z,
        List.length(&2, U32, List.append(&2, U32, rest, Con{a, ys})),
        1n+List.length(&2, U32, List.append(&2, U32, rest, ys)), pr.len_app_con(rest, a, ys))

def pr.len_app(xs: List<&2, U32>, +ys: List<&2, U32>) ->
  {List.length(&2, U32, List.append(&2, U32, xs, ys)) == Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z,
        List.length(&2, U32, List.append(&2, U32, rest, ys)),
        Nat.add(List.length(&2, U32, rest), List.length(&2, U32, ys)), pr.len_app(rest, ys))

# Removing one cell from a list (used for pop.spec)
def pr.rm_u32(xs: List<&2, U32>, +c: U32) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+a, +rest}:
      Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, pr.rm_u32(rest, c)})

def pr.rm_mem_ne(xs: List<&2, U32>, +c: U32, +z: U32, +hne: {U32.is_eq(c, z) == False{} : Bool}) ->
  {K.Mem(pr.rm_u32(xs, c), z) == K.Mem(xs, z) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.case(U32.is_eq(a, c), {K.Mem(Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, pr.rm_u32(rest, c)}), z) ==
          Bool.or(U32.is_eq(a, z), K.Mem(rest, z)) : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_eq(a, c), True{}, ht) :
            {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{a, pr.rm_u32(rest, c)}), z) == Bool.or(U32.is_eq(a, z), K.Mem(rest, z)) : Bool}
          +ea = pr.u32_eq_ok(a, c, ht)
          +haz = Equal.trans(Bool, U32.is_eq(a, z), U32.is_eq(c, z), False{},
            Equal.cong(U32, Bool, w => U32.is_eq(w, z), a, c, ea), hne)
          Equal.sym(Bool, Bool.or(U32.is_eq(a, z), K.Mem(rest, z)), K.Mem(rest, z),
            Equal.cong(Bool, Bool, w => Bool.or(w, K.Mem(rest, z)), U32.is_eq(a, z), False{}, haz))),
        hf => (
          %Equal.sym(Bool, U32.is_eq(a, c), False{}, hf) :
            {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{a, pr.rm_u32(rest, c)}), z) == Bool.or(U32.is_eq(a, z), K.Mem(rest, z)) : Bool}
          Equal.cong(Bool, Bool, w => Bool.or(U32.is_eq(a, z), w),
            K.Mem(pr.rm_u32(rest, c), z), K.Mem(rest, z), pr.rm_mem_ne(rest, c, z, hne))))

def pr.rm_not_mem(xs: List<&2, U32>, +c: U32, +hnd: {Hp.V.nodup(xs) == True{} : Bool}) ->
  {K.Mem(pr.rm_u32(xs, c), c) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      +hna = K.bool.not_t(K.Mem(rest, a), K.bool.and_l(Bool.not(K.Mem(rest, a)), Hp.V.nodup(rest), hnd))
      +hr = K.bool.and_r(Bool.not(K.Mem(rest, a)), Hp.V.nodup(rest), hnd)
      K.bool.case(U32.is_eq(a, c), {K.Mem(Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, pr.rm_u32(rest, c)}), c) == False{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_eq(a, c), True{}, ht) :
            {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{a, pr.rm_u32(rest, c)}), c) == False{} : Bool}
          +ea = pr.u32_eq_ok(a, c, ht)
          Equal.trans(Bool, K.Mem(rest, c), K.Mem(rest, a), False{},
            Equal.cong(U32, Bool, w => K.Mem(rest, w), c, a, Equal.sym(U32, a, c, ea)), hna)),
        hf => (
          %Equal.sym(Bool, U32.is_eq(a, c), False{}, hf) :
            {K.Mem(Bool.pick(List<&2, U32>, _, rest, Con{a, pr.rm_u32(rest, c)}), c) == False{} : Bool}
          K.bool.or_f(U32.is_eq(a, c), K.Mem(pr.rm_u32(rest, c), c), hf, pr.rm_not_mem(rest, c, hr))))

def pr.live_sub_con(xs: List<&2, U32>, +a: U32, +ys: List<&2, U32>, +h: {R.Live.sub(xs, ys) == True{} : Bool}) ->
  {R.Live.sub(xs, Con{a, ys}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.bool.and_i(K.Mem(Con{a, ys}, x), R.Live.sub(rest, Con{a, ys}),
        K.bool.or_r(U32.is_eq(a, x), K.Mem(ys, x), K.bool.and_l(K.Mem(ys, x), R.Live.sub(rest, ys), h)),
        pr.live_sub_con(rest, a, ys, K.bool.and_r(K.Mem(ys, x), R.Live.sub(rest, ys), h)))

def pr.live_sub_refl(xs: List<&2, U32>) -> {R.Live.sub(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.and_i(K.Mem(Con{a, rest}, a), R.Live.sub(rest, Con{a, rest}),
        pr.mem_con_self(a, rest), pr.live_sub_con(rest, a, rest, pr.live_sub_refl(rest)))

def pr.rm_sub(xs: List<&2, U32>, +c: U32) -> {R.Live.sub(pr.rm_u32(xs, c), xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.case(U32.is_eq(a, c),
        {R.Live.sub(Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, pr.rm_u32(rest, c)}), Con{a, rest}) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_eq(a, c), True{}, ht) :
            {R.Live.sub(Bool.pick(List<&2, U32>, _, rest, Con{a, pr.rm_u32(rest, c)}), Con{a, rest}) == True{} : Bool}
          pr.live_sub_con(rest, a, rest, pr.live_sub_refl(rest))),
        hf => (
          %Equal.sym(Bool, U32.is_eq(a, c), False{}, hf) :
            {R.Live.sub(Bool.pick(List<&2, U32>, _, rest, Con{a, pr.rm_u32(rest, c)}), Con{a, rest}) == True{} : Bool}
          K.bool.and_i(K.Mem(Con{a, rest}, a), R.Live.sub(pr.rm_u32(rest, c), Con{a, rest}),
            pr.mem_con_self(a, rest), pr.live_sub_con(pr.rm_u32(rest, c), a, rest, pr.rm_sub(rest, c)))))

def pr.rm_len_mem(xs: List<&2, U32>, +c: U32, +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {1n+List.length(&2, U32, pr.rm_u32(xs, c)) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      K.bool.ff({1n == 0n : Nat}, hm)
    case Con{+a, +rest}:
      K.bool.case(U32.is_eq(a, c),
        {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, pr.rm_u32(rest, c)})) == 1n+List.length(&2, U32, rest) : Nat},
        ht => (
          %Equal.sym(Bool, U32.is_eq(a, c), True{}, ht) :
            {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, _, rest, Con{a, pr.rm_u32(rest, c)})) == 1n+List.length(&2, U32, rest) : Nat}
          {==}),
        hf => (
          %Equal.sym(Bool, U32.is_eq(a, c), False{}, hf) :
            {1n+List.length(&2, U32, Bool.pick(List<&2, U32>, _, rest, Con{a, pr.rm_u32(rest, c)})) == 1n+List.length(&2, U32, rest) : Nat}
          +hmr = pr.or_elim(U32.is_eq(a, c), K.Mem(rest, c), {K.Mem(rest, c) == True{} : Bool}, hm,
            ht => K.bool.tf2({K.Mem(rest, c) == True{} : Bool}, U32.is_eq(a, c), ht, hf), hr => hr)
          Equal.cong(Nat, Nat, z => 1n+z, 1n+List.length(&2, U32, pr.rm_u32(rest, c)), List.length(&2, U32, rest),
            pr.rm_len_mem(rest, c, hmr))))

def pr.nodup_insert_mid(xs: List<&2, U32>, +c: U32, +ys: List<&2, U32>,
  +hnd: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool},
  +hnc: {K.Mem(List.append(&2, U32, xs, ys), c) == False{} : Bool}) ->
  {Hp.V.nodup(List.append(&2, U32, xs, Con{c, ys})) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.and_i(Bool.not(K.Mem(ys, c)), Hp.V.nodup(ys),
        Equal.cong(Bool, Bool, w => Bool.not(w), K.Mem(ys, c), False{}, hnc), hnd)
    case Con{+a, +rest}:
      +hna = K.bool.not_t(K.Mem(List.append(&2, U32, rest, ys), a),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)), hnd))
      +hr = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)), hnd)
      +hac = pr.or_fl(U32.is_eq(a, c), K.Mem(List.append(&2, U32, rest, ys), c), hnc)
      +hncr = pr.or_fr(U32.is_eq(a, c), K.Mem(List.append(&2, U32, rest, ys), c), hnc)
      +hnm1 = K.bool.case(K.Mem(rest, a), {K.Mem(rest, a) == False{} : Bool},
        ht => K.bool.tf2({K.Mem(rest, a) == False{} : Bool}, K.Mem(List.append(&2, U32, rest, ys), a), pr.mem_app_l(rest, ys, a, ht), hna),
        hf => hf)
      +hnm2 = K.bool.case(K.Mem(ys, a), {K.Mem(ys, a) == False{} : Bool},
        ht => K.bool.tf2({K.Mem(ys, a) == False{} : Bool}, K.Mem(List.append(&2, U32, rest, ys), a), pr.mem_app_r(rest, ys, a, ht), hna),
        hf => hf)
      +hnm = pr.mem_app_f(rest, Con{c, ys}, a, hnm1, pr.mem_con_ne(c, ys, a, pr.u32_ne_sym(a, c, hac), hnm2))
      K.bool.and_i(Bool.not(K.Mem(List.append(&2, U32, rest, Con{c, ys}), a)), Hp.V.nodup(List.append(&2, U32, rest, Con{c, ys})),
        Equal.cong(Bool, Bool, w => Bool.not(w), K.Mem(List.append(&2, U32, rest, Con{c, ys}), a), False{}, hnm),
        pr.nodup_insert_mid(rest, c, ys, hr, hncr))

def pr.all_own_insert_mid(xs: List<&2, U32>, +c: U32, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +hown: {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool},
  +hc: {Hp.V.own(x, st, c) == True{} : Bool}) ->
  {Hp.V.all.own(List.append(&2, U32, xs, Con{c, ys}), x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.and_i(Hp.V.own(x, st, c), Hp.V.all.own(ys, x, st), hc, hown)
    case Con{+a, +rest}:
      K.bool.and_i(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, Con{c, ys}), x, st),
        K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), hown),
        pr.all_own_insert_mid(rest, c, ys, x, st,
          K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), hown), hc))

def pr.rm_nodup_app(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32,
  +hnd: {Hp.V.nodup(List.append(&2, U32, xs, ys)) == True{} : Bool}, +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {Hp.V.nodup(List.append(&2, U32, pr.rm_u32(xs, c), Con{c, ys})) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({Hp.V.nodup(Con{c, ys}) == True{} : Bool}, hm)
    case Con{+a, +rest}:
      +hna = K.bool.not_t(K.Mem(List.append(&2, U32, rest, ys), a),
        K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)), hnd))
      +hrnd = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, ys), a)), Hp.V.nodup(List.append(&2, U32, rest, ys)), hnd)
      K.bool.case(U32.is_eq(a, c),
        {Hp.V.nodup(List.append(&2, U32, Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, pr.rm_u32(rest, c)}), Con{c, ys})) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_eq(a, c), True{}, ht) :
            {Hp.V.nodup(List.append(&2, U32, Bool.pick(List<&2, U32>, _, rest, Con{a, pr.rm_u32(rest, c)}), Con{c, ys})) == True{} : Bool}
          +ea = pr.u32_eq_ok(a, c, ht)
          +hnc = Equal.trans(Bool, K.Mem(List.append(&2, U32, rest, ys), c), K.Mem(List.append(&2, U32, rest, ys), a), False{},
            Equal.cong(U32, Bool, w => K.Mem(List.append(&2, U32, rest, ys), w), c, a, Equal.sym(U32, a, c, ea)), hna)
          +h1 = pr.nodup_app_l(rest, ys, hrnd)
          +h2 = pr.nodup_app_r(rest, ys, hrnd)
          # Show nodup(rest ++ Con{c, ys}) directly from not Mem(rest ++ ys, c) and nodup(rest ++ ys)
          pr.nodup_insert_mid(rest, c, ys, hrnd, hnc)),
        hf => (
          %Equal.sym(Bool, U32.is_eq(a, c), False{}, hf) :
            {Hp.V.nodup(List.append(&2, U32, Bool.pick(List<&2, U32>, _, rest, Con{a, pr.rm_u32(rest, c)}), Con{c, ys})) == True{} : Bool}
          +hmr = pr.or_elim(U32.is_eq(a, c), K.Mem(rest, c), {K.Mem(rest, c) == True{} : Bool}, hm,
            ht => K.bool.tf2({K.Mem(rest, c) == True{} : Bool}, U32.is_eq(a, c), ht, hf), hr => hr)
          +ih = pr.rm_nodup_app(rest, ys, c, hrnd, hmr)
          +hnm1 = K.bool.case(K.Mem(rest, a), {K.Mem(rest, a) == False{} : Bool},
            ht => K.bool.tf2({K.Mem(rest, a) == False{} : Bool}, K.Mem(List.append(&2, U32, rest, ys), a), pr.mem_app_l(rest, ys, a, ht), hna),
            hf2 => hf2)
          +hnm2 = K.bool.case(K.Mem(ys, a), {K.Mem(ys, a) == False{} : Bool},
            ht => K.bool.tf2({K.Mem(ys, a) == False{} : Bool}, K.Mem(List.append(&2, U32, rest, ys), a), pr.mem_app_r(rest, ys, a, ht), hna),
            hf2 => hf2)
          +hnm_rm = Equal.trans(Bool, K.Mem(pr.rm_u32(rest, c), a), K.Mem(rest, a), False{},
            pr.rm_mem_ne(rest, c, a, pr.u32_ne_sym(a, c, hf)), hnm1)
          +hnm_all = pr.mem_app_f(pr.rm_u32(rest, c), Con{c, ys}, a, hnm_rm, pr.mem_con_ne(c, ys, a, pr.u32_ne_sym(a, c, hf), hnm2))
          K.bool.and_i(Bool.not(K.Mem(List.append(&2, U32, pr.rm_u32(rest, c), Con{c, ys}), a)),
            Hp.V.nodup(List.append(&2, U32, pr.rm_u32(rest, c), Con{c, ys})),
            Equal.cong(Bool, Bool, w => Bool.not(w), K.Mem(List.append(&2, U32, pr.rm_u32(rest, c), Con{c, ys}), a), False{}, hnm_all),
            ih)))

def pr.rm_all_own_app(xs: List<&2, U32>, +ys: List<&2, U32>, +c: U32, +x: Hp.Cx, +st: Cr.Cir.State,
  +hown: {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool}, +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {Hp.V.all.own(List.append(&2, U32, pr.rm_u32(xs, c), Con{c, ys}), x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({Hp.V.all.own(Con{c, ys}, x, st) == True{} : Bool}, hm)
    case Con{+a, +rest}:
      +ha = K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), hown)
      +hr = K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), hown)
      K.bool.case(U32.is_eq(a, c),
        {Hp.V.all.own(List.append(&2, U32, Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, pr.rm_u32(rest, c)}), Con{c, ys}), x, st) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_eq(a, c), True{}, ht) :
            {Hp.V.all.own(List.append(&2, U32, Bool.pick(List<&2, U32>, _, rest, Con{a, pr.rm_u32(rest, c)}), Con{c, ys}), x, st) == True{} : Bool}
          +ea = pr.u32_eq_ok(a, c, ht)
          +hc = Equal.trans(Bool, Hp.V.own(x, st, c), Hp.V.own(x, st, a), True{},
            Equal.cong(U32, Bool, w => Hp.V.own(x, st, w), c, a, Equal.sym(U32, a, c, ea)), ha)
          pr.all_own_insert_mid(rest, c, ys, x, st, hr, hc)),
        hf => (
          %Equal.sym(Bool, U32.is_eq(a, c), False{}, hf) :
            {Hp.V.all.own(List.append(&2, U32, Bool.pick(List<&2, U32>, _, rest, Con{a, pr.rm_u32(rest, c)}), Con{c, ys}), x, st) == True{} : Bool}
          +hmr = pr.or_elim(U32.is_eq(a, c), K.Mem(rest, c), {K.Mem(rest, c) == True{} : Bool}, hm,
            ht => K.bool.tf2({K.Mem(rest, c) == True{} : Bool}, U32.is_eq(a, c), ht, hf), hr2 => hr2)
          K.bool.and_i(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, pr.rm_u32(rest, c), Con{c, ys}), x, st), ha,
            pr.rm_all_own_app(rest, ys, c, x, st, hr, hmr))))

def pr.rm_refs(L: List<&2, U32>, +m: Cr.Cir.Cells, +c: U32, +q: U32, +hm: {K.Mem(L, c) == True{} : Bool}) ->
  {Hp.V.refs(L, m, q) == Nat.add(Hp.V.occ(Hp.Ptrs(m, c), q), Hp.V.refs(pr.rm_u32(L, c), m, q)) : Nat}:
  match L:
    case Nil{}:
      K.bool.ff({0n == Nat.add(Hp.V.occ(Hp.Ptrs(m, c), q), 0n) : Nat}, hm)
    case Con{+a, +rest}:
      K.bool.case(U32.is_eq(a, c),
        {Nat.add(Hp.V.occ(Hp.Ptrs(m, a), q), Hp.V.refs(rest, m, q)) ==
          Nat.add(Hp.V.occ(Hp.Ptrs(m, c), q), Hp.V.refs(Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, pr.rm_u32(rest, c)}), m, q)) : Nat},
        ht => (
          %Equal.sym(Bool, U32.is_eq(a, c), True{}, ht) :
            {Nat.add(Hp.V.occ(Hp.Ptrs(m, a), q), Hp.V.refs(rest, m, q)) ==
              Nat.add(Hp.V.occ(Hp.Ptrs(m, c), q), Hp.V.refs(Bool.pick(List<&2, U32>, _, rest, Con{a, pr.rm_u32(rest, c)}), m, q)) : Nat}
          Equal.cong(U32, Nat, w => Nat.add(Hp.V.occ(Hp.Ptrs(m, w), q), Hp.V.refs(rest, m, q)), a, c, pr.u32_eq_ok(a, c, ht))),
        hf => (
          %Equal.sym(Bool, U32.is_eq(a, c), False{}, hf) :
            {Nat.add(Hp.V.occ(Hp.Ptrs(m, a), q), Hp.V.refs(rest, m, q)) ==
              Nat.add(Hp.V.occ(Hp.Ptrs(m, c), q), Hp.V.refs(Bool.pick(List<&2, U32>, _, rest, Con{a, pr.rm_u32(rest, c)}), m, q)) : Nat}
          +hmr = pr.or_elim(U32.is_eq(a, c), K.Mem(rest, c), {K.Mem(rest, c) == True{} : Bool}, hm,
            ht => K.bool.tf2({K.Mem(rest, c) == True{} : Bool}, U32.is_eq(a, c), ht, hf), hr => hr)
          +oa = Hp.V.occ(Hp.Ptrs(m, a), q)
          +oc = Hp.V.occ(Hp.Ptrs(m, c), q)
          +rr = Hp.V.refs(pr.rm_u32(rest, c), m, q)
          +e1 = Equal.cong(Nat, Nat, z => Nat.add(oa, z), Hp.V.refs(rest, m, q), Nat.add(oc, rr), pr.rm_refs(rest, m, c, q, hmr))
          +e2 = Equal.trans(Nat, Nat.add(oa, Nat.add(oc, rr)), Nat.add(Nat.add(oa, oc), rr), Nat.add(oc, Nat.add(oa, rr)),
            Equal.sym(Nat, Nat.add(Nat.add(oa, oc), rr), Nat.add(oa, Nat.add(oc, rr)), pr.nat_add_assoc(oa, oc, rr)),
            Equal.trans(Nat, Nat.add(Nat.add(oa, oc), rr), Nat.add(Nat.add(oc, oa), rr), Nat.add(oc, Nat.add(oa, rr)),
              Equal.cong(Nat, Nat, z => Nat.add(z, rr), Nat.add(oa, oc), Nat.add(oc, oa), pr.nat_add_comm(oa, oc)),
              pr.nat_add_assoc(oc, oa, rr)))
          Equal.trans(Nat, Nat.add(oa, Hp.V.refs(rest, m, q)), Nat.add(oa, Nat.add(oc, rr)), Nat.add(oc, Nat.add(oa, rr)), e1, e2)))

def pr.nat_le_add(a: Nat, b: Nat, +c: Nat, +d: Nat, h1: N.Le(a, b), h2: N.Le(c, d)) ->
  N.Le(Nat.add(a, c), Nat.add(b, d)):
  match a b:
    case 0n 0n:
      h2
    case 0n 1n++q:
      +ih = pr.nat_le_add(0n, q, c, d, N.le_zero(q), h2)
      N.le_trans(c, Nat.add(q, d), 1n+Nat.add(q, d), ih,
        N.le_rw_r(Nat.add(q, d), Nat.add(Nat.add(q, d), 1n), 1n+Nat.add(q, d),
          pr.nat_add_comm(Nat.add(q, d), 1n), N.le_add_r(Nat.add(q, d), 1n)))
    case 1n+p 0n:
      Empty.absurd(N.Le(1n+Nat.add(p, c), d), h1)
    case 1n+p 1n+q:
      pr.nat_le_add(p, q, c, d, h1, h2)

def pr.rm_stat_le(L: List<&2, U32>, +m: Cr.Cir.Cells, +c: U32) ->
  N.Le(Hp.V.stat(pr.rm_u32(L, c), m), Hp.V.stat(L, m)):
  match L:
    case Nil{}:
      N.le_refl(0n)
    case Con{+a, +rest}:
      K.bool.case(U32.is_eq(a, c),
        N.Le(Hp.V.stat(Bool.pick(List<&2, U32>, U32.is_eq(a, c), rest, Con{a, pr.rm_u32(rest, c)}), m),
          Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m))),
        ht => (
          %Equal.sym(Bool, U32.is_eq(a, c), True{}, ht) :
            N.Le(Hp.V.stat(Bool.pick(List<&2, U32>, _, rest, Con{a, pr.rm_u32(rest, c)}), m),
              Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)))
          N.le_rw_r(Hp.V.stat(rest, m), Nat.add(Hp.V.stat(rest, m), Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n)),
            Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)),
            pr.nat_add_comm(Hp.V.stat(rest, m), Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n)),
            N.le_add_r(Hp.V.stat(rest, m), Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n)))),
        hf => (
          %Equal.sym(Bool, U32.is_eq(a, c), False{}, hf) :
            N.Le(Hp.V.stat(Bool.pick(List<&2, U32>, _, rest, Con{a, pr.rm_u32(rest, c)}), m),
              Nat.add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Hp.V.stat(rest, m)))
          pr.nat_le_add(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n),
            Hp.V.stat(pr.rm_u32(rest, c), m), Hp.V.stat(rest, m),
            N.le_refl(Bool.pick(Nat, Hp.Fl(m, a, Mc.F.static()), 1n, 0n)), pr.rm_stat_le(rest, m, c))))

def pr.cells_is_eq_ok(xs: List<&2, U32>, ys: List<&2, U32>, +h: {R.Cells.is_eq(xs, ys) == True{} : Bool}) ->
  {xs == ys : List<&2, U32>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Con{+x, +xr} Con{+y, +yr}:
      +ex = pr.u32_eq_ok(x, y, K.bool.and_l(U32.is_eq(x, y), R.Cells.is_eq(xr, yr), h))
      +er = pr.cells_is_eq_ok(xr, yr, K.bool.and_r(U32.is_eq(x, y), R.Cells.is_eq(xr, yr), h))
      %ex : {Con{x, xr} == Con{_, yr} : List<&2, U32>}
      %er : {Con{x, xr} == Con{x, _} : List<&2, U32>}
      {==}
    case Nil{} Con{_, _}:
      K.bool.ff({Nil{} == ys : List<&2, U32>}, h)
    case Con{_, _} Nil{}:
      K.bool.ff({xs == Nil{} : List<&2, U32>}, h)

def pr.rt_count_app(ps: List<&2, Hp.Rt>, +rs: List<&2, Hp.Rt>, +q: U32) ->
  {Hp.Rt.count(List.append(&2, Hp.Rt, ps, rs), q) == Nat.add(Hp.Rt.count(ps, q), Hp.Rt.count(rs, q)) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, _, _}, +rest}:
      +b = Bool.pick(Nat, U32.is_eq(c, q), 1n, 0n)
      Equal.trans(Nat, Nat.add(b, Hp.Rt.count(List.append(&2, Hp.Rt, rest, rs), q)),
        Nat.add(b, Nat.add(Hp.Rt.count(rest, q), Hp.Rt.count(rs, q))),
        Nat.add(Nat.add(b, Hp.Rt.count(rest, q)), Hp.Rt.count(rs, q)),
        Equal.cong(Nat, Nat, z => Nat.add(b, z), Hp.Rt.count(List.append(&2, Hp.Rt, rest, rs), q),
          Nat.add(Hp.Rt.count(rest, q), Hp.Rt.count(rs, q)), pr.rt_count_app(rest, rs, q)),
        Equal.sym(Nat, Nat.add(Nat.add(b, Hp.Rt.count(rest, q)), Hp.Rt.count(rs, q)),
          Nat.add(b, Nat.add(Hp.Rt.count(rest, q), Hp.Rt.count(rs, q))),
          pr.nat_add_assoc(b, Hp.Rt.count(rest, q), Hp.Rt.count(rs, q))))

def pr.rt_count_eq_occ(ps: List<&2, Hp.Rt>, +q: U32) -> {Hp.Rt.count(ps, q) == Hp.V.occ(R.Rts.cs(ps), q) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, _, _}, +rest}:
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, U32.is_eq(c, q), 1n, 0n), z),
        Hp.Rt.count(rest, q), Hp.V.occ(R.Rts.cs(rest), q), pr.rt_count_eq_occ(rest, q))

def pr.occ_zero_of_not_mem(ps: List<&2, U32>, +q: U32, +hnm: {K.Mem(ps, q) == False{} : Bool}) ->
  {Hp.V.occ(ps, q) == 0n : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +hp = pr.or_fl(U32.is_eq(p, q), K.Mem(rest, q), hnm)
      +hr = pr.or_fr(U32.is_eq(p, q), K.Mem(rest, q), hnm)
      Equal.trans(Nat, Nat.add(Bool.pick(Nat, U32.is_eq(p, q), 1n, 0n), Hp.V.occ(rest, q)),
        Hp.V.occ(rest, q), 0n,
        Equal.cong(Bool, Nat, z => Nat.add(Bool.pick(Nat, z, 1n, 0n), Hp.V.occ(rest, q)), U32.is_eq(p, q), False{}, hp),
        pr.occ_zero_of_not_mem(rest, q, hr))

def pr.all_in_app_i(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hx: {Hp.V.all.in(xs, x, st, L) == True{} : Bool}, +hy: {Hp.V.all.in(ys, x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+a, +rest}:
      K.bool.and_i(Hp.V.in(x, st, L, a), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L),
        K.bool.and_l(Hp.V.in(x, st, L, a), Hp.V.all.in(rest, x, st, L), hx),
        pr.all_in_app_i(rest, ys, x, st, L, K.bool.and_r(Hp.V.in(x, st, L, a), Hp.V.all.in(rest, x, st, L), hx), hy))

def pr.all_in_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(xs, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      K.bool.and_i(Hp.V.in(x, st, L, a), Hp.V.all.in(rest, x, st, L),
        K.bool.and_l(Hp.V.in(x, st, L, a), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h),
        pr.all_in_app_l(rest, ys, x, st, L, K.bool.and_r(Hp.V.in(x, st, L, a), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h)))

def pr.all_in_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(ys, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+a, +rest}:
      pr.all_in_app_r(rest, ys, x, st, L,
        K.bool.and_r(Hp.V.in(x, st, L, a), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h))

def pr.all_in_mem(xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +h: {Hp.V.all.in(xs, x, st, L) == True{} : Bool}, +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {Hp.V.in(x, st, L, c) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({Hp.V.in(x, st, L, c) == True{} : Bool}, hm)
    case Con{+a, +rest}:
      +ha = K.bool.and_l(Hp.V.in(x, st, L, a), Hp.V.all.in(rest, x, st, L), h)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, a), Hp.V.all.in(rest, x, st, L), h)
      pr.or_elim(U32.is_eq(a, c), K.Mem(rest, c), {Hp.V.in(x, st, L, c) == True{} : Bool}, hm,
        heq => Equal.trans(Bool, Hp.V.in(x, st, L, c), Hp.V.in(x, st, L, a), True{},
          Equal.cong(U32, Bool, w => Hp.V.in(x, st, L, w), c, a, Equal.sym(U32, a, c, pr.u32_eq_ok(a, c, heq))), ha),
        hmr => pr.all_in_mem(rest, x, st, L, c, hr, hmr))

def pr.all_in_not_mem_fresh(+xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hs: {Hp.Room(x, st, L) == True{} : Bool}, +h: {Hp.V.all.in(xs, x, st, L) == True{} : Bool}) ->
  {K.Mem(xs, R.Alloc.cell(st)) == False{} : Bool}:
  +n = R.Alloc.cell(st)
  K.bool.case(K.Mem(xs, n), {K.Mem(xs, n) == False{} : Bool},
    hm => K.bool.tf2({K.Mem(xs, n) == False{} : Bool}, U32.is_eq(n, n), pr.u32_eq_refl(n),
      pr.in_ne_fresh(x, st, L, n, hs, pr.all_in_mem(xs, x, st, L, n, h, hm))),
    hf => hf)

# =============================================================================
# Section 4B: Free.list, pr.fresh_room, and H / Cov Unpackers
# =============================================================================

def pr.nat_pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def pr.free_list_mono(n: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>,
  +h: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  {Hp.Free.list(1n+n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      K.bool.case(U32.is_zero(c), {Hp.Free.list(1n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +ec = K.u32.is_zero_t(c, hz)
          +h0 = Equal.trans(Maybe<&2, List<&2, U32>>, Some{[]}, Hp.Free.list(0n, m, c), Some{F},
            Equal.cong(U32, Maybe<&2, List<&2, U32>>, w => Hp.Free.list(0n, m, w), 0, c, Equal.sym(U32, c, 0, ec)), h)
          Equal.trans(Maybe<&2, List<&2, U32>>, Hp.Free.list(1n, m, c), Some{[]}, Some{F},
            Equal.cong(U32, Maybe<&2, List<&2, U32>>, w => Hp.Free.list(1n, m, w), c, 0, ec), h0)),
        hnz => (
          +h0 = Equal.trans(Maybe<&2, List<&2, U32>>, None{},
            Bool.pick(Maybe<&2, List<&2, U32>>, U32.is_zero(c), Some{[]}, None{}), Some{F},
            Equal.cong(Bool, Maybe<&2, List<&2, U32>>, w => Bool.pick(Maybe<&2, List<&2, U32>>, w, Some{[]}, None{}),
              False{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), False{}, hnz)), h)
          pr.none_ne_some(List<&2, U32>, {Hp.Free.list(1n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F, h0)))
    case 1n++k:
      K.bool.case(U32.is_zero(c), {Hp.Free.list(2n+k, m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +ec = K.u32.is_zero_t(c, hz)
          +h0 = Equal.trans(Maybe<&2, List<&2, U32>>, Some{[]}, Hp.Free.list(1n+k, m, c), Some{F},
            Equal.cong(U32, Maybe<&2, List<&2, U32>>, w => Hp.Free.list(1n+k, m, w), 0, c, Equal.sym(U32, c, 0, ec)), h)
          Equal.trans(Maybe<&2, List<&2, U32>>, Hp.Free.list(2n+k, m, c), Some{[]}, Some{F},
            Equal.cong(U32, Maybe<&2, List<&2, U32>>, w => Hp.Free.list(2n+k, m, w), c, 0, ec), h0)),
        hnz =>
          pr.free_list_head_elim(1n+k, m, c, F, {Hp.Free.list(2n+k, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, hnz, h,
            k2 => F2 => ek => eF => htg => hr => (
              +ek0 = Equal.cong(Nat, Nat, z => pr.nat_pred(z), 1n+k, 1n+k2, ek)
              +hr1 = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.Free.list(k, m, Hp.Fd(1n, m, c)),
                Hp.Free.list(k2, m, Hp.Fd(1n, m, c)), Some{F2},
                Equal.cong(Nat, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(z, m, Hp.Fd(1n, m, c)), k, k2, ek0), hr)
              +ih = pr.free_list_mono(k, m, Hp.Fd(1n, m, c), F2, hr1)
              %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
                {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(1n+k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
              %Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), True{}, htg) :
                {Hp.V.free.step(False{}, _, c, Hp.Free.list(1n+k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
              Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.cons(c, Hp.Free.list(1n+k, m, Hp.Fd(1n, m, c))),
                Some{Con{c, F2}}, Some{F},
                Equal.cong(Maybe<&2, List<&2, U32>>, Maybe<&2, List<&2, U32>>, z => Hp.V.cons(c, z),
                  Hp.Free.list(1n+k, m, Hp.Fd(1n, m, c)), Some{F2}, ih),
                Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, Con{c, F2}, F,
                  Equal.sym(List<&2, U32>, F, Con{c, F2}, eF))))))

def pr.free_list_add(+n: Nat, k: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>,
  +h: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  {Hp.Free.list(Nat.add(n, k), m, c) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match k:
    case 0n:
      Equal.trans(Maybe<&2, List<&2, U32>>, Hp.Free.list(Nat.add(n, 0n), m, c), Hp.Free.list(n, m, c), Some{F},
        Equal.cong(Nat, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(z, m, c), Nat.add(n, 0n), n, N.add_zero(n)), h)
    case 1n+p:
      Equal.trans(Maybe<&2, List<&2, U32>>, Hp.Free.list(Nat.add(n, 1n+p), m, c), Hp.Free.list(1n+Nat.add(n, p), m, c), Some{F},
        Equal.cong(Nat, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(z, m, c), Nat.add(n, 1n+p), 1n+Nat.add(n, p), N.add_succ_r(n, p)),
        pr.free_list_mono(Nat.add(n, p), m, c, F, pr.free_list_add(n, p, m, c, F, h)))

def pr.free_list_exact(n: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>,
  +h: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      K.bool.case(U32.is_zero(c), {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +ec = K.u32.is_zero_t(c, hz)
          +h0 = Equal.trans(Maybe<&2, List<&2, U32>>, Some{[]}, Hp.Free.list(0n, m, c), Some{F},
            Equal.cong(U32, Maybe<&2, List<&2, U32>>, w => Hp.Free.list(0n, m, w), 0, c, Equal.sym(U32, c, 0, ec)), h)
          +eF = pr.some_eq(List<&2, U32>, [], F, h0)
          %eF : {Hp.Free.list(List.length(&2, U32, _), m, c) == Some{_} : Maybe<&2, List<&2, U32>>}
          Equal.cong(U32, Maybe<&2, List<&2, U32>>, w => Hp.Free.list(0n, m, w), c, 0, ec)),
        hnz => (
          +h0 = Equal.trans(Maybe<&2, List<&2, U32>>, None{},
            Bool.pick(Maybe<&2, List<&2, U32>>, U32.is_zero(c), Some{[]}, None{}), Some{F},
            Equal.cong(Bool, Maybe<&2, List<&2, U32>>, w => Bool.pick(Maybe<&2, List<&2, U32>>, w, Some{[]}, None{}),
              False{}, U32.is_zero(c), Equal.sym(Bool, U32.is_zero(c), False{}, hnz)), h)
          pr.none_ne_some(List<&2, U32>, {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, F, h0)))
    case 1n++k:
      K.bool.case(U32.is_zero(c), {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +ec = K.u32.is_zero_t(c, hz)
          +h0 = Equal.trans(Maybe<&2, List<&2, U32>>, Some{[]}, Hp.Free.list(1n+k, m, c), Some{F},
            Equal.cong(U32, Maybe<&2, List<&2, U32>>, w => Hp.Free.list(1n+k, m, w), 0, c, Equal.sym(U32, c, 0, ec)), h)
          +eF = pr.some_eq(List<&2, U32>, [], F, h0)
          %eF : {Hp.Free.list(List.length(&2, U32, _), m, c) == Some{_} : Maybe<&2, List<&2, U32>>}
          Equal.cong(U32, Maybe<&2, List<&2, U32>>, w => Hp.Free.list(0n, m, w), c, 0, ec)),
        hnz =>
          pr.free_list_head_elim(1n+k, m, c, F, {Hp.Free.list(List.length(&2, U32, F), m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, hnz, h,
            k2 => F2 => ek => eF => htg => hr => (
              +ek0 = Equal.cong(Nat, Nat, z => pr.nat_pred(z), 1n+k, 1n+k2, ek)
              +hr1 = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.Free.list(k, m, Hp.Fd(1n, m, c)),
                Hp.Free.list(k2, m, Hp.Fd(1n, m, c)), Some{F2},
                Equal.cong(Nat, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(z, m, Hp.Fd(1n, m, c)), k, k2, ek0), hr)
              +ih = pr.free_list_exact(k, m, Hp.Fd(1n, m, c), F2, hr1)
              %Equal.sym(List<&2, U32>, F, Con{c, F2}, eF) :
                {Hp.Free.list(List.length(&2, U32, _), m, c) == Some{_} : Maybe<&2, List<&2, U32>>}
              %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
                {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(List.length(&2, U32, F2), m, Hp.Fd(1n, m, c))) == Some{Con{c, F2}} : Maybe<&2, List<&2, U32>>}
              %Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), True{}, htg) :
                {Hp.V.free.step(False{}, _, c, Hp.Free.list(List.length(&2, U32, F2), m, Hp.Fd(1n, m, c))) == Some{Con{c, F2}} : Maybe<&2, List<&2, U32>>}
              Equal.cong(Maybe<&2, List<&2, U32>>, Maybe<&2, List<&2, U32>>, z => Hp.V.cons(c, z),
                Hp.Free.list(List.length(&2, U32, F2), m, Hp.Fd(1n, m, c)), Some{F2}, ih))))

def pr.free_list_le(+n1: Nat, +n2: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>,
  +h: {Hp.Free.list(n1, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, hle: N.Le(List.length(&2, U32, F), n2)) ->
  {Hp.Free.list(n2, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}:
  +hf = pr.free_list_exact(n1, m, c, F, h)
  +es = pr.nat_sub_add(List.length(&2, U32, F), n2, hle)
  Equal.trans(Maybe<&2, List<&2, U32>>, Hp.Free.list(n2, m, c),
    Hp.Free.list(Nat.add(List.length(&2, U32, F), Nat.sub(n2, List.length(&2, U32, F))), m, c), Some{F},
    Equal.cong(Nat, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(z, m, c), n2,
      Nat.add(List.length(&2, U32, F), Nat.sub(n2, List.length(&2, U32, F))),
      Equal.sym(Nat, Nat.add(List.length(&2, U32, F), Nat.sub(n2, List.length(&2, U32, F))), n2, es)),
    pr.free_list_add(List.length(&2, U32, F), Nat.sub(n2, List.length(&2, U32, F)), m, c, F, hf))

def pr.free_list_put_outside(n: Nat, +m: Cr.Cir.Cells, +c: U32, +o: U32, +v: Cr.Cir.Cell, +F: List<&2, U32>,
  +h: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}, +hnm: {K.Mem(F, o) == False{} : Bool}) ->
  {Hp.Free.list(n, Cr.Cir.Cells.set(m, o, v), c) == Some{F} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      h
    case 1n++k:
      +m2 = Cr.Cir.Cells.set(m, o, v)
      K.bool.case(U32.is_zero(c), {Hp.Free.list(1n+k, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>},
        hz => (
          +ec = K.u32.is_zero_t(c, hz)
          +h0 = Equal.trans(Maybe<&2, List<&2, U32>>, Some{[]}, Hp.Free.list(1n+k, m, c), Some{F},
            Equal.cong(U32, Maybe<&2, List<&2, U32>>, w => Hp.Free.list(1n+k, m, w), 0, c, Equal.sym(U32, c, 0, ec)), h)
          Equal.trans(Maybe<&2, List<&2, U32>>, Hp.Free.list(1n+k, m2, c), Some{[]}, Some{F},
            Equal.cong(U32, Maybe<&2, List<&2, U32>>, w => Hp.Free.list(1n+k, m2, w), c, 0, ec), h0)),
        hnz =>
          pr.free_list_head_elim(1n+k, m, c, F, {Hp.Free.list(1n+k, m2, c) == Some{F} : Maybe<&2, List<&2, U32>>}, hnz, h,
            k2 => F2 => ek => eF => htg => hr => (
              +ek0 = Equal.cong(Nat, Nat, z => pr.nat_pred(z), 1n+k, 1n+k2, ek)
              +hr1 = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.Free.list(k, m, Hp.Fd(1n, m, c)),
                Hp.Free.list(k2, m, Hp.Fd(1n, m, c)), Some{F2},
                Equal.cong(Nat, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(z, m, Hp.Fd(1n, m, c)), k, k2, ek0), hr)
              +hnm1 = Equal.trans(Bool, K.Mem(Con{c, F2}, o), K.Mem(F, o), False{},
                Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, o), Con{c, F2}, F, Equal.sym(List<&2, U32>, F, Con{c, F2}, eF)), hnm)
              +hco = pr.or_fl(U32.is_eq(c, o), K.Mem(F2, o), hnm1)
              +hnm2 = pr.or_fr(U32.is_eq(c, o), K.Mem(F2, o), hnm1)
              +egc = pr.cells_get_set_ne(m, o, v, c, pr.u32_ne_sym(c, o, hco))
              +etg = Equal.trans(Bool, U32.is_eq(Hp.Tg(m2, c), Mc.K.free()), U32.is_eq(Hp.Tg(m, c), Mc.K.free()), True{},
                Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, z), 63), Mc.K.free()),
                  Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), egc), htg)
              +ef1 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(1n, z), Cr.Cir.Cells.get(m2, c), Cr.Cir.Cells.get(m, c), egc)
              +ih = pr.free_list_put_outside(k, m, Hp.Fd(1n, m, c), o, v, F2, hr1, hnm2)
              +ih2 = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.Free.list(k, m2, Hp.Fd(1n, m2, c)),
                Hp.Free.list(k, m2, Hp.Fd(1n, m, c)), Some{F2},
                Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(k, m2, z), Hp.Fd(1n, m2, c), Hp.Fd(1n, m, c), ef1), ih)
              %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
                {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m2, c), Mc.K.free()), c, Hp.Free.list(k, m2, Hp.Fd(1n, m2, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
              %Equal.sym(Bool, U32.is_eq(Hp.Tg(m2, c), Mc.K.free()), True{}, etg) :
                {Hp.V.free.step(False{}, _, c, Hp.Free.list(k, m2, Hp.Fd(1n, m2, c))) == Some{F} : Maybe<&2, List<&2, U32>>}
              Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.cons(c, Hp.Free.list(k, m2, Hp.Fd(1n, m2, c))),
                Some{Con{c, F2}}, Some{F},
                Equal.cong(Maybe<&2, List<&2, U32>>, Maybe<&2, List<&2, U32>>, z => Hp.V.cons(c, z),
                  Hp.Free.list(k, m2, Hp.Fd(1n, m2, c)), Some{F2}, ih2),
                Equal.cong(List<&2, U32>, Maybe<&2, List<&2, U32>>, z => Some{z}, Con{c, F2}, F,
                  Equal.sym(List<&2, U32>, F, Con{c, F2}, eF))))))

def pr.all_own_next_le(xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +hle: {U32.is_le(Lg.St.next(st), Lg.St.next(st2)) == True{} : Bool},
  +h: {Hp.V.all.own(xs, x, st) == True{} : Bool}) -> {Hp.V.all.own(xs, x, st2) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +hc = K.bool.and_l(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st), h)
      +hr = K.bool.and_r(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st), h)
      +h1 = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hc)
      +h2 = pr.u32_lt_le_trans(c, Lg.St.next(st), Lg.St.next(st2),
        K.bool.and_r(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), hc), hle)
      K.bool.and_i(Hp.V.own(x, st2, c), Hp.V.all.own(rest, x, st2),
        K.bool.and_i(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st2)), h1, h2),
        pr.all_own_next_le(rest, x, st, st2, hle, hr))

# State-field preservation for Alloc.put, Alloc.st, Make.st
def pr.put_image(st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell) -> {Lg.St.image(R.Alloc.put(st, c, v)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.put_first(st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell) -> {Lg.St.first(R.Alloc.put(st, c, v)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.put_nregs(st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell) -> {Lg.St.nregs(R.Alloc.put(st, c, v)) == Lg.St.nregs(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.put_outn(st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell) -> {Lg.St.outn(R.Alloc.put(st, c, v)) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.put_out(st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell) -> {Lg.St.out(R.Alloc.put(st, c, v)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.put_limit(st: Cr.Cir.State, +c: U32, +v: Cr.Cir.Cell) -> {Lg.St.limit(R.Alloc.put(st, c, v)) == Lg.St.limit(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_set_image(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.image(Lg.St.set(st, r, v)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_set_first(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.first(Lg.St.set(st, r, v)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_set_next(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.next(Lg.St.set(st, r, v)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_set_outn(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.outn(Lg.St.set(st, r, v)) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_set_out(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.out(Lg.St.set(st, r, v)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_set_limit(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.limit(Lg.St.set(st, r, v)) == Lg.St.limit(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_alloc_image(st: Cr.Cir.State, +r: Nat, +p: U32) -> {Lg.St.image(Lg.St.alloc(st, r, p)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_alloc_first(st: Cr.Cir.State, +r: Nat, +p: U32) -> {Lg.St.first(Lg.St.alloc(st, r, p)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_alloc_next(st: Cr.Cir.State, +r: Nat, +p: U32) -> {Lg.St.next(Lg.St.alloc(st, r, p)) == U32.inc(Lg.St.next(st)) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_alloc_outn(st: Cr.Cir.State, +r: Nat, +p: U32) -> {Lg.St.outn(Lg.St.alloc(st, r, p)) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_alloc_out(st: Cr.Cir.State, +r: Nat, +p: U32) -> {Lg.St.out(Lg.St.alloc(st, r, p)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.st_alloc_limit(st: Cr.Cir.State, +r: Nat, +p: U32) -> {Lg.St.limit(Lg.St.alloc(st, r, p)) == Lg.St.limit(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def pr.make_image(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) -> {Lg.St.image(R.Make.st(st, r, v)) == Lg.St.image(st) : U32}:
  +e0 = pr.put_image(R.Alloc.st(st, r), R.Alloc.cell(st), v)
  +e1 = K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())), {Lg.St.image(R.Alloc.st(st, r)) == Lg.St.image(st) : U32},
    ht => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, ht) : {Lg.St.image(R.Alloc.st.of(_, st, r)) == Lg.St.image(st) : U32}
      pr.st_alloc_image(st, r, R.Alloc.pages(st))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hf) : {Lg.St.image(R.Alloc.st.of(_, st, r)) == Lg.St.image(st) : U32}
      +f = Lg.St.reg(st, Mc.R.free())
      +s1 = Lg.St.set(st, r, f)
      +s2 = Lg.St.set(s1, Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f))
      Equal.trans(U32, Lg.St.image(R.Alloc.put(s2, f, Cr.Cir.Cell.zero())), Lg.St.image(s2), Lg.St.image(st),
        pr.put_image(s2, f, Cr.Cir.Cell.zero()),
        Equal.trans(U32, Lg.St.image(s2), Lg.St.image(s1), Lg.St.image(st),
          pr.st_set_image(s1, Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f)), pr.st_set_image(st, r, f)))))
  Equal.trans(U32, Lg.St.image(R.Make.st(st, r, v)), Lg.St.image(R.Alloc.st(st, r)), Lg.St.image(st), e0, e1)

def pr.make_first(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) -> {Lg.St.first(R.Make.st(st, r, v)) == Lg.St.first(st) : U32}:
  +e0 = pr.put_first(R.Alloc.st(st, r), R.Alloc.cell(st), v)
  +e1 = K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())), {Lg.St.first(R.Alloc.st(st, r)) == Lg.St.first(st) : U32},
    ht => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, ht) : {Lg.St.first(R.Alloc.st.of(_, st, r)) == Lg.St.first(st) : U32}
      pr.st_alloc_first(st, r, R.Alloc.pages(st))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hf) : {Lg.St.first(R.Alloc.st.of(_, st, r)) == Lg.St.first(st) : U32}
      +f = Lg.St.reg(st, Mc.R.free())
      +s1 = Lg.St.set(st, r, f)
      +s2 = Lg.St.set(s1, Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f))
      Equal.trans(U32, Lg.St.first(R.Alloc.put(s2, f, Cr.Cir.Cell.zero())), Lg.St.first(s2), Lg.St.first(st),
        pr.put_first(s2, f, Cr.Cir.Cell.zero()),
        Equal.trans(U32, Lg.St.first(s2), Lg.St.first(s1), Lg.St.first(st),
          pr.st_set_first(s1, Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f)), pr.st_set_first(st, r, f)))))
  Equal.trans(U32, Lg.St.first(R.Make.st(st, r, v)), Lg.St.first(R.Alloc.st(st, r)), Lg.St.first(st), e0, e1)

def pr.make_nregs(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) -> {Lg.St.nregs(R.Make.st(st, r, v)) == Lg.St.nregs(st) : Nat}:
  +e0 = pr.put_nregs(R.Alloc.st(st, r), R.Alloc.cell(st), v)
  +e1 = K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())), {Lg.St.nregs(R.Alloc.st(st, r)) == Lg.St.nregs(st) : Nat},
    ht => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, ht) : {Lg.St.nregs(R.Alloc.st.of(_, st, r)) == Lg.St.nregs(st) : Nat}
      Lg.nregs.alloc(st, r, R.Alloc.pages(st))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hf) : {Lg.St.nregs(R.Alloc.st.of(_, st, r)) == Lg.St.nregs(st) : Nat}
      +f = Lg.St.reg(st, Mc.R.free())
      +s1 = Lg.St.set(st, r, f)
      +s2 = Lg.St.set(s1, Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f))
      Equal.trans(Nat, Lg.St.nregs(R.Alloc.put(s2, f, Cr.Cir.Cell.zero())), Lg.St.nregs(s2), Lg.St.nregs(st),
        pr.put_nregs(s2, f, Cr.Cir.Cell.zero()),
        Equal.trans(Nat, Lg.St.nregs(s2), Lg.St.nregs(s1), Lg.St.nregs(st),
          Lg.nregs.set(s1, Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f)), Lg.nregs.set(st, r, f)))))
  Equal.trans(Nat, Lg.St.nregs(R.Make.st(st, r, v)), Lg.St.nregs(R.Alloc.st(st, r)), Lg.St.nregs(st), e0, e1)

def pr.make_outn(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) -> {Lg.St.outn(R.Make.st(st, r, v)) == Lg.St.outn(st) : U32}:
  +e0 = pr.put_outn(R.Alloc.st(st, r), R.Alloc.cell(st), v)
  +e1 = K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())), {Lg.St.outn(R.Alloc.st(st, r)) == Lg.St.outn(st) : U32},
    ht => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, ht) : {Lg.St.outn(R.Alloc.st.of(_, st, r)) == Lg.St.outn(st) : U32}
      pr.st_alloc_outn(st, r, R.Alloc.pages(st))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hf) : {Lg.St.outn(R.Alloc.st.of(_, st, r)) == Lg.St.outn(st) : U32}
      +f = Lg.St.reg(st, Mc.R.free())
      +s1 = Lg.St.set(st, r, f)
      +s2 = Lg.St.set(s1, Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f))
      Equal.trans(U32, Lg.St.outn(R.Alloc.put(s2, f, Cr.Cir.Cell.zero())), Lg.St.outn(s2), Lg.St.outn(st),
        pr.put_outn(s2, f, Cr.Cir.Cell.zero()),
        Equal.trans(U32, Lg.St.outn(s2), Lg.St.outn(s1), Lg.St.outn(st),
          pr.st_set_outn(s1, Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f)), pr.st_set_outn(st, r, f)))))
  Equal.trans(U32, Lg.St.outn(R.Make.st(st, r, v)), Lg.St.outn(R.Alloc.st(st, r)), Lg.St.outn(st), e0, e1)

def pr.make_out(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) -> {Lg.St.out(R.Make.st(st, r, v)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  +e0 = pr.put_out(R.Alloc.st(st, r), R.Alloc.cell(st), v)
  +e1 = K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())), {Lg.St.out(R.Alloc.st(st, r)) == Lg.St.out(st) : List<&2, Word(8n)>},
    ht => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, ht) : {Lg.St.out(R.Alloc.st.of(_, st, r)) == Lg.St.out(st) : List<&2, Word(8n)>}
      pr.st_alloc_out(st, r, R.Alloc.pages(st))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hf) : {Lg.St.out(R.Alloc.st.of(_, st, r)) == Lg.St.out(st) : List<&2, Word(8n)>}
      +f = Lg.St.reg(st, Mc.R.free())
      +s1 = Lg.St.set(st, r, f)
      +s2 = Lg.St.set(s1, Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f))
      Equal.trans(List<&2, Word(8n)>, Lg.St.out(R.Alloc.put(s2, f, Cr.Cir.Cell.zero())), Lg.St.out(s2), Lg.St.out(st),
        pr.put_out(s2, f, Cr.Cir.Cell.zero()),
        Equal.trans(List<&2, Word(8n)>, Lg.St.out(s2), Lg.St.out(s1), Lg.St.out(st),
          pr.st_set_out(s1, Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f)), pr.st_set_out(st, r, f)))))
  Equal.trans(List<&2, Word(8n)>, Lg.St.out(R.Make.st(st, r, v)), Lg.St.out(R.Alloc.st(st, r)), Lg.St.out(st), e0, e1)

def pr.make_limit(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) -> {Lg.St.limit(R.Make.st(st, r, v)) == Lg.St.limit(st) : U32}:
  +e0 = pr.put_limit(R.Alloc.st(st, r), R.Alloc.cell(st), v)
  +e1 = K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())), {Lg.St.limit(R.Alloc.st(st, r)) == Lg.St.limit(st) : U32},
    ht => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, ht) : {Lg.St.limit(R.Alloc.st.of(_, st, r)) == Lg.St.limit(st) : U32}
      pr.st_alloc_limit(st, r, R.Alloc.pages(st))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hf) : {Lg.St.limit(R.Alloc.st.of(_, st, r)) == Lg.St.limit(st) : U32}
      +f = Lg.St.reg(st, Mc.R.free())
      +s1 = Lg.St.set(st, r, f)
      +s2 = Lg.St.set(s1, Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f))
      Equal.trans(U32, Lg.St.limit(R.Alloc.put(s2, f, Cr.Cir.Cell.zero())), Lg.St.limit(s2), Lg.St.limit(st),
        pr.put_limit(s2, f, Cr.Cir.Cell.zero()),
        Equal.trans(U32, Lg.St.limit(s2), Lg.St.limit(s1), Lg.St.limit(st),
          pr.st_set_limit(s1, Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f)), pr.st_set_limit(st, r, f)))))
  Equal.trans(U32, Lg.St.limit(R.Make.st(st, r, v)), Lg.St.limit(R.Alloc.st(st, r)), Lg.St.limit(st), e0, e1)

def pr.make_next(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.next(R.Make.st(st, r, v)) == Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(st)), Lg.St.next(st)) : U32}:
  +e0 = pr.put_next(R.Alloc.st(st, r), R.Alloc.cell(st), v)
  +e1 = K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
    {Lg.St.next(R.Alloc.st(st, r)) == Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(st)), Lg.St.next(st)) : U32},
    ht => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, ht) :
        {Lg.St.next(R.Alloc.st.of(_, st, r)) == Bool.pick(U32, _, U32.inc(Lg.St.next(st)), Lg.St.next(st)) : U32}
      pr.st_alloc_next(st, r, R.Alloc.pages(st))),
    hf => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), False{}, hf) :
        {Lg.St.next(R.Alloc.st.of(_, st, r)) == Bool.pick(U32, _, U32.inc(Lg.St.next(st)), Lg.St.next(st)) : U32}
      +f = Lg.St.reg(st, Mc.R.free())
      +s1 = Lg.St.set(st, r, f)
      +s2 = Lg.St.set(s1, Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f))
      Equal.trans(U32, Lg.St.next(R.Alloc.put(s2, f, Cr.Cir.Cell.zero())), Lg.St.next(s2), Lg.St.next(st),
        pr.put_next(s2, f, Cr.Cir.Cell.zero()),
        Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), Lg.St.next(st),
          pr.st_set_next(s1, Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), f)), pr.st_set_next(st, r, f)))))
  Equal.trans(U32, Lg.St.next(R.Make.st(st, r, v)), Lg.St.next(R.Alloc.st(st, r)),
    Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(st)), Lg.St.next(st)), e0, e1)

def pr.make_free_reg(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.free())) == True{} : Bool}) ->
  {Lg.St.reg(R.Make.st(st, r, v), Mc.R.free()) == R.Alloc.free(st) : U32}:
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +enr = pr.fix_nregs(x, st, hfix)
  +hrlt0 = K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr)
  +hnf = K.bool.and_r(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr)
  +hrlt = Equal.trans(Bool, Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(r, Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), Lg.St.nregs(st), Mc.Mach.regs(), enr), hrlt0)
  +hflt = Equal.trans(Bool, Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.free(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.free(), z), Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
  +hr3 = K.bool.and_i(Nat.is_lt(r, Lg.St.nregs(st)) && Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)),
    Bool.not(Nat.is_eq(r, Mc.R.free())),
    K.bool.and_i(Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), hrlt, hflt), hnf)
  +hnff = K.bool.not_t(Nat.is_eq(r, Mc.R.free()), hnf)
  +ereg = Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(st, r, v), Mc.R.free()),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, Mc.R.free()), Some{R.Alloc.cell(st)},
      Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), Mc.R.free()), Some{R.Alloc.free(st)}, Lg.Reg(st, Mc.R.free()))),
    Some{R.Alloc.free(st)}, R.make.regs(st, r, v, Mc.R.free(), hr3),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{R.Alloc.cell(st)}, Some{R.Alloc.free(st)}),
      Nat.is_eq(r, Mc.R.free()), False{}, hnff))
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(R.Make.st(st, r, v), Mc.R.free()),
    Some{R.Alloc.free(st)}, ereg)

def pr.make_sp_reg(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.free())) && Bool.not(Nat.is_eq(r, Mc.R.sp())) == True{} : Bool}) ->
  {Lg.St.reg(R.Make.st(st, r, v), Mc.R.sp()) == Lg.St.reg(st, Mc.R.sp()) : U32}:
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +enr = pr.fix_nregs(x, st, hfix)
  +hr12 = K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.free())), Bool.not(Nat.is_eq(r, Mc.R.sp())), hr)
  +hnsp = K.bool.not_t(Nat.is_eq(r, Mc.R.sp()),
    K.bool.and_r(Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.free())), Bool.not(Nat.is_eq(r, Mc.R.sp())), hr))
  +hrlt0 = K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr12)
  +hnf = K.bool.and_r(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.free())), hr12)
  +hrlt = Equal.trans(Bool, Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(r, Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), Lg.St.nregs(st), Mc.Mach.regs(), enr), hrlt0)
  +hflt = Equal.trans(Bool, Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.free(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.free(), z), Lg.St.nregs(st), Mc.Mach.regs(), enr), {==})
  +hr3 = K.bool.and_i(Nat.is_lt(r, Lg.St.nregs(st)) && Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)),
    Bool.not(Nat.is_eq(r, Mc.R.free())),
    K.bool.and_i(Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(Mc.R.free(), Lg.St.nregs(st)), hrlt, hflt), hnf)
  +ereg = Equal.trans(Maybe<&2, U32>, Lg.Reg(R.Make.st(st, r, v), Mc.R.sp()),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, Mc.R.sp()), Some{R.Alloc.cell(st)},
      Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.free(), Mc.R.sp()), Some{R.Alloc.free(st)}, Lg.Reg(st, Mc.R.sp()))),
    Lg.Reg(st, Mc.R.sp()), R.make.regs(st, r, v, Mc.R.sp(), hr3),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{R.Alloc.cell(st)}, Lg.Reg(st, Mc.R.sp())),
      Nat.is_eq(r, Mc.R.sp()), False{}, hnsp))
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(R.Make.st(st, r, v), Mc.R.sp()),
    Lg.Reg(st, Mc.R.sp()), ereg)

def pr.mk_fix(+x: Hp.Cx, +st: Cr.Cir.State,
  +h1: {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool},
  +h2: {U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) == True{} : Bool},
  +h3: {U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) == True{} : Bool},
  +h4: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +h5: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +h6: {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool},
  +h7: {Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool},
  +h8: {U32.is_zero(Lg.St.outn(st)) == True{} : Bool},
  +h9: {Hp.V.no_out(Lg.St.out(st)) == True{} : Bool},
  +h10: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) ||
    Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}) ->
  {Hp.Fix(x, st) == True{} : Bool}:
  +a2 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), h1, h2)
  +a3 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), a2, h3)
  +a4 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), a3, h4)
  +a5 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), a4, h5)
  +a6 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 214748364), a5, h6)
  +a7 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), a6, h7)
  +a8 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), a7, h8)
  +a9 = K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), a8, h9)
  K.bool.and_i(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.reg(st, Mc.R.free())) ||
      Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), a9, h10)

def pr.fresh_room(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hs: {Hp.Room(x, st, L) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.free())) == True{} : Bool},
  +hn: {U32.is_le(Lg.St.next(R.Make.st(st, r, v)), 214748364) == True{} : Bool}) ->
  {Hp.Room(x, R.Make.st(st, r, v), Con{R.Alloc.cell(st), L}) == True{} : Bool}:
  +st2 = R.Make.st(st, r, v)
  +n = R.Alloc.cell(st)
  +hp = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hs)
  +ecells = pr.put_alloc_cells(st, r, v)
  +efree_reg = pr.make_free_reg(x, st, L, r, v, hs, hr)
  +enext = pr.make_next(st, r, v)
  +himg = Equal.trans(Bool, Hp.ImgOK(x, Lg.St.cells(st2)), Hp.ImgOK(x, Cr.Cir.Cells.set(Lg.St.cells(st), n, v)), True{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.ImgOK(x, z), Lg.St.cells(st2), Cr.Cir.Cells.set(Lg.St.cells(st), n, v), ecells),
    I.img.frame(x, Lg.St.cells(st), Cr.Cir.Cells.set(Lg.St.cells(st), n, v), pr.fix_img(x, st, hfix),
      I.img.put(x, Lg.St.cells(st), n, v, pr.fresh_gt_im(x, st, L, hs))))
  +eim = Equal.trans(Bool, U32.is_eq(Hp.Cx.im(x), Lg.St.image(st2)), U32.is_eq(Hp.Cx.im(x), Hp.Cx.im(x)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(Hp.Cx.im(x), z), Lg.St.image(st2), Hp.Cx.im(x),
      Equal.trans(U32, Lg.St.image(st2), Lg.St.image(st), Hp.Cx.im(x), pr.make_image(st, r, v),
        Equal.sym(U32, Hp.Cx.im(x), Lg.St.image(st), pr.fix_im_eq(x, st, hfix)))),
    pr.u32_eq_refl(Hp.Cx.im(x)))
  +efi = Equal.trans(Bool, U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st2)), U32.is_eq(Hp.Cx.fi(x), Hp.Cx.fi(x)), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(Hp.Cx.fi(x), z), Lg.St.first(st2), Hp.Cx.fi(x),
      Equal.trans(U32, Lg.St.first(st2), Lg.St.first(st), Hp.Cx.fi(x), pr.make_first(st, r, v),
        Equal.sym(U32, Hp.Cx.fi(x), Lg.St.first(st), pr.fix_fi_eq(x, st, hfix)))),
    pr.u32_eq_refl(Hp.Cx.fi(x)))
  +himfi = pr.fix_im_lt_fi(x, st, hfix)
  +enr = Equal.trans(Bool, Nat.is_eq(Lg.St.nregs(st2), Mc.Mach.regs()), Nat.is_eq(Mc.Mach.regs(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_eq(z, Mc.Mach.regs()), Lg.St.nregs(st2), Mc.Mach.regs(),
      Equal.trans(Nat, Lg.St.nregs(st2), Lg.St.nregs(st), Mc.Mach.regs(), pr.make_nregs(st, r, v), pr.fix_nregs(x, st, hfix))),
    {==})
  +eoutn = Equal.trans(Bool, U32.is_zero(Lg.St.outn(st2)), U32.is_zero(0), True{},
    Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.outn(st2), 0,
      Equal.trans(U32, Lg.St.outn(st2), Lg.St.outn(st), 0, pr.make_outn(st, r, v), pr.fix_outn(x, st, hfix))),
    {==})
  +eout = Equal.trans(Bool, Hp.V.no_out(Lg.St.out(st2)), Hp.V.no_out(Lg.St.out(st)), True{},
    Equal.cong(List<&2, Word(8n)>, Bool, z => Hp.V.no_out(z), Lg.St.out(st2), Lg.St.out(st), pr.make_out(st, r, v)),
    pr.fix_no_out(x, st, hfix))
  pr.part_elim(Hp.V.free(st), x, st, L, {Hp.Room(x, st2, Con{n, L}) == True{} : Bool}, hp,
    F => efree => hnd => hown => hlen =>
      K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
        {Hp.Room(x, st2, Con{n, L}) == True{} : Bool},
        hz => (
          +en_eq = Equal.cong(Bool, U32, z => Bool.pick(U32, z, Lg.St.next(st), Lg.St.reg(st, Mc.R.free())),
            U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, hz)
          +enext2 = Equal.trans(U32, Lg.St.next(st2),
            Bool.pick(U32, U32.is_zero(Lg.St.reg(st, Mc.R.free())), U32.inc(Lg.St.next(st)), Lg.St.next(st)),
            U32.inc(Lg.St.next(st)), enext,
            Equal.cong(Bool, U32, z => Bool.pick(U32, z, U32.inc(Lg.St.next(st)), Lg.St.next(st)),
              U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, hz))
          +efr2 = Equal.trans(U32, Lg.St.reg(st2, Mc.R.free()), R.Alloc.free(st), 0, efree_reg,
            Equal.cong(Bool, U32, z => Bool.pick(U32, z, 0, Hp.Fd(1n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.free()))),
              U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, hz))
          +hinc_lt = pr.u32_lt_inc_of_le_cap(Lg.St.next(st), pr.fix_cap(x, st, hfix))
          +hn_le = pr.u32_le_of_nat(Lg.St.next(st), Lg.St.next(st2),
            N.le_rw_r(U32.to_nat(Lg.St.next(st)), U32.to_nat(U32.inc(Lg.St.next(st))), U32.to_nat(Lg.St.next(st2)),
              Equal.cong(U32, Nat, z => U32.to_nat(z), U32.inc(Lg.St.next(st)), Lg.St.next(st2),
                Equal.sym(U32, Lg.St.next(st2), U32.inc(Lg.St.next(st)), enext2)),
              N.weaken(U32.to_nat(Lg.St.next(st)), U32.to_nat(U32.inc(Lg.St.next(st))),
                pr.u32_lt_nat(Lg.St.next(st), U32.inc(Lg.St.next(st)), hinc_lt))))
          +hf_le_n2 = pr.u32_le_of_nat(Hp.Cx.fi(x), Lg.St.next(st2),
            N.le_trans(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st2)),
              pr.u32_le_nat(Hp.Cx.fi(x), Lg.St.next(st), pr.fix_fi_le_next(x, st, hfix)), pr.u32_le_nat(Lg.St.next(st), Lg.St.next(st2), hn_le)))
          +hfix2 = pr.mk_fix(x, st2, himg, eim, efi, himfi, hf_le_n2, hn, enr, eoutn, eout,
            K.bool.or_l(U32.is_zero(Lg.St.reg(st2, Mc.R.free())),
              Cr.Cir.is_cell(Lg.St.reg(st2, Mc.R.free()), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
              Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.reg(st2, Mc.R.free()), 0, efr2)))
          +efz = pr.some_eq(List<&2, U32>, F, [],
            Equal.trans(Maybe<&2, List<&2, U32>>, Some{F}, Hp.V.free(st), Some{[]},
              Equal.sym(Maybe<&2, List<&2, U32>>, Hp.V.free(st), Some{F}, efree),
              Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(st), Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), 0), Some{[]},
                Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), z),
                  Lg.St.reg(st, Mc.R.free()), 0, K.u32.is_zero_t(Lg.St.reg(st, Mc.R.free()), hz)),
                pr.free_list_zero(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st)))))
          +eL_all = Equal.trans(List<&2, U32>, List.append(&2, U32, L, F), List.append(&2, U32, L, []), L,
            Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, L, z), F, [], efz), pr.mem_app_nil(L))
          +hndL = Equal.trans(Bool, Hp.V.nodup(L), Hp.V.nodup(List.append(&2, U32, L, F)), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), L, List.append(&2, U32, L, F),
              Equal.sym(List<&2, U32>, List.append(&2, U32, L, F), L, eL_all)), hnd)
          +hownL = Equal.trans(Bool, Hp.V.all.own(L, x, st), Hp.V.all.own(List.append(&2, U32, L, F), x, st), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.own(z, x, st), L, List.append(&2, U32, L, F),
              Equal.sym(List<&2, U32>, List.append(&2, U32, L, F), L, eL_all)), hown)
          +hlenL = Equal.trans(Nat, List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
            Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
            Equal.trans(Nat, List.length(&2, U32, L), List.length(&2, U32, List.append(&2, U32, L, F)),
              Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
              Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), L, List.append(&2, U32, L, F),
                Equal.sym(List<&2, U32>, List.append(&2, U32, L, F), L, eL_all)),
              K.nat.is_eq_ok(List.length(&2, U32, List.append(&2, U32, L, F)),
                Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), hlen)), {==})
          +hfree2 = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(st2),
            Hp.Free.list(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), 0), Some{[]},
            Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), z),
              Lg.St.reg(st2, Mc.R.free()), 0, efr2),
            pr.free_list_zero(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2)))
          +hnd2 = Equal.trans(Bool, Hp.V.nodup(List.append(&2, U32, Con{n, L}, [])), Hp.V.nodup(Con{n, L}), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z), List.append(&2, U32, Con{n, L}, []), Con{n, L}, pr.mem_app_nil(Con{n, L})),
            K.bool.and_i(Bool.not(K.Mem(L, n)), Hp.V.nodup(L),
              Equal.cong(Bool, Bool, z => Bool.not(z), K.Mem(L, n), False{}, pr.fresh_not_in_L(x, st, L, hs)), hndL))
          +hown_n = K.bool.and_i(U32.is_le(Hp.Cx.fi(x), n), U32.is_lt(n, Lg.St.next(st2)),
            Equal.trans(Bool, U32.is_le(Hp.Cx.fi(x), n), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), True{},
              Equal.cong(U32, Bool, z => U32.is_le(Hp.Cx.fi(x), z), n, Lg.St.next(st), en_eq), pr.fix_fi_le_next(x, st, hfix)),
            Equal.trans(Bool, U32.is_lt(n, Lg.St.next(st2)), U32.is_lt(Lg.St.next(st), U32.inc(Lg.St.next(st))), True{},
              Equal.trans(Bool, U32.is_lt(n, Lg.St.next(st2)), U32.is_lt(Lg.St.next(st), Lg.St.next(st2)),
                U32.is_lt(Lg.St.next(st), U32.inc(Lg.St.next(st))),
                Equal.cong(U32, Bool, z => U32.is_lt(z, Lg.St.next(st2)), n, Lg.St.next(st), en_eq),
                Equal.cong(U32, Bool, z => U32.is_lt(Lg.St.next(st), z), Lg.St.next(st2), U32.inc(Lg.St.next(st)), enext2)),
              hinc_lt))
          +hown2 = Equal.trans(Bool, Hp.V.all.own(List.append(&2, U32, Con{n, L}, []), x, st2), Hp.V.all.own(Con{n, L}, x, st2), True{},
            Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.own(z, x, st2), List.append(&2, U32, Con{n, L}, []), Con{n, L},
              pr.mem_app_nil(Con{n, L})),
            K.bool.and_i(Hp.V.own(x, st2, n), Hp.V.all.own(L, x, st2), hown_n, pr.all_own_next_le(L, x, st, st2, hn_le, hownL)))
          +en2_nat = Equal.trans(Nat, U32.to_nat(Lg.St.next(st2)), U32.to_nat(U32.inc(Lg.St.next(st))), 1n+U32.to_nat(Lg.St.next(st)),
            Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(st2), U32.inc(Lg.St.next(st)), enext2),
            pr.u32_inc_nat_cap(Lg.St.next(st), pr.fix_cap(x, st, hfix)))
          +esub2 = Equal.trans(Nat, Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))),
            Nat.sub(1n+U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
            1n+Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
            Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(Hp.Cx.fi(x))), U32.to_nat(Lg.St.next(st2)),
              1n+U32.to_nat(Lg.St.next(st)), en2_nat),
            pr.nat_sub_succ_l(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)),
              pr.u32_le_nat(Hp.Cx.fi(x), Lg.St.next(st), pr.fix_fi_le_next(x, st, hfix))))
          +elen2 = Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, Con{n, L}, [])),
            1n+List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))),
            Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), List.append(&2, U32, Con{n, L}, []), Con{n, L},
              pr.mem_app_nil(Con{n, L})),
            Equal.trans(Nat, 1n+List.length(&2, U32, L), 1n+Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
              Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))),
              Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, L),
                Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), hlenL),
              Equal.sym(Nat, Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))),
                1n+Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), esub2)))
          +hpart2 = Equal.trans(Bool, Hp.Part(x, st2, Con{n, L}), Hp.Part.of(Some{[]}, x, st2, Con{n, L}), True{},
            Equal.cong(Maybe<&2, List<&2, U32>>, Bool, z => Hp.Part.of(z, x, st2, Con{n, L}), Hp.V.free(st2), Some{[]}, hfree2),
            K.bool.and_i(Hp.V.nodup(List.append(&2, U32, Con{n, L}, [])) && Hp.V.all.own(List.append(&2, U32, Con{n, L}, []), x, st2),
              Nat.is_eq(List.length(&2, U32, List.append(&2, U32, Con{n, L}, [])), Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))),
              K.bool.and_i(Hp.V.nodup(List.append(&2, U32, Con{n, L}, [])), Hp.V.all.own(List.append(&2, U32, Con{n, L}, []), x, st2), hnd2, hown2),
              Equal.trans(Bool,
                Nat.is_eq(List.length(&2, U32, List.append(&2, U32, Con{n, L}, [])), Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))),
                Nat.is_eq(Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))), Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))),
                True{},
                Equal.cong(Nat, Bool, z => Nat.is_eq(z, Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))),
                  List.length(&2, U32, List.append(&2, U32, Con{n, L}, [])),
                  Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))), elen2),
                K.nat.is_eq_refl(Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))))))
          K.bool.and_i(Hp.Part(x, st2, Con{n, L}), Hp.Fix(x, st2), hpart2, hfix2)),
        hnz => (
          +f = Lg.St.reg(st, Mc.R.free())
          +en_eq = Equal.cong(Bool, U32, z => Bool.pick(U32, z, Lg.St.next(st), f),
            U32.is_zero(f), False{}, hnz)
          +enext2 = Equal.trans(U32, Lg.St.next(st2),
            Bool.pick(U32, U32.is_zero(f), U32.inc(Lg.St.next(st)), Lg.St.next(st)), Lg.St.next(st), enext,
            Equal.cong(Bool, U32, z => Bool.pick(U32, z, U32.inc(Lg.St.next(st)), Lg.St.next(st)), U32.is_zero(f), False{}, hnz))
          +f2 = Hp.Fd(1n, Lg.St.cells(st), f)
          +efr2 = Equal.trans(U32, Lg.St.reg(st2, Mc.R.free()), R.Alloc.free(st), f2, efree_reg,
            Equal.cong(Bool, U32, z => Bool.pick(U32, z, 0, f2), U32.is_zero(f), False{}, hnz))
          pr.free_list_head_elim(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), f, F, {Hp.Room(x, st2, Con{n, L}) == True{} : Bool}, hnz, efree,
            k => F2 => ek => eF => htg => hr2 => (
              +hnd_c = Equal.trans(Bool, Hp.V.nodup(List.append(&2, U32, L, Con{f, F2})), Hp.V.nodup(List.append(&2, U32, L, F)), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(List.append(&2, U32, L, z)), Con{f, F2}, F,
                  Equal.sym(List<&2, U32>, F, Con{f, F2}, eF)), hnd)
              +hown_c = Equal.trans(Bool, Hp.V.all.own(List.append(&2, U32, L, Con{f, F2}), x, st),
                Hp.V.all.own(List.append(&2, U32, L, F), x, st), True{},
                Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.own(List.append(&2, U32, L, z), x, st), Con{f, F2}, F,
                  Equal.sym(List<&2, U32>, F, Con{f, F2}, eF)), hown)
              +hndF = pr.nodup_app_r(L, Con{f, F2}, hnd_c)
              +hnmF2 = K.bool.not_t(K.Mem(F2, f), K.bool.and_l(Bool.not(K.Mem(F2, f)), Hp.V.nodup(F2), hndF))
              +hfl2_k = pr.free_list_put_outside(k, Lg.St.cells(st), f2, f, v, F2, hr2, hnmF2)
              +hfl2_1k = pr.free_list_mono(k, Cr.Cir.Cells.set(Lg.St.cells(st), f, v), f2, F2, hfl2_k)
              +ecells_f = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st2), Cr.Cir.Cells.set(Lg.St.cells(st), n, v),
                Cr.Cir.Cells.set(Lg.St.cells(st), f, v), ecells,
                Equal.cong(U32, Cr.Cir.Cells, z => Cr.Cir.Cells.set(Lg.St.cells(st), z, v), n, f, en_eq))
              +hfree2 = Equal.trans(Maybe<&2, List<&2, U32>>, Hp.V.free(st2),
                Hp.Free.list(1n+k, Cr.Cir.Cells.set(Lg.St.cells(st), f, v), f2), Some{F2},
                Equal.trans(Maybe<&2, List<&2, U32>>,
                  Hp.Free.list(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.free())),
                  Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.free())),
                  Hp.Free.list(1n+k, Cr.Cir.Cells.set(Lg.St.cells(st), f, v), f2),
                  Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(U32.to_nat(z), Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.free())),
                    Lg.St.next(st2), Lg.St.next(st), enext2),
                  Equal.trans(Maybe<&2, List<&2, U32>>,
                    Hp.Free.list(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.free())),
                    Hp.Free.list(1n+k, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.free())),
                    Hp.Free.list(1n+k, Cr.Cir.Cells.set(Lg.St.cells(st), f, v), f2),
                    Equal.cong(Nat, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(z, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.free())),
                      U32.to_nat(Lg.St.next(st)), 1n+k, ek),
                    Equal.trans(Maybe<&2, List<&2, U32>>,
                      Hp.Free.list(1n+k, Lg.St.cells(st2), Lg.St.reg(st2, Mc.R.free())),
                      Hp.Free.list(1n+k, Cr.Cir.Cells.set(Lg.St.cells(st), f, v), Lg.St.reg(st2, Mc.R.free())),
                      Hp.Free.list(1n+k, Cr.Cir.Cells.set(Lg.St.cells(st), f, v), f2),
                      Equal.cong(Cr.Cir.Cells, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(1n+k, z, Lg.St.reg(st2, Mc.R.free())),
                        Lg.St.cells(st2), Cr.Cir.Cells.set(Lg.St.cells(st), f, v), ecells_f),
                      Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(1n+k, Cr.Cir.Cells.set(Lg.St.cells(st), f, v), z),
                        Lg.St.reg(st2, Mc.R.free()), f2, efr2)))), hfl2_1k)
              +hnd2 = Equal.trans(Bool, Hp.V.nodup(Con{n, List.append(&2, U32, L, F2)}),
                Hp.V.nodup(Con{f, List.append(&2, U32, L, F2)}), True{},
                Equal.cong(U32, Bool, z => Hp.V.nodup(Con{z, List.append(&2, U32, L, F2)}), n, f, en_eq),
                pr.nodup_move_mid(L, f, F2, hnd_c))
              +hn_le = pr.u32_le_of_nat(Lg.St.next(st), Lg.St.next(st2),
                N.le_rw_r(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(st2)),
                  Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(st), Lg.St.next(st2), Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), enext2)),
                  N.le_refl(U32.to_nat(Lg.St.next(st)))))
              +hown2 = pr.all_own_next_le(Con{n, List.append(&2, U32, L, F2)}, x, st, st2, hn_le,
                Equal.trans(Bool, Hp.V.all.own(Con{n, List.append(&2, U32, L, F2)}, x, st),
                  Hp.V.all.own(Con{f, List.append(&2, U32, L, F2)}, x, st), True{},
                  Equal.cong(U32, Bool, z => Hp.V.all.own(Con{z, List.append(&2, U32, L, F2)}, x, st), n, f, en_eq),
                  pr.all_own_move_mid(L, f, F2, x, st, hown_c)))
              +elen2 = Equal.trans(Nat, 1n+List.length(&2, U32, List.append(&2, U32, L, F2)),
                List.length(&2, U32, List.append(&2, U32, L, F)),
                Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))),
                Equal.trans(Nat, 1n+List.length(&2, U32, List.append(&2, U32, L, F2)),
                  List.length(&2, U32, List.append(&2, U32, L, Con{f, F2})),
                  List.length(&2, U32, List.append(&2, U32, L, F)),
                  Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, L, Con{f, F2})),
                    1n+List.length(&2, U32, List.append(&2, U32, L, F2)), pr.len_app_con(L, f, F2)),
                  Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, List.append(&2, U32, L, z)), Con{f, F2}, F,
                    Equal.sym(List<&2, U32>, F, Con{f, F2}, eF))),
                Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, L, F)),
                  Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
                  Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))),
                  K.nat.is_eq_ok(List.length(&2, U32, List.append(&2, U32, L, F)),
                    Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), hlen),
                  Equal.cong(U32, Nat, z => Nat.sub(U32.to_nat(z), U32.to_nat(Hp.Cx.fi(x))), Lg.St.next(st), Lg.St.next(st2),
                    Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), enext2))))
              +hpart2 = Equal.trans(Bool, Hp.Part(x, st2, Con{n, L}), Hp.Part.of(Some{F2}, x, st2, Con{n, L}), True{},
                Equal.cong(Maybe<&2, List<&2, U32>>, Bool, z => Hp.Part.of(z, x, st2, Con{n, L}), Hp.V.free(st2), Some{F2}, hfree2),
                K.bool.and_i(Hp.V.nodup(Con{n, List.append(&2, U32, L, F2)}) && Hp.V.all.own(Con{n, List.append(&2, U32, L, F2)}, x, st2),
                  Nat.is_eq(1n+List.length(&2, U32, List.append(&2, U32, L, F2)), Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))),
                  K.bool.and_i(Hp.V.nodup(Con{n, List.append(&2, U32, L, F2)}), Hp.V.all.own(Con{n, List.append(&2, U32, L, F2)}, x, st2), hnd2, hown2),
                  Equal.trans(Bool,
                    Nat.is_eq(1n+List.length(&2, U32, List.append(&2, U32, L, F2)), Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))),
                    Nat.is_eq(Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))), Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))),
                    True{},
                    Equal.cong(Nat, Bool, z => Nat.is_eq(z, Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))),
                      1n+List.length(&2, U32, List.append(&2, U32, L, F2)),
                      Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x))), elen2),
                    K.nat.is_eq_refl(Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Hp.Cx.fi(x)))))))
              +hfr2_ok = K.bool.case(U32.is_zero(f2),
                {U32.is_zero(Lg.St.reg(st2, Mc.R.free())) ||
                  Cr.Cir.is_cell(Lg.St.reg(st2, Mc.R.free()), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) == True{} : Bool},
                hf2z => K.bool.or_l(U32.is_zero(Lg.St.reg(st2, Mc.R.free())),
                  Cr.Cir.is_cell(Lg.St.reg(st2, Mc.R.free()), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
                  Equal.trans(Bool, U32.is_zero(Lg.St.reg(st2, Mc.R.free())), U32.is_zero(f2), True{},
                    Equal.cong(U32, Bool, z => U32.is_zero(z), Lg.St.reg(st2, Mc.R.free()), f2, efr2), hf2z)),
                hf2nz =>
                  pr.free_list_head_elim(k, Lg.St.cells(st), f2, F2,
                    {U32.is_zero(Lg.St.reg(st2, Mc.R.free())) ||
                      Cr.Cir.is_cell(Lg.St.reg(st2, Mc.R.free()), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)) == True{} : Bool},
                    hf2nz, hr2,
                    k3 => F3 => ek3 => eF2 => htg3 => hr3 => (
                      +hmf2 = Equal.trans(Bool, K.Mem(F2, f2), K.Mem(Con{f2, F3}, f2), True{},
                        Equal.cong(List<&2, U32>, Bool, z => K.Mem(z, f2), F2, Con{f2, F3}, eF2), pr.mem_con_self(f2, F3))
                      +hof2 = pr.all_own_mem(Con{n, List.append(&2, U32, L, F2)}, x, st2, f2, hown2,
                        K.bool.or_r(U32.is_eq(n, f2), K.Mem(List.append(&2, U32, L, F2), f2), pr.mem_app_r(L, F2, f2, hmf2)))
                      +hfif2 = Equal.trans(Bool, U32.is_le(Lg.St.first(st2), f2), U32.is_le(Hp.Cx.fi(x), f2), True{},
                        Equal.cong(U32, Bool, z => U32.is_le(z, f2), Lg.St.first(st2), Hp.Cx.fi(x),
                          Equal.sym(U32, Hp.Cx.fi(x), Lg.St.first(st2), pr.u32_eq_ok(Hp.Cx.fi(x), Lg.St.first(st2), efi))),
                        K.bool.and_l(U32.is_le(Hp.Cx.fi(x), f2), U32.is_lt(f2, Lg.St.next(st2)), hof2))
                      +hicf2 = K.bool.or_r(Bool.not(U32.is_zero(f2)) && U32.is_le(f2, Lg.St.image(st2)),
                        U32.is_le(Lg.St.first(st2), f2) && U32.is_lt(f2, Lg.St.next(st2)),
                        K.bool.and_i(U32.is_le(Lg.St.first(st2), f2), U32.is_lt(f2, Lg.St.next(st2)), hfif2,
                          K.bool.and_r(U32.is_le(Hp.Cx.fi(x), f2), U32.is_lt(f2, Lg.St.next(st2)), hof2)))
                      K.bool.or_r(U32.is_zero(Lg.St.reg(st2, Mc.R.free())),
                        Cr.Cir.is_cell(Lg.St.reg(st2, Mc.R.free()), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
                        Equal.trans(Bool, Cr.Cir.is_cell(Lg.St.reg(st2, Mc.R.free()), Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
                          Cr.Cir.is_cell(f2, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)), True{},
                          Equal.cong(U32, Bool, z => Cr.Cir.is_cell(z, Lg.St.image(st2), Lg.St.first(st2), Lg.St.next(st2)),
                            Lg.St.reg(st2, Mc.R.free()), f2, efr2), hicf2)))))
              +hf_le_n2 = Equal.trans(Bool, U32.is_le(Hp.Cx.fi(x), Lg.St.next(st2)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), True{},
                Equal.cong(U32, Bool, z => U32.is_le(Hp.Cx.fi(x), z), Lg.St.next(st2), Lg.St.next(st), enext2),
                pr.fix_fi_le_next(x, st, hfix))
              +hfix2 = pr.mk_fix(x, st2, himg, eim, efi, himfi, hf_le_n2, hn, enr, eoutn, eout, hfr2_ok)
              K.bool.and_i(Hp.Part(x, st2, Con{n, L}), Hp.Fix(x, st2), hpart2, hfix2))))))

# H and Cov unpackers / builders
def pr.h_elim(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, -G: Type, +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  cont: @+hroom: {Hp.Room(x, st, L) == True{} : Bool} ->
    @+hcnt: {Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool} ->
    @+hclo: {Hp.Clo(x, st, L) == True{} : Bool} ->
    @+hrts: {Hp.Rts(rs, x, st) == True{} : Bool} ->
    @+hfrs: {Hp.Frs(fs, x, st) == True{} : Bool} ->
    @+hchs: {Hp.Chs(chs, x, st) == True{} : Bool} ->
    @+hcov: {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool} -> G) -> G:
  +h6 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), hh)
  +hcov = K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), hh)
  +h5 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), h6)
  +hchs = K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), h6)
  +h4 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st),
    Hp.Frs(fs, x, st), h5)
  +hfrs = K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st),
    Hp.Frs(fs, x, st), h5)
  +h3 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), h4)
  +hrts = K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), h4)
  +h2 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), h3)
  +hclo = K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), h3)
  +hroom = K.bool.and_l(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), h2)
  +hcnt = K.bool.and_r(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), h2)
  cont(hroom, hcnt, hclo, hrts, hfrs, hchs, hcov)

def pr.mk_h(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hcnt: {Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool},
  +hclo: {Hp.Clo(x, st, L) == True{} : Bool},
  +hrts: {Hp.Rts(rs, x, st) == True{} : Bool},
  +hfrs: {Hp.Frs(fs, x, st) == True{} : Bool},
  +hchs: {Hp.Chs(chs, x, st) == True{} : Bool},
  +hcov: {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}:
  +h2 = K.bool.and_i(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), hroom, hcnt)
  +h3 = K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), h2, hclo)
  +h4 = K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), h3, hrts)
  +h5 = K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st),
    Hp.Frs(fs, x, st), h4, hfrs)
  +h6 = K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), h5, hchs)
  K.bool.and_i(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h6, hcov)

def pr.cov_elim(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, -G: Type, +hcov: {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool},
  cont: @+hgo: {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)) == True{} : Bool} ->
    @+hin: {Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L) == True{} : Bool} ->
    @+hstat: {Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n) == True{} : Bool} -> G) -> G:
  +h12 = K.bool.and_l(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)) && Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L),
    Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov)
  +hstat = K.bool.and_r(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)) && Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L),
    Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov)
  cont(K.bool.and_l(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)), Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L), h12),
    K.bool.and_r(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)), Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L), h12),
    hstat)

def pr.mk_cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>,
  +hgo: {Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L) == True{} : Bool},
  +hstat: {Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n) == True{} : Bool}) ->
  {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool}:
  K.bool.and_i(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)) && Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L),
    Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n),
    K.bool.and_i(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)), Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L), hgo, hin),
    hstat)

# =============================================================================
# Section 4: Remaining open defs (to be filled next)
# =============================================================================

def R.inc.spec(x, st, L, rs, fs, chs, r, c, d, t, hs, hr, hn, hb):
  ?TODO

def R.push.spec(x, st, L, rs, fs, chs, fr, h, a, b, ca, cb, hs, he):
  ?TODO

def R.pop.spec(x, st, L, rs, fr, fs, chs, hs):
  ?TODO

def R.swap.spec(x, st, L, rs, fs, chs, fr, fr2, v, h, hs, hh, hk, he):
  ?TODO

def R.one.spec(x, st, L, rs, fs, chs, r, c, t, hs, hr, hw):
  ?TODO

def R.h.node(x, st, L, rs, fs, chs, r, v, ps, t, hs, hr, hn, hc):
  ?TODO

def R.h.arg(x, st, L, rs, fs, chs, r, ag, c, ln, as, hs, hr, hn):
  ?TODO
